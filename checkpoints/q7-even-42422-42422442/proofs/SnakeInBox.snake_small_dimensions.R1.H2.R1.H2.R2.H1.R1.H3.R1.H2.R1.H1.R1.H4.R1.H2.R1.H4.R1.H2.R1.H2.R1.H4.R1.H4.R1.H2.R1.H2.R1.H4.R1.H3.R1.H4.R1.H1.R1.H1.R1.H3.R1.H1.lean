import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 14362001436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1071941932593037320) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 9002677715489687502856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13356032135) (lf 117658683621404) (lf 13356032135) (lf 13356032135)) (node (lf 105564995961004) (lf 1135039058096914462) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 1130494775867523092) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 7969876222341210996748) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161436819) (lf 954862087988478004) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 9371729710346070769708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369885) (lf 1130522264866586662) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443678910) (lf 972858889278717972) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 16912449552) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 1080976073640476736) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1130531063107223622) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 1098968476817162276) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3342711) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 918839882200645660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1130500272888872972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 5460875833932270125068) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 1134996726899245086) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 16107552814) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 1062934734143586324) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 7969669057857863204878) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 131954281570368) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 9371909854331165917228) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 96767425773616) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 6789194535126662774806) (lf 3326211) (lf 3326211))) (node (node (lf 15033958558) (lf 819754091852234768) (lf 15033958558) (lf 15033958558)) (node (lf 565315) (lf 1080981572004003916) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 138004682096720) (lf 7449927719) (lf 7449927719)) (node (lf 3473723) (lf 9076861034940148318264) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630814725) (lf 3178881) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510351) (lf 1144031961552699420) (lf 97318524510351) (lf 97318524510351)) (node (lf 184723389906960) (lf 1130534357749841932) (lf 184723389906960) (lf 184723389906960)) (node (lf 16040911023) (lf 666609716033650700) (lf 16040911023) (lf 16040911023))) (node (node (lf 25840603766799) (lf 15033983072) (lf 25840603766799) (lf 25840603766799)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 137998776270870) (lf 761931) (lf 761931)) (node (lf 16443449529) (lf 7969786151448175050766) (lf 16443449529) (lf 16443449529))) (node (node (lf 819742003734659206) (lf 1144052854756982908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 9371900848231422787630) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 891813891691561016) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 7231916400593078714404) (lf 3457297) (lf 3457297))) (node (node (lf 10773348927598900822020) (lf 1135012667535654928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 1135039062526099552) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140266084) (lf 1130538761970434152) (lf 197919140266084) (lf 197919140266084)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 123156241842192) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715651726) (lf 139648580960286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726246480931749908) (lf 891797947900542990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880275) (lf 738667310071709708) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 131954482970668) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508503) (lf 16107864148) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728715) (lf 972867689868099620) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 6789140490831622602772) (lf 8389566573) (lf 8389566573))) (node (node (lf 1261038683465875464) (lf 810734797835190288) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 16980091053) (lf 1080980470881746996) (lf 16980091053) (lf 16980091053)) (node (lf 1925283) (lf 972885282054144068) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 882795692287361060) (lf 3473695) (lf 3473695))) (node (node (lf 127005875364007) (lf 1135030259721961488) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143175) (lf 1130494775062216712) (lf 15638143175) (lf 15638143175)) (node (lf 16040943819) (lf 6493884492663606050824) (lf 16040943819) (lf 16040943819)) (lf 3211609)))) (node (node (node (node (lf 90119) (lf 3162479) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 17046683676) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1107970729612066824) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 7969669054559328321544) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1188959098322862084) (lf 138549404860444) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131954281685164) (lf 112161729380396) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804250415303) (lf 1130504671472320532) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 9076861010750892507148) (lf 16443416757) (lf 16443416757))) (node (node (lf 5704425491) (lf 1135006073083625524) (lf 5704425491) (lf 5704425491)) (node (lf 1515577) (lf 1080962878158569516) (lf 1515577) (lf 1515577)) (node (lf 14832804045) (lf 1130533259983028262) (lf 14832804045) (lf 14832804045)) (node (lf 8523849825) (lf 9076770943156391444500) (lf 8523849825) (lf 8523849825))) (node (node (lf 10551960982613777399822) (lf 819749693805658128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 9298113881832055013440) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 8781623046772594769956) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1144019866924613660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735787) (lf 6493893502061884063756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 112162266251316) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 1130537656821645332) (lf 6510288981) (lf 6510288981)) (node (lf 16577781975) (lf 6789140487533087719438) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838725143) (lf 131955087138892) (lf 5838725143) (lf 5838725143)) (node (lf 1548443) (lf 1144046258291195948) (lf 1548443) (lf 1548443)) (node (lf 2089183) (lf 1044931880975925296) (lf 2089183) (lf 2089183)) (node (lf 3178761) (lf 8707745990788493377558) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 1135006070465789968) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1144046260438679628) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1044953871208480856) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 9076861042636729712710) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 1597456) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 138554572242972) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309199059) (lf 1130538755796418572) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107185) (lf 8781316788803793485836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9961448974183116652550) (lf 16912769148) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 123158187999296) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 1071941933532561430) (lf 680011) (lf 680011)) (node (lf 135256306548920) (lf 9076861011850404134926) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 963870386419851398) (lf 98959536390160) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 942187) (lf 1130522266074546232) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 8560081973902582349860) (lf 3424537) (lf 3424537))) (node (node (lf 810742502000967812) (lf 1008918473160097808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1468220762288046086) (lf 96767426125872) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 24160051302) (lf 1130537662727225452) (lf 24160051302) (lf 24160051302)) (lf 3178833))) (node (node (node (lf 2617434119) (lf 139648916504592) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 1080958479172468766) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 972862741193359374) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 8781388846397831544844) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 1144021519279570988) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 16107880534) (lf 105015777091751) (lf 105015777091751)) (node (lf 1663131) (lf 1098968479434702884) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 7969732111551181389844) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261056277933621256) (lf 1134993975837704208) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592287) (lf 9298167918430513791028) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1130533261996294212) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8781532974780047196196) (lf 3227941) (lf 3227941))) (node (node (lf 1035927981061849222) (lf 1144052852273938448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564237449) (lf 1130504670667014152) (lf 14564237449) (lf 14564237449)) (node (lf 68726792478797) (lf 7969624018563054534664) (lf 68726792478797) (lf 68726792478797)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 1144008871808172060) (lf 130304007577771) (lf 130304007577771)) (node (lf 59929625468997) (lf 666609718919331852) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 7969786148149640167432) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 774708756708950046) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 138550008840236) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 1130512368053829652) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 6789068429939049660430) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 954863187500105782) (lf 5704687637) (lf 5704687637)) (node (lf 4362543157) (lf 7822338316140471222316) (lf 4362543157) (lf 4362543157)) (node (lf 8523620447) (lf 1130537658029604902) (lf 8523620447) (lf 8523620447)) (node (lf 211114689265728) (lf 7231862349700968775702) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 12819095695) (lf 1008900880973791248) (lf 12819095695) (lf 12819095695)) (node (lf 11806208975238779568176) (lf 9371909865326282195008) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074085041038983332) (lf 1130538759688732742) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 9076861023945032040484) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 61026184060967) (lf 131955086163996) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059348295822) (lf 137998105182220) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175194343) (lf 7969633027961332547596) (lf 16175194343) (lf 16175194343))) (node (node (lf 94567463469188) (lf 12215148598) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272279) (lf 1130494776001740822) (lf 15101272279) (lf 15101272279)) (node (lf 16577896681) (lf 7969732108252646506510) (lf 16577896681) (lf 16577896681))) (node (node (lf 47832447049751) (lf 1144030864524427348) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 7896026214343152943150) (lf 1564827) (lf 1564827)) (node (lf 6510288977) (lf 1071953478740197424) (lf 6510288977) (lf 6510288977)) (node (lf 3326217) (lf 6789149506826970382372) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 954863182198259728) (lf 1368227) (lf 1368227)) (node (lf 11953868503918561476612) (lf 1135039061720793172) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 9076861061328427384936) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 95668450738192) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 95668115193886) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 738675560569667598) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587504) (lf 6789077436038792790028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 96217938911371) (lf 878297596391964716) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424759972) (lf 116561923440716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810643) (lf 792723704772952100) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 7231799298206673846292) (lf 2056315) (lf 2056315))) (node (node (lf 5972877333) (lf 116553869918224) (lf 5972877333) (lf 5972877333)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1130533261190987832) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 9076590807967389319204) (lf 3391773) (lf 3391773))) (node (node (lf 8412526040113556504708) (lf 963886874261880848) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761479) (lf 1130480481410842632) (lf 1761479) (lf 1761479)) (node (lf 1908967) (lf 1130538762238869612) (lf 1908967) (lf 1908967)) (lf 3424597))) (node (node (node (lf 10134560903) (lf 94568939094044) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 8264961087021922041886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002018649834406084) (lf 1130533258372415502) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 792710505600253964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389073414974177288) (lf 954858789453594670) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 138553498501216) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1130504672680280102) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 9076536755975767752724) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1302683) (lf 12080021520) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 9298023804341949300790) (lf 8523341879) (lf 8523341879)) (node (lf 7047258149) (lf 1130537660042870852) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 8560181053094384680996) (lf 3211559) (lf 3211559))) (node (node (lf 11745468587) (lf 131951998779420) (lf 11745468587) (lf 11745468587)) (node (lf 118760544960648) (lf 1130512367248523272) (lf 118760544960648) (lf 118760544960648)) (node (lf 13429788191944845590572) (lf 6493893499862860808200) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3211639) (lf 1138823) (lf 1138823)) (node (lf 130304812916909) (lf 864790088797028380) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 747682759690207244) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 8707745983091911983112) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13624270987) (lf 918823944785068062) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 112161863598126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 972862741596012564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390070) (lf 6493929531958414721038) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 116560313360530) (lf 1135007172595253302) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953526453) (lf 9298077842039919706156) (lf 12953526453) (lf 12953526453)) (node (lf 8523603999) (lf 882802294390292528) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 8560027923010472411158) (lf 3187075) (lf 3187075))) (node (node (lf 15101075615) (lf 918829986595848208) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 7896161338824648720460) (lf 12953559225) (lf 12953559225)) (node (lf 7047274567) (lf 138004279394384) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 9076861030542101807152) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 131955623100444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978770662473870) (lf 1130531059214909452) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16175194287) (lf 6051198665889813790732) (lf 16175194287) (lf 16175194287))) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 117659958689846) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272277) (lf 1130511268676403222) (lf 15101272277) (lf 15101272277)) (node (lf 16577798329) (lf 9002749776382260445198) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782145171) (lf 131956429316192) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 9298023799943902789678) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 1107982275759226928) (lf 876645) (lf 876645)) (node (lf 3211535) (lf 7969741127546529169444) (lf 3211535) (lf 3211535))) (node (node (lf 29140078338053) (lf 1144014369366392848) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295867589) (lf 9371954913417183887446) (lf 14295867589) (lf 14295867589)) (node (lf 16577781927) (lf 1071984265065775208) (lf 16577781927) (lf 16577781927)) (lf 3342661))) (node (node (node (lf 1105927) (lf 105564055535632) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 117658348077086) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327403610133) (lf 1130500273023090702) (lf 64327403610133) (lf 64327403610133)) (node (lf 132506990739632) (lf 6493992581253686394892) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 783713206178758790) (lf 918841537910636588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424645268) (lf 138552156323916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827027) (lf 891802896575283236) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8559964871516177481748) (lf 2089211) (lf 2089211))) (node (node (lf 3825377289) (lf 139646432673808) (lf 3825377289) (lf 3825377289)) (node (lf 12953559213) (lf 7822338320538517733428) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 891820488761327684) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 7969822192339821985828) (lf 3522845) (lf 3522845))) (node (node (lf 10847144907794593103878) (lf 1144030862041055248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 1130484879457419272) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 5239505895649074839560) (lf 1925227) (lf 1925227)) (lf 3424599))) (node (node (node (lf 11208351879) (lf 100066497314844) (lf 11208351879) (lf 11208351879)) (node (lf 106114751783085) (lf 7896161313535881281566) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 698140415546802196) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 7231952416195958210572) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 1144009973803499566) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369941) (lf 1130512369261789222) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227999) (lf 8560081965106489327636) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10478164980977407000588) (lf 14227767312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 9298167919530025418806) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 138001997496390) (lf 7852564517) (lf 7852564517)) (node (lf 3375405) (lf 972867685371740196) (lf 3375405) (lf 3375405))) (node (node (lf 8633859947400709554314) (lf 12214255644) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 1044920334828765192) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 6493920521460625080328) (lf 132507057873101) (lf 132507057873101)) (lf 3178857))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 15033171996) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921925) (lf 1130534357481406472) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823949) (lf 6493929528659879837704) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1122313) (lf 123156241842204) (lf 1122313) (lf 1122313)) (node (lf 131953275027628) (lf 95669054717996) (lf 131953275027628) (lf 131953275027628)) (node (lf 103366625961301253300994070) (lf 792718756500865044) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 891789697402585100) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 963869287243235380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7527082324569524437036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1044926383417786406) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443547838) (lf 1062930883168305172) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10551816850382935736334) (lf 17046683664) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292319) (lf 9298077853035035983936) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 1062958374113345606) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 1107975676206120996) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 954868679756480540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 828747552983023628) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1648378493627318318) (lf 5534662810227242549260) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 24740957921293) (lf 1144003926154002462) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 138550143057966) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348821) (lf 1130533258775068692) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 8559964868217642598414) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 1135012670153392192) (lf 2080563219) (lf 2080563219)) (node (lf 1564861) (lf 1080987067414741036) (lf 1564861) (lf 1564861)) (node (lf 1827031) (lf 138000521101360) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 792716003158392854) (lf 3350935) (lf 3350935))) (node (node (lf 15033958558) (lf 918833285130780688) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 9371909871923351961676) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 138005084799056) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 972885277557784644) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9463472261) (lf 3244417) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221931) (lf 131956428505116) (lf 131403519221931) (lf 131403519221931)) (node (lf 184724396580880) (lf 1098963530625744908) (lf 184724396580880) (lf 184724396580880)) (node (lf 17114718383) (lf 7969660049559096819724) (lf 17114718383) (lf 17114718383))) (node (node (lf 25840603750411) (lf 1966115) (lf 25840603750411) (lf 25840603750411)) (node (lf 101716973625493) (lf 112163071557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1007709) (lf 1044920335768289302) (lf 1007709) (lf 1007709)) (node (lf 15638143161) (lf 828740402130911246) (lf 15638143161) (lf 15638143161))) (node (node (lf 963857191810515078) (lf 86863432089616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1080981569990737966) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1130512370469748792) (lf 942183) (lf 942183)) (node (lf 3277079) (lf 7305703376888051138596) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499013) (lf 1144019866924613648) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172895966150788) (lf 1144046261780856928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 1071986464089030764) (lf 197919140266084) (lf 197919140266084)) (lf 3293511))) (node (node (node (lf 1543626759) (lf 16107462672) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 6420241643651337650206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 1130512367651176462) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 1135001675037114412) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633159703) (lf 138552693194836) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 8389566525) (lf 7231862348601457147924) (lf 8389566525) (lf 8389566525))) (node (node (lf 1261056275651919880) (lf 918821190502694928) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564735) (lf 9298113875234985246772) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 1044942876092203076) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 7969876235535350530084) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 1144037459110920208) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564253833) (lf 792718755695558664) (lf 14564253833) (lf 14564253833)) (node (lf 16040943787) (lf 6789032397843495747592) (lf 16040943787) (lf 16040943787)) (lf 3277145)))) (node (node (node (node (lf 548871) (lf 3244399) (lf 548871) (lf 548871)) (node (lf 90671650296583557193433100) (lf 864785690750451740) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162629) (lf 1130538755527983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 6493992579054663139336) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9195012228) (lf 139648916504604) (lf 9195012228) (lf 9195012228)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 882790749048438804) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 5534689832924518449166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46731190509587) (lf 1144013272338382900) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 9371756731943835041836) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353237) (lf 1071947981182058534) (lf 16980353237) (lf 16980353237)) (node (lf 8523849793) (lf 9076861015148939018260) (lf 8523849793) (lf 8523849793))) (node (node (lf 10671546511) (lf 864785690750451728) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 8265105220901695832128) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 1098987171132375110) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 9076770951952484466724) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 954875276826345500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 891797947766325260) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 6789041407241773760524) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000834017446539126980612) (lf 11678277678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054346977364) (lf 1130538756333289492) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577781943) (lf 7231862345302922264590) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1144026466477916236) (lf 5838921751) (lf 5838921751)) (node (lf 2056381) (lf 9372080991117006307372) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 1130531061630828592) (lf 1826975) (lf 1826975)) (node (lf 3211529) (lf 972859988790345750) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 1144013269854748688) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 8265105231896812109908) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1130531064315183192) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 1062968266563715152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 94568939094032) (lf 10000375941) (lf 10000375941)) (node (lf 131404458762415) (lf 139654083887132) (lf 131404458762415) (lf 131404458762415)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 9076464693983683182604) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961448981879765196810) (lf 16913031292) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702859460757) (lf 16107700288) (lf 134702859460757) (lf 134702859460757)) (node (lf 679963) (lf 1098963531296833558) (lf 679963) (lf 679963)) (node (lf 1108019664322756792) (lf 6051207677487115059220) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7896026205551422750854) (lf 100059182235664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 9371954891426951331886) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 1044936279022436408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 8707655926492527198244) (lf 3473689) (lf 3473689))) (node (node (lf 1026919682631049378) (lf 131955086163984) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1468229558381068294) (lf 16844980251) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 24160051300) (lf 1108015258624950299) (lf 24160051300) (lf 24160051300)) (lf 3211601))) (node (node (node (lf 4764917767) (lf 89620801110044) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 7895990176750040891422) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311307415701) (lf 1044920335231418382) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 9002749775282748817420) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44533509398541) (lf 810743601377476654) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091735) (lf 138552827412566) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956932425629850) (lf 1107975678689460260) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703836) (lf 8560027921910960783380) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269787) (lf 1144001175226662928) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 1135039059573309492) (lf 8523358271) (lf 8523358271)) (node (lf 7315726437) (lf 1071964473856475204) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 9076680879959936892964) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 10603446300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 882790748243132424) (lf 15637979273) (lf 15637979273)) (node (lf 68726792478765) (lf 8707493781512778776584) (lf 68726792478765) (lf 68726792478765)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 864786790262095900) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 1130484879725854732) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 828737103596027912) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476770955) (lf 783715955963707422) (lf 11476770955) (lf 11476770955)) (node (lf 16308936883) (lf 139649520484396) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 85222083919892) (lf 135804116066455) (lf 135804116066455)) (node (lf 65428660084791) (lf 666610815545278478) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 46732801187861) (lf 963870386754863158) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 1107976778201088038) (lf 6510338079) (lf 6510338079)) (node (lf 1729451534465105984) (lf 7305649325995941199894) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 14966579343) (lf 131952938418192) (lf 14966579343) (lf 14966579343)) (node (lf 12953575609) (lf 1080987068756918336) (lf 12953575609) (lf 12953575609)) (node (lf 1892455) (lf 118757658394704) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 9076861025044543668262) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060943) (lf 1135019264605519900) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855441318030) (lf 972862741059141644) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507192058031) (lf 8559928838321111941132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112159649513604) (lf 12886237248) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025196665124454420) (lf 139650057355316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 792718756635082774) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 8560027918612425900046) (lf 16577896665) (lf 16577896665))) (node (node (lf 84023517546408279781031942) (lf 131955757965398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056383) (lf 8264961095818015064110) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1130534360165761072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 7231871364596804927524) (lf 3195149) (lf 3195149))) (node (node (lf 1400995) (lf 1008906378532012048) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 1144046260975550548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 1130538760896692312) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 9076870070726705397868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 107214061027344) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 100066161770526) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135158341) (lf 1130493675953225742) (lf 64327135158341) (lf 64327135158341)) (node (lf 1085498367919587504) (lf 675616915288408076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671480967) (lf 810742501865848876) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759956) (lf 117661435084876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810635) (lf 1130500274499485732) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 7305586274501646270484) (lf 1024123) (lf 1024123))) (node (node (lf 3825393673) (lf 123151744991248) (lf 3825393673) (lf 3825393673)) (node (lf 8389107757) (lf 7527091336166825705524) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1071957876786708536) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7231952429390097743908) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 1008922871206674448) (lf 1368103) (lf 1368103)) (node (lf 1892551) (lf 698136016694919176) (lf 1892551) (lf 1892551)) (node (lf 16175145189) (lf 1099009161364930670) (lf 16175145189) (lf 16175145189)) (lf 3539285))) (node (node (node (lf 11208302727) (lf 107213926793244) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842879504) (lf 1080963976730689566) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8117540287063797563540) (lf 1071941932995690510) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 7969786150348663422988) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1204243) (lf 1008901984982138926) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 139653010145376) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 882796796832153638) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 7231916391796985692180) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 12214255632) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 1080976072969388086) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 1107993270875504708) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 8707755005684329529380) (lf 3227943) (lf 3227943))) (node (node (lf 11611234443) (lf 11543085084) (lf 11611234443) (lf 11611234443)) (node (lf 127556637982856) (lf 85221278613512) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429720636300764741676) (lf 6789041405042750504968) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1008905279020367900) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629957) (lf 1130494775330652172) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368015970476) (lf 972852292208951304) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7453250302387237781643) (lf 954852741804097566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 116559910174766) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 1130522263658627092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 6789077437138304417806) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 954862087049461892) (lf 1144014371850010678) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532897460) (lf 9371864818334892130348) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101321431) (lf 1130511270421233712) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 8707601875600417259542) (lf 3195139) (lf 3195139))) (node (node (lf 1573022) (lf 131953072652304) (lf 1573022) (lf 1573022)) (node (lf 12953559217) (lf 8265096220299510841420) (lf 12953559217) (lf 12953559217)) (node (lf 7047274535) (lf 129752774836304) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 882806687403638840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 1135023662652096540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750395921) (lf 1062934733606715404) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 6493920523659648335884) (lf 17114718443) (lf 17114718443))) (node (node (lf 112161729912964) (lf 14228676692) (lf 112161729912964) (lf 112161729912964)) (node (lf 99517816152213) (lf 123157516910646) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777877) (lf 891797948437413910) (lf 1777877) (lf 1777877)) (node (lf 16577667257) (lf 9076536752677232869390) (lf 16577667257) (lf 16577667257))) (node (node (lf 100615985488007) (lf 1144037461594194016) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 9371810776238875213870) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1130538758212337712) (lf 942181) (lf 942181)) (node (lf 3244303) (lf 8560036937906308562980) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 918839882200645648) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 1135039061855010902) (lf 15369609413) (lf 15369609413)) (node (lf 15503777959) (lf 1130534363923857512) (lf 15503777959) (lf 15503777959)) (lf 3162439))) (node (node (node (lf 1006706695) (lf 112155286593552) (lf 1006706695) (lf 1006706695)) (node (lf 7010555477762724118670) (lf 123155906297886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 828747553117241358) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 6789140486433576091660) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 954857689941966892) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 139651667968076) (lf 1499191) (lf 1499191)) (node (lf 1827019) (lf 1130512369127571492) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9002686729286012026900) (lf 2056435) (lf 2056435))) (node (node (lf 5972860937) (lf 10603446288) (lf 5972860937) (lf 5972860937)) (node (lf 16980123837) (lf 7896125296833490157620) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 1130512371275055172) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 8560118002699601379364) (lf 3359007) (lf 3359007))) (node (node (lf 10847144912192639614982) (lf 1008923970718318608) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564253893) (lf 698140414741495816) (lf 14564253893) (lf 14564253893)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939)) (lf 3490135))) (node (node (node (lf 13355835527) (lf 105564055535644) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849709) (lf 1080981568916996126) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426915254343) (lf 1130485979774369812) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 828739302619283468) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 6715398563727063498796) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 91269867634726) (lf 6241820701) (lf 6241820701)) (node (lf 69826975227967) (lf 7969822183543728963604) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10478164998020038606868) (lf 14362001424) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 9371954895824997842998) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 972886381565771846) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 1044925280483409956) (lf 3457325) (lf 3457325))) (node (node (lf 1417261) (lf 12885426204) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1130531058946473992) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 6789068426640514777096) (lf 132507057873069) (lf 132507057873069)) (lf 3211625))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (node (lf 59926672416781) (lf 1966108) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162635) (lf 1098963530357309448) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057823917) (lf 6789077433839769534472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140924423) (lf 123158389325852) (lf 1140924423) (lf 1140924423)) (node (lf 1080969475564880044) (lf 98967589650476) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151126) (lf 1130500273425743892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547861) (lf 972854491232206860) (lf 16443547861) (lf 16443547861))) (node (node (lf 1220629) (lf 1008905283517022260) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1130531060959739942) (lf 15101305037) (lf 15101305037)) (node (lf 1148555359906676926) (lf 8707836061681529323540) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10551960965571011592206) (lf 783720896249823248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 9371864829330008408128) (lf 17114325175) (lf 17114325175)) (node (lf 16443613413) (lf 1130533262130511942) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 8560262117887677497380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 131954280759324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1130504670935449612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648386740300103726) (lf 6051171644292049518604) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 42333143965709) (lf 11543085091) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638464533) (lf 139649654702126) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401685) (lf 1071941933398343700) (lf 5973401685) (lf 5973401685)) (node (lf 17114783959) (lf 6125057700878335901710) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838659603) (lf 954875282128011340) (lf 5838659603) (lf 5838659603)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 972874286937866288) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795))) (node (node (lf 1835200) (lf 954862082686615568) (lf 1835200) (lf 1835200)) (node (lf 1614019) (lf 9298167931624653324364) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 135250333057104) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 8707836088069808390212) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3277185) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155303) (lf 1135030259721961500) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1130537656284774412) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 8559955859918876213260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81604190059559036492267526) (lf 1966243) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025317) (lf 116561118134336) (lf 134702591025317) (lf 134702591025317)) (node (lf 778323) (lf 1062934734277804054) (lf 778323) (lf 778323)) (node (lf 135256306680024) (lf 891790796914212878) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 963870386419851410) (lf 229392) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 9371909855430677545006) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 101165472284728) (lf 843843) (lf 843843)) (node (lf 3375385) (lf 792723699739787300) (lf 3375385) (lf 3375385))) (node (node (lf 125906229502117) (lf 954875276826345488) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 9372081019704308629600) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 1130534364192292972) (lf 197919140266084) (lf 197919140266084)) (lf 3342663))) (node (node (node (lf 2617368583) (lf 16107724816) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 7527046288075924013086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 85221681266702) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 44533509398543) (lf 1135014320024813612) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 139652204838996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1062939682415673380) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 7305649324896429572116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1261056277933637652) (lf 1008893184392282128) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4362592311) (lf 9371900851529957670964) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 1130531062973005892) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981531652258) (lf 138554572242960) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15637995657) (lf 1130500272620437512) (lf 15637995657) (lf 15637995657)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 918828887084204060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 698136016963354636) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 738665111048454152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 1130511268542185492) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664330421) (lf 6051198666989325418510) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3557007381) (lf 864791194952532022) (lf 3557007381) (lf 3557007381)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 1130534359494672422) (lf 16980353229) (lf 16980353229)) (node (lf 8523620417) (lf 6125057705276382412822) (lf 8523620417) (lf 8523620417))) (node (node (lf 12819095703) (lf 918828887084204048) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1080981571198697536) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 8707908128071660404772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 963882476215304220) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1130512367516958732) (lf 16040648847) (lf 16040648847)) (node (lf 132507192090799) (lf 7305550241306580729868) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835723) (lf 13087653934) (lf 112711552835723) (lf 112711552835723)) (node (lf 93089501971846011145191444) (lf 123157382692916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384981) (lf 738675561106538518) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 7305649321597894688782) (lf 16577650871) (lf 16577650871))) (node (node (lf 30238650327059) (lf 963886881576763476) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1062946279485440048) (lf 17114587295) (lf 17114587295)) (node (lf 3227913) (lf 9076861016248450646038) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 864791188308672528) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 1080981572540874836) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 1062968269717995608) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 1108015258624950352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 94562496643088) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 1144052852273938460) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 6051207673089068548108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9961448981879765196806) (lf 17046986878) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 1107970730551590934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135255501242552) (lf 6493929535256949604372) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1543675913) (lf 105557411463184) (lf 1543675913) (lf 1543675913)) (node (lf 4094074909) (lf 1135039059170656302) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 1130531062167699512) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 8781442902787499622436) (lf 3490073) (lf 3490073))) (node (node (lf 1026915284114751620) (lf 1135019264605519888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736550504384708614) (lf 129752774959212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1108015261108060268) (lf 16175145191) (lf 16175145191)) (lf 3244369))) (node (node (node (lf 4765048839) (lf 1335324) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 8264925058224903012382) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771093) (lf 1130531059349127182) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 9076536751577721241612) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44533509398537) (lf 819750800632234030) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505339063) (lf 139652339056726) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810525) (lf 792724804284579878) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 8707601874500905631764) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 237595) (lf 11543085072) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 1144046258828066868) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 1130534361507938372) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 891802891542118436) (lf 3326245) (lf 3326245))) (node (node (lf 1400875) (lf 774706000279355420) (lf 1400875) (lf 1400875)) (node (lf 15638143113) (lf 1130511267736879112) (lf 15638143113) (lf 15638143113)) (node (lf 68726792233005) (lf 5460875831733246869512) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 131953072652316) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 698140415009931276) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 7969822176946659196936) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 100067235512366) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 137998642053140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 6051207674188580175886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 98966046916740) (lf 1008906383028650038) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639157) (lf 8265060173910305767468) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 828759098861748272) (lf 8523604055) (lf 8523604055)) (node (lf 211114554818624) (lf 738672807629848598) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 105014031999119) (lf 1135001672419213328) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575601) (lf 1135039060378615872) (lf 12953575601) (lf 12953575601)) (node (lf 7449944167) (lf 138003205521488) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 891809488611885104) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 25841409253391) (lf 1144026463994478620) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 1130522263121756172) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114734831) (lf 8707502790911056789516) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828891447050372) (lf 13690830883) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 112162400469046) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777879) (lf 1130500273559961622) (lf 1777879) (lf 1777879)) (node (lf 16577896633) (lf 8707601871202370748430) (lf 16577896633) (lf 16577896633))) (node (node (lf 100615985488019) (lf 1135024764781297750) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 9297978763947629002798) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 1098975076504469552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3244301) (lf 7305658340891777351716) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 131953609588752) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 1080987070233313366) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1062977065811017832) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 9076897092324469669996) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 98966985670672) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 112160789856286) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327403610181) (lf 747682759824424974) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990128) (lf 7969669056758351577100) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11745222791) (lf 819749701120606252) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 123158993305676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056413) (lf 828752501791981604) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 675621313334919188) (lf 1040507) (lf 1040507))) (node (node (lf 5972877321) (lf 16106356752) (lf 5972877321) (lf 5972877321)) (node (lf 8389107741) (lf 7527136372163099492404) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 1130534360702631992) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 7305739405685070168100) (lf 3473693) (lf 3473693))) (node (node (lf 10846928735012479320070) (lf 131955623100432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630343) (lf 1130481580922486792) (lf 1630343) (lf 1630343)) (node (lf 1908965) (lf 1130538762373087342) (lf 1908965) (lf 1908965)) (lf 3359063))) (node (node (node (lf 13355786375) (lf 95668450738204) (lf 13355786375) (lf 13355786375)) (node (lf 1369129474381430800) (lf 7896125284738862252062) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002018649834406036) (lf 1130534357884059662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724904574675183108148) (lf 8707655913298387664908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675923) (lf 131953073610798) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 16913399932) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 2089087) (lf 792714903646765076) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 12885426192) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 1080981570527608886) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 1130538759554515012) (lf 7315693605) (lf 7315693605)) (node (lf 3309863) (lf 9002902910864219226148) (lf 3309863) (lf 3309863))) (node (node (lf 15772000427) (lf 11677319196) (lf 15772000427) (lf 15772000427)) (node (lf 127557845958792) (lf 137997836746760) (lf 127557845958792) (lf 127557845958792)) (node (lf 13429788191944442740780) (lf 639585919246123016) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3162467)))) (node (node (node (node (lf 1335431) (lf 3277175) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 131953475354652) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 792710503452598284) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298226494919463764140) (lf 1062924286098538504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 1008895937332641822) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 117659421818926) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 1044920335634071572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783987) (lf 7305586271203111387150) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516147) (lf 1080980470344876076) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 891809493645049904) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 8781388851895389683734) (lf 3219847) (lf 3219847))) (node (node (lf 1835166) (lf 1135002771930857488) (lf 1835166) (lf 1835166)) (node (lf 12953526449) (lf 1080980472492359756) (lf 12953526449) (lf 12953526449)) (node (lf 7986864231) (lf 138004547862608) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 8707746009480191049784) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3506559) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 1144030862041055260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 184724396580940) (lf 1130533258238197772) (lf 184724396580940) (lf 184724396580940)) (node (lf 16040943791) (lf 6789068428839538032652) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 16107618358) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843417) (lf 1130512368188047382) (lf 1843417) (lf 1843417)) (node (lf 16443580633) (lf 7305703364793423233038) (lf 16443580633) (lf 16443580633))) (node (node (lf 118208171532423) (lf 138554572562556) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 7896125293534955274286) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 882806692436803640) (lf 827459) (lf 827459)) (node (lf 3375377) (lf 8707610890496253411364) (lf 3375377) (lf 3375377))) (node (node (lf 10773132750418740527108) (lf 954868679756480528) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758931077) (lf 1144046261109768278) (lf 13758931077) (lf 13758931077)) (node (lf 9076870068535266164902) (lf 1099005862830047336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591))) (node (node (node (lf 1543577607) (lf 112163272884240) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715651750) (lf 16107421726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762089264516544363790356) (lf 882790748645785614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 7231862344203410636812) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854093) (lf 1008900885470511148) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 90170356006948) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 6125057704176870785044) (lf 2056427) (lf 2056427))) (node (node (lf 5973155861) (lf 774706000279355408) (lf 5973155861) (lf 5973155861)) (node (lf 12685058221) (lf 1080976072835170356) (lf 12685058221) (lf 12685058221)) (node (lf 1990891) (lf 107762542051396) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 8781478931584518651940) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120685952352403462) (lf 131955757334544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995717) (lf 738675560167014408) (lf 15637995717) (lf 15637995717)) (node (lf 16040960235) (lf 5534653800828964536328) (lf 16040960235) (lf 16040960235)) (lf 3539287))) (node (node (node (lf 11208417415) (lf 112163272884252) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607919) (lf 9298167906335885885470) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 738675560972320788) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 7969822179145682452492) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7527055302971760164908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369933) (lf 137999850012710) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 9002839851673342902292) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10478164998020038606860) (lf 15033171984) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 1135039059707527222) (lf 12953575583) (lf 12953575583)) (node (lf 15906709733) (lf 1130522267014070342) (lf 15906709733) (lf 15906709733)) (node (lf 3506477) (lf 1062939679261327396) (lf 3506477) (lf 3506477))) (node (node (lf 26941055131685) (lf 13690830876) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 1062934733338279944) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 666607517010395144) (lf 139104127639757) (lf 139104127639757)) (lf 3228009))))) (node (node (node (node (node (lf 548869) (lf 3244397) (lf 548869) (lf 548869)) (node (lf 33538124849165) (lf 16912449564) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 1130537656016338952) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 675614716265152520) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1140924421) (lf 16107462684) (lf 1140924421) (lf 1140924421)) (node (lf 131954281685166) (lf 105564659515436) (lf 131954281685166) (lf 131954281685166)) (node (lf 122610110881991) (lf 828747553519894548) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 8707836057283482812428) (lf 16443547829) (lf 16443547829))) (node (node (lf 1946329107) (lf 131953476263988) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 8264952087519248678956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 9002983966861419020308) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 810742494416699408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 1080980471687053376) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 8707836070477622345764) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 1135012667535654940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648386740300070958) (lf 6124958620587021942796) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 42334217707533) (lf 11544059948) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 105565196386356) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288983) (lf 1130534358286712852) (lf 6510288983) (lf 6510288983)) (node (lf 17114783927) (lf 6493992582353198022670) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691241495) (lf 1008918479804039244) (lf 3691241495) (lf 3691241495)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 1130522265537675312) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 7969822184643240591382) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 131953475354640) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1135039061183922252) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 138005219033168) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 1335312) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 1144037459110920220) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 1107970729880502284) (lf 14430150867) (lf 14430150867)) (node (lf 132507192107241) (lf 8707529812508821061644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961376916589078724614) (lf 1966275) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025301) (lf 117660629778496) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 1130533258909286422) (lf 778315) (lf 778315)) (node (lf 135256306679992) (lf 972855590743834638) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 963870385950048390) (lf 94560953008144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 1080987067548958766) (lf 4362575901) (lf 4362575901)) (node (lf 843811) (lf 138001057972280) (lf 843811) (lf 843811)) (node (lf 3408153) (lf 7969786163542802956324) (lf 3408153) (lf 3408153))) (node (node (lf 125905692565637) (lf 963882476215304208) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229559387742274) (lf 1144052859924365436) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 197919140266084) (lf 1099008061853302892) (lf 197919140266084) (lf 197919140266084)) (lf 3457357))) (node (node (node (lf 4764852231) (lf 138549404860432) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 7895981169550786134046) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 137998239399950) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 1144008874291871788) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 123159664394326) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 1071946881670430756) (lf 2056395) (lf 2056395)) (node (lf 114852565098911132447113276) (lf 738671708118220820) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1261056277933637640) (lf 131951998779408) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 4362592303) (lf 9371909858729212428340) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 1062957274601717828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 8707745998485074772004) (lf 3195173) (lf 3195173))) (node (node (lf 1035923583015338118) (lf 139654083887120) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143173) (lf 828747552714588168) (lf 15638143173) (lf 15638143173)) (node (lf 1941613) (lf 630578719991365640) (lf 1941613) (lf 1941613)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 131952938418204) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 698139315498287116) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 792708306576998408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 16107536428) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 891797948303196180) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 6493920524759159963662) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704491029) (lf 918834390481076278) (lf 5704491029) (lf 5704491029)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 1098969578946330662) (lf 6510338135) (lf 6510338135)) (node (lf 8389402689) (lf 6493992586751244533782) (lf 8389402689) (lf 8389402689))) (node (node (lf 14966579351) (lf 954857684640038928) (lf 14966579351) (lf 14966579351)) (node (lf 4362543153) (lf 9298122889031309770816) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 1107994370387132486) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 8781695104366632828964) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 1008918473160097820) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528134) (lf 85221547048972) (lf 130856783528134) (lf 130856783528134)) (node (lf 140203907735783) (lf 639588118269378572) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552835717) (lf 12080930868) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 16107601972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384981) (lf 747682760361295894) (lf 14564384981) (lf 14564384981)) (node (lf 9372058511608756486326) (lf 738668409583337486) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832446984211) (lf 1135023665269669972) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564843) (lf 1080962878292787246) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 1130533260654116912) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 6494001601647080685604) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 918834384642424848) (lf 1351843) (lf 1351843)) (node (lf 11953940565911115702338) (lf 9371954912317672259668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9076861052532334362712) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 107213926793232) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507124990184) (lf 6493929530858903093260) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9961448981879698046982) (lf 783720904101576748) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 139650862661696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 134155989614776) (lf 6789077440436839301140) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825393685) (lf 112155286536208) (lf 3825393685) (lf 3825393685)) (node (lf 8389107765) (lf 1144046258425413678) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 1062950677531951160) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 9002803831672416895012) (lf 3375389) (lf 3375389))) (node (node (lf 1026919682161262724) (lf 1144026463994478608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504384708614) (lf 698134917183275016) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1108015258960576620) (lf 16175145191) (lf 16175145191)) (lf 3391829))) (node (node (node (lf 9597689991) (lf 1597468) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605713) (lf 7896017198347805163550) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 1062934733740933134) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 7305703363693911605260) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035244958226898321416) (lf 918829992434565166) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101717107859607) (lf 16107962464) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 1130500274633703462) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 9002749779680795328532) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 253979) (lf 11677319184) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 7527136373262611120182) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 1098986071620747332) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 7969885242734605287460) (lf 3162407) (lf 3162407))) (node (node (lf 3154485291) (lf 918821190502694940) (lf 3154485291) (lf 3154485291)) (node (lf 127557845958852) (lf 891797947497889800) (lf 127557845958852) (lf 127557845958852)) (node (lf 13429788191944845590604) (lf 5534662808028219293704) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3162487) (lf 1597573) (lf 1597573)) (node (lf 103915728511117) (lf 1144009971319816220) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871749) (lf 738675560435449868) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 882780299124572168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 105564793733166) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 972858889278283796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 6124994650483552600078) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 116558232961156) (lf 131953610481718) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953526455) (lf 1080976072298299436) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 1130504673351368752) (lf 6376054815) (lf 6376054815)) (node (lf 3162371) (lf 7969732112650693017622) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1144008871808172048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 1144046259633373248) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986815079) (lf 127553751547984) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 972874282441506864) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 34637770711055) (lf 1008922871206674460) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783495310) (lf 1044920335097200652) (lf 130856783495310) (lf 130856783495310)) (node (lf 140203907735727) (lf 5534689831825006821388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112161729912970) (lf 13691805772) (lf 112161729912970) (lf 112161729912970)) (node (lf 101716973740181) (lf 116560447045686) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 882790749182656534) (lf 15101272277) (lf 15101272277)) (node (lf 16577798361) (lf 8781388847497343172622) (lf 16577798361) (lf 16577798361))) (node (node (lf 118208171532435) (lf 1144031966183538774) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 1080969475362652206) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 1130537658700693552) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 747687703466000420) (lf 3162383) (lf 3162383))) (node (node (lf 1351717) (lf 1135007169977434128) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 9298167937122211463254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1130533264412213352) (lf 16577781959) (lf 16577781959)) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 100066497314832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 116558836432926) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972254741) (lf 792718756098211854) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124957360) (lf 6125057699778824273932) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 11745353871) (lf 11745353871)) (node (lf 9002857884217955877012) (lf 16107798604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810587) (lf 882795697320525860) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 7969669061156398088212) (lf 2072827) (lf 2072827))) (node (node (lf 5973155863) (lf 138546786828304) (lf 5973155863) (lf 5973155863)) (node (lf 12953559221) (lf 7822284277342989189172) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1130537659237564472) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 828752496758816804) (lf 3490077) (lf 3490077))) (node (node (lf 10847144912193109418018) (lf 1135023662652096528) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 698139315229851656) (lf 15503909063) (lf 15503909063)) (node (lf 1974505) (lf 1130538762775740532) (lf 1974505) (lf 1974505)) (lf 3408215))) (node (node (node (lf 10134610055) (lf 98966985670684) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381414416) (lf 1080976071358775326) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 9003002017000365523092) (lf 1107970730014720014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 9002803818478277361676) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 1135002774548742190) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 17047617662) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749)) (node (lf 8523800687) (lf 7969786154746709934100) (lf 8523800687) (lf 8523800687))) (node (node (lf 10478020865789331144716) (lf 13690830864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341855) (lf 9371909859828724056118) (lf 8523341855) (lf 8523341855)) (node (lf 7852564549) (lf 108862053679174) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9076689887159191650340) (lf 3326247) (lf 3326247))) (node (node (lf 15772016811) (lf 12080021532) (lf 15772016811) (lf 15772016811)) (node (lf 127557845942408) (lf 972862740790706184) (lf 127557845942408) (lf 127557845942408)) (node (lf 139104396091627) (lf 5534689829625983565832) (lf 139104396091627) (lf 139104396091627)) (lf 3195235)))) (node (node (node (node (lf 1597575) (lf 3309943) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 1135006070465789980) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 792718755963994124) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 9076861008551869251592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 24740957888523) (lf 131952335372318) (lf 24740957888523) (lf 24740957888523)) (node (lf 31339638579221) (lf 123156980039726) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1130531059751780372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 675618014800035854) (lf 16577880279) (lf 16577880279))) (node (node (lf 116560313360516) (lf 963875884313002048) (lf 116560313360516) (lf 116560313360516)) (node (lf 417835) (lf 8265105209906579554348) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 1130512369932877872) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163))) (node (node (lf 15033958558) (lf 1144009971319816208) (lf 15033958558) (lf 15033958558)) (node (lf 869299194305118384) (lf 9371900864724097204300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449927751) (lf 130852286480464) (lf 7449927751) (lf 7449927751)) (node (lf 3440955) (lf 1062950674377605176) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3539327) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 131955757334556) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513262256791060496) (lf 1071941932861472780) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 17114718439) (lf 7231790286609372577804) (lf 17114718439) (lf 17114718439))) (node (node (lf 25839664226315) (lf 15033720928) (lf 25839664226315) (lf 25839664226315)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 778333) (lf 85222218137622) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 792711605111881742) (lf 16443580601) (lf 16443580601))) (node (node (lf 118209782210711) (lf 139654084190334) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 1080980470479093806) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 1130511270958104632) (lf 827427) (lf 827427)) (node (lf 3408145) (lf 6789194542823244169252) (lf 3408145) (lf 3408145))) (node (node (lf 10773348923200854310916) (lf 131954280759312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369674949) (lf 9372081014206750490710) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 1130537662458789992) (lf 1908841) (lf 1908841)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 117660831105040) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 138549069316126) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632852) (lf 1130511268139532302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 7305649320498383061004) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361898509) (lf 131952939393068) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 123159530176596) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 137999715794980) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 6493992585651732906004) (lf 2072701) (lf 2072701))) (node (node (lf 5973155849) (lf 783713199668314128) (lf 5973155849) (lf 5973155849)) (node (lf 16980091061) (lf 8265096207105371308084) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 138001863278660) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 7305793448880598712356) (lf 3440927) (lf 3440927))) (node (node (lf 100617059360903) (lf 1144031961552699408) (lf 100617059360903) (lf 100617059360903)) (node (lf 13356277897) (lf 747682759421771784) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 6051162634893771505672) (lf 15906726091) (lf 15906726091)) (lf 3178841))) (node (node (node (lf 13355901063) (lf 116559171977244) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 9371954882630858309662) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426915254295) (lf 747682760227078164) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 8707691942095406694412) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7895990184446622285868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241755165) (lf 972868789379727398) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 882786896194338836) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 85837127663780156267462668) (lf 1966096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 7822338327135587500096) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 1044943975603830854) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 1071946878650286116) (lf 3359023) (lf 3359023))) (node (node (lf 24741897609229) (lf 14227767324) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925323) (lf 1130533257969762312) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 7969660047360073564168) (lf 139104127639725) (lf 139104127639725)) (lf 3260777))))))
set_option maxRecDepth 524288 in
private def p31922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44368819074a21716bc884c1b103d1441e2d781b105f607a2882c38f04e943de030910321ee0222881c03522030f9c7b050ff83163aba87ec5af21e543ee11781d8a1eb43bc87a8f370d7211967b685a703523de40308f8321d21f0c3dd87ed104a1dd439481db01120b6c171815b005a00d478a8ee71ec203dc7f88705028e063c2328494a1f31f0c86c81d8a1ef1cc43d387c520dd43d67bc85af21de43ce81190f182aa3c52877cf7921db057c7ab50eb80961c12874c3a30b4611ec1e650e784924082872c65b0d35438e85c8776a1c3003c00d846b022d085e10b820f068102fe05f800ca1bf3f8c3de50dd88b63b9a86dc00f003611b4163811aa1b31fb43ba50cd8f8643342e050d7a10e1eba86ac55d0c89434610d90d0a1a7433c2e38f7d0ade086c7b090d1883e02d2867c56b0b8d43363f68800a197171c855d06d20921fe2003c07d1e6e01fc7b685a700ee3abc0018001000a001c11790ab03b206043bb87a70f8a0f3423c847b028a0bcc7c150c984620762863c3a10aee11541da50c58e62430e3d387c520d90f261d183c8893b3d140708eaf2102095c1279091083e1064111842f06b214740d0449b8936136424e50c18cba162c2b350bf88ae0ed285ec04b210142ee1718742a1731e9c40185c2a16f0f6c2e3856f1ec142d61ce819aa16700cc0178e60a163168c24083cca15f063c84643058fda1cba181c303065a0c12820c1a720811d0e0d48742a15b06a416f81db20aa1722855c1a9045e076406290a98ee61cee40d873aa14f004c0078140a14b003c0a147438b3601a40ed42d9901a1d0a16ac2d9064a0b52851c52307a212527f0c0811fc120662a586970fee209c40c4fe987123fa2850d0a10e1e1c3457c50a195e21c2c579509f89aa133c1c287028293010c0458019016905160a4801b02891c0635387008d33165c2b6865b0b821fe441288170d3142760d7804d0391426e1fc84308c3f03dc08a461b8c3e153c30d483190621dee408877a813310dc217809901b142662cc85c6a12f1eec837509583de08f2849c5dd0c89424604880b083d70e0c1c381eaa11f1594015508d81ee050a845c54d0a9e1912844c7a71005421e41287bb20d906fe0d38039041206fa842c09101b1420e04880b4978716e40f5483f86f62f0a41dc3a50a0614141e147a5907e0c843d687a48f2f0b9441d88230f2d420604880b2a0ff05d405944498892199a83ec7bd20f7209c4095079856e045283bc1b303e600aa83ac06120a141ce16f81daa0e300742b3506f8b4e41b61d183caa0d70e8c03683cca0d30a3c1a0506786520cec110506580a6045a831c1b10b6a159a830c7f50e51417e2da807303cd1d9e044876720bb209c395505b8ffa1e2640d8788a0b3171482bc1d920ab1fd43fc4785904a1e12829d0490f9141461d183cb209f02243dd904d904a1ca2417c82f0fa3208c3e846618ace1b6c33084eaa0970e841d943c787460f1a824c8250f75411e26b84e9084541160d381bea0870e842b783b2a0830a942b8803d038140fe2b785c6a07b07c404b80d8a0771a34377470581ee045a05dc52d07161c1205bc0b7002202ea81cc16f06de049c0c350378bae196281ac6d90d3a1c0a378c6d906fe147c38185b106b6141c37885dd205940ce28f8bc0978707c413c826097831b641bf870497272e4c5e1870b178140c628686f0a05f0ffc36e85290c761c1419785e4a05b1b5c37786f10cba16142b341198232004c08f502b835e011c2c682c5039d1c76006871d0e351d264118748a0530e2480550278b2a1722812c571037d408e0d882ef03d11c061c28700a04306c42d781e6a03f025c12780d8a03b1a6c29d85c6a007062c808814902860e0412080fd06820e6c0cd400b80160004801501b852e0d0280cc6890d95405e14782fea023062c80880d8a02b014c809c46f023540460108142a01f20943fc500d81ee051a805c6d90e0d40261d281af00aa00aa20dc58708360f0a40ad0090b8d202641288088e3f1c7c40a4c7598ea31cc27550098eda1fea803c7ed0f6d40160c58141004203623b6c8270ecd1c8e07c8340848b1c8c3b6409b82ea026a11fc245047e0d02801c56f0b8e3f441da5001814a029c5074fff901a1f8a7fec5051ff70fe42114ff98db21c127fbc5b903d13fd63218fee9fe703f40a04ff181ee05027f7c3f908693fb606b82609fd714242394fe98db214a432187048e6b206c39a48079036201a7f3cfe71782182c5924fe78c0e184c59147918a0a108a393c7270f21210e40d88429fcb1b5c3784fe3904e1ec27f0c5bb03d13f7e00580010ae617cc1d9880710361eca3eac8390fa93f763a887f08fb71fcc3ed4fdb8f6e1fb43b54fd986b23f223f0c7b1104e1f827ebc78d10461d4a380c6d90e013f5600580010ade0ecc7e9c5c71fa31ec441387fa9f9f1e34411882e9f9b07c412e48338e4a20ca7e5c1b3036a0d027e4c1f1044d3efe1b28fbe9f8f1ea43a8c82d0ea11e2e416878a87530ea41d584ea9f8b11142424fc3851e07c41ae83409f8305b4280817a9f7f0a341724fbd8eca1fd6412876e8f571c9c3d547198e321fd42a5478190221e023bfc8390efd3eee07b802a9f73111c23a482b905a20aa3adc8390eb51d8e3f98762906f20e441b47258e4a1d5a39fc751105a1cfa7dbc3ff085d) (ReplayFast.packedGroup 6 0x42e43985089a1121cc2814c6432051457e0ad8ee6a27308c489c515d8dee189a402c38d033510de4138804886710cc26d8436a28f15dc22d8674a28306040a1511f819243de41287369017206c40550f5840a15cc209915888cb11941394275835209d2407c6230eee1e9c40750d9811a03227bdc18b02851e6e03691408d2f20e43cd8320856f3c54043cf5702a63832003cf7b010e001c03f80751e2a383415b86c321e90ade03a8e0d00fe451a003c08700b23dec7b690f7000e01c40398f151e6e169c36186b90d7e3de47c18f8108fa43a432d82e321b1001e7bd808721ee3db466f8cdd1c1a447c79b85a70d861ae435f8f791f063e0489e847b0cb61f0c3f6881f0d361a5c16d82e30dee3c547bf80071e8a192c0ad8ee704970e7418d82b705820a1c12582430681440e1ae82d6800f01dc757805901c243ec3b788250e52022488180071ef143ee0d490faa2b704ac1e6514b8a3a14d288fce0d00fa3c5487a86c321ef3d5c87b80711e2a0fb48a550f79eae3db470690f7223d440608b83b9016543de7ab83a300b2440c8a3807d00ee3cdc75786b70d7a43dc7c18f8101b6093c730914d0aee4402887c57d0bba191c30c510ba1e6443a409c53720d919c616e9114810f021c7068f7b07ca19c23efc1b11fc10c0e35683028ce3021c7068f7b1eda456c36186b90d7e3de47c18f810b4611ec32d910b1e2a444c79b806d21d21ef43e187bb104e1fb44128813103e1f7c34b83eb1ec215dc22a86710e1212aa885c5a3074601ac85887c30fda207c34d82db05c6442c79b515b9eae0fb47bc815d22af3b9c8a8c0450115450e0479142a29f14ec34d40fb80da03ea8a5c1571ef14526356849aa28744bc8745141a22a093c16d914f1f0544c6836912f8192449639d87bea243138426d84948fef1ec4413806d22491e16021808a84eb076413a84658f0a1dba0c9c5a700da1fda043cf7b08ca021c0c991211eae1afc89751298a7e14dc893c2dd03b5064e043853b0a6e3db403081931eae1b0c35c8f791f06056c0aa90e908f63b9c78a87c301ee1fb440f869b05b63fc40a38527031610c4270849483273db40af81931ef143f620f83c285c314f429d8537090242c417090d98f8644a434d4193810e054c0ac8f151dce03dc87990eb1cc2036c86c8eaf1e6e062c0c98143091a3e0a879c46b08da45047b0507385820adc1a040fba1d21064127408781f6021c7ab86c31ef2056c0aa8ee71e2a0e743838e6101b63abc0c5819a8e0f012c382819b034a140c0c78534810f021c8a1424f835241ca043d15b1f06021c0c98f36810f03ec03083a321b2398487e87bd104e1ec4043815f22963de20c9c05f05be455c88a40fb9e8a03840738eaf1cc244c436186b91ef23e0c07d8f6d049e3cdc0d4805f0b4a064c11681d90ee2209c3d89149224d064e7c18cdf210a064c0c8842d0e0e3dfc37b82311549093e36190f31ef103ee89886b91f063d140708eaf00c203ec1278f36a2633d5c8a1915d1f063d5c03080fb22a23cdc89887c2a2bb3d5c8adc6b7223d45662ed85f2a2af1ddc3d387c5093945561638118a2a70e7414351238916423286cc0e701b63d147578775848e408224ec06120dd10761d182e32162445420cd0d90f85093e0d485a322a21f0c3f68775222a076416d82e3045a401478a40fb836201841e28cdf19ba3d1407080e71d5e398404891510f7a209c3d8824f005a00d40188f611dce0e94861802b083a106407d84eb03261274842424f8b5e0e8c89185af0362337c66e914b1eae408c78a81e703d205341c0824f05ce3b9c1a0804b221e047e160811ea2a3168c836514f891a051a8a6c771104e1ec48a5c15302b23c5477380f70096443c08b5149806a0e840738e6107660ed4200845721863b9a8a3d1171ead45162cf8622a1fb439c7bf90ef8b3e41b2861c04b01c242047575093809602ca232cf7b08ca424a3fbd0c30eed119629f85370fee3e0c8778f3721fa3d5c36186bf08ca44be7c08577224d43f602f82df03b61dbc4128729225e0222877d0fd21de3d5a87ed0fd228744847b651418aee3e0220bc41709d544fe34e8566a27b0184874465f8cbe0d0289dc53720e944360ac8ee70316423287ed11f0a6e4432877c6c321fa3de23fbc6b70d7243ba2a5c8270fee152a894c7ed103d1c7e38f87b6902f209440b51239ef2057c89151258f7a41ba107c04b0126083c05850f582aa3de2849cf7b19be449487a85ad07c23de48908f570d723e0c8798f370352017c2d291290e5e1fb43ba81db03b205540ad82db045a3c547738ff1031a063c0c587031d5e08bc11c8f451efe193484950f38b5a43ca89ccf7f085a3aba89bc1a900be41ce2d29072a26b0bc40f45133874200d41da513185be1fb43ba9114a25f440c88f512d88f20b6c0a3512b8b4e41d2892cf7b1efa43d41f08f79224a3cdc02f91211eae44a4395882710261ae435f8f831f02196c370867108aa449a894c089006a449e1ee8f60a24b0f847bc85ad2242448e8798f56a2430f8488fc15f1ef144763a8875ca23707dc1a0505da0ba1ec288cc035218d441e2459116a1eb3dec7b690f5220e3dea88bc1531e2944560d485a703b5444e2d79022a20f440c8838f832223168c83a510f88a211ac1da8f60a20f43dc79b91071e2a442c17881531ead)) (q (ReplayFast.packedGroup 6 0x10ba1cbc1b103d2079c173823e842f06c486140bf905a1f3a043ce0d0b863cdc02f80070b863cdc2cd881f074e02fc10b8479010e3de41d98f451c1a1c6c77383971e2a123c249849100fe3e0c80e82db1fe20ed47b084170ffe200440687ed0fc61cbc1ce818b1d5e39848758451034a14bc25543b5800e0e842b78035207e1fec40088270fda1ec4397818b076a3abc22884628b87207c05f80871ef2170c706441b874215bc85f441780a6001c66f8cdd0b8e433c2b4856d1efa3e0423783c30836105a24ec1810341085e7068007017e127410b8f830b2e1edc07b881f00fe45bc8068f3705b606a402f81db0eee1e9c4019176903f001c04391348f6f3834043915f1ef1085e24e80bf07663d147068cdf19ba0bcc38d8ee701ee40340a28019001e016403f8077031a3db475791751cc241e410b80b08e37021c7bc815b1c1912761cb8f14890f3f1c1c84397810e3de40aa8e0c856f0e8c82640bf810e3de48768e0c810f0ecc7a28e0d000e337c66e8087017e11e4243848909163e0c78a805d02a63d5c86e901d1e6e06c404085bb1fc2079c17382e9048e08fc0cb8397033504262cb8820817f021c70682b722e20adc04383b31e8a38340038cdf19ba1edc78a807f103e2f0c7c18597093a3b9c018808920063abc3608f810ada171c3fc88250ede02fc2dd85b31e6e3dfc0d4823903b102fe24e8ee700fe408c79b81a9000e0f6c85b8f610ff61fe41d0856f104e20943d8871b0ede0ed40ec8109017d127603f8007201a0b6c1778f37035212740ed481f810e001c398881f0f4e3cdc401859b216d42be22d909787420ed23dbc2b7000e1edc79b859b17863e0c85d849d8eee1e9c401849d0b8d2f0e35d82b68f6f383415b808707663d1466f8cdd036202042dd8fe103ce0f6c0a682f105ce08fc7b08ee71f0600d43db82c10231207e39887a710060adc043800703623f841ed82f11ec23e0c2b7853b8b2e171215bce0d1eae0adc02c805d00b63c548868eae856f3d5c15b808700fe207c7c1853b1c1a05641ed8ee71ec2423401a818b0f6e118c757481f87663d14706881f00be017402d8f371e2a3abc1238bc2903f021c29d8e0d000e05640a98ee71e2a01fc07b908d07b6051c0c58f6105b60bec75783a10ade00d479b8e610352166c8a681da8a77021c1d98f45000e1cc43d3880322d614ec7c18597216d14ee00390b70b2a166c7bf853b1e6d1e6e0d481da85c306a42cd9126810f38340038f6d07461664030808705c211e440f83cc893b15b43cd42e19eda383403082e11e2a425c79b90af216638340308145093a1f0c3f68801218a398487f449d893a3832862c00722c642647c0856f1ec211a402790fca167001c2cc809587460b6c04a9114a15f45e47b650979eda021c1708f1507663d140d882ef00fa408c0f185b5048e10ca170c2e11f063db40438e0d00c20e8c00390b1103f1f0c3f6880122c61e6e3608f808a7709245e14467835243bc11c90f885c33db435d80879c1a01840038f57010e3cdc1708f1508ce123423c8f8305be4072233ce0d00c245d47ab80871e6e0b8478a8e0d00c2001c2cc83b31e8a056477384670032003c03b8eaf212e398480790d288cf03dc03080070f3642343bb818b0f4e3abc4018e61213243cc87543cb8b324312170ce0d00c2001c2cc83a30ce202563bb87a70795021e7ab8e0d00c2001c2cc83a307663d140d8808708f20f343e187bb0fda2094400881f0e5202547c1916321323e0429d856f05c21a6c7b08f1505b611a403e81e3048e05647578ee708c743ac73040959c1a021c7ab848d222d021e7ab8e0d00c20ecc7a28cdf19ba021c78a807d22721e9c39881591dce03dc84690af028e0e0c0c582f51d5e3984025821721d602c423384630129398673090b322f7036c04443cb8f8a0f2a5e1c07d03620bec5e150fd874a001c2cc9099219e15a487e8f7ca2f3383403091758e621e9c89cc7c5000e43c62cc906ca03b166c0d481db0eee1e9c410c803104240722e1d16f21e10ece0038e0d076645d42e1917102aa3c548b78f370b3644e43bb87a71006056c77380f722ef40fc2e38f610ada3e041639014a2df06c48b75139800e166c0d481d922da44e28bac0070766128489ac5bf07e9441e2818534a09b11f41e645c39c1a43b41d9ce0d000e3de489a904d0d761b048b88f831f02165c2b683b30b85437616d82e30fbe3cda1d9c7fb104e1ec4003856d07b63d841d08035076643741da50c983524322826d1351ef238347ab91071eae44d47bc8e0d02a6056478a8ee700fe42340c0818b1d5e016c07084bb21d63984859808f01124134063517180be45c40d88f36a2e706c417d8fe08fb313343ec88230fd145c602f805d1e6e3c548b7c2ef1fc145b62cd90fa812b0254275516ba22e38328b4c56f22cb16542e251359ef238340038f6d22ca1b047c0913522c545967068f5702b23de47068f6d1eae054c78a8061000e1664773916521d6398485980e70112459e39887a7100617228b2c061000e11ac8798f61076642628b1c56d213144d603080070b3242aa885c7f9104a1eec1e550c38b7244d2826d04d0e6d0ece01a80070ade0e843fd8801104e1fb43d8872f0766022420080e7218639823dbc0070b2e0f6c7b083a122161edc3f68801216d45867e89098a173) (ReplayFast.packedGroup 6 0x42de0a3818105b63d947998e5d00ca166c3cd80df011e42da869c53122f2110a7acc08f0076434a3b7c0c90ede0ec2770d15f1dc205447ac51839e263c447268067011e1034876d0ed019146068298440a2ff3b8c0a88f62a2533d6c72d91291ea545f62b685c6a0df00ec83751798f9a1ff42e550e58d723aec17190e4a2ef15dc84b51758a6210fa8b8c7f5221945b67e883ae88331e6c20c83cea2d714ac1c18196a2bf053c0ab8ee8a2b718e421951578b36169c7b85011845e40428a6c1571edd401603390051e1944e678680651e2640168028f0ea26b0b7483c4103836216d4884802b052a040a869d0d320dd44b629b904aa25300ec837859921ad449e0398fc2a22f393478c8f131e221664033803b21ae41ba88ac03b20de10fc889c7cd0f6544363fc85cb8b9614dc2e4510b9c9a11f4731453d83520b7417090030ee214f438e50ff8a5a065a87ec51f0a69026e1fe809a99b7336466d84eaa1f3019c86190ef08c616bc0f3822d019a1ce439d8fe30f7e41b429b85a31ed639b4879c40d209543be0338e571e66430404780c721db1ce439d8fe30f7e204e409904aa1bb039406f8e58a1a700343d750c58ede031a861c0671dce1efc39d80c7019a023c1178e58a183395c2068f32a0ab415481f50bf9ea6103472d50b78ee61cec06350b3a07e15bc01f87fb1fc6425a858c06522d942b62cd81d8a15316648369053088541e677384191ead41be2069042a0bf1b3c32e86cca0b300dc22b840d0761415e03390049fef3fdc773504d8ada172a81dc0370e3940ce357865d0d9d40c60ae8eeaa0533dbc0ae8ee4a04b13642708430a047118c75d501f881a00ec2b78fd32085407616d86aea023032485481d8a00b3b9c2d3822f1fef1f143bb81d89f8709247dfc5b503cd211626788449f07147484d4f7985b60512422c4d3086120e62cd90ac905b012c7e1471b8b361c6a413c59b0f61093e2cd824e88cf167c233482580ee4012411c07720212076037808a9037016c8b6481180be43ea406c06922511fce1d290c0883b01b420e47ed874642c2338c06d0ce11fa60d390248f5b1b5c81d46f18de240ca0bdc16d02f5060e0b78182831305bc0c446e78da61b9a0dec1a7037907060d381c082fb05b40be417f82da05fa0bbc16d02ed05e60b68178875f0e841d743b187420ec21dbc3a1076d1e9e1858fbe830f05bc0c3418582de06120eec1a903b907560d481d483b306a40ec41d78352075a37ec6d50df90f3e1d183ce8eb31eb43ac474d8fe61d32390c7a70e411cc63d387308f871fb43e147c790221f1a3a0c8110e811e36411878c8f4320b43d04717905a1c5a3d1c8390f451e4e41c87928fcf203442247e5901a20723e6c81b0f991cce4138732801b209400644cd8fd213323d1c7e509991e863f384cc86431e8c190479f8f3e0c823cec7a106411c5e3ce8320801b1c5c00647218e4200327b6c06721dd3d8603887849eaf01b488a41eb836207aa78ac1b120bd112636d8448837f15d40df4ee780da41ba757c6d72061200e03e90228e0701e480f410382e6040a333c6db0ccd07e60d981f88dff1b6437f46ef8db21c0a0f3c1b103cd07960d881e483a306bc0e841cf835e073a0e5c1af039507360d781cc83c706c40f143c3874a0f0a2f2c6dd0bc91bb636b86ee8dd71b5c376444f8dae1baa14cc1b505310eae1d5844e839306bc0e4419782e2065a379c6d70de5118e03e84628f6f14a4814477580fa444a39bc0790ee902ee36c80ba8597019c0368ea480170cd419782fe800f0b2c00580871e2a01c400385bf0116012425a83ee8597002c7b6880300ce3abc0438f1503b701c40c5808b0026050a067c2cb0c3d002e0438f1500e20e9c0ed916f1eae0f8c7bc815d1dce03dc0d880450056023400383df1ec215bc2dd83d10f6e42347c181810316165c75785c70ff2209439b800b019e08b40f3400b800e021c78a81db22de3d5c1f18f7902ba3b9c03883d10f6e3e0c2cb83df1ec201140058f3788a21c123b7d0f70f5d076e003808707be3d841f18f791e6e166c78a848f207e3b9c3fc80f7104a1dbc003859b0352021c78a807107a23fdc0a181db03160194757500f8a72188a801c59b0352438c0ed4ff787a20b6c0438f150b8701c42e1422b80e606c412381e6844b0894193822a9fc3134c21a4f7f8e1a2db278ac0871fc23de47bf80871fc23de478a806b07c63db27f0c0871fee01cc7f08f149fef3c5479b8ff71ef2054477380691006021c0228bc380ea022a3f5c4cd06422f0c3f54ff7810e01a47bf4fe182a2455a7e3c08f0191106e01f841a9f8704547c0c02101613dfe1f188029efb177430a4f45811601241f7418d831a0502730c0451c190f362cc83cd201e42623ddc1a90b320e8c84c87f9104a1dbc3dd915b03b53836038808a99bf0e047e14cdd8b32432a3abc75706422f0e3f987a283d301cc0d8905f0b6a094412a81e8904301cc04547b781ee1eda40fc29b0235200e0038f6d0fc716641d1910b0b911f3e03982168eef1e9c3bb43cd83520e8c3b787bb03b644b41e647b785f6051a0f4c1e905cf0b9c1a047b18352409c11890568e5f0fe4213471b835208c482c45c3828e1246009808a891f00fc81f8fd10835093e871824e88c706c417d8ff6882f06c417885b903c90ed629583b387f2))) (q (q (ReplayFast.packedGroup 6 0x114422a811b058e39aa777c00700ca3b9c3de8fe30f7e1cec3e687c11ffe3d9c1f683eb20b23dcc06f90c51e3611f40a88ee10a6212ac22a86bf1ddd3dce00383e507da3bb47b980450116006486d80b3080245d286dc0072216469a7b9c3e5000e43147b98f1b9d9600fc22b83b10802102c0a4821b1e3543168ce8f8ca0b31efc3e6873b0f7a3f8c0328f611c1a00b402290c7218a037c82c50c5a18e3bb482cce391cd6115c1d886bf02ba42fa7c6ce4d20b23b2a7bac45707613d9e0038ee70f823ffc3df873b00ca0fac1f68f631ece037c72e80430f0a3d8400d8f1108fa3dd4255917f1eef114408b4f758a623d8a7b3c3eb07da3d8c00383e51ece3c447b9c47d234d3d9e0388f611c1a3974009808f22f2050a092c0c307ca0fb47b7812500863d8478987850032006c8a68f55073a05447728117016606940cd85091dd7148429a4eb58a4217d62828534892302c408b80b304361424170c3f90841092e78981571ea9049606183e507d63d7c1d083ed1ede01940d480071cbe037c047803b081a092c7898007234e14c421f87cb024a1c72125c03b00ca06a40388e0d008a3b9422b91988187001c248824b01863a947598eb11d5a455c1f482cb1d5615bc3fb906f1c4a3d842e28e950ff21fd482482e10fda3aa435d8eba82470e141a040c3849612440038eb507de048c0338f531dce030c3de80df1fc617d47b28e6500861e1400c801b1dd63e3410d80b09dd7102c2b983af2096114401f81171dd517d60338f531dce41243fc87c50eee1efc4059157219e3dcc7b090c50bea0e7481f8f6704360a241408649045a17047b4853922893dce0338f531dce41243fc80df22ae3d6681f8e5c9ea73cec7998ee38b321c862b790ca8187048c03391571dce1efc3e2873b0f9a1ddc06187211eca3c647768e651dc63cf6066812703b93b8e11682391f1e3b8c7c6840b08813bb6047840d018e10fc733c18113b714bc0ce47218246030c77390490ff21f143bb87bf0e76455c03390cf218a17d41ce872113b603341168239207e44024edc18103351c8688b89db018e0334047822d0472399c14386491cd117d681f8f5281873b9c82487f90f8a1ddc3df873b0f7a455c0d48067074601c47b087210186433c06380cd011e08b411c8e5d1cce39a4776864922a644a2091cf711e6a3d7c2cd80651dda15bc7aa839d0246037c72f8f610f0a171478987fb0ff23cf421b8fe30fea0774116828103f6086c2fa41239e6a3dc42cd8f5f1dda3d541ce91151e26276c09145f59ee6102c2fa90430dc200fc7ba90db1dc93cf617186bb1eed048e2b780650b36048c72f85c50ff61fe47f190f7019a031c11680030502410c10d840b1ee5276e0c081a30a5e04a44ed412380ca3cf40918f58a22b3d7c79a806503523dc40388f612282397a75ac3e91d6a3dba880cf671ed23b8e10d86490505030e7f18065035206040a18145211a03cc16d81dd01861c747718e5d007e38e2771d06f006e3b8a862c0651dda0b847884f59874201940d48f5893b712f44ed4f3d811e43148374eed8ade171c3fd87f91fc6445483780710f0a461275acf391dce41243fc85cb1f09092e24884a107de01247768ea51d663ab48ab82cb1c1a3a5423e83cf0f8a41243bb87f9219e3ad41708ea918a631440a88e8d073a10cc3248287045a077416d824a9ddb124425083ef0092001c7768f3b1e6a019c2cc906d20921fe48678f3d1c1a3c3488080df1cae086c20f8148a2033cd423e859920da41243fc90cf1e7a10cc32489dc9ddb124425083ef0092001c8ab8eed1ee2022c00c801b00e23c6423e91a701be39940a891011dd5469e25088450a62452c4ed472180e21e14732808f018e06040a1908d01e63bac01b87209ddb01240458019003601c477650d18a0e113a776c007234e037c86891a902a246bc773847d0f8241247ff87f90956114486781171dd946be72f91011dc946a678991a91dce15ac86650d18a62001a776ceed21a238e28d3c007234e46b677391ab8f7e1f348d051a99c9a434478d51a78942001c789853102a23b948d391011cbd469e003808f234e46944ed51a780ca04a406390f70f92110a8d2c8452295468e22883c2a34314c4221511580ca1fd482482e11dce3c4a248c00707c601d41ef84911d4a3cec79c87851cae037c2988f331cae430488a449187be01d40038491233f3acc755859b0ade1e147128fd320dd46760a88e38a32b106c8ca519b858e11c28a0c3a1011e41bc01d91410f5d46661d080df011e10348a0919ca2bf1fec2e2449187be01d41f180070f0a12447c28f6322be398a248c0750f0a01940d484912332466c78c8e65011e00ec206919f22a23baa8cfc3a101ea115c006919d8f5e0ec28cdc0750b3640fc24787fb1fc641bc8a88e38a333454485bd17f1e21124603a878500ca06a424883a1216e399406f808f007610348a087af0f920ec4254843ea28343dc00680c701e6450285bc59b0ade40fc24790030ff60b6c7f1900d2329124603a8785092242dc0a1519782ae3c628cad06f1c71464e0ae8e8ca323140c239518f87d23d7a869c0e521a5415682a90b0a2e345c4858518d8ff2462e8248ee6a313141421040b58802102c05a918784363e1a8c2ce5f1cae3974773856f20921fe484c51798302031a8afc59b203d) (ReplayFast.packedGroup 6 0x1ce4732840d0c451ce616591948ce3077400386711ee23dbc8698f428ce302d403980070ce2030c2e485cb0ff63f8c83787388c473e3c22087cb0f923f8c404904b0a7214dc3114ea59e2239740318fc69cd31f348ba4671816a01cc2dd83df03ba45443388f329caf07dc2b34671816a01cc0f380b500e6454411680070f0a4374338863912fd19c6039808b0026395c0658181028639a47ae90bf0ce21102734c15702ba3b2a72bd0f7221907ae0f587e485973f442e540cd894e2772065c0cd0012032a0eec0b500e607741ce808b00920fbc8b787df05d21f940cd41dd816a01cc00381dd01be0b2c39cc7851cc50b2e00381dd01be0b2c05a800701be01cc3c28e4d02ae396a165c0b500e645441338f611dba397c7328e390b2a123c75a41dd816a3a9416580630e7207747b747398596018c0048ea5016a01cc7e180070e723c7c78c8f1d0b72395c0f342cb816a001c73480c30b920b2c7b74e699e723cec05a80731f8610cc05a80731f86099c00385bb1d6a079c3c28821008a46543d787b321ee1f347768e571cd13a9605a80731f86099c0038ee91d4a0024031873908663c6478e85bb1d6a079c1168671088210343c28e4c8e7302d403980071ec238340098049008a050c1f781810b76079c11680cb0e723f8c79a4ee984ce01cc06185c91ede3ba42b785970b76079c2e0822d0ff220248ae4ea59e7202d40398fc308663a9479dd1971eb53a9605a8821008a01cc3c285bb03ce0f7c13380070b2e3ad4752856f1fa53ce605a8073000e383402483ef0b76079c79c80c30596172279cc0731c1a004c0a18181045a033439c8fe3008a01247b08f359d4a3cce8188f5a9d4b46547524f31a30241b278dc4df09d210c2786c2330c453ba67a38fc31f113b9623783c28aaf155c30a4edd80e63f0c3c28e689d6b02d403985bb07be001c7a081e71d4a037c3c28e5c9d4b01cc7e18f691caf08b433891a08fcb14ac0cb46718b2a1f243e688090ffa188c29c85c08b9317247b883ed1edd17261f183e51f090b2e03983e30f0a049473141dd9f1645cc78b4125a0de103424840b5800e049475281dd1d5a169c05a8eb107da0fa47598eab0497463481f40b5824a02d47538007049603ac7128f611d2a3a940ee8ead0b4e0b2c23e83cf0f821f143f287770b923acc3388eb48b9304947528007016a077475685a705963a9c12580eb1c4a3d8474a847d079e41243fc85c884970494752800703ba3ab42d382cb04963ac41f683e91d663aac81f87fb0ff23f8c3fa904920de1e6c1e78e251ec204ac74a424b824a3a9400381dd235a3ab20eec3e500ea0f7c8cf41258496019c09281dd1e720fb41f48f5283bb092c0038067024a02d479781dd1e1a11f41e487bf0f9a03948d041dd81ca01c47b08e5707d6077479d4e579cae019c79990c1007643bc0c0908d1dba115c8cc83b10a8e435a0eec0e500ce16648d5906c824b092c03380071dce1f143bb85a7024a08bc0ee80e50f7e1cec06681270496019c0038ee70f8a1ddc2d38125045e03943df873b1dca02d48024125824a0fac1f6824b000e3b9c3de8fe3016a3ba47a38f411e1e3c6c86e815102ae010c3c28edf1e7e006400d80b3022a045c20082c708a23d3c2bb83ae9e37092c05a80071dd23c3c09283ed1e8e11f41e291a6824b092c0038ee70f8a1ddc3df873b0b4e019c1e280b5024a039411780cd03ba3b940939138824b092c0038ee720921fe42d380b51e92049486e80430f0a006478d8f49078a12841f790cf1e96107c0594125816a092c7738f4920921fe42d381251e373d1c1f4903f1e81049605a824b000e3d241e28ee9227212841f7804908fa3b9c82487f90f823ffc2d390cf1e96161c2988125095610048d14ee99dce1ef40d48067074601c47b090dd218639640c0808f211a050c76f80f320753b9677480cc849702d4003824b1e5e3cd407283e500ea0f7c79d87851e66430472b8ee18882444c837424b800e02d478d8ee107d63d7c1f68f6f1e863cc472f80431ec21e1478980190036092c0a88ee50166045408b8509058e40942384f31845e03940328f309e370f9403a83df0f0a3c6a7acc59b20213c6e86e80651e363d9c2cd90b120221fd404787f91eb13d9e11780651eca3994798c08f0076103406487391fc6412c29b90109e373d247a08e590b36407c7a44eef8a5e067a774c1811ef20772770cf4322e23dc275cc40b2085124688984408187030c1f1918e81873dbc1ef8f62816b001c06183ed07ca0fac05a8ea51d623ab475582cb0b4e124474a847d079e1f043f281571d6b3aa487286bf1d7112467b08e0d1c4a00b4022840d1d1a115c3fb83b0824b3b9c829843e816b030c1f583e507da001c05a8f351e723ccc03381251e1a11f41e487bf0e761f347768e5700861e1400c81571e620e740d2819b1d6a02ca092c0711ec2383472b8013005a037c0a1818121dd02d606183ed000e01940928ee70f7a1efc7f1873b0f9a3d9c2488eed1cc6010c3c28f610032006c78b80b51dc2045c058845104363bbc1d74ee19dd23b8401f864d20963bbe2b98f869dc33ba4770803f073a412c1448573230d3bb606f8eec8923001c1f68f671dce1f047ff87bf0f9a1cec3de8fe300ca0fac82c8f7301be3bbc022808b0032006c2488e4d2216055c72d85310956)) (q (ReplayFast.packedGroup 6 0x1fe2092c0eb02493ab620682d915113aae200906d21be412a754d18b1f253a9680f8e890086208274ac03904024112409c0370ade204a746c58d039d39b61398e6ba0b6172a732c4cf0931398e2c181cc9cbf20042e54e5d808215ec3b782a51cb71ee412281c08edf115c84b4671854a3e82081d18d0b8900de7d780371f32040c0168049008e01140218fa71f223c2c74484570402314a081ce0d020509d6032822f0b3609d210ec21d0391040e0818fa900ea1dbc33841039cb61dbc74480431f5e0f1424d8f2d08fa3b2403180371f32040c7d88599079e1f143bb8e5d21f63e4a72ecfad02063cb423e8ec9006e3e6407289dd0ca618e478a41039e5a11f41e28ec900c600dc7cc8fad01ca0f243df87c508661cec3bb85a91cba3e4c03983c50866079c8a8822d0205397603180371f3208bc2d38f3c9cb71dbc40f8e8898a715ec8228fdb212d1dbe04e876f18a63ea41ef8fa71f5a393616c880a98a73ebc796876f078a11f424d897a8edf00dc7cc80eb1f5908ae2d785832212079c0e78cdf039905262c781ce806f00dc7c9822b224e0524219453d8b1e07320a4c0371f26449c7d9876f1e160f7c1f183e51f4e3ebc7d88595091d00de0a48faf0ede3c2c01b8fb107d63e9c01f845707ca3eb47d48ee70f7a3f8c84b83b10ad215ec2068f911d12011c01ec213039900de2cd81491f5e08ac76480650ede3c2c01e8f91008e314c7d0848f1f4e163c0e682131d12023c01b8e0d1e5a03d429e4c5384563b243b78f0b029200f47c885bf20561b1201ec59b00ca00f42b8885f20821fa47d081fb0b8e1fe43fa81d9045a259e1ce828090bf166c40a41498ede3c2c1f483e307da3e9c7d48fad1f6200fc77387bd1fc61db4821906f08023a240a481fb04261fa47c8476f90be3ea43b783e31f5d217e3b78faf07d23e9c1f68fb104563b240338ee28edf01143b78e0d1e591dbe02288211f26217c7d4807507be0f943b78fb090bf01144108f9308fa169c42f808b073a006c03587c11ffe069429780451eee12aa42fc1571f4117263fb9096845708ac2e4881387d23e9a2e4c22b103a0f8c1f68fa91f623eb42cc881284573ebc42f8f0b04563ec439b8f9307d63e9c01f8457103a011c7c8857b07ca425c3fb8fa8845708ac7d7885f1e16123c7d3806f0b91217e03791508457164c2cd822b1f25207e021881c9027010c80f8e88901710344bb476f9f5a3e9c2b7859b0b8e1fec7f1906f0ce31e14744449d8082425c0e08451103d110e2cd90548857011c04544258f2a0b9216cc42509a610aa160c5a700da08c47fb42b7807e3dd20f4c60b0ca503ce2b7916120dd032e12b8fbe81870e0c18040b5816a030c0658ead00e603cc74a83e31d62022c02281511d1904ce228829b023103ce1f1916f1d5201cc3b78eb08197032c06180b500e6001c045802d0092010c0228eab1c4a3a3420680eb1d4e3f0c75b859f01e63acc1f68eb108ae0ec43d79049078e01ac23d90231d2903ce2cf901e80d701ac15b40cf8cee159a065c0c3016a19c475680cf1d2a01ac0658eb108fa110c3e78ebb0fda1f0416c8fff0866314c62880730b6a07a488482db02a23a3402282c10732047c2288115095603cc297849d0265110e06180cf1d2a032c75881571d51032e06183e91d560fb47598007019602d2067c0c3016a01cc00384431d62033c3ba8ea90edf45448c940cf818602d43388007088601cc1f7804908663ac42318c5318a216d40f3910904aa094417a82ef06823aa40ae86cb019e3a32221c3ed07d2110a338c0c3016a001c1f283df08873acc75580cb80e61e140928e24818702d4039800701860fb41f285af07d6079c11687850196037c86e91510116397c72e8e631dba38e4016859f1eda115c3de87bf1fc6202c8079096819702d406180730f0a16bc0f3822d07d60f941f680071026019c06584430ce2398c047840d007643b2338c0730b5e079c11687850886019c338910b1c9a0f243de87bf1fc61cec0648003218e39ac0ab86bf1cb519c6033808f007603248c1873b08fa1efc1e4444380ce19c475291250791032e4098067000e02d406180730f0a16bc0f3822d07d60fb43ba84630ede439c0658e631f16023c2d191308197019c42f8443211a060406590f90e7600ec3df90e91cd9110e2218e5b02ba38e2221c067011e00ec06484430e76115c3df90e91de1217e0338e5d22863daa409c0b501860fac1f28f5f00e61e1472f8007081a023c2d781e7045a204c7898063019243dc3e48440902701cc1f283ed0eea3d548a890288207019c1e4885f0f7e409439d90d902051dbe06183e5086519c67b1847d1e211726024808a8887023c206876e8187001c22180b500e6030c2e483e90ce23d240728f6500ce1ce43c28e648e7300ec20687388fc71dec3ce473988821f2c3e48fe32092204a338c0670fc514e629c8f0c8c47019c7b68233225d172606183c507de02d402488208887030c1e280b500e63f0c21941dd851e0b3a066c5b903cd030e05a8073000e033425083e3018607742e441eb8f9a11020eec7851cbe037c09240cd800e077405a867100e61e1486e9151011600b402483ef0b7645bc0f381eb045a033406185c91cc63c5c047906f00c6447c3d740cd845a437485b86230c72277406689670252110c8898f8c8c47) (ReplayFast.packedGroup 6 0x144164861e81f300dc70f8ec9043a3e64070805b1e5a03e47b78f55005a00cc01a8f9102923e9a7aac0371c3e3b2402d821d1f32038479680f91ede0224395876d1f163e447c387e91eaa3a227c5c0371c3e3b2402d821d1f320384044872b1fc63cb407c8f6f1f6a15b402881cf0b1e3e9c84b845102313dbe7da856d05363e34395876d1f1607047b74f8b806e3e2c70f4f8d806e387c0448f8b80663dbe7588f9081f33cb401b8e1f01f20b1c7b740f99d9208747cc811f1f223e2407c81149f1300dc70f804b1d123e1c3b583050119047e028858d059a073a07ccf2d006e387c04285b51ba23734009801b01f2079c884825504a20c041a0811f08da3db27c3c5711d293e162c7805507853de6100896c9eef1e241394f758b3200cc7b9c5710e413dc62f181f89edb05547d7421d810a3b247b68fb121ce020403e8f2d043a1ca48248fa9006e387c764805b079211f47d786c31edf054c7d04f6d9d92397c10ec0371c3e016c0468e89043a3e440198f68843b021412485b5006e387c6e88dcd009a079c10e807d1f423dae0a98f2c9ecb0e143774e5f860a397a40ac5710b2a205474a408d805e016c8bd40859eca3db479680851d123ecc0468fb10b2a00dc70f8f6b00b2017c02d80611f263b247d48fad203e3e9c1ed8faf031600dc70f815b02be3c2c7d082ef1fe13dae01b8e1f010a3a240178f6a9edb00dc70f80851d1200bc02e8f651ed702240748fac9ecb3ecc0468fb10b2a459a788c2c5039d3ba6017859501d21c8685c80888a7310048254085811a3ec429c8f910ae23ecc2ca808521721c82042c0371c3e016402e805f00b602147968f931d9202340c59085048e3d92390cf11006e387c044808d1f6214e47c885711e221c847d48fb30b2a00dc70f8fad01c6171476487fb0ff201ec3b687f50fd207040fd829b105a3c2c0a681591e2a3cb47d0908522de3ba27aec04b21d6187c228829b1cb6425a29ccf11006e387c7ae8ec900b614e47b4c0891e63038c7d645399eba3b247d9808d1f62165439483051e6220244008f990a72171278ac0371c3e053478a4f5d809a3d740468fad006e387c1338f6781da3d92798c04d060a20047984f5f847242b2788c0371c3e00b401980351f223e9c2c78fad1ebe3d9c1098f109ecf02347b2c65312fd3d8e0af8fa09ebf00dc70f80e301da3b247aecf99042642427adc0f71dbb0b0c08a4721806e387c0308fb3011a3ec42ca8edd009e1c847d34ee9845a42b47c94edd9dba3ba2798cfb3011a3ec42ca8213039a15a42e34ee9878a10ca76ec091006e387c0308fb3011a3ec42ca8edd00663e4405990910802084c7d68f9901da3cc276ecfad006e387c0308fb3011a3ec42ca854f20ea15a42b880ed1f2200f47cc454f8b2a432a115c57b0edd023601b8e1f0a9e3e6404680ed1f5903268438764811b3ecc0648fa90a9e3e6404682c11f25023676e8fa71f6603247d4859f006e387c0468dd11b9a01e41158f91006641d2115c05504553b767d980c91f52167c01b8e1f006a41d2064c0371c3e032402e805f1e5a3b747c940c981923ba279ec20104e5032601b8e1f019200d479e40c99f5a00dc70f80890e521cb43fa87890f9a3d6c0648e889eb711042068f3d87ba3e9a064cfb30a9e3e647658f93011a01ec2d680c903cd3b2e2d090c88193012c2a78f99011a08b413981fb212102362a78f991f6600dc70f8ec900b608cc0708ecb1f423d6c3fa904921ee3cf47c985af019202340478e891eda3ea404087df03ce0ba413081f11eba012c0584f5d9d923b2c7d080371c3e3ecc2a78f991eb61fd479e8f930eea3bb27adcecb1f423d4c01b8e1f0a9e3e64070805b0e5202227aac1fb10593d4e01b8e1f005a00cc0188f911e163d2e2c18f3b8586073a765c0371c3e3cec01a8fa707ce3b2a79ec5a110213c761538f1c9e77153c7cc8fb3046600dc70f80e100b63ce439686278f124412312c6250a82189a79cc0370112387a79ac4011e6715ec8254f1f82b23e8278ec579038139362bd90f28a9f3eb478e8fa7006e387c2a78e8901d2393278ec54f1d123ecc01b8e1f1f5a0f747d48f198b3e00bc07490749e270a3c18045c98aee116c2e44ee3a3161ca22a7cfad006e387c2a78fa11e263e4c39b8ec901c63b2c01b8e1f0e6e3b2402d8fb307ce3e9c01a80890e5241247b68ee29e2f05647854f139f6600dc70f805f0b423c4c76480e3047207643b9873b0192000c7864f13806e387c7d080911e263ea41f08eca9e2b062c7964f139f66168401b8e1f00be41b489a87c51e5a1ddc0c5807703b21c1e11680d88a9f0e742a784a1006e387c0ad8f0b02aa1c1c7964f11806e387c0168033039a3e42774cee91e153c362d0805f01c608e4778c08920c20762776c8131e593ace01b8eb31c3d3ba601b8e1f02b60f847d74ee39f5200dc70f8edd1e5a054c0aa854f1f413b7601b8e1f0eea0f847d08ecb82be3eba75dc14d1e593ade8578fb49d6b01f41154eb382b6153a758c0371c3e054c0a68fa105863c2a752c5bb03cd153e3618fae872f14bc0d2421d843a084c0e6909d0a9a153c15a8397047e00640f281f905d20d02409c14d1e15087615f821c806f00dc40983e31f51204e01b88130b323a92409c03710263a961f68fb09027204c01b83e91f5a3e9c2e28ea51d52)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2e34186ec9d9318142fd85669d130d847444ebb8d5a1262759c28f05a53ac63408ea986c2141c3764e898a0e204a70fc5b503c9374603c82609b9f1d643e94dcb844216240e74967820a0b4a409c6091fc91e9636a8695051a1e92406c10d02f51fae7e782b08f4b1e9437e479d85461a5a3bcc28d0d2d19c61a584f70152044c0bf45e382c217263a88746883301440e443cd8b06072a15fc57b1d290ad62c18287808e073212cc04b0239094603b8fba843b169c0ec4195888a1faa0c9ce9501ce1d9a099c53703b103fe2b880330e561ca43b687f50fd20704856834b03de021207cc03301ce1d9c7c340858b36017c85680ff0f3500de07c8085085a00da07fc28d06da08f43c0879c812b166c2b885c4806f00dc70f80951f2200cc04280f91f5204cc07f81930eca41140e081fb05363eb407480ed1d123e64416824d1e16259c338419383263ea207fc0ff1f5104ce04280f9006e387c04a8f910af615c47d38fb107ce3eb47d780ff01da3e64126864b0ef20a1a07fc0951f22021407c80cb1f26169c01b8e1f0066017c8284095810a03e404a842d1f510256099808501f2032c7c980371c3e37446e680951f62160c10e8f0b0062094407f82591e5a0f3415a82c5057e3ed420c81cd0b9208dc7d383a520ee0d040ca82eb0281172601b8e1f0b4e017c07c87af0fea41247ab83cf05b611e478a814a883300dc70f803100aa17247d343cd84a200dc70f821d1e1600c404a8fb10b06021407c80cb1f26073c02a8fa70d7e17247da4259806e387c10e881281ff094401b8e1f043a3c2c04a8fb10b0602142d480f9026606bc6e88dcd0026073c15a82c5057e3aec014802101fe199c2b385e3068209640ca80d884a300dc70f821d1e3e3c2a11bc45b22ed087604a8fb1010a04cc07c80cb1f2601447a5821d01ee169c01b8e1f00be03e40c58f7b1fe211e416d84188327021407c80cb1d51025604280f901963e4c2d380371c3e017c04a8eb11e5a064c7ab81d905b608b44124193810a03e406581931f25025607c82371e5a0f347858f151e5a021407c80cb1f26169c01b8e1f00be09440e78095214d094601b8e1f00621fdc12843cd826600dc70f808501f2032c7c9805f00a203dc0e78569079908de01b8e1f010a03e40658f9300be05347858051046d04ce01b8e1f010a03e40658f9300be003c03d80771f523cb40998fb11d6208de0e785690f75087604280f901963e4c79691351f4104ce07c80771e5a003c2c18eb1039d032e03c80ca81f300dc70f8ec900b608747d38035046e0224182880101f204cc81f8fb0826700dc70f8ec900b608747d38035046e0224099872b1fc6203207cc133006e387c764805b043a3e9c01a823701121cac7f180f91f26166c7d8880d806e387c01a86c30d7e3ebc8638fb4893b166c81f41339f4200dc70f8ec900b608747d38035046e0224395876d1fc63acc24e80511f2215ec84b81330381127601b8e1f1d92016c10e8fa7006a08dc044872b0eda3f8c759880d02a63cb407b8705093a11447c89097059a15dc7da480d806e387c764805b043a3e9c01a823701121ca43fa872b1fc63acc07c8f930232187c2288f2d101a425a3bcc39d1ec508de11b8ec888db04b438e421d81f23e4c01b8e1f1d92016c6e58dcf08da08747d783e71f623c5c7c88033046a3da211bc0371e62387a11ac5710066166c02d872b0e521db43fa87e90382206c856879b051a0d2c11a82370d2e1de41064f1781f23e4c759821d1f5e11ac01b8e1f1d923e141ed84011f523eb477380e32301087601b8e1f1d923cc410e8eb300a600dc70f8ec900b602240aa815f00663cb47d08f5b1f21087607c8f93006e387c764805b0e520c143fa88011ea63ec42cd8f390f36087478b8fa09ea71ca482480f91f263b9c1ee8fa89e730c1440080f91f263bb62cd85c688db03e47c980371c3e3bb47d8859b1d92023439487f500b61e6c18288011e2e11b47d04f1781f23e4c2cd8eb300a60b7479685c701ee15c42b68f911f6a0b34809446d81f23e4c01b8e1f1d923bb47d8859b011a0c14400846c9ddb3b2401b8e1f01b600bc07c8f9307ba44ac7d44eb3806e387c7858eb31e3d3ad6018876e837b0a940de4eb39e1600dc70f8ec91e623acc7d880f91f26166c01b8e1f00623b2402d8089060a200481f8fa708db171410ec5690ae215b47c88fb500aa3c4207cc0371c3e03e47d8846d1f421dd4796881301f23ec42368fa10eea3adc7c8821d1d6a3e9a75bc0511e953ad679680371c3e0f9c7b6421d81f23ec42368fa11ea600dc70f8ec9043a3e64070805b0ece03e47d8846d1f421afc7da85791ea600dc70f8ec9043a3e64070805b03820a6c044872b02323f8c228909688db00dc70f8f6b006e387c10e8f991d6a3e4401980f91f623b2402d80e11e721cac3b68f1d1f6a057c0ac8faf1e160f9c2368fa721d615ec74a8e88893b15ec24e4eb5806e387c07c8fb11ba2373475b8eb500a23c5a75bc0371ed6387a12ac5290ddd09462b4858f0b1a3adc7d340f9806e387c04285b501f23c2c12888031e3d094601b8e1f1dda03e601b8e1f043a3e6476480e1010a16d402d8dd11b9a03e403e80f703ce442412a825105de0bd41a08fa11eaa3e4401985711f1202243958fe30eda127478e81c11f4e3ed414d90149eab) (ReplayFast.packedGroup 6 0x41143b4876b100e401c7e98c3f1802104c0228a0d11ae0eda7e9c573075a176c80785f290e700b44398fd3179e01240238c271f76305c2b98273208a1e1e3b687869fa708141398787086e1db487a81bf1f7f3efc02a804917b93efe5f5804719ad21ce27484d7187e30041028049085235ac209898c90bb0cec198823304ba08b411c802d10e63eec42e8575208a1da43c48fb504e521ce19d83310466097411c8329044e13a40b984d702ea402421488731f6b03b40738c2e90e701440ba8173201208b40168fb51f7e21ca7e7ccb71a7a3f1e17790a69f7f05d40b9900901121cac3968fe30f1209cc1028c27181e15cc75a82371866310c7df86bd186d3ed602e806102ea05cc80481711f6a3f1c0a181411f9e0bbc6a0cc8f02b235027e7c05d1f8e45bc7e7848b02b2057c64c4fc78bb630547e38cb69f9f176c6118d3d1f8f08142098fde9f6b01740308ca51b0e33240ac916f1aa521767dd8c1719ce039c1398787086e43d466b805318fa203e0b9817102b2053466a8cad04e30bbc0a04233901e08cc42e827117ba039c194833b044e3eec4b64afd8f120e3c13b48e9a112022242ec27104660ca419d82270472203c42e8fbb02ea05c40df87690f12239447480d917a523a613883290676089c11c880f10ba176c7dd8575037e1da440387890be2039c13b80e71f760ca419d822709be0cc47fc870b132d09c6194833b044e08e4407885d1f7609c2470c15f186509c6194833b044e05d40b88fc7150508ce194833b044e08e4407885d1f76238460b8575005a05c482287690f1221f46068233100a09c2470c4d709d208e4024842906520cec113880f10ba3eec0ba817111c206fc3b488070f1243d447280d918b9239611980dd04e52386024817502e2335c2098afd04660364628485d9f7613a426b8c3f10ba3004024842911a235aa42ec85d187d235e0878ca4901f0ca419d822709d205cc26b8175201210a440788739ad630fc20982051511203e26b84e902ea05cc80484290472011c194833b044e176c4398bcf101e30640f385930b5e3ed461b4873840a21cc468c413151121ce1028beb10bb039c4b6480f8462168402f880f03b108e6194833b044e404c42e83290676089c0b984df0662135c0ba82391f9e3eec46b88d104ba06c40158873200a30fc4708fd3186e3fe47f288e911ca1bdc3708c470d62310a439cfbb10e63fc461d48d19f76234443e84e902e6137c0ba88d9036200ac1d384389f8f08cc06c8c0c9f773eec7e38c3a9f9f08e442e83290676089c27481730662135c0ba8429074a00ac0d8825d10fa23644688fbb206230ea7ddc201040a339246cc8d9046608bc68548d989d2137c26b84e518aa08c463a487d82ea05c406c423990ba0ca419d822709d205cc19884d702ea05c46968c1f1a62334446c820908520e9401581b104ba33b4468823901b2315a42ec3290676089c274817309ae05d47dd8d2d183e2174668820911b221f421448d999a208240b9817511ae104c68c887d874a229c015485d983e34b4194833b044e13a40b984d702ea06bc804802b0852346420988d910fa028c42e4fbb86520cec113901306620ca419d82271f9e408c12d8fbb09d205cc26b81752062081481488d100560e9421488d7082640ee679822f18b940c660c8c0d182e08bc10188d0a0533eec10283290676089c453501382e605d480950239f760ca419d82271f9e13a426b8427085a05cc0ba9023040a235c807840f201233ec6bb80070b4e01b406481bea04705cc0ba81712052305c10188d7201e0e94015902311bd40a60b9817502e206bc804802b201e24a4811c63901b140568308088a02707340d785530055235e0b9817511ae2364015500fa01e103c2058c26a01f30bc2098d5c9f770ca419d822702e605d47dd802b187606bc672820110e2403c46b80a51095403e27484d7084d3eee194833b044e30ec27484d7074a10a46b38fbb19ca080446c840d1b353f3e274817309ae05d40d8802b074a154c2148fcf1876403c0e68ce4a023166483a500f8402403a7e7c4d709d20e942148fcf09ae13a41d28429040623648088c27081630ba808c3a50826103c6ae4fcf8aa63f3c102900f91b240164398ff1814a213a7e9c5bf0ca53f3e0e68c1691a305cc0ba88d1119e00aa7e3c203182d3efe0ba81730b2a06c47da802b1f77154c0e64fb582ea05cc8048c27008e01445e78c0f2166116c621858d02b23ecc6114185825206123d6c50b06be1eb27d9c2c503953ec6054817c9f5f17e430185669f5b149c356813f09313ea61e880d722b5178636e85e109d53e9e27a880c827b04dc09e802a8f43144436a816d09ea1e827c6c2cd1f191a2e30085f70acd19f633e868b0acd3e8627a8f9986a2028c0be4f9389f219bc373882f1f231114252845e9f1f15743474f8d8b1a0742264c4c908061172292c66908bd098e35285250ddd097e131832f04bd1ede35287b69f1318dc7c44f8b8a3e3e261c48ff89edf141c7f241e58b7207927b6c66f05613dae1ad8fe49ed301e40f14f638fbe10ca7aac58903993d4e1a886710cde1d6441a8f169e97156486a4f3985de01f47f84f318a522f02796c6a70ddd1e0e3b187828efb1df4392817e9e3f1dfc11e4f178bda13f437342af863e07f41574f158c6e1c0218ec31d0561)) (q (ReplayFast.packedGroup 6 0x57c5e78bd700760afc84b90c717ba11446028051059a0472084c10909171fec2e541098b3616640b981751fc61db420d815f179e2fbc5ef8bd7057e06c45ee8051074e00aa02bc5dd20c500e601c8329066205c41cf819a807300e402b8d2902e605c43dd814302820b6c17782f319da34e40848b11200614ec02f87fb17c63f8c245410989ca128426f8495074e34e42cd847902e605d40b8802b035e33442b89003021201943bb8c570e0e075a3ddc03902e605d46598927125a0e943dd802b036233b2496c4a1125a2f260b984d709ca045c8cd81148f7732cc03480571a5200e40b98175201233442b8815517c60f7c3dd8d1c924f00e46598927008a24b60a88c82924f32cc0aa8be2891701240228d190836320a103c17302e2122c0a1403980ae34a401c8b11005a307c27484d7040e012402380451a3233446418d21084641bc20687b9048a070408689fc840f015c6948039162200b46928c1f17c6081c5e48927125a34525e4c1ff01112c462b785711a320154668492d925a1aec69c492d860a200429d49278e561db47f189271a3241bc690492780aa014c66890411905081e0b9817100c2017c02e8d1d19da32cc1ed848b02960bec68c8d211a7210342cb8fd483ff03a4690403980723492042c17302ea158c847403980ae34a45e48c1f02e605ac0ba8d21124e00ac0d781b119a233b401c85710b3624b42e287fb0ff220043b687f5060a41140e0820703fe0fa41ed8be31a3a3c640468084925b348460f901f1a31249e02b83a5074e10a604583f280af307c274817309ae05d402b842900560e941d38d191a3a3484211840d124e34941f68be301d2018439c49278942348426f84d70a6a14c449348d19a4a0e9c68e83a51a32137c26b84e50d7e1ae469a84711a72125422a847b12591cd634086ec8853307c0d7832906760884453886d0146211a11cc3170335072e239845715a1015e02b8d250396346460f823917c6348415480e9005a05c40288cd11c9a1ee4398808902be055402f8d1519663ce467642a982b6320a11cc1cb1a32015c69280451906115c27284d708e6307c6909047081a2b4202bc1cb020e307c19d832900ae01140288be3044208e469883e11a3a3c6469042398afa13a426b86470bba070e211861880af072c68c802d020e15f460f8c830472191c2ee83e107da3474690904717c6015c03080e9081a186404481c30e562aa44fe8fe302260ec211cc1cb1a62320c68c832909be0cc426b833709ca1af435b86c31a6a11dc7fc8d391a2a0b4c22d86f705522d920e5c04900a62f8c64181cb0d8626320cfc17302e2050a083c239020e34b460f819f1a320154668820900922f8c01681bf0ed21dac39a83051a42103c07480ab001202220e5c053190601240e58be2833f041c60f8d2d04720ca419d822709d2135c1d68413085223441048cd1008e01445f18c83033e072e0ad8d24833f014464183ad09ae13940cf81cb0b1a34d423b845b16b20434515419f80a2320c0238be302e605c40a68159196634548538143062612c40cf498d82b23452468c4d709d20eb42148107183e34b4194833b044e234242ec0eb081a26320dec4df0861041e083823910ba2ff402383290676089c0de8d6718763eec7568d9a90bb041c194833b044e08e40de8d67187600b4073885d19ca01445888db51b8e40446c1842d1b86165480f8d9a9b8f041c194833b044e08e40de8d67005a30ec42e8ce500a22c446da8c6f011a1cac7f1906f1b352c466b3885d19ca160c6508b110e563f8c11b8dc71f6605646a74b1181ce056c0448dad00c20f846c1485d857e1dac8038e4d1b3506f661d802d00aa01240298fbb19ca2ff465080e7037a056c6d6814d198a21746da87e90eca1fd40b9817102b2429c0a18d4f05b6122c1778d831eae341a42ec02d07c2360c0308088837b30ec395876d208a3e1c0de85791b6a353c35f8dc6876f2c440878a0c820f0ca419d82270472041c1db820509d2135c42e842717e6103c74a485d876e13a426b804908520124102885c9d2b03ac4c648738092011c0228873141a04340878b030d122c42439ca0d0652135c19b84e505ae11dc581811316210ede01684e909ae2f3c0248047008a10a46138fbb182e21cc61b83b7201e1af46078c2709ae1394619847308ae2c421dbcc0f182e309c19484d7066e139462182d708ee0eda439c7e90ed6401c75c8c2e820f041c11c802d02e605d461780ed10e64024613900f0ae612448254873820e30bc0768239005a05c47dd8c170aea21cc3b48789100a09da439cfbb208a305a426c659162d08ce80483f2820f08cc11c802d10e615d408380610325041e27484d7084e15d474a87690e6a1d940d380e7040a00b4194833b044e3efc016898d128e2134207900f0142014c006810719253efe004805b0156103c632842d1aed235e82e808890e70814194833b044e13a426b8873084e001c2078a8890e70814194833b044e13a40b984d702ea4024214885da01e2a221dbc45b05562c12119c33b046608b411c802d0652089c42e8873076e3efc1018575208a1da440388d7180201246b548d79f7e15d410185db0be63f4c024900e876f0ca419d8227045a21cc27484d7075a10a41db88d71fa72f3c0758bf291af011c60b80eb000d0ede2b9802d0406) (ReplayFast.packedGroup 6 0x27e01c8fb50342027c615806102e605d41388c1720123ef461387ed81121cac7f1913b209509c60308033011207ac396409f813e1fb4194833b036e08840b98175114e2a244548271208d1fb601c81090342070c08384e906760ca426f84d709ca1fb41108cdb00c200bc7da857d1e32022467387290bba191c887904918d114fe6b5853f18b91fb60ba8173201200e47da84e909ae108c4bb453f819633ca04fc039020e04240d081c30402321c3949049013e14fc27484df09ae139466d8cd500c2330c3ba8217195a1fb4675409f990e1ca4824872b007208040fd802f020e04240d081c30afa32ec04f8f190a7e339c2ee8647221e31a630b904718d2330e7738cce98d30e9419484d71ba6418a29fc1fb09d205cc26f84d702ea4024211810ba21e10ba04fcfe3040207ec274817309ae05d466c9009084635641d0904b0a7e15dc6c58c69191e27f404f810a997706840308cd9202601446614c87807208040fd81090342070c643806100be017467b8cd91976404c3ba80511a81330e0ac8c8e990f00e40178fb5011108ce6738d531d6e3292085cfe30e3a042c1d841c3986e2fe46bf8fb502e605d40e1823319c5070e030802f2276064a0d0c109038606845fc8c8702ea05cc1d381b10056014c64e83db1fbd321e01c81090342365c5fc8c3702ea05cc1d381c3036200ac0168d631ef2338c0288c9d190e05346614c8782ea05cc1d381b1005600b461b8d971ef2338c0288c9d22de3fc20d0c1c3020e271c0d049df8cee199a4e3c57d074e1774831864709d2135c19b84e50fbe0f7435084230cce19dc30a48e1836236e20d0c1c3007213a426f833109ae13941ee8423034245bc3618217201612644708fb5138e367c6c98cbf13be36924e3c4df09ca1264198900b138e35ac6b08d7313be32da4e3c4df09ca12646438c33081a271a643c33109be402c64381551999321e4e3840d187e30544efc47f0dee277a4e3c5d71395238626f84e5093213a426b8423179e2fcc5f58bdb1fa62fdc604840d08fe271a0d0c4df02e20ca419884d707c214d41cf81a09023238461142b7982a054c61141cb9932057c64341c3856e2fcc5e78811074e13a40b984d709ca05d40e181af201200ac2118beb00a210345eb83e103962fda0e1c10710223cf432385dd0afa13a419d832909ae08841ee81c29e7b0adc5ef881100720cec198825d180208c41ee8bf3179e13a426b842317d6103454c4db98afa0cdc27285dd0ace1afc35c866699ff056c67f42b780723ed440885ad020e15f41d384e906760ca426b82b71832017c6dc84231f7a309c044872b0e523f8c3fa8ecb187e177432386190c2a0f841108c33035e431c2b3867718853a5679e8cd6856f00e47da88110b5a041c2be83a709d20cec19484d71b72108c15b85dd0c8e186430a8221035e159c6e9c6770dd90ade01783a702e605d474a81af00560144807805f01121cac3948fe30fea3b2c6cf8d6b194a103411b82b71ba61af46d8500f9d2a05d40b983a7035e00ac028900598fe056c1f08cfe9d2b00bc74a8cfb19e6333c7bcc2bf1fb6393274ac02f00be022439587290eda1fd47658ce7057e35aa6dcc3dd1023042401c833b02e60ca40ba8c3717f2365c68180e71022358c80482211ef2338a408d0051b72017c073802f081a022439587291fc61fd4825853710223a52802c05f01ce00bc80a8eca930b08044c24ff182b2352a7efc15b1b513efe7e38cc28c4730646858cf70c4631527dec02f006a309a7ddc59f20e93ece7de81d89eeb00cc0178c169d2b10b46354c6980a23e32474c061209e44f2092c08f2261042609280391f6a04244bf4815829a081c65b4109807204940848fb511d200bc6348e952022205279cc257199d205627484df09ae139466d80f9102a017c02d8d8719ee032c6304ead9ab224b466b4e958b7e05cc0ba8232999740446ac4c69824a00e408488e90b7e05cc0ba8ccb18d2338480483f698d303e440a805b1b6210b46344ccb8072042409288e90b7e332c32b4dc78aba1872665cfb51cbe00bc046808900ba081c2168c4c91d33ed461988e91b8e305c0198e5f011201746654dc791d20e9c0b98175035e00ac0288c0f029a332e1038c1491d305cc0ba8c2b199616640309009184e00d4474903e9997305c615892d80c23dd23ddc4e909be10ba311c08f01ba188a092cbcf0f762fac01c812517e51eee5e7803902e605d43dd4271877a00aa084c03902e605d40848271179e2fac3ddd0090f762f72138c03904e2309c2e580e7005e2004182808902be0554030805f1a7a32dc6ac916f19e509c601c817302ea40241388c170ae200cc2e587fb0eda070414d815502b63054607892780a6187a138c7bb01ce05d40b990091cbe00bc0b981710112057c0aa805f19aa32b41388cce8f773e1c3b6848a8213042401c42cd80c20f3a084ce5f059a042416580350ade106c84b90c708a21eec611906f1a891eee49380e701121eec02f8d0f22aa31fa3ddc7bb124f303c8aa8c428f7705c4073808902aa01843dd8f3902320b1c66547bb991e45bc63c470782e6014408b42cd82122f3c5f382cd0b2e166c604821717bd0b3601d856f02e6171c24787fb17ae3f8c3b69097218e0afc2288c0517ba0b1c028811c821315bc0b981090b8e123c3fd8fe30eda))) (q (q (ReplayFast.packedGroup 6 0x2f7c03d8bef083a1adc60441ff8012042c5e9807b17de01e45ef85a700ee2f6c5e78be3007200745fc81ff046230045f9841d203e30245f585b1040217743f98c050ada040a100cbf317c62f3c274833b0652135c1138bfd084e0814207884c83ff2f4c5f1807917be016403d8bef0b4e07643b9878903fe2ff400780ab04e5042e5e78be30072002402c808f02162fbc0408bdf04023d645fc420197c600240858bef010201fc19880bd0676096c5ef822f057e2f6c5e7800f065208040558a830496088215fcbdb17be0cc419b8be705fa0b7454a424b8d863adc5fb815117ad08065f1800902162fbc0408bdf045e0cc405e833b04b62f3c194822717fa081454141ff840a09ca055c1fb0155070e0b8819c82170f1405e8f1a815708047aa8bdc807302ac01c810b1f6a2f3a092c17300623dd476e8c0e821702ac01c80eb01ce2fca055c039001201bc0558c0d01d63192055c0dd01ca30ba01cc009183e00e462b80df1a4100e603781ff17c5002608380ab02160494004824b1b2d002600480ab03621ccc092817302ea16fc01c804700560e9c0b9817110de223c1f781c3117612b40a188bd025232fa0e1c451021e1c1c6494039824a30bc01c80ab0216032c63280dd001206c439984e909ae108c19d83290aa504963b482bf0156042c2da81e7045a00e40e180eb0c4200240d8873303a6157c6ac853f0b32019c092455f82ea05cc05581b10abe00ac0e184e909ae00243998423081a22da2afc039015613a426b800903621ccc21181c301d60cec194855e8ed300e405584e909ae00240d887330846070c075833b02e60ca40ba83a70056157e02385538442157a15fc107015613a426b800903621ccc211810b0496032c01c81c3067605cc19481751ac6103478d83a70056011c022822119c6327410088728497032c27484df0495070e055810b020e13a426f80cb038630dc125c9c70861070e01c80ab0216032c00481b109d205cc26f81750386011c12541c38362303407284e902e6137c0ba81c3049700ac1d38430838706c43998c27008a303c0e18217188e165c859845b08ae310c3608c32838701146078c1706520cdc61182cf054a25c2085c2bf09d2135c00480ab03621ccc2118039067605cc19481750216070c6178d970f760e9c752802b045a011c11080071f0e27cc5448769014a3dda0e1c009015606c4274817309be05d412580470385092e01c800901560afc08584e909ae06c4399842306760ca4110824b008a1eec752822d0aa603ac42e8d6319ae3a543c38f868aa71dc4613424b89d205cc26f8175038700ac1d3842e821707ec085824b03621ccc0e1817302ea027c2a983a7005600b4022877101d608042068ce30922410a3b8cc37187e303c2ca90b308ae0f8c61942bf89d2002426f83e5085d092e6178201000d070e0e18c26821304447c940ab86760cc40ba8171057e02ac12e80d881570afc12583290676042411080ab007205d40b881a101b230ac2a9863901d6264a2a9c4e909be135c2728c2b0402336a15fc3290676042411080ab001200e408382bf0aa623643b8884f040222a47c3876b200e212c837903a909703ac4258732915331ac1178d02909f333c1178c508ee313a426f910f208e0f7c218455380720afc198833b04b6092c1948109044200242a988cf10ea08040548cd911de0f7c82345538012154c399c17302ea0e94024802a8aa702ac01c82bf01d60cec1948109044213a426b84230abd0afe19d824b0652042411080090072041c274817309be135c0ba8c2b183230341d38435057e00ac0248423184e443c2218c36857f02ac198833b04b600e460c8c0d01ca08bc428424b89d2137c1e28431057e0f14194833b0212088405580090072041c27484d704961eec2a9842301d6157e4a28977015225b22a9c17302ea012401580eb02ea05c406c863910c5092e60c8c170496411c1de83eb186d0ef68c68094849705cc19484d702ea092c613858700920f0c01585610e6a1872125c5a7058230fc887824b186d0afe0de855f06520cec0848221020e154c27484d7074a108c30c833110fa18e412e41c38402335a0dec4e9078a06f2084c42b001102ae0848d77185e00e40d08c6501ba02aa0d0c33b066205d40b880d9085a0972084ccfb185e00e40ba817100da169c08480dd18ca03641168ff68217011c809410999f600240ba817101560364116842b0b4e01b4617800900720cec0b9832902ea088400382011096213c0ec802b0ee201243b682bf1ab902ae67d8c2f001200e419d817306520cc40ba825b18ca08bc42988510056011c1108985000d027e1e287ba801300245f981a11aee02ac01c8fb509d2137c21784312256032c67d4009820e00e408481a1038613a419d81730652137c0ba80090802027c7da80ab085e10c488782212012032c085840d1ab209c68958cf2821730ac8958c18815705cc0ba8f7520123ef204fc009080200e408481a10386041c274833b02e60ca426f8175179e10345f590090442042a004c107007204240d081c309d205cc26b8175013e2f3c5f780eb04e22f74804842317d61eec88781fb0076110439c87cb00121ccc0554271813e068427484df085e0ca419d81b704422f3c01c8201020e04240d081c302e605d4323910f208e0e941de88df0055) (ReplayFast.packedGroup 6 0x95c06c480b82220702064c0c91a391fde200841f208634623f9c0a103f6087c3f48cd08e6f05d439b40c980c202840ba8737014205d406480b30162100420f81fb043e34648218cd10f72091612287e8819316640268cd10192013c68c8b110b323aaa064c0b703f603243f447b183f602e23c3d07f0ee3107c6ae457989d2137c26b84e502ea336c2bc8d588ecf05d46b5857919cd1d0e0ba8c5d0af2314239bc02d006a00cc68c8cd10af3107c10f80b8893300b483a44818b36017c3d841258012126403b800f090200bc60a8153024a308a240c03900120164240849900f21cdc2bc912b1a051cde6bf8c2b005e188e72f80888bb30ca426b859da05a137c19886ee8af3166401c90748933120478d408d9a06342c8b48cf2801b319465f8c2f19f60234017808f045e0032046c089011a0492240c3d50011105e3118cec85c7013417142dd86760cc420b8dd1042d069e19884df0bb23fe469887751966069c2d781b10afa0cdc2728d3905ba1afc2ce86f71a3a127c69a86670746120432d8579093117662d781b11b721b0c4684499903224dc2ec856685bb137c35f8d390eea32cc26b84e5074e020436181d50012349424c804f0096348416e847f0a6214d42388baa8e3f0144124470780aa09222d0c71f228d0b8e2c4821f03990b7664184571a310936326857d0c31080627484df001201bc1004249842a3d5211ac045022d00360068728814302846cd416b808204be79987b9048a411207fc33b065205d405980b7009a088a07ccf33080202da062c7f71e65028627484df01fe10c407c83df01f20e940508c3b009e04bc0ea8d0717fa03fc637805b01c603146728033179a05ac044823507ba36d20eac17302ea06c4040802a825f03fc78d40f989ae13a42108d6701fe31bc0628ce5014230ec07c907f03f6010c5fe80e300b6041e2bd80410ece411207fc0c519ca028461d84e909ae05d40b880ff1a5a03e40fd812f00f6041c06c8d67084208b41268247008215ec83f8dc31a0e010c2d08bfd00be3ecc822412f81fe34b409780791a0e360c07f8d2d025e01dc6628171226a42d46a7412f89d2137c0ba817101b209342174107814230ec02783a501fe34b407c817302ea05c403d80d9005609ec46240ff818a028461d833b0652099c11180f989d2135c0ba80b70162013c21040c5814230ec274817309ae05d402680f9014230ec0268175018a331409780fe818b041c27484df0862028461d804d02ea031407fcd2d042602c2062c06f17fa031407f8d07020e360c0768ee300b202240188155194243846d6412f820e360c07f8d0700ee415c63740c5814230ec02684d709d20312083c05901fe341c0508c3b009a13a426b817500ea01ec03f8bfd18de331407181071ace108401a80b9042634b41178443011236d439487f503b207542d282dd1b9a1ae46a7410780fe331403a8bfd07b605546d640ff89d2137c07f807905c503fe0508c3b02ea013426b84e902e603e680480c5884241fa050c09d018a31bc05081071a0d028607c824917fa03a40628c6f09d2135c04e842702e605d405090091016359a050c02f00be022439490490fea1cac0d484e909ae0274213817100f601dc6c18cc50746169c7ab83cf026204bc52a89eb01421c7207cc24917fa00bc07480c5179a05ac67287071b6a15c439b8d0700be3ba404480f901fd1cde0628c6f013a041e0ba817100f2041c12380d88e0f0314637809d0e0e341c39b807900111c1e67287071ace09245fe805f005e03a4044872920920f747738d828e0f09245fe802f01d203146378f791c9a34b43dc87370e62341c2a2c05f011109260628c6f09d2027426f806f0e0e041c12682471b86341c21783df1ace09241f28db48493168480f40c589d203145fe84df017a10c41ef8d67081a037c1f28ee11b69031605e84e9013a137c062824900120b8e04084308493031405e84e909be10d405e84e909be09242328430818b023483080df00b6341c0628cc509d2135c04e842706620cdc046872b0e523f8c8248ee71b060b8c3cd87430b4a36d401b86b905fa0f7455a840d1acd0b8e01784e909ae027421382dd05c6353c01b86b91b6a41bc6b385450ed233922a2c4d709ca01542c78f8507b604b678881cf058611d2062cd07005e016c046872b0e523f8c8248ee71b0604b43fa879b05b60312096c5370b3636d41ee90f31acd0316394904902e605c47738d8300fe0502006c1a921ee1fd40ec81d5018a1514096800c8ed3166c7b94765845e2662399c51903111c1e0ba817100de03622afc53112f9154e8508ac88a7f34846cf8ecb19f511960408ea4857f12f429a427584ea0afc06d80df17e50afe5e780e3185d09d65e98c0d01d231920dfc1bf0385080603a843083ff13a426f8434837f00e4004864702e22014297894500b2003c0b98975037e25c408a810d1906324c6258c9d04ea42a463f8081191d06fe194833102170c641cf40ab8012003c5f1810b17a601e40ff8329067602ac1138bfd179e081403d8bef17be01dc5ed8171149e398c5ee81bf0eca1fd40938f56815700245e78be3001e02ac0ff800902162f4c03b8bdb00f22f7c03d8bef17c600e402c84df09ca092c600864704022fdc24b847d13b9092e11884651d9508060ff800902162f4c03b8bdb00f2)) (q (ReplayFast.packedGroup 6 0x1774007800903820ca426b902c8457074c016800f024a08ac63082c118e508ae02f80e101121ca43fa90491d963b9c6c3412586760cc412e887c811b003c004805d024a0f8402f85ad009a012c027802d001e0284046822b18fa324c0768089020e1cac39481fb1fc61fd47998ecb0802443c652422b80be013401680a105ba1cac3948fe30fea3b2c11580ed0a723ad48258ce11b62100408381fb221d14e602680a10a6e15ec0ec8ce7045a072a115c0070456364a16ec08902b603b46c941cb802a005c2be832909ae177432386450b3a070630a80af0c2d0496092805d0b5a003c004804d0096013c00b80a109be0cc426b84e507c211cc0e580ed1aba324c6c981c108ae238416e8ff91b3e369437b8ae4839701741f0848b03951266088810f1291122e27284d7001e0024027804b08e625e4087894483970174007800900960f8426f84d71926326429a855e8383357464980071a8a39746c9412580ba003c004804b20090236645815b102a358202ec08d1a52017468181c11afe049424585a709310496046805d1a06017c0928d29014214e41718ce28383023402e8d0300be049469481cb1ac600d405081750382003c03d848b0a7231ac0448ce30e561ca410f8fe30fea02e487d8401225907061d3808d024a05cc0ba81c119c61d9e0d7804d00550706092805d011a340c694805f0396358c01a848b01121cac3b68fe30af614e484b81c10096044464e405d811a049469481710ece0e9c0ea804b193a122c0ac87691a9601747df4769811a049469481cb1ac61d9c1d381d5009a338c2bd804b193a020401a80890e563f8c3b68787212d1d9e0e58d63006a02840ba8d7f00c21d9c671821f009a02e424584010fd91d9e03081cb1ac614e40258c9d091615ec0308035011205643958d4b1fc608dc3b78dbd0d8236a229cc1cb1ac615ec01a817509160224083872b03f63f8c29c80b8891703b46cb41cb814203260278095883e41fa046c125010602840ba8095011a00b401a80330ee202e410f8086811b02540648125039602343dc83a703aa013c6ae408d824a03240e583a7011a0754027804b009a1da2046c125019202540e5848b02e605d40469009000e367c6908cfb0ae20912046ccf30342017c68c8c5d01c2022468c88d90119122e0508771001e41fa0e5c0950192072c245805900f634843b38cfa8917072c04a80c909161ee667d805f1a4210b43b3cc6501c2405440d448b839615bc1d68095019234840d088d90916016c046857981c20222046c729060a1fd440090ad0119122e62a8d9f048b017c38d41cb812a03241d3812503aa012c0e58c9309160e9c0ea804d010215bc6cf82450b2a1fec859876d0f0d122e2168d21040f038463241cb824a03241d381d50096025464980c9024a15bc04a81cb0e563f8c3b6909701020e9c0ea804d0ade1e1a0e5c3a703aa012c026856f03960224103842d048b45a46cf420780b6319204ac0c9024a091404a804f009601342bc8767091610b43b4856f0b96072e00781710ff620047f1876d060a425c044805d0f0e31e47e3820703951e1e405880e8ed305c466b8c8b0ae235ac2ca85c50ff61db4820814d1f9d122e0278767009a012c1d380a10916335c6458c5d0ae2016c044872b060a1db440081c10b8a0aac2cb85951ade35cc3b48d6a8917013c3b3804d0096122c0b887b91fc61cc43fd8089207e016c02e8597189a31dc17d90a68917122c2b790970eda172c40083050112016c628880b18951da62ee865d0b0a418a3b3c0a101da038c68c8c57085a34c42ca903f0ff63f8c3b687f70fe602da2bcc095001e03242bc80ed01c61d0e0d08c568af3049404a804b001e091406485790112017c02e8c7f195e081c67f4579824a0254026804b009e005412280c9060a20042bc874300be1da23a1c30510021cac7f183a7014233cc0468c7f0bba16cc11b903f1a1e165c2c28d130cba159a2bcccd7093a333a04ac24501920e9c09280a102e605d40ea85790802107c3c380950ece022439587291fc61fd43fb904319ae33cc0d7881b005601ec3a1476782e605d402c805f005606bc6674095824a09142bc878701920e9c0ea80950ecd1e1e050817501da02c43f98fdb0fed1d9e3b38088812b028420f84010e560c147f1880120860254679476782e605d402c8847005515e683f8124848b03241d38125014205d4000802d006a00cc39b81d501da091420f80b903f6087c667824b0ece45c42168742848b0b8c66b40c9824a020c05087bb01920914000802d006a00cc01885790b321e1c07687e9083e3ab4645821f1f1a35bc855917c8fd305d405c821f19ae31f42c383c308d60fd23c3c7870141091604180a102ea212c3f480b3016221340fd821f0f720914043484d8802410c3b847e9909603b43f4872b0112206602c88188fd303b405084e909be135c27281751fc61db44268ccb2086100405c81fb043e1fa48088cda909b03b404180a109d2137c26b84e502ea161c20f83c301720fd423481fb043e1fa466d8ce900c21664390c56d0e41212e050800f009e013442680b70802212c7f190431ab21dc466b80ed12592136026800f010613a426f84d709ca07ec425876d0fd2336c80880ed010d212e40c872b0f7a022407690f11aed20660ba817100c2017c02d8cf718c2) (q (ReplayFast.packedGroup 6 0xf445ed82db0295023604684e909be023c06483e9024a027c6948d7f033e340c21881a789d2137c10b842e833f067c0ba817100da415c63581a701b1067e039806f1a06415c6354125801e010c004409f824a02840ba809f0401049610084e909be0354092813380de10c2097cd5919e6415c62e412582ea02cc20080b103f613a40b984df09ae13940b88125005604bc2b7816b19b616642e287f910ca0214842918b1e7210ba097c4e909be05c46ac8cd70b3215c42e288650ff2021c8c5908519e6095c217412582e206c478d9085045a03e42b8816b020f356407a8cf281f313a426f84d709ca336c66780f580da0b7206accd11a32010409740c9811a003405080ab01920fca04ac2370556396a047c00d011e023405580a107e6013c02c408f811e0284004806f037e07fa047c0a100860162046c6c3014200341f683e717d602ac0ba86bd011a087c02680b0811b2f9c5ee80410af605cc194833705a2301478e876b200e425c11b845104b22f5a043cd5d01ca3172042c00701ca314202ec17302ea22ac456802a80b305d405880338c1602ca006c4e909be01642178059010e028402e800d011e0b8c66c85af036203e4046857d0bba191c0198d59074a107c2b380850c2900ce6bb80ed103200ca047c00d01420b8c02c808719ee017c07c8d7701da003404680a119b200cc04a8d58806700cc044872b1fc605d408381251e65016604683a703aa01640d083a7011a0754047805f00b63152047c331074e02340ea833b04b603e4103817502e6016401581af001a017405083dd011e191c06a8c5d19e608bc47a40d5835e01741ee83a7011a075407c803501121cac3948fe30fea035407a84011e66412c427813281eb02341d381d5035e0cc419d825b01f205d405c81fb020e213c45540d582ea333c06a8125020d0166006805d01420f741d3808d03aa03e419d833100b201ec12d80f505c6023a07ac01d0b5a0e9c2be819e811f081c07a808f1aba14fc01a901481eb05d46738d6b0066041c04481fb0e5602e47f18f34811f05d404781fb0172100406a8ecb03d61dca06acccf19e600cc46b8f32811f092c667810719e50036047808d01f2021c0048039001a03d402c801d003e028402e857d185600bc04487290fea3c6c03c8cf71d96361c2ee86470b52035430a408f811a03e404380090072003407a8059003e017419d83310b5a075403f807b07ba096c7de80890e5608ac15b833706620bf40b881cb19e632bc62a83a1081a023c42d896308da26ba0e5c21d02a632dc0e58c4c8457002400e801f014236e40ff421d9a7a316c0e5c40d0ec9003602c801f1aee075403f807b197e00340a98d44833f17743238645033e159a07ad0470802002402c8039010e01741ee83e7185635ec01780891cd21cb2043c05d010e00bc01880f51f7a3dd460783e71d6e204207ac0a1011a021c019803501ea025466b40f581420234062c175013f087c0584087813e03d41e280f9014201742be84df0bba191c0e586150c2e100420f81fb043e021c84d8217043a03b467d80c50ee10876030810704e1085e0ba817104ae01e406c420781da081a043c0610106021c66b80ed0fd9072e04680f5014205d405986130161064e00f9070810b16a432385dd0ac6159404280d581aa17742ec40f58142017404683c501ea002400e857d0b52007c2ee85670c8e0cdc27281930cce19ec33b81cf20ce185a0c9c01d0afa16a400f85dd0ace191c34e80d481eb018401c80890e521fd43958009074603e402e84e909be135c27281cb042e01f483a85370a8e167c61f8c751992064c047871d01ea054c1194217878a105c46c821c839700e40048079225641d42cf8d0a833f137c198903481ab13a426f80d50c8904be0508175016602c420081fb043e33442bd812e81f301740e586b701f213a426f842f01f2347403081cb1a4201741f38d19006a08ac0cf8d390b46085c83a817101c6315c12b9084833f34e42d1817302e233b420e8cb3033e11e41e781410f8a0b6c3bb8f56845734e411580e318ae01e403b8ced083a32ca115d1111a71085e02e81cb07ce346469080f91a3a018401c8739183d072e69080a101f23474030805d0afa020c19484d71a4a0fc41d281cb001200e460f801d005e3c6404488e91a621cb469c85dd0c8e16a43e6902d0a621854200843e81ab035421841cb8142023404a40f980ba03e41f08d2481f303e403f81ca81f30e9c046805d014205cc0ba800900561cdc1ee83e11a4a03e40e5c1551965049620087b081f3349468c81af19a215ec00480f91a2a39747ae8c8281f334945e482a8811b003c004804b011a320c0268cd100ba028409280f91319049604681251a3a003c016805d014233b469081c11a623c343a141c18b5a003c004833b0662072c216825a824b003c004804b011a320c0268cd10142017403081591a2a03e467681250b52072c0d3c22d05b904966768d31024a119c62b40f9842e069a046c08d0f76017407c85af011a003c00480a109d2137c0e58257086103e60e0808d001e0024026804f005a33cc6678cf700c233ec0768089020e1cac0fd8fe301f1070602f808d001e002401680a100ba08ac2d481cb045a070416e8d8f1aee16940768ef085bb169c7fb41c18142023402e822b0c8e16a400a857d002e) (ReplayFast.packedGroup 6 0x3a46f949c78e9e0dd43ad8182901b20340d2498589f626124ccd085001e42023fbc78500861fda21cc7df0871263627d8347130b043c0bd42bd866a0af411145398a722b2249bc37b073d172627d81690b9205e2406c319101924b60878f9091c30dec13c839e8053005c0148116901b20341ae88df873e0df40ce48d9a2a2011400d811691a3182432848ad814a05e2455c35501a922a61aa8fc0911f175c367462b88961a7c33d862a87ff3b241ff856690fb035c1324873851e0bf2437c75b0f0d219641a86e6806700cc11048639be238a40748ebe90bb133c42dc4d30871214e6f88de101be383a428c3d1109f148c217484d8ea204ba3a5c7410e95212e1678689022d206e5dc8a47175e204628081eb021e204240cc5b900f2079a40ac06f0116004406c40f58a52049407a8ff89023373c7c845e386aa178c7e042bb85760d02407c7930e9d203613f8aee901701c403781968fef006405947f38d4e05d23f6c81d032d1fa68538e0c8f7709ec0f88773870e1dca3dcc4a51f891ec6356813f06011e1e28c903881a7149c2eb84b507a20fd41f78049011601c40698777a04a125a3b9c6391fd91dc6304816a8edf121c0bb476d8b621aba3b5c5d707e908963058224815702ec31480aa8ed30f441f843a9875240b23b3c6071d5d1d961a380d48e870f4421947398a5618e406b8fee8e6f104c7cd472f865a0b3a396c6dd03ea0d02394c35d038a1a1c16841838a32060a12ac6a704a906261b9818889d303041b984e88e3b1dec3aa46a38c16193a335c5290c6a3fe231bc07d03cd168e0f785a3098114de28485368c67116c8594337896a0cda2c8c335064e0cec2c8462b8526199a2d0c5a10439184e16882d300a207321ffc3ff0bc9176634386c68b473c7c3a7459d84de2a322b8c4e1085d0fee12e857104c107e61fd83fd03f116467e58e57068115ee09584848ae301e488445638bae195a2afc2930681060e0608188826304c40c1454f946e03545cd454786823f2c0fa85668a7f013c1e1453d8042051a29cc26d153d01ce03981e28a6f0ee42104531812e07e220ec5ed083913a628b818889cb1d4406a41078182041a01ec04d007913260988517030d13062808f9889170eec2c8446d8cd6152a233c6a10d56159a20ec0a70419105e31586310acd030e14780c287c3148c21a433787a2126a198c62d0c66159a0d3c51d034d0b7607290a8856f166c86742af89821322155c34b055d067e287819e8553165486742718ada14ea084c34f0211061628b818484b30d34406425780ee3dea11bc05f1ebd08ce1a881fe845714742fa416b86be05aa097c355025d04962948124843f1414397404180823cca10ec03f046d085e1a98f16839714ac0e540958b120252046c58b0119081e02a853c84030d6c7b741ff89fe3ec20f5c4f9021e0d540bd41d98d421aac7d741d58a3e3d920e8c4fb1f31035627f80d483970e1c06b8196838318dc05d41bf986a30cc27541bd827e45aa0d3c43509a614d20d0c5170252061a0cfc4a31f8905d6296838b0ddd05ae34186ea829718d405d412f8a0205f2092c63f0d461bfa083c12703050326064843481f3184c75740f58c76159a06ac0a502f90326842807b085d0316351913e81570e2c29680bb0dde18bc89f409f871643fa04ac04d043e0742047c05f215902360298ee480d301c4806405d82e605d43b3405980da153a016d0e303b100360068059011e2fbc04680a1005a01a45f18bd317be08bc04a83d506620cec12d805c812b13a426f81c1086901a6034800d00b22fcc055808f17de0e9c5f1802d17a603940ea804b09162f5a047c02d0379023602c806907ea01a4006805917e62fe45f1802d17a6039405580a102ea0e9c04681d517be08bc22190b117d61dcc20f8789017207ec139408d8156021e02783f6810b15bc38d402d801a0164016807b17de01a45fb807717b611f426f84e5092e135c5f985350a622b9a016c00d00b202ac0b89085045a00b45ef81a101ea2fba016c21700b200340348bf7015613a426f8bf3085e0e9c0ea802d009e012c0268beb17ae2f7422b857b18a6425c0fd87b3016e1f3420085310879016609280a102e605d404a800920fe02c40628401083e07ec06a8059036200ac1d381a7010a212202cc12502ea025400480b103f6028483f841f080203140b88059210a068411680f9011a041a02cc0950012049405080c520fe107c06a8175016207ec200833b02e60cc412d808500b2213c4288853005501660508125012a0024062907f0802107c0ba80b103f60354042805902e6023c1d3886300550216043808d0109025609280690142137c272807500e601bc0388497012a00e483f80c5083e023c05a409586620cec12d817112de256c4bd8129196632bc1178c4c811f05d405881fb20fe100405080c501aa04bc046c57b02d501a603483e3011901a6006808d07b62fac1f08bf90ade0e9c03481d5005a02ac0258bd7009a2f7404a8c05011e30048b487fb0eda41043608be6811f0034055808d074e01a40ea80a107b62fac1f08bf90ade00b40258bd7009a2f7404a8c050b0a1774831865d1812165c81f90b30ff61db4405406987b62fac1f08bf90ade2f8c5ef859b088640fc5e987f90fea10b403d8bdf0b362f8c0b9817118021c6c118806903ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c4f741238db20a3c0914679814a282a134c269152e315454342698cf209a262bc4d3085d3156135897498a70c3c4b94c4d9e4a38440a68ef684d309a44b7467984de09b4541453d803214f2134c26912d9090e33c8242854b142c1524a7f86d60da453f4c4b86e60682607c5851f1e1852012cc0f004a159a623c47d1d790bde1c587f304c6051a14fc2f7053d064e33781131c010086010801b01b100960c9802501b1310e21683ee987f183c33f86ea853f03f43318298853b05b414e829f02fd30ee7068f0e97c70dc45f1418386ea060a21cc28b0cd210e251bc10d146d30de8a880450036046a0b0c3710a32049c0b08186986b0d6c5efc37917bd30ce14684388e6b0d6c39a4c2f868a0ac23f5c7eb0f0130ae34f844b092919862db8660984f04447c84c2383de0d2c38b4781869e1b9a11dc30d0561074e3ae87610e2e1e0414581d30475307e1b08dd298330d841a042218442177460bc5890c2910e61a6843910b5305688e84e8981f008c00e80d885cb0c34172477986da1de2604cfd704b1301612c836d051a1d5a439c04b022919961a6885b1fae21ca226c665089a0a62600c4cf1fc11e5e1b88be30d2a04ac3cb4bfda0661b325fcc021002602ca5fbc02101652fce18682ac97c714545f14beb87a20fd251bc111146d03e61b080f885670acc0db822297cf19b42a54bdf862e0e7a39ac50b0e6910e6089843897b7010c0594b2386ca0dac5bd47e39fae05da306c35b0dd917f633f844e819f143475786ed0bfa183406745ad8b5a159a152c681089d0a7e152829f0fc6082a14ec34b053907fe146875703fd1e7e3c6879e8f1f1d5c0bb4255870a0952129cb230ea5025e1298096863f07f434b429d8e9e1d5434b877b063e0a74105474d8e9a1e3a3b9c1ed0ee52f4e33486c692cf0c9c3b94937844601342c181ce90e7044c7b648658a02096242dc34d09f6044c0bd410182020a62406c045022913261b784c88d0b0e1c5ed414980aa052233ec27d126d18661468501021a096421ccfd705610eae009801b0115090e3428566848314041aa8865025d08fe1138223009a3a320c7c787223a08ca06dce7b1c26036c7614029834a0c640148fe9031d07de0078116831f10e40fb880d0052259c1bd81c306be1b5c147834117be3f2c0ce8beb047e090c12087ad10e60bfc5e9818f026a2f9c33e85590a9a16dc1d5885b0dae3dac27583f90c312fbe7638e8501b6386a5f3c70517cd2fae1af89368cfb0d7c00b867d0bb30b4c02882d08873259c014837b03ee0d7c4068bef066a0a4c5f586ed0dd6133c269850d033a035c21c85dd221e19042ec861897df07dc1af880d17d6153c3754beb8d0607da5e6c51906ee061a346c35f0d1a142c379473386ee1cca5c9d10f0d9d259e014837b03ee0d7c13e810a8fbb035c31c8bee8eef1d643ee46518d12259a21cc43904c9154e60386e117fd0a2629680d71fe907de0148651034620340fb82890382154a328c02903ee09f4577425f87a2148c3bb41f780523fa45e68beb034620340148b930e721dcc06b81cb0c7207dc12f8775100619442a6861c97df3d8c12f4beb86322f325d5c3b91fd517662ec8bab0d9d2f9e167888503992f365e681a497c71a5437e4bdf8dba446a31ec63d0c82159a5eec13b026a00aa5edc0d703962d1c03e825a979b00a41ab89368abf1b6c2af4b4784c2096c2da910890c70d7c7854097812e3dc2429c85310c6036c0718e70805300a418c81a496471d240b247b187061ec2521c3851e592216167858d05a5220e03f81469063060c309c7630641153e16885890c2505863af874902c108f60f7823c805306942a78a43106200a41af86eb0c0220342a786ed110a220c59186490c9a184c149868b0d8e134c26785b7085d2c8e418835f11bd153e4068bcd168e20c41af80290f5a1bac37685e70a1a153c5914b47968e2f36418835f00521eb437587670bce2a7c5e6854f86a2028c13581ef0a9e1c7638e820c83a7074c17f48319062280a5d7c30f072120c60d28baf033a0df441844af895e3ee25d7ca9f06ae00a40ce837d073e099c5ed828f05a20b4c0db8105179a0d4405181ef175e05da5edc357153e06741be839f04ce00a4578816d0da60d545e680a303de13043a787550ef6082c0db82d105161a5c3358bc897af013c8484bab8d5e12342938196805300a40d24939a10a003c84840298d0600a2460c7530e92058a014c19d005223040b8835706fa1b647e580bb02ea24e42d8865d0c761a1c2b348c1833a0df43358029833a0df40148831901a0d5c3bfc283073d00a60148a02847b0d4c10b8831083900a654f819d179a00a457880a306a207bc135837d09821d3c3aa877f0ef6107410685e71182062c5d58bc9047a18845e7c5d70c9d230629586870cf62b5446088bf179d00a6344802890371194219402995e22a7c05e819d0cd200a41ba8bc9037a206a014c19d153e2f341a880a304d607bc26087550ef6082c0db841d0e9e1b4c0b6837d06ae1a5c14582cf0d0e19ec0144bd38a4e04fc0cb4029817a00a429587e50e0a005420b8fef15a92f3e20b8fee979b20345464bc986da0dd45bd454f86a207442a74baf8e3a082a432c75910c92eae147887310320c025cdc37f0cd515fe2c2857f0c9d2c460b68756948f138c26a847293bb) (ReplayFast.packedGroup 6 0x30f4609804d1195329e36e86db0dae06bc17185891872159c2e7861499371034568810f13f931160e7842117b203cc6578cb511ad2f6619583330dae1b642c686c10d7a31140798bd9187a00f46404bd98dba0cac19986d70db22f62622c6dd06560ccc36b86d91b6e2f6630e8215190108be8318c68839f073c08f84e309aa08bc25d847091af37241718c449197160c5ec82e3007a2ffc6978061006a44cc07688d690931b5c209838f8dc22b62117c1cf08420f141c7822f119630c41f980510dba1b6c0d785831d6e21246ce8413190921261248848990b22dc67148cb823e368c36e833d0db60ccc36b81af05c636746428d231936160c37088cb0ace16bc2d48cfd04ba36841188aa299370f141f94c85878a00f42c183f2845f0e3c0e78421023e368c1e2822f1b2a11541f785d715c108be642811f00a208bc1f68d98845f36746d185770b3208bc3fd8fe3191230c404580192125322601d8cc4990b01442c4824919ce2122640c39f117b12f467648498656137419984d50dae1b641cf82bf19d90e3e0e7811f08420f1436e86d7071e102c20688bd0b06212460986150c8e31a2609c5830dba1b6c0d78dc9187a00f46978c130ace16bc2d48d0918f70b046e24c1391760fb422a8dae909301442c186dd0db606bc5ec82e3007a2ffc697803501da3eec6e285a91092159a5ecc5830dba1b5c5e88c3d006a092430a8c210c8e03b47dd8c40917b01441e283f30756045a442c78518790e3e1c784210db22b6c36b8ad9097a1c2456a4819878a31a21c7c421116e0f1436e86db035e0fbc2c18ce2839f10841e28c9510320e3c0e78ad1110a326c1f88455205632a2442c6d715b21b643608ca90cde2aa425e831919d90e3e64a84d509c6114423b8a470d7a0e3c64f48198816103424ecca305c6304a1c7c599071e407c609438f8ade0b8c651840b22da433a0e7c421192a206424e8c9b19120cac19981cf0d7a327c0798c1305c600f4642839f0cb20e3c56541cf992a0f1436e86db06560ce40d782d3039e005c023804d0ace2f641f98c131e3216a465348198656135436b833909c616242c68885194632a423b840b15a22b643378aa8893b0f140d784a1093a160c1f7449d89420f1436e86db09ba138c24e8495195611ec45e87c39032159a24ec49d08fa33dc63d85a708c6320224ec4a1148e0f1436e86db09ba138c67d849708c6320467f8c9d193e1f0c400849c99ff1b7436d85ab0ace22ec3588455195133ee45e85670b560fba67bc6db0db211e423e8c7b08c63204036906d20f21f0c16d88010d5e12742d58c9e99e70b14523868e99db42845678ceb95921c245664ce99a0a1a4419983391a9a0bfc16f8abc99cf014479d4ce5a0561b32671c5d10acd108627384d508460b8c21041c9867a0cac0e481cf0b12089a670c2311541335e2d681af0b1e20946828cd7040d336e27384d50e0e32842134cc798062f8419e833304ba331c5f245ad835e160c2d64cc784622a52244c6db0db216dc2444cb59fa20872658c5c50ff63f8c62c8c8d029a32e2639cd4d1a7e355c3198c8898b300d475c48258dba1b6c1d38c728bdf354401b8dc90b961fec7f1911902a636bc2378cc685f734fc6b28d5b0b2e35d40a98cb909260bea236c43708da17ba237c48d05f71b6c36c85b905f61aba166c2cd07b63402166c05502aa056c6588f5b190108de7e88eec811f023c68f91631a6e163c36d86d7058a1a3c2378469190a056c693408f9976017c3fc9049011e34cc2d990f11a3d023e11b8c590ff241242c783a50b36017c3cd82db011e08b436e84e7067e137426a81af104a32d485d812b1a760b343308d1e99b31714844854499af07ec65d805f1a5616cc6dd8d9901da092a2d6c6dd0db60e9c2d64cd5809a084c8414ccf874e1982666c02f0062304a665cd0918de00da664d0e3226d3316209904a9987054c663448989121aba65fccfd00da35e265dc6dd0db606bc1d2858f0acd32de1d386dd0db606bc65b85670b2616cc81f90271ad932de2c4858d045e166c8268d10845f433c8be8dc880cb15bc2b68d70805b0194117802c99670c6433e4caf8ade4262016c59b005932b60878253130932961af85071e1532861098206993b169c83547a782561e9a270c4e109a611c264cc4d90a6907de00d81f6992705e47ee85328af7111429987ef0faa15ea647c35b0dd5061e454911d030d322e12c911d03411d9e1ad8766903317441f7407980f240820f2c81903c9234613f88d0915b13fc45642dd80ce0b7261fc361187d04c61b7813086770d347d34329867600342f38329044d1e961b887a4990f0d440be4c838b160f0a63fc07d21190626060818898fb214c07080dd01ca379a21ac4dd09ce10d263cc523092d31de07680eb1bb131d600c800f016131ce2dd85668a7f107c29f43ff8ace07d41ff41e588c645ac0f241e79c3e079c1c1813b0fc931be02f883898cb06bc6324c6b89760fd2634c4dd09ce10ba632c1b3044528ae2c4861c8ae315c424f44ef89ea13c42778a2a857b0d7415e4c619bce38742098e1698af133c62b4c5d8aa2371a4f6c0a513d90a1e2c4828689e713cc27a84f114650046008800f01b1151e1ae85468e6f1cdc7cf4c5b8ea208ca29fc5870a7d3156196832305ad2a5e14882d69417011416b49ef814e)) (q (ReplayFast.packedGroup 6 0x8145e88237219e1fec3fc87fd1fc641ec3e68eb9075e0014236854904922f841278be50426427414d85a10ce5093e221842d17a909260408fc301962f945ea80e5088108de5fd859b17c202047e1865915ad0816205856b20de1ecc7f188070ff617042a0859b0be62f8410280811f862f920ebc063043a2fec5f68595046e2f941248bd103ae41ba124c6210842335421a423780c608745f6840b0c42179c21082670ca62b5a10ec0471785075e7f187fb219d06a62c985a90b5616bc6c48d9119f2176c32d81a90e310726571870915c9071e1618418835b08b4118846517c106ae82e8544832b039c02f8ef080c700fc36e833d09ce1b6c19f84dd0666135436b86d9035e10846bc8d5f074e16b46cc81c900c636742c4861500b23b2441286611a46164c2d98cfd04ba369c6d0823122d22a943fc83d70fea2a7434a81d680c707240fd8d5f007e35e42d68d990ade0e841d386dd09ce0cfc26e84d5035e179c2298da300c636842ed859505521fec3fc84371fc617c46448c310426194c46187190cb619b46d38aaf038a1982031c1c9035e1b6c36e803f1af20e9c2d98567038e07142d68d9900c6351c2298da31abe15bc2e587fb0ff23f8c644821d1862325410981950b36165c67e8da70102118c660815322a22fd20cacda31abe3f8c10e8c951b3215bc1d084d50dae138c0ca82491b2a11c48638455000a0ebc5718aab0bd22f9a0cacd471b32368c6af856f07421b5c6d3865b032a1f7c67e81a9049e0b7c38c8fd50bd22afa0cac3330672187c1804063807e35e42d68d9908a6368c0e481fb1abe15bc5e586d1046e33f43ef808122de0b6c1788cc11b4e196c2cb81951b423f0c0658d2318ce018c2e087f91002205c182869b08fe36541f18bf5006a15e20cac5970cb615bc1d085db05521a643fd87f90df61be421b8fe30a96205c8ac85f1035600140d6869b080e10443728195212d08de01f8d7908a6368c0e48d5f084208dc2d68d990ade3bb43fd8fe3191230c41098d23005a42f463342378b5a36642b78c95046e0872229c03f1af216b46cc83a71abe1b7427386db067e137426a86d7035e163408f88250cc2159c64a859308a61b0467944539b4e33f42b78d471992123c5fa83e31b2907266af803f1af216b46cc856f084206bc0e48c31039a36746448fe30ff6114c6d1858d104a0adc67e44539092357a0e6c6dd0dae28aa0e4c03f1af216b46cc8d5f009a42740e6829b0b1a368c22982c303923252229c03f1af201340e6858d1b460b8c6ce8d5f1796108436886d70db2351c2a184a10dc22be456c83e3097a12ec2038411096a2fd45788ae315d614440a984530fb2120a2d0c5a1151222942f487188b4317ac2f688b50e31150e6d18d5f09aa1b5c2718d9508e211541c7cad1151617b4571424986561b5c36c848917be22f20e4c56f043a16847f1854322bd019636e86d7182d016636e86d70b12085430e403f884200fc02c8c8d023e11dc6b2859900ca072461485c50ff2412412490bd18bd092603390f0839300fc02c8c8d023e35c40288d5f08421b5c0e48d1b049235a4207838e8393027423b803f00b2323408f80511abe099c07581c9058618cc0fd82051eaa35a2319cd3f1ae235942cc917d07472bf43fe4059807e357c21086dd0dae01646b482e30b12187430a8c2903f6085468d85d71aca03ac36b863307462602319c0eb0db2260a1d1c70b1cd609da02cc03f08ee35942b585990b8a1fe43fa83c50db61b641f783f300b215342c683a31aea18cc67a8f57096a4072319c1050f9e11bc639814f19710e8e01f84771aca15ac2cc85c50ff210841e284e709ba1b5c36c83a3103233d4065843080b311dc1e283f3007e35942b585990b8a1fe42f384210dba1b6c36b86d900b235d440c83a319ea449c8318659118d0e8e82487f5074606a47ab8c9d0d261a5438c8af90bd22b6a02cc03f08ee35942b586dd0db606bc31985670b7216c467a80591ad918ce23b803f1abe179c21088b7118e103c6098c288aef16a463444778b061b7436d81af039f175c4638ce2807f108436e86db035e15dc01f8583039e102c64241cf807e160c0e781af08ee1af435f8d9502ba351a23bc1050dba1b6c26a84e308ee368c22d88bb0ace173c570403f8aee073c01f81050842135427187c30b1a11dc4658599188a18cc6d14c45988a3ae2465cd991b7e102c22d8ad08f8715dc21088cb0f8632046cc47c3919615dc21087c31903102c56b47c38aee15cc3e1803d18623224622cfe30ff632ba3e1c599039e0f1419583330dae1b6485983ef08b61f0a5ecc39f19d9232e2bb85e7039e00fc5ec88cb182700f432c4bd98aee15cc0e7803f08420f1436d81af1b32102c45b904b07e61ecc0238807039a07ec8ac84171b75232e2b985990b8a1fec7f18eb9191230c22bbc1cf08421b7419583330dae1b642bb8d9d0b12187430a82150bae36642cc90b308ae116c6ca87c39b461b046404577839e041421083c50dba1b6c0d78577148e232c2c68bd91826115c45d87c298271b7436b8daf1b56175c30a4bd989ce137426a84e30b32123c07981bf9b5e0b8c0df48cb8aee0f1446585bf07dd232e0e781050aee291c21083c51936235c22d88bb07e20fbc6538c128aef073c21084bb17b2311464d88d70aee116c45d8ca71b6e) (ReplayFast.packedGroup 6 0xbc6668ce700c900b60008cbb0b6205245f08c0b00da20e45f482c5180e46341384005800232ec2c9858f09ce13740d785e7005a015423b800517f615ac02c8bf1085e16d40818be080b32f9419e8333104a16cc5f08653180609746704005843a001202ac0011976020402a80010292328466d8f85005a016401f86890d9d01662f386d707d211a45e8840f0aa62e9a02ac00119b63e14103827f00aa12dc0d240558002016402a83f5104200042f38cbb00c616c432740638002016465d858f074a1b6c0d784170b7901660008cdb1f0a05242c783a50dba139c19f84dd09aa06bc33083db007e4062016c0011976020c01680630b9e0162032cc39183631246378c2480c700b404180011976018c0328cd70aee0fd2042c47b15d10196016800119b63e1401f80631976163c1d281af00ca02062d6857680cb020c36e84e7067e137426a83f5104a19846748dc080c700b40418001197616fc02cc3d307e900fe000858f00aa1354271812c807b339c23a402d810600041f383db005a336c6358f84805b000465d803d0b6a0f6c2c9802d0ad617143fc9049007e03b468f8ee719dd00fe01f897e805b000401f8cbb007a16c42da83db07ce00b436c8d811a0a370457b8ae90d2a41e201fc0010bce12ec7c28cdb206d00f600083db18d100b60008207005a139c26a85e7084e02b465d8055074a137427181af07b600f463485b1093e04f403b864101b100f6000802d09620f6c1f3820709ce13542f38427015a336c65d8055074a137427181af007a00fc2d8849f027a067201fc4dd066616f42468197033900f60008cbb0b1e0e9436e833d0db6137419984e320c616e4130849f00fa402409c81e2805b12b47c24001826600b42328081042606bc099802d104a15a402c85ad0002018c01e8d651a5600d4205904b01da124201ec0590002018c0328063035e04cc01688250ad2119411685ad000200fc68d80ed007a34fc17d85c50c4e1ff201ec0630002346c0768059035e04cc01688250ad2119411687df22de0bc46ba85971cda32c40fd81c6805b016409985ad0002018c01e80850ad606a468d8cf5005a017c62f871b085a35b20d4c06300b2000409985ad007a021462c8fe30ff632da042cd651a56341401a8573081603b40d5904a807b016409985ad0002018c01e8d65006a15cc205904b0f661f3422081330b5a0004031842101c603a46368cd5187100f602c800100c6108436b808519ea166c02f82b70ff21fd43cd81a9081e30a401e8cd50b1a317c6b880e30dc226020d4c2db026616b4000808308421b6456d83f7091235d434a84b515a50216000805900c601961658c5880b304cc2d683a70002018c21086dd0db606bc0d480591ad236dc01a840d0ade30f40328dc50b66159c2c68dc9010a34242cd805f039a34bc66a8c7101c61c820e6c59b01da3362042c059035e1b6c36e8133074e01946e285b30ace16346e480011ad200d42d68db700c602047e180cb1a5e31c4076805b01121cac1828fe3100244641388daf006e1aec2f7406580b204cc2d6800100c618840328f671a5d019602c813300ca342423286210409019602c8063035235a42068c3d026616b46db856f000200d4210805f1e1a1c6c6388cd51a5d01660d481330b5a0e9c000806308421b6c0d782e30b12016403281cd1d9220942d98085081a30e46208c21183615bc1224085835e04cc2c48825084201642d680011aca021468d848119e906a60998421067a0ccc0d781a91ad202142c480590c42209468d825d046e33d20d4c1330b5a0e9c00084210db606bc01a81a91b6e162402c8065039a3b2465388251a56164c2d98d051b7606fe11881948353000401a8083026616b41fb856f20863f8c3fd81a922ca06fa0d4c56f03523bb468441a9826600040d788250b1a372413880370d7611bc6618d508267000404183f3000200fc6ad803500c610840d78583026636142b9840b20961ecc40381a903f645640eb8d88835300fc6ad8063026636142058001006a15cc82587af0fea160c1d086dd0db606bc1e68e63002e159c2d585af0352364467c8d8d226e0b146a1400180c6108401f81af0002160c2d68d5b026636142058c6903af1b7436d85a90ace175c49441338842175c0324001807e00045f88005808e022c27384dd026500060318005049200045ff8bed05c606fc5e88595203d000603a8001010a06fc4428001010a0f8c0df8daf035e1b6c36e83a71b8a16cc2b3858d1b921154127856f00c61084206906f1fc61fec2e0859b03ae34220dfc3a700c61b7436d81af05c616242b385930b66407c6204085874e1b7436d81af1ad235b42c485b30acd00060318421035e00046b482e30b1201640e68c29104a346c0fd8cf501d608c473640018b2a018c2b783e30b821fec7f1906f010a106c00088d7023e1272042c4e709ba135427181be80031654031856f0b821fec7f1906f00ea10840d790c700022214171858900b2209461080851835093e26a84e3148e047c2384249800a0e9c03184210dba0cf436d8333035e36dc6b282e30b12016461c88250ace34ac2068d050b6636ec12e823784622a62002c21d0009084e7e18205848e10d20ebc4650c722e72002c1d70bce0e9c03184210dba1b6c0d78bfb18062fb42b585b30742102c2b3858d180e))) (q (q (ReplayFast.packedGroup 6 0x5920c4c75b031106b6397839e83570d8430486ea83530d84409419590b6373c22f41498f3e0ab209ece3d1c7638e415382030dcd04e61bf826282670cb434482d2825b1434431411f851e0c4c1bc82fc8207043c64940fb8a0e452a047c50721f9021e13c8fd8810b1a3c36740818a36125a036c1a500d30d5c65940658ea61f4422e40438086021a031c56f006a412c82e803680b70ba41734059822204344ff403d9556043c4fb403780b6038c04440058a0e1832000c4e309ba1b6c36e8001074a081c2c78cbb000a00f46ca80371a8e01642288f8519b6348c23b8d9900c616ec83185b91af207a46d384950109018e03183df02be2fd2031ccfd1af232fc07d88271b4e16c46d04059800a00dc6a3803d1b2a000465d84dd06660ce427180591b3216b42d585af092a0bfc0ab815d1982057c64a806917e9016600280371a8e00f46ca8059023e057464a4059800a000465d85931b4645f400280011976052414d803d1b2a368c2b6832b006e0ce416985bf1a8e1fec3fc907b209219d432d8da70b6e16e46bc8cfd197e055c8018c9d19820b6c23c806907e900de01e80051b2a00040a4829b1976163c10384d509c60b146738da308ea32547c2845919b611dc6cc856d006e07a436b86d9063201565d98bb10e162e1a01bc5b30b6a16c46bc8cbf006e369a01fc6a9092900f601f8005007a366201fc3e7000100f6002803d1b4615b401f403d807a000419583330dae1b642348f85097a336c5ec403f800a000465d859307b635e41f48bf500c2432a01ec005000205241628da3007a32ec01f85b91b4e15b432d86dd074a1b6c2c790631b4216bc2c9829b040e1b6437b85c10ff641ec33a84511f0a1a8c57b403d800232ec01f85af007900fe002803f0d86366201fc005000205241628da319fa15b477687f907b6462c6bc403d800a3662018caf7005b1c2457a4005800200b41f48001197600142db85b118d1001601e8005006216fc0009019029100f6002802d0002163c26a84e3205600f2002c02d0002163c1d286dd0db60f7c1178001005a0f7c63480011f0a00b41f483df0062001465d8149040e137436c84e30b62125401f8d7d1b5e34046d9860b00da2ba441c8af70d2a352418a8abc807f1374000858f005a0f7c1f484e3197616c424a8f85006216fc002820700b2015401f811f19ce1b2a02cc0010b1e0e9436d81af082e2b8202ac4dd000200b41ef83e909c612547c280310b7e0014103845919ca015201fcc91194600fc65540559b1a37246eb803f8c16021201bc65b21d241f433a4031805a00140008cbb0b1e081c1d284dd09aa138c10e83eb07d236dc6c08dab05c61c1c61c8d2b01d600c48158ce71b7e11d464f8f8508b2182c01b803f0b62370424a847b13a100fe6828d2b067a0ccc12e8dbb04622cfa01bc6dd0db608ba018c02d00020fac0028db70e0e34ac1f48dab043a360465d858f074a1b7436d8d4d006208bc682403181f60b046e085b11b7500b600280010b1e00b402a8ce700b200dc01885ad19ae1c1c6db4031800232ec2c98d851b02324417187070b5216bc0188c2d1a3e36240df8cf8806f0164000858f00aa339c0a482c5005a001465d8593040e07ec1d286dd0db600dc6c28d8d19220b8c383856d006230b40408d1f039a171467c87fd20c61e246c4827311ca05341168c63197a0bbc7b4403780aa000401b8cdb07b600fc7c24037835e00042c7882500b20154166800100b206bc2c78825010213741d284d50dba139c19f8661000a017c01b862280b300040168005040e07ec65d8bff17e20b8c38385ad0b662f445f28bfb180603ac0d68e6c80ab00b40008cbb0b1e0e9436e84e7067e137419984d5067206bc02c805517e22fa441286610b662f8417f8c0b05be331a02ac059005a000410381fb1976163c1d286dd0db6020402a85af0b76418c6c08d1f1a8636241d1902680ab0164040802d0002081c0fd8cbb00aa335c6c08d1f19f216a402f824b1b11015602c8081005a00140008cbb0b26018c1718055185a347c6a18cf9005e065402f8839046236442d88d8880ab16fc04080011976164c10381fb0b1e0e9436e84e7067e137419984d5067206bc33085b305fe019402a808f1a2e35540df8cf0811f023c67785cb0ffa1e246298276811f017c41c8d3b04963752031c001040e07ec65d8d851a5e34242d9805f0496371202cc02d000a00042c783a50dba139c19f84dd09aa06bc3838d8517fe35442d688250cc2332c6db402d800a000465d83c5005a328466d87071f0a2ffc61e80591e32371202cc5a918d500b61e286dd00020e9436d858f045e00140008cbb005a018c02c8d2f1a560b8c2d48c211e3234ca02cc001197600b40318081000a164c02c85a90b6236dc171805520e9016602c80010b1e1b7436d81af0582073c6dd4063878a15dc5fd402d805a018c5f28be10582300a031c00500c2016472f8081011200bc03182e318f634ba040c00501da03a469782e31841018e61082c1188101660028d091a1a0b8c78c8c1a805b16fc0028001197616c4016806100b2342467782e301da015431140598002018465d85b1078a001401b80591a5e34ec17188391842345c0749015011d016603080ed0796151201bc5bf0002163c018805505c600dc651883919ce354202ac0010b1e) (ReplayFast.packedGroup 6 0x49c47c801d004603641188868817302e4004837b0226009c0048379003a0df40a0837b0046036408e88a7046e211a08ec00906f60074011837d01b20de400a8027035e235448c88fb10ae07bc1358735069603041258ea702360a847474113919e0de41bd88ed11d61b540b7837d003a009c0a0812702261d745e6411386f20dec476830d051a0d2c1b1878b0e2e0aac1c98f20817300241bd837906fe0df41b180b90216238c4a089091142246422988f68217042c004837b06f20dfc1b186d3022605bc289811d1216239c48d88f9069e07bc14687170eba40e208ec7090215044e085800906fe0df438488a28217064c004837b06f20dfc1be836311ba24ec44e891511e6114c48240b98cd20054011800906461bb428680b909da009c39a811d06f60de41bf837d06c60d0c085890b1236228c47c892b111624c41a5828d02de07bc33880a902261d3c60886968217009c00a811d03fe225447d88ff10ee02a40858c8683ff1b541a581ff1132226c44b889310d619c414681ef162107fe1a586d502de0c7c43f88f1122224940f781fe863f05bc1a586d5035e0c7c476890f10f207bc33880a902261d3c3ce8e38863f05bc1a586d5035e0a34229887511de216c08980a90e9e38e418f8e3a88a70a340b786d518461d743c3434380120de41bf837d11ce234c44888d511b621c442d810b90de1d3a004c0090216064c36b86d9119204f64668709117d042e004832b0215002600a81b3003a06d4011813d06b60d0400680090bce3abc05c413d88a60e64453835706860054011886d1192140405888471f3210a43ac883510da14044578015004e06bc08a813c88a706cc0da8341002a007401180b1001110be1be835b1f9500ce1ac8015036606bc011827f006631920ebc4691279064e457842103ae11640c98309062e21b446488b908de22c20c9c5550aca11643478027002a045443688c91172043400a801d011619bc0c984bd1dfa057c78344218972140c8a543e78972140c1f341d7884210bc28d84b303ae441c48041d7885e108422c8015004e114c1a28311033611b408a81d708aa140c257866908c6222c4a086191235118e38588c888ab24bc385893088a710bc259851b0842441c48e44438d2a0b92217c459119210bc43d819b08861c2c44544438296221a217c42f03361084221891d0972140c775819a88871484385844308ce24c2221c7f302ea052c49986910a0209643a787930f4e245a217c19b0a421084233890088431164231819b08a610843f9843488431164231819b08a615542b284510d1e11542108909085e222448c8935069a071e25281c68843009c00e8147002a114408d84f9088619bc76d842110f204ac4404421931a10843a989130fa23e42221c87711f6240c22184a50256106222ac45908c6066c229845508e20d24337885510ee23ec4c6844306ca1d443d483910e1609b44858907038223aa238c45908c6066c2298909085e22244338919069a26341b287510f520e44136893d1f5223da22ac45512122224210891888ab115438581d71215115622a870b03ae246a22ac4210e161152229c45111fa21ec491845309f619bc3a987d11f22247c236890d088611be146866488db06c40da8383027e1ab418344698e1624fa233c503097214d221ac4351191118e087811110ed116625e80fa88ab075c445445390f6216c48e4443861a0c3c47e4441802a009c0da81af10960b4221bc51f1f1110d638588cc885f242418889228853229c051886c85cb0a341724421861630ca130c85318fa31dc6fa80e71c5d096e05380a51421015e130805704b5106e5a380198032003c059441984a622a2162c2c50ddd105e051871d1f410f5e7c883d70341104625a840787a231e21ffc475124e11c21f3c51b0a69065627d811303290f5e3e8875e879b18fc31d82c287972b2c1d7caf70e162bd21d3c6ed099e135c3778fcb01890e9681290a2802f02440258016850f081c14382d887470d8460f8c3f1fca17fc16142c58b623f942ee82c483ab1a9c0ea43a18bba16cc161417d81de1cfc0be4251897a175c3624017802e094219fc0170a8d0ce600b83fe8487005c1214333802e2f72067c017019d0cc600b863c864f005c20b40f5802e03d217ec0170b2102ae00b80aa818b005c06241d9802e076202bc01700ad0bee00b8ec885e3005c19842e9802e119a173c0170d150b7e00b8fae85a7005c83b42cd802e1bc2162c01720590b0e00b85668057005c01541ad86ae06b2160c315202d0336066830103c50ade36e86d70afa18520bcc10f02f1016619a8327059d00f602c803c855f0abc56f84a715b90abe25484a515cd017600b805d00110ab600990a485530aa41568e8508163a02156c40f08263e8a154cfab1d0e10347d2427186f209c2153c313202d09de1bd82791f9904f6086813c84e70d444c2427186263c4a12ec3770341093e2eb86cc849705bc36a8377106108be19e822e848b052c0cd401f888a043c15787a2802f231c1d3801f002e0e9412242499c6e103476841038952040a122c5d7085108de0938231818209ac74c422f8002088a10ec1591dad073e27a81ce84270d1c656420586ae042a101cc5b0fe107a625485331fba26120ebc38b04c5073e2998fdd067507361b98c8a838f04ac65641bf821a)) (q (ReplayFast.packedGroup 6 0x18241ad837d073e08fc35f81f511a218c401941698e9605a208dc3910a8a156c39a897b01f228fc29784e30a52046c5de8bad0a22040a2adc391187e156c2a2411b947e02945d0401b8036003c08d455b86fe09922aac4a91759138e2718bb48aa72f5c170454b83ae193a15fc507057d1526188810d0edd15160d2845907210cce1b08609066606aa062cc3f0189150633b81d68a5313d42788a2c89bb183c2ff8032891f2e343868bbc81eb14a407a85d50c221a1c24743a1811a0fda1c8caeb0722041c15383a10e162bb225cc6db20350e4625c810712f60a9c2a483910a9615043aa877b09ba0e3412244dd89ba154c2a2870b1641152e083854b0a910e461c6819b0a9625ec0a5839083e707cc0ff439189ba0e442a9c70b16890e463b287510f5214041a4836704da11541c8870b16ce0c2418784bd0bae125c366905f16ee1a1c35582c28a972014385814b14811526083897b054e28fc1a48ba116861d941b3826d0ea21c2c3d48bbd072207541878b7489bb1c2c5d14107820e2b1a256cf81028506ce32c85e7036612b225cc3a3054d0c8e13f84dc820f0a9c1d18ae9054e2804083827d042f18e42b1413384fa0dec0f884910c72195c2e683fa820f25ec2808107167a066453a80c117362e8c399875d0ea209640f588a90a822d6c5cc810506b2138418c8132820f25ec455874f0eb21d6c41a819917360c8c08383170922152410b84af8cd2125e25e888e89230d64248410789722ddc5a2836f020d0c8e4558759106a1d543bd83550a0229ac2108a79097a125c53384af0645125e2eb827f0cb2125c2f383190dce19bc537454995fe060c590454789f219bc3c0454584d60c8e0f783228a8719ec34381d689bf0dbc09384d9821e061a153c4d9176e0a9c26f8aef17161c2c0a58bb889b3151415384df09b2052c2a1454589be0a9c5dd8b8f0e1a052c5df45438e1e2e322a0c4c111562c4a289c37d05060812271c43b1741138613f820489bf0a9c0d144d98e121c3c5c842a795d20a9c26c44dd8c1640da26ccb9b15d912e60c1878716610a9e1538ae6895f299c1358a6a854f1c24575427184e231fc153429583620a52256cbd30dcd0bd661f82658a5203d6377869d01e9051e13282f501fa01f40a3449d824a0b3224bc24f0bae196482f86570b6206c2248c27f17bd123e0e2848a891b10b404f44898b020b7a243c601191d120e3538a4309b2120484f87010c5e18a409e85fd0065120614b89de88ff1b5c431816b06be1a0c26884cf0c0217dc1d380c5065a199c37f862f027911de354869f006511d62ef8fe488e30f441fc884e88471384211446d905e1182234c3d302150eee61583ef0776075a174c50b05d1118e29682aa88ab0d1c188848704b111062838534886b13ec087806513190c763d58727063a0e42217c28f0f6110a66e78984879b1d4445543a3897a08aa1d0c6431f150d0e1ab9068867300a44f0429583e20c9414a8223085e0134015433383e209ec11f433184b2203c172432780962fdc08b431f8c16021a17dc6090ca90aae1bf835b0a1a0aaa067c51d0765002600480ce85e3002421a42ab80120aaa174c009063d005e004801685cf00241d042df80120f32166c00907450b0e00483388487002412142098012333a0ffc00906650766004833083af002419340f5801203d2055c009015506d60048342818b002406241b3801207620d8c00905f506be00482f083270024174413d80120b9a085c00905bd02c600482cc80670024161402b801200aa012c65f0dd900560a8815b1c0500260ff8009021622ca004c015001200cc462401d868e121c4c64015802a007413e8639004a066a050c4bd229500960d881b3070e21f2011c51b096617d200ec01d03fe0094011401d803a00967f48014803b2bbc0ff801d03ad0056462801503fe042a00ac01504fe22ca011c93d0e1224fa00ac01503fe232409e8281003b0e741cd8192802b0a041cd81b509be2f0400a863511e90056140839b036a137c5e085650aaa15842ad801d004a005401180b1088207fc0508891018210a460640a18ac215540d7845510d603046288c0d041218d430b80a088ab028c60680c10c6a227a220c1ff0882042c42c444183fe219c1ce83950736110443481b509be3fe431a828288831c2443081938882064a091c35d0245114e1c382a0819f0d6c06744498cae177432c42f985f20bd41a044358a161a0415286010bee1bb436283250b9a1124161442f84f63f2220ec013001e051a20cc3d122910ea677d814d1c290e961c08335052e015a0bcc4fb02f1079e06581e687130d6447042a786f20a9a197c04b0c3d0bf619782fc845f0cac11743638002334a14ec35105390d0e36b83a8867b14543d241e78b6a079a19cc32706710c8e1a9841c85fb0cf417e431f86b60dfc15542c5852e199a155c2c5178106d60d981b50db20dfc1a042a18dae3062125c3890681075e0eb892084630c2c1468c2e83ff08c40d2823103fe067206ac34d01a908de1e883a4846332940c941ff82e21b5c217411d821a1062089cc150981042e1c6819b086a052c46240d9888a065205cc4a5055100760b8801c804f028c0bb401d8db20e2c7e5400980120074191831908810076085800906fa223405c800906fe0dec473837912360df400e80270282) (q (ReplayFast.packedGroup 6 0x2b5a016c02d04fa276c27987dc836b09641398b5880fb16a4506403f805a00fc21d807d0a4a1edc26289be80fb00fc21d89db0a4e05c4016852501ae3fa41e8807d0e860e7c81284310c8212d41ad81b5092900fe29781a50a4a00b401f8fe90af21cd4123825b03d228242788ae509520d2a0f4c4f112b227642b081e8848f00b44ed85250af21cd406b803f0a2216b40b583190d06218c26983e1096a2e4a0dec1bd027e30d418b8246820714444ea810312a914964ed8fa900590f66507900107b22c72291c94704b2261a279c31717be131e19287b0898b1c344f3448993721c244db445f94d217b4540405d928602a44ae40018002017220ac25904662c2a11bc12706de11da016c397027200b454c802d072e105411b873509e22cfc254899b0696285211bc237082b00b427983bf969e1c245a6402d805a13bc1cb402d872e04e4016434b887602940f4c10f07b205e426384c50eaa1d4c3e387d1082a0d2c22f402d805a16ac2e88397005a1684279803f077e170439a8489149607bc1198351082e148c5d9875303d2179c08787d1098a149464745d1805a13cc4f345c1807e2a4a2d0c02d0b4216ae2798ba88b4300fc01684f3073e12245948a4b03de105c2f68bc689e713cc1cb458d825e08cc595434b8bce16aa0f2c23301521c720efc4b50b4100b61cb86d50e120dd4016803f03be2e9c4e58b170dae0d6c13581ef03ca29dc0b8837d0a4e28c41a884170a62179c1458f6b06820f4404b807c83cb00fc58b81e516e60a0c61a41df872e00b42e0858d03be17441ba86d512ee2aa40f7834b156a0a3429889fc8ba300fc54441df872e00b473381df14a9173e0c0819c8b8300b42dec70915b114c60b687571f31079639a8b9d0f0e1d743a88273146100b61cb8531005a00fc288828303ca0df439a82050b5a16be21d897e8b5b281457084a90206073c58441e58a620e5c01686f50e6a12d40f283d1002220541f844f3896a168406984f283bf04fc18b830303ce077a17dc1ab187e150417d458d8d0618ac0b583190b1a04f432686a90d8d14c606989da89e70f4425a876b0fd2205412f4097812e3edc29844ef89de13ca2d5c669191d16a612c8b028b431ab42d044ef8e6a13ba2d0c317049d164605389ec8b1b0d6c341816b0ee2081418c832d0a9d15c633b80328a4712a45d944e392aa08cc4c9425b84b625640548996891309ac59443298e1a2b6a164cf4b065108ee1a6823a85770b2415d41078dbe041a1a1c3790685110e1b88442823700fc08d44818d421202221c12b0885105e1a88416877f10ec4f34237896a0f442eb83ef077e11c41e185870b061dac227881d00f907963a181e50b6208da19bc52307a212d461586a5066e448411b8851091201dc31d84e31e89159e238881c88ef04340c343bf888e148c1e885d7214630ac1f783bf08ee075c7db410389e2040a2adc0a91315040e05481028937043c5ab4329a1160b9a02ec1f100b903fe00680ff0651112e4c1870913010b4e40582d2852b01241e141e587a23c6c1e885230e8601f4812844a83bf148c0f284650ae101760ef829500ba0d02026c27903e20d64026447380ee3fca07fc5e701fd0a5614b81e105290f6627a810285a7454421582d4853f2bd450288ab15ad06a6893881a808b0124022847280fb0f44422403f872e0d64297803f03e209e45ef868503390136043804d044500fe25a839703520d642c8852f033a159c03e839706b20a7c0d48bdf063204e41be803e826f12a451c403f82e200fc16681370316156a14fc69f053d04de2918197180204dc169403f8a46126c1ec818b204a00fa2b3c58d0352159a2c9c937044d164629788de8b1f160c367458d8af20e5a2c4c4d1099e00fa14fc6a90d6a0a7a2c1c3ef07ea078e0248c828353276c1cb835902e2149c1be81e30352160a14fc4dd0dd506a61e88c2b0352174416684dd09a21bac35890a2835330fc36686cf0d5a1aa423b86830e5a06a414f84068b070e5c13f8579827200c22bbc27903e20d646e580868aaf15342ab417382e61c8a2b9caa50ad31c2455145678a4612d42eb83d10cae196461586310361021682f8084889b3c0470d814d1e55112e2f0864483c70e741cb41a988961134396803280fb06a426b87710dae078c03e423b851a043411d455f97061c245c2449f8a5e33b20f4c4f503d111d623a870d0e1e2f1a23acb970e122e52238c3ef00920fd2237c6570caa17340d844538d0e174c36743bba14e1c12199c55f00650be61368aa0836b11d40da40af878202bc16c414183e2114a026c04d210101f6291833303520d8461f81ab09a219dc0eb82c30d5217341ec85bd10ba127c03e870300420be40a0430b896a0c2a0f1c7bb0a4606a461f81ab09a219dc16181d70d5217341ec85bd093e01f409f81e286930d241a38a4c8617148c1e885d7077611c2056c30b08dd026e04d80ad0055126624c8951021a26921f8c3f507e216041e141f583ea089a125c6d903e2092a244c3d110a21da424483f48acb1c3c5d3442f862a10ba2b0c4a913b1156e2688e648137026c01545298e520cfa15dc00105750b4e7a582d30c89138e2e885d50065126e1ec86a90935091e123830285a70a64396409b85a6026a1cfc9e70e12279208dc39102361514297819d035619dc61f877104fe) (ReplayFast.packedGroup 6 0x13ac84d809705060d0461a810086032db43848b6a85eb09ac58442f1872e0b64174c76700f90b660eb82d483cf14ac23281e707650b5655987091561075e16a81d7005a03d61c580f485ab075c1cb814b05a70d5c1c583190efd075e0eb807d025a0b465048709140d075e09b807d025a075a104c26b0541075e169870913020b4c018870906ea1b5427a82d906a207bc7d080a304d60a84298874f0eaa179c14587d50ef6082c0db82d10a5e075c18582a683af08245c4821516e2175c16a83150c9e122c36386a103ad0b461ab831905aa0b4216cc7090a5e2a4415c8cea85ab175c33d8543076a11a432742d3825a260c29782d302360a9c185851308e90b4e20084f5094e00c41698a9306a207bc7d080a304d6105c3aa87530ef61f4410582090392010608784451f22117437080410e221f9c3da420987f214ac0b8820885a700c415c8396857b1a2406142b986fa1382150c1ef082d0a7e431850d005908262eb84bb0d1214241dc85370d8a0fbc2fc860304110a76146836d1846109214cc50108a90526146836d029109662c28f8f0c39094e07b9064802b313400a8ecd02aa37e211fc5b1006508ce20e861e827b142c09e42158a2a0a720f2c35103c905963a681648407111c1ff41f385b2109c1e083fd005507663c19094824b129465640c5987e0d8409282f5093a0cb4062902f0ae21baa062c4d10bfe137437480c50ccd073e26284c8837f174c3028658836b075c237402588921872002c005040216141ad85070dae0dec13c81f1071203fc1508025057207641cf829900262fe42bb419f89621da209ec3610de61a3411f4103857a08fa05fc0d7074900b603e80bf005a04f40df8ba1094e28c427a8255039e06d41c581750d22067c1a38b7302560c3c0818cad16ba1eb45ce419f89ea129c5b7812b02062d543d681f316fe2c3c0cf877704e5073e2b28b80837f06d40a5807c820709643a9874902d6040c5b741b59dde04f605f813d15ad05ae186825304b104f65cd807d80fa02fc56b407d80fa02fc194407d817e05ac0da850f13b602fc03e813d0abe2e1451087710f5a0d7c5878b7f16de09cc0958695042a1d3a09ec0bf06fa138409e81be80fb06d429781a5017e06fc4fe80bf15b6129c05f852f039e01f43a787931552110c55a407d8e6a04641ad825900fa2d645a9827f0356043c34a88df0d6a1b0478441cf8daa1cd408c835b017e124418b8c35016e19f41338a9906ea2aa408689771512028c0f78232837f16f456d41b5817e00b4569407d836a01f20b5c4f509de288209bc38d072d040e18881be817f0e5c01680bf13b60a7c081816b02ea1a4429682e909e21fcc0e78a3f147204dc4aa8abd0a1e10ec2bd41cf89e2073c28784a70406275427189b50e9e04ac10ac7d50f71073e17884f112f60d2c5d6416b86fa0bd2081c02d017e0a7c0b5873505a6073c502850f09e2040c101c43b0a66080c1ec41038a1e13c44c989e713aa138c08186d5003d073e16984f1082905ae01680bf053e276c08d850f05a60df42788735039e0c64341816b040a085416a810512fe10ec29987f10ea222b450241cf8a1e1214502843b09e20d2c0e78300890b143c278895513ce269c4ea86d50676073c00fc74f003e1d4a14fc0bf0b5e14bc01682a7094e143c05f84f10a661fc43a8829f12fd10565d68a3f069625ea129c10d04a50b4e25384a9091e1cd45d640bf817e052c169440986aa17b40f781e485a714bc0d18b9b017d0aee3ed84cb09090abe12184bb0d890a7609586950f710a460948a52803f1f4400f40bf8576276c05f8396803f05b400f40bf891204f405b84f1055e129c28780bf130610ec29987f10ea21054504413d86fa0d6c39a8683063205ac43182050a9e1934267829105261b1c169813d0b6e0fcc7c2906505a902fe39a829d017e13cc28884a709e214cc3f7879313f2110c4fb40bf817e10ec20487950fae25cc34a812b0886067c4d2429d8e6a30d418b826704fa0a7427284f388762512272c9f302322514053803d1c810a7608c86d509e202fc21d849912e225bc4b6837503de02a4119c29d1c7902fe28884a709e214cc0e787f10ea202fc1198b04855f1cd4016897b09e214bc5008add055e0d2a244c02d0722143c25384e504b612242c68a08891313c424444e5894e143c3848a070e12139421d898089cb13c429987f10ea208cc54844898ea21fc4299843b08950d7e1af868302d60c54147854e857713cc15d43318cde309a15dc02d13b60cc424f40c386ba05c41c18315051e3acc2ec82d10e5a1ca415d819301850cc6248837d072213841988a09094e139421d89e9091226ac08ec12b02391396253850f09e214cc29181cf0fe20d5427289aa866313c438485250876255c4d4848906e21a5409583308a4b281c291c4a70a1e073c55844f3835619dc61f86090bae152a17dc27f05f513163b1883d17c50476186811c892b09b44f24431875a0aa20eec31303b90e9e4a88233131d07ce1ae86d90d0605ac61f85ff074d030e0f980c288131d442788233017e148c3d6898e817f02fc3a884a709e2111408781790f42102422e43e192ce2f7a1cfc83f04ee01340f084dc86031cd45b042f18e6a1552123c2a505e218042fb819283d31b3418082ff0b9a18da01fc6770d8900b61cb802d007e))))) (q (q (q (ReplayFast.packedGroup 6 0xb43b380a7016e05b41ad838d051a0c34086848f02ee1d4c392878d056219a464786ed0a16046471e8c11073a38ec13581fd06420dc42128841108620243fe86251c92443c2e58e44853f140425540a7814e109c0548302814f029c051831c83f707ec24e829e89e339f472881551bc50bc6178815b02a23772178ce3702aa376a09cc4e10272028c51042d985e20b6450c44ef944a292c3858a4889d71c2c4e744e993ae276438589bc89732abc08684b889cb034c01643a7821e0e9a271c7670651138605280a713e51376251833a89b30c3403e4339867209ac19844cd89220692265c6d50da60aea244c1b1050106d60df81b488d711ac12942d79f0a0b5c2c38488898f3e747cf840d1cfd13161a3854889732abc0888a38873f00a41cf44ab86ee322a254c5e70929129e2538338841b0d443be820c894f09f401644a380520b52247c10d0fc6123a10fc5050aa6087a24fce471cfe057474341d986e603040ec84e88203127c080815f02ba37da24fce051e4e056c767449d84b6028c51a445f88be29da24dc129025629ca24ac30d051a19bc3f5448f851a04345f9448b8b02161c32c448980a60f0a242c51702521362004c009146d11d60048a7e88df0024591446d801214e2234c00917910b7600482dc88c700247f34461801226ca225c00914d9111e0048b48887f002421f443d80122e9221dc0091489109e00489c8884b0024389441780121c5220ac009095510160048b32880700245bc43ff80122dea1fec00913a50f660048b1e878300245db43bf801229c21dac00912c90ece0048b06874f00245af43a580122da21cfc00913210e5e0048b0c87030024592437b80122c521afc00915cd0cee0048aac8673002454f433180122a32194c00915e10c760048a2e8617002450d43038012254a180c00915e50bd60048ade85d3002450142e580122b5216ac00912f90b46004843c859b00244f042c5801229f215dc00917890a8e00489e2853b00245a5427b80122c9a013c351004d088e3f983ca8443035c0cd400d81222f6a000c5e70c0a0034000420b83e208847e442098afa3df20f3c6db0dba00ca0f0c5d504ca0dfc1c5819a83a7141c16641c9801216720dec00914b506be0048ac882d712544ce41318d420b1208dc009067100a6004802881f305bc1a786d3051a184c098407d80122aea034c4f90cde1b4c03484cd0f461f4441484610816151a034c4f90cde1014201846d0a8d00b60048aee800307c41c084b9035e09ec0f8838109720ca40f080010362088a004c02d00fa0024185807d00d22b2a03ec00900fa05ac0048069093d0026016800880d301a407c802d155d00267f4800881f32e6c1748069173600b416a403186220c72016c11b005a00c4565870d15ed00c6018811b005a06f403e80f9151d06f6018835b005a01f428686ed0cd23abc2f387351cce074c08d8a05039229747d0820905ea1d4c5508ae90f1a06f411d8abc83a7046c4bf4031823600b401841c982362b8209cc679161d047618b8bdf098e067208dc02d00fa046c29787390339046e1cb802d023601f2066c1d30c421a8435585d70199046e15189db0ece07241c8811b023a082c0f387090daa1d9c1a68a9102720a720f3c767069a00b457c86d3152604e40f341c983920a8e016876705a107260e48767041715a40168aa483930474191876705761b54384837506761d543bd872515220d340b6802d04d607bc051820904160c842f382a305ea072215dc767005a0aec180802d152600b410485e7039304b40e442bb8ece2be214ec16d1f4207bc3a78779157d079e0b68fa103de1d3c3bc8ac0823b00b403e811d02d714bc09fc767034904e609f831703ce0c0a08ec44b005b0e5c19889db0fe600b408d8a0502d62af2016cfe913b600b44ed81750d221fcc09c83310722143c1af86d3094e2af408e836d02d604ac18682e5141e0a7415d879886bf29240b58b7c869701c40a1402d88c600b2198cb9b02963bba194c27b1f990c2e0348f7e82d713d40b5411d969a2854253811c860319bc17a416b894e05aa17ac4a301b10bc624d82d9821a0444511416b825605aa169c609027907ce28481f282070cd408142ab89f624b20f3c73903cd0a9e27c8330828305c40a042a18152262214fc25b139d0a6e7918f9708fa3e52144c59113de2992131d1210b6a213a036c3a7138901a6131829b001214bc03680690345098e14f829b00123fa4018412d87f214da036c02d05360024297806d05360024144812d006105ce0b98116826f3e1409b421d84de2a3a0ebc047141504de02982d6823f159c1fa410b8aa215343574101843a382207ac621039d0336085864e801300244ed40978ee20d7a020c0cd023d0026004809700822cba04bc0410012025c03e812d077d025e0168041012e03d416940978082002409b8b368083052c004804100fa1d9c2b94041801204dc5968b3b00fa04b43848b38801300240eb8397005a0c8c55740098012075c020814b134d01060eb813700120e2c131852d0dea14bc016809705ea0e5c15582a7143a2c2427a84a7080207bc15080a306a23e842f387550ea61dec3e8820b00820fe429b8b60812f052c004c1d705e2002418080f900f9002617881d7072e0df40b882d90dae0d6c03e80090a1a156429583f907a6) (ReplayFast.packedGroup 6 0x38c06d82071c4a004401084210311036e1ce82b902be0aa425b80db0022008408b818280a3001c10380511cc612f41fb405180a239041ce8159057106de0bd819d04fe04bc13e84e1016e108406d801100423d540c4417b833a025c13f812f09c202dc6ef8de7040e3794205839d1bd6378c3268f550e3e0fdc009800f1bb612c40a1814f1bb903ee13e8814812f2e6c097827f012e129c1748331037a0c0427f89c71f31025e07d81b704fe04bc27080b704fa10840bd80db073a378c0d480971bb600f40a781dd028a377204bc11903ee025a0d4c4b107a2469204bd08d1bba010404b40db873a036c0a9815902be0a240718e231c4206a471842899c82394c5f781a983ee12c4846417b836e09fc09784e1016e09f4008802102f606261cd839d022e060c71e803d029a0b3c0ee84731ca1060e0a9815902be38dc72184b1104505ee13e8021002206dc13f812f09c202dc1cd839d022e378c6ed803d029e0b3c0ee84731bb903ee13e881504fe04bc270808302f6099c0c480fb018227ac52781ef03ca179c10085ed14bd03ee13f812f09c2020c0bd827d154a060c1f183d101f60c720c4c27f025e1384041818902f7099c25382e9066205ec0de418984fe02dc210827d0352389c0be839d11b219243258e2b1c4238d471990410aea217a0c1c31f234905f640a843307c6069a097c17d025e0b920bec27d153104be5cd812f15b505ee1a880c101de05f439e84bf031104be019827f033227f456c82710a0204bc14480a303061d743a8817b08420eda097c12f0e9e1d6c0c18a548643273c4cb8959133e10244f4431f897a129a18ec39104fa129c12e819914a1097612e875d0ea209fc13e8aa313ea1304541431384fe09f449c42ff8d9e1b3411f865685f70c6413f8205065a1ca4251824f8ac612f424b90370bba08fc12742c1897a17d2138c35506a627ca11fc65d047d09ae7418e8508fa394a12dce731c9e11f47374031868a00c20fdc25b03f50106189804083b309ac0ec40f986de03e2081c32502050826323820884c73294251401f89ee007a0f3c1e7067d08ce78182631c81080e7608c471d31067e0ae82a88017002c16082ff064a164a08ac1151cc212f40cf822b0741067e36783170632067a08ac11504061ab41198199055908ce2108704840706640a283e70775045625e8115062e0c6435f819f823208cc2818202822b06641d18115097a1b240468e61033d045615680f7028a09c408a42bb8a3612cc2fa83d10142211426882bb080e428c35690a707e1040608082fa861b20ec8a542dd81ca37ba080c2dd02010aee85184070d5a062c3f441fb83f62c6a06dc0db05762774715430b9bf237f40728dec86072a241378ac285fb3a440a88e9a85f704041d4815102aa37ea177c44d05de05440ad8e0685df3c0476a81551bf90b760a7815702a637fa068c40f0e6d015e2ab83fa800307c4302800101a2015a166c26b0b450b16014833a857f170c3f642bb81c6037c6f142b9898e39e42058e7a85632fe443942a580461512126c60b0cb1092675484390281091e252810f11822612092c12b061e04920f4c4d119310176144805d12c506ae1788e4280671b7c01980d5097a1b7c01980fb01a9025e04b8a530256296204bc129024e2ae201fc2491da900ce01986010bee00fc0f481ab032608e404b41e9835600cc2fb86090c0e093461a819a835700fc08dc521057d025e25e86cc807f00cc30085f7032618243038097090600fc0d2873505aa046c05b81190012392c72486f7060100ce0198e89099900ce01f80330c9d04fe7168e2308fa38c2019c1ab027e00fc2e985cd006607a414081a505fa141c86885e50d7a136c29a41e98ba617340d58033027e00fc7b58c8f04fa0e5418b84d30d7a1ac40f483350bc906ae33b848109a2113a09fc655007f1b7c22c80d5007e192c0d5403f8dbe116406a84cd08b2091c01f813f0dbe035404b82a50012046416a80b702363914723856b034a0e3464784170d66210c72587fd0a75091e36f845901aa19240d5cc35034900fe22c81ab08b200fc36f80d5048e0fbc1fa813f0529002600483a7061500fe22c803f035719fc24381a4807f00fc2a086590dbe116406a81ab0d8a323c0c9862d050100fe36f845901aa17dc1738193007d0a8e7668ed51db23b4c16e8e8a84c7104c2078efe844f200c11385bb0b72098a139c0b704c1089e8b7877507ea0bbc2e14225811601d41f74041851e0de402041dd86ae07720e4c491005905de42d88330a8d035606a81a4829307240d7411b89c2029c1bd40d58b9e00b406a8403058a052c166802d02360e94146843b069a04340b682bb09960dc40a48447044a0c843928177115a0274051843d063e0e02112c02d02360e941668149088e129c3b9414985760dc4265830d051a10ec1a6810d005a08ec1c0827f06b205240f6822502ee1d3c3c9844309ca0f02112c381013a02941138463087905261a6828d09960aec1b8823b070205b419081490e4a06dc0bb88ad013a089421e423b82da028c0f7878e81ab173c01680d50f5a00a41fe8461076a11fc18182a305720e7c139874f0faa0854272897a81ab00b417d80d483fb302411d40d585d2067403e802d05aa1d9c0fe83b306f603543a787931736139413d844307b107f616a833b06a2)) (q (ReplayFast.packedGroup 6 0x14c80684791e6e1052024c0271c16018466e403b805e43ac72c4027804e01240098f4700763b7c0a88c3a8077009c024803b0c3e00ec01383df1e860fac7a4859900a2004c7a38f0f00d61f047ff841508a230da01dc03b004e0f7c7a183eb1e9216640098f47058e3d3c2b680631e1e43340354063804e0124706403b804e0f7c7a183eb1e92166402880131e8e3cfc0ab815d1e1e3b7c03380f70f823ffc20a845120c9009e7a0805100263d1c01d8e5900c63d0c01380670f823ffc20a845108ae236476f406780a20f1a013c013007639640318f431ec2009c12f80b480c701d43c2403b9e82014400380131e8e00ec20680671d4e01bc031845722a23b7a031c0630829019e003840d013a014405e90dd00ce02d41e88f4280cf019c8c083c880c71f841d8405188f202d400380511e860f941ef842d1e923d047a6856f0b2a407c2e28e590ffa02443e682d108022f6a028c0131e8e11f4787847903b602d201bc0131e8e11ec23e80371ea100fe0f48080806f0bcc7874013897a02647a183e31c1600dc03d80131e7e05640a98edf1e1e062c8914013806e022c7a080991e860f8c7058035007e3d242b7800700a21fec7f1906f2086425c72c840107c6382c0098f0f002e3b7c360845b1e9d014601b80991e8600fc7a4808b1e8215bc21691651e9900de0458f4101323d0c1f18e0b006a00fc7a4856f000e3a9c01b83051002014401f8f490d76171c2cb8f5080a300fc7a4808b1e8215bc04c8f4307c6382c01a8007006e1cac7f1909708a2018c0288f3e8133022c7a08007007e0f141f984b5016a026440f8e58813300fc0798f4881170fa4705803f000e12ec01686590a7e396407482d480a3103472c815902a63b7c8758f0e807f12f42eb802c804f167c2d38f4d01963cba009d0bd029a3b7a008c2eb20e5003e01382d50332009c16a84bd001e192c01382d504fa452c0088845102a0fd2008c26704fa09fc01382d5001e192410080c917360c848a584ed073a192c05b842107a225ec0088013055a022c1ef8235092e19a42a18499007e01444ae403f82520ddc1eb803f1389022e1fb80530201004601383d505aa0e74007864b0192108404583f71906125a007cbcf0192009c16a842104fa033c2c383c30332003c28e809900220f6c0d340cf8c9a009c16a827d019e069c1fb822503320042067c027097a0b52064c02705aa147413f827d033217d41fc81050c92033c06483db1ff90416282821f05c20f6c7c140fb881a104c70e40f988163792077c19905a9033611283f680a3257c4b4896303de17b40f28942804f03e401380c1017a014404b876704fa2e6c0d48aa504ba0e42013c097004e008c02840738a32137a013c0510ece0e4407c80970332099c09481850ec21d04013814507360e741ca8073013a0c4c0778c4f1d36057c0ac8ea1096e3a2c025820f02e501ce13e8051012e066407c8767072204a4013814504fe08ac07d8e9f1c4603a46f78287016a01cc1f183ed1d2e3a741de8ea2804f01443b3839101f206143ae8751004e09fc13e80cd020a31d4020812c820b03340288767072203e40c2875f0e921d743a88129004e025c13f822b01f6128474f8e2301d2058c6f78105050e04ba066c0510ece0e4407c81850eba1d440138097033209fc13e82ad022e208c706827502d20334115416989ce07e41a1812c819b014404b80270ece09fc066879108d604be0ee812d93ee2a142608ab0822f0ab463a84ac81f303e405e8051012e141428e914b1fde3e0c32483db05c1044e0b480ee81f3014404b81990ece09fc13e8b9b01f603e452740fb80a2025c282914b033209fc189821f1ff619241ed80ce81f314747f7862114a2297c4f58a6106ea0b32066c20723120b8c3c8402784fa01443b380970332033407c80230722297c013825d166a07545a8402784fe01443b38097019a008c1c88c4b0eba1d44503810d004e2a4207cc051012e066401180cd0ece09fc13e8391140e297c551836d021a0d3414681cd1522130c11d40cd822e03ec09681ef00a2025c01180cd0ece0e44060811301f227e2096c051012e008c066812d00a21d9c1c8851704fa2a5411b89f4825b025c0cc827d14a1033604b819904fa033452880fb012e0754066812d0a023e643a987d100a21d9c011839104fa09741538421168104b60288767012e008c1c8827d04ba285a066c097062e0de407d834f0da601443b380230722099c0f7811702de0dcc06081a1019a076208bc09701f601443b38023072206644f585010146321c3a987d1054e108452b40fb80a21d9c04b80230722066413f827d01f607544f98117149e14040e6411794c60a7c58040fb80a21d9c04b80230722066413f827d01f62bec5318517022d03ee0288767012e008c1c8819904fe03ec5274117846e27ca07dc51706e604a423b89f2812f025c26e834f0da6129c13f82e9066203ec0b6850103de13043a787530ef21f4403e811705ea19bc61381df06bd045e13382e904fe0cc405180970a02129c0f7820d0bce04b402840fb821a0ba204bc4e300a309fc133812f00a2129c04b80db80660ca204bc2c509c213f41748331021a07bc2f6820c80a3066413f8097033a014407d81a9016a081c15a8047097a0892028c19d012e09fc09784e1016e09f40bd81b700a2) (ReplayFast.packedGroup 6 0x25ec1b7848508ce271200bc06712c614641bb8017134601ac4dd894f06ae0c6413189cd12fe003c1028bdf065a26bc09384df030e19444e2406b802e268c03589cf00c625fa035c26300dd005e035806712c60b5400b89cf03aa0cdc4d7897b0a2e08dc4a7401780ce258c1bb8519002e01e44bd401780ce258c28c837705aa146c2598535129e08dc23b8017135d01e60948477129d01be38589cc80cf0b540cc89bb00ce01ae4e6803312fd019e275814b12fd018e5cd824480c3112417f405f829a3952029c97312da25144bb818f13050146150894a809327344ab80a91329004e22584050013004c00480490e6a0ca402481c900920144016822d094e0f82028c049066200b417482d509821d6441a8339001e0d5428083170022175c0d9404b85d20a641624049805a00cc6764009805a036c17484a30012069445487530fa20b54007838d023a041c16282a705e900c639481e68017002c25280d9140e012c25280d9022201244fc81d502121c2c15385e70fa6292c0188267206d012e1c681a48017046c0054049862204ac0b28230808704dc1e1403b83260c1a01cc01917f2050a017c10f042a1ddc0bf401f898e034415c401b89a23eb40cd40178242133c26884b31d75004e1c2866b0059004616a800f014e02dc003400b806600b2003c5d70cae18c42eb86570c421964224819d06fa081400384bb00663074610803900160abc1218e770d9e0b142728b9b062e0e443b680d518ba198c371830106b20d040f6833d00f9001e00380091c75002e1dc84bb04861424211400789460462000c1a5000e002c01b8267003600444fd810f003e2b340f587530f1a0004009835d154e005c0bb85e7206d004e0f8838302e2092c1a08013079500061aa81f107060a2c192828f052e2a9c00b866f00020aca00fc50702820d8400f81030de5007e01781408023006c008801f00662b3200fc00700362a1c4fd81d10ea61f440d28011006e007c553842f062a151425782aa803f001c0e887530fa206947a982a7054a0c0a00dc1a504de007c00d8011152600cc3858a90803f002c0b8803704ce07c400f828f0246337c0a08013075d007e0d2800b000e00dc3dd8a05155e0c4400b824915e9005e36f822280270e0c19586db0025001e005803704ce001c00b8ac5159a007c0f88141027a00be30780be803f00cc0084017800e09bc00b801f00662a4200fc0170f76002a00bc017000e00445708eb115e9005e003800b04ce052417a832903e20b4c0164007801600dc36f8007035e00b478a90a0800f108401b81d5000e2b12009c001045d002e005846d04d2004c744826d154600dc2908a430e162a92005c46d001615142598017006e002c2a284d11f59005e8a5846c801711b4290800b094a119c00b400b88da00dc13489fb0a42004c1c1826714862b3c017803b032e02f400f8ac30c1617d412686c300f21adc005401f8a2a11b413480131d122b3436980a511561d543a080f1003e108400b403b88da004c017826913f63a2456683550242010c0248ac3079a1d1a017c2670106039c07680e1097a00ec0178e2e809311b401b826913f6004c7448acd06aa091c0b18017021a0af4553404384d2004c3058037024204ec09a8247002e02bc0f981ff0122026a013c0271d8d00ee25e85d70ac610b41fa403784ce00dc10b801103e21a140cd403784ce11b400982690a3a12f42eb8037084217d481b81b5063619ec1ae829305ae0fdc0eb8224806f175c2b184970d9a06fc224823e806b0b74703402f8bae010c1fb848b061900ae05b81f10835009e762847d1d3d006e008843704d1005e562826d1535004e17c8aca8023087456540078e162b92001c0271c16000c787801302aa3d1a001c0271c16004c7a3815b02be3b7c79f800700060042003c0071e8601247a480131e8e11ec0294003800e3d0c0248f490eea3cbc2d380271c1601840098f4700063d041e787bd0f823f8c7ff9119082a3d3c22882c7003500460098f47004e382c0038f4300923d243ba8f2f0b4e01840018f41002e403423c8010802f001c7a180491e921dd479785a7004e382c03080131e8e000c7a0803700230f3c3de8fe322321afc7a7400780263d1c0138e0b00063d041b18cd100fe001c0ad815f1dbe3cfc0088e59081a03a400b401181ee012c197802b012641cc008818c802f009c70580131e8e000c7a0815f1e7e089c797815b1dbe001c03f8035002e403416d82f3087e3d443e587c90b4a3f8c40b83b1209612948a74017804e004c3b480038006009c705800700263d1c07480e31cb23a9c00b8050800701247a483dd1e86009c705806100263d1c0ad815f1dbe3cfc1138f2f0b4e00bc3e280030e62114401d8088805f009c705806120d9000e0138e0b00263d1c0af8f3f005e3d44179815b1dbe03dc03087bf0f821f1439d8fff0e62105404484790006051412b8181018e3a9a017c0131e8e009c705815b1dbe23a489e847b005e1f0472c8fff21d6114420a40538d723d42024c0530092009c70580131e8e0ee40ad82531dbd012602480538b7e009c00983f68093009c70580131e8e0124046805182b63b7a024c0271c16004c7a38f4f0ada01240af8f3e809301247a1807f004e382c0098f47044e3cbc02f859b0b8e1fe43ff87f51ffe1e6c0ad82db1dbe))) (q (q (ReplayFast.packedGroup 6 0x2c053809b05e60bb40cd801d8bae002401681970026047c2eb842d00de158c244864e8017008c079801d0006002405885d7006619a42c185850d0e162c1fb80750f0a066c7d6839100161c2c03c80b91479008e011801d0006002405885d70066001c0cd801b0722009423883d3058604c433d866900161c2c504400b9476002c50f402581160332011c0f30bae00cc004807d002601bc1408025206d007600e8003001202c4019819b1452289c5118171005a0e0c7d6809500260e445108515088a129401182d90232286464b80691e01008e5108033144e175c0048315051e029c366905f08a619a435580610062099c03789f3047a284a00ec94d12b200cc38589568007010c00e802301020284276800301a6066a017c365175d000e019800f0006014c81b84991292255c4a589510bce0d3c24a401d803a010c2eb803300120e44028807d012a02bc00984ed00ba26b44e189c1129a26f41aa802e80bb00a407680530c4201744ac4051871a00cc1c880510086175c004819b005a0254057806706122ff42db858e80a3010c2eb803300121b341848051005a00a40578391015a019e03389b912b20d240e389d8815b26b44a689c1137a0d540e340678e16255c4db89d7068e071a028c09b0cd20074021805100660e440cd85d70066003c07690370c42179c02e8241136e073c4b4405d9286073c4a54051803a010c019839113d226e44b584c90eba21344ac401d808600cc028805d005a00a4057801d12ae27044db89d7068e049406f401d80a20174004802d002602bc01480430066019c4e18959137227641a48365061e0494056801d072226ac133862b206e158c0df81b105ce1622033c70b00cd037e069839080cf00b40578029135a25344de8355130a1d3c3ea821501a6041a02ec0430bae00cc0cd838d001e0c8c0768053000603a481b862112b2255c4a589490f0e073c2f3875d020e20ac050854712a10146021803301e6017403380330722005c024819b0142014427e8271001e014c00190371292254424c84a880cf019c014804901be07ea02ec0f30086175c0198017009207ec02e802901bd01760cd801703f6017407680f500a1037e38580dd8ab62532013c26101be0f7c013826b01ca04fa013c0dd01d6009a06fc26107be0a6c12d80df0405017e178805e8087175c004809d000e024c03780430d9a417c2c785b707a21aba037c63901da08846004043861202740198043001e00a405f8393040a05141c88119007a002403d800901c2129403782911dad038652b8ae502c22ada02fc1ab00be37a2021c19b01a60024049809d00fa175c18d80e10c62150c04d86af02160a4c08180b507aa010c1fb88d90b8610ac62a819680870a54021835d01f1040e0048093013a175c621842d052a1daa070c19b000e135c2eb80090ac6193c60080e10502084410c860503220f4c2fd833281f30a0413940f7881e03e2055c009015503ce004809280cb1114087817909f60192078c49b16ea049c53d40db81b62b02077c41d0e0902264ba894500da25e2040c0890102004a076c00f0cad03a6029894281cf13844bf40e3833e08ca070cc570131036e3858abe81b307ec385813880f328843858a34800701e400140d58582000a01fc03f000503461278002819f464400140cb82fa000a064c1a90005031e08a8002817f0aec00140238046000a05ad1a5000502c60f48002815f119c00140ab8882000a054c1d3000500160028002814f125c00140a187ce000a04ec4210005026e12880028133452c001408f811e000a04bc1a7000502562fa8002812708ac001408b9076000a044c51b00050206258800280fb1474001404b8a06000a01bc51f000500b629080028053066400140138a6a000a008c5070005002625e8002800f0284001c2d5009600b401b80331736004c04b8391033a002403e82e9058a21943a78837042e175c19c8657000618841cb8be304f5000e17480a3005a00dc162810d002600a404b8011000e40dc2eb8401012a20b420f80031de63be40dc81bb0596412a03ec0d500120672009c013005a124401b4013805a00dc04b9037005a035401b82c505d221943a7883709b206741be818106aa140436981c306b2025c1c685e70bf618140bb80ab0096041c2eb87dd0cae06d4318862100260abc17a40138db605b43488663068207b4009828d0f2e301414e401387fe004c28a84690df9012e272819c806f06bc0408037005a035403e804a810300240d1407d80fa0da41b383650026070478a83be80fb11d4004846e80f7020c17780ed002901ce03980e101c63bd2039ce9301da3a3a01ac0351c0501b622284a5086901ae0b5826d1699014e4bf82d500f201cc007803300a60b5425e85d7206e179c035831709220964367406b936226840bb89b680a70b54210806b00a603bc4bf803314ae27644eb836f024e1e1c28c81870eba12643a882fb00d901ce21082d480a70b540cc806b00e6014c17d897e80a70b6c029895a80f3003c18c84bd08a6093a039c2d508b201ac039801709fe01e40fe407392c226a403989aa80f319bc4c0406f8256129476b406b80d60b540cc895a80d70cdc4bd836f00d6005c27f8c8b12e101ae1bf8205001e25fa00bc2d500ce258c03589bb129e005c4e7851f016227340ea8337135e) (ReplayFast.packedGroup 6 0x3bc0128a9705ed010e002803500761514004809304c600cc01c801d006e0d1c3a887a9005e036c06186690d120124001403b8012024c1318033000a0cdc2178039006e0d1c3a887a9003a00bc06d401d803a1c2c01d403583e20e1c0e580d7006a010c05481410c82051a021cfe9000a005201ac0d70191004e01a8012804b01c4012400380060152010c0030099003e00780208083000c607403f89c2008201dc00300d500e600184ee806f1d94010403584de0082018c0a5004100b6001861a8057000c557402980062892013c0030509007601080030039008e13285d50d0e0042010c00312fd00660c58410802f1294032401580060f2a009c003151d004600486ce801b00242c7400b8272037400b40058012002c0018319062e02740138029073a04640028013001a205400a897e801b01f4009800500160e64004839d005202ac18b809d004e003404a80030632025c05a801103c20002008c5b3059200440fa8644802701f4002800900160c6404e8119073a00a404a800313321fdc4bf84b900a1001603e800b072600241ce8095062e004c002802a802701f40058393073200241ce802901560c5c04e8027001a02540018319002207c41058057010d00461c88119002212e424d8e36801b027401480be801701f4057807d0012004c3678095001607dc046915107ed002e03e800900261b3404a800d00460034010807d0012004c36780190b0a02543fb81e30015006603e802d001202543fb8019000e004c36686cf000602141ab8029035a016414182290062032a016c009008e10ac40e80750169006603e800900261b3404a800d0032008e08080290046429c24983f080330034010807d0012025400986cf03c6000c00383890c3602dc005c0330552007c00c815d02ae014c0054013801a004c013c029017e008a010c0290fd1004e03e802d00120254001802902020f943fb80ab007e00840098389102a009a016c07d001202540638033000625fc193802d0041003603e800d005202bc05f401981c6007a006c009012600340018034801b00a40068009016e00641c480410f0a0ac408040358052003401a8020804f00241c88033004e25fc09480a5006e030450a403780863a8201ac03312fe00b60528a04804f00cc07480a513e10086004802d006a008401384f102ae054c6f4403582a2053c73e402d80123954728815f02ba37740108027813a2362010ce3d1c6e055c72140138722186c008849f08be04a472a8e3702ba3942008c0e70065003603e80090126000c04e80210156025c00880131efa0032010c07d0012024c03b814300420e2404e80ab0c360044006c00900720ab400983c300660aa400f815f0019004e00485d50d9e162c1fb401187560d2a006cc6101ee37ac07d8e1880030024000801106320c5c1ce8beb001200a4001801312fe03c403d8015001a00d2009c09d023100460088001033600241fb83ad000600b40558013015e0354277897f00aa13b4019810f115a1d4c3e8805b17d61512008c00900020fd4008803b0335004601b80af04aa0cdc0018009063200a41ce8f31023210b44bf80f100f600d2000c00900060004047833704aa0e44008802901e2009a008c001066e002401b82550336027c1c580bb085a11c415f40018012004420c8011062a0c5c041800306121514022802d070602ac05780d509de12e43f2897f00aa00cc05280bd0002129408940458472004602280078022001a022c05f07220174013809d0006020c1848055094a059c3a287470faa1d4402782151579009e00480b100060c641ce83ab101a009c3fb8785103e2eac03a84b90545009e4bf83ab101a018425c804b008a033c40e802680c33b5476680eb1c6d017e00480b1080d0176041800306120e4424d802d005202bc06a897f09de015401980a5094a043c2e4405b888a129422e4053881e1034794404f97662e5c4c68a4a809b2e545128811170d012621482aa80870bf40ae81571d1500c62ee8030801b066c002c09101e60034059804f009203cc0148999016e09e4014807d016e00644cc804306b203fc002903d009a0e242be82b70412185413b8fb700b61f7a00ac01505de03ac02f405180e60c2a024c00907ed010e05b8133133100ee24680ba8067000c56b400f81b2003a018c585047d009603f83f4804700a40a2401d84da2d3a007c049001e13840518a32801f01242708b18801738fc2058e468007018c001800f001202c40cd83830016029c04d81310d560bcc00e400b8012000c007819b005a004c26a838302e2175c018800b062a0a3c33d86cd00c21aac294806f0501002e01885d70012000c007800b033600b404a80af0b0619a400984ed006602c47d683910706021434783090aba0a5c037846500760484012808307ee0eb4044800100461114252819504262a9a012c003001e002c0cd802d015e002400984ed006602c47d68391012a0094000849909d2178c2528213138100c62eb80090006003c005819b005a025405785830cd2004c276803301623eb41c883830b0a1a1c2bf858b206e10b41fb806f04ce1f940418121004b009422284a5048e06541a38aa6804b13a4011cac500462e7c5a08b65014a0d9c26240238e160dac22a8b62801f003c18b9037014e1614068400b813a000c01185510a9a)) (q (ReplayFast.packedGroup 3 0x78416f8001004a03bc17b80fd001a00443348020801b1a1c0e291028003027400480930fca0004216800c803f151425280ef083a14f40598e43021e00a200cc0190191005600280070029006e00d801d800a066a00dc0090126001401a8023003e027408c8099000e00cc01c801d000600f40188037068e1d443d4802f01b6006c2a284a500da3c0477b8e430816086c782401f813a05d41c582650baa09540048093018a00cc05d833700460044020858b0d6a310c2c1809f11062fe400f831100550046002838b04ca175412a831b0021008e01a800906ba00ec021838b04aa008c0ba82650d6a1ae40e2809d0002) (q (ReplayFast.packedGroup 2 0x1c0198093005a02dc01f8e731cea12941c740018012024c00280110a8a001c05b802d0066002c0cd800301760e2c12a8fe903c2009c13480011cea007c1c740038012001c00280030072129421880168023007400480b100310036004801d0036001404e8007016200642a2801501760e2c12a81750d3a) (ReplayFast.packedGroup 1 0x9d001a001c0048093006600b400080050162066c05b8019001e000c2a24001800200240498005066e3fa42a28013004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31922 : (runProg 6 (evenMask 217) (s31922,get4 s31922 0) p31922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h56 h64 h72 h76 h78 h80 h84 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1107,Z1107⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨Z2771,Z6761,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z130 65),(R Z4166 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5308 u56 56),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2209,Z6184,Z2209,Z2209⟩,⟨(R u124 Z2984 124),Z6994,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4442,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,Z5430,Z1409,Z1409⟩,⟨(R u45 Z2339 45),Z6424,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3259 u128 128),(R Z7265 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,(R (R (R Z4797 u20 20) u72 72) u84 84),Z724,Z724⟩,⟨(R u93 Z1590 93),(R Z5721 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z6580,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,(R Z7543 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,(R Z5139 u78 78),Z1142,Z1142⟩,⟨(R Z1971 u104 104),Z6056,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2787,Z6884,Z2787,Z2787⟩⟩,⟨⟨Z256,Z4246,Z256,Z256⟩,⟨Z1315,(R (R (R Z5336 u20 20) u56 56) u84 84),Z1315,Z1315⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,⟨(R u124 Z3029 124),Z7061,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z512,(R Z4538 u56 56),Z512,Z512⟩,⟨(R u29 Z1483 29),Z5498,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),(R Z6462 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4826 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5803 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6616 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3594,Z7725,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3887,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R Z5182 u78 78),Z1177,Z1177⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6088,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,⟨(R u103 Z2832 103),(R Z6909 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z308,(R (R Z4296 u20 20) u84 84),Z308,Z308⟩,⟨Z1345,(R (R Z5362 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z6264 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3094 124),Z7111,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4730,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1499 93),Z5571,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z6498,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3395,Z7502,Z3395,Z3395⟩⟩,⟨⟨(R Z907 u20 20),(R Z4857 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,(R Z5864 u56 56),Z1756,Z1756⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6668,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4030 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1198,(R (R Z5207 u20 20) u84 84),Z1198,Z1198⟩,⟨Z2161,Z6134,Z2161,Z2161⟩,⟨(R u113 Z2933 113),(R Z6951 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,(R Z4356 u56 56),Z359,Z359⟩,⟨Z1370,(R (R (R Z5399 u20 20) u56 56) u84 84),Z1370,Z1370⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),Z7204,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4771 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5634 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2517 113),Z6542,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7523 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z980,(R Z4896 u72 72),Z980,Z980⟩,⟨(R u100 Z1852 100),Z5980,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2719 113),Z6719,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3818,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1114,Z1114⟩,⟨Z1931,Z6022,Z1931,Z1931⟩,⟨Z2775,Z6772,Z2775,Z2775⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4182 u78 78),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5318 u20 20) u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2223,Z6192,Z2223,Z2223⟩,⟨(R u124 Z2988 124),Z7029,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z463 12),Z4462,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1413,(R Z5439 u56 56),Z1413,Z1413⟩,⟨(R u109 Z2360 109),Z6432,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3267 64),Z7276,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4801 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),Z5736,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,Z7548,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,(R Z5147 u78 78),Z1146,Z1146⟩,⟨Z1975,Z6064,Z1975,Z1975⟩,⟨Z2815,Z6889,Z2815,Z2815⟩⟩,⟨⟨Z267,(R (R Z4256 u20 20) u84 84),Z267,Z267⟩,⟨Z1323,(R (R Z5343 u20 20) u84 84),Z1323,Z1323⟩,⟨(R u12 Z2255 12),Z6224,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u124 Z3033 124),Z7084,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4608 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1487 93),(R Z5505 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6470,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3351,Z7357,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5813 u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z7789,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5188 u56 56) u78 78),Z1181,Z1181⟩,⟨(R u109 Z2115 109),Z6096,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2870,Z6913,Z2870,Z2870⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4306 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,(R (R Z5368 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z6278,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7165,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4755 u72 72) u78 78),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1504 29),Z5579,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2499 49),Z6508,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,Z7506,Z3434,Z3434⟩⟩,⟨⟨(R Z930 u84 84),(R Z4871 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5907,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6680,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4046 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R Z5218 u56 56),Z1203,Z1203⟩,⟨Z2176,Z6142,Z2176,Z2176⟩,⟨Z2946,Z6955,Z2946,Z2946⟩⟩,⟨⟨Z366,Z4368,Z366,Z366⟩,⟨Z1391,(R (R (R Z5404 u20 20) u56 56) u84 84),Z1391,Z1391⟩,⟨(R u109 Z2326 109),Z6390,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,Z7208,Z3201,Z3201⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4782 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1556 29),Z5645,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,Z6552,Z2522,Z2522⟩,⟨Z3491,Z7527,Z3491,Z3491⟩⟩,⟨⟨(R Z986 u84 84),(R Z4903 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1859 100),Z5988,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2742,Z6724,Z2742,Z2742⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z5101 u78 78),Z1125,Z1125⟩,⟨Z1941,Z6035,Z1941,Z1941⟩,⟨Z2779,Z6822,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),Z4194,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z6200,Z2233,Z2233⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),Z4486,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1425 12),Z5474,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2385 45),Z6440,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z7310,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4808 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1627 u16 16),Z5742,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2574,Z6596,Z2574,Z2574⟩,⟨Z3570,Z7559,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1155,(R (R Z5161 u56 56) u78 78),Z1155,Z1155⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6072 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2819 103),Z6894,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4266 u20 20) u84 84),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1330,(R (R Z5350 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u100 Z2273 100),Z6244,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3080 124),Z7088,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z531,Z4670,Z531,Z531⟩,⟨(R u93 Z1491 93),Z5526,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 Z2452 64),Z6478,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3359,Z7490,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u36 36),(R Z5848 u56 56),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3994 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,(R (R Z5194 u20 20) u84 84),Z1187,Z1187⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨(R Z2888 u128 128),Z6921,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z340,Z4316,Z340,Z340⟩,⟨Z1355,(R (R Z5383 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u109 Z2314 109),Z6354,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7178,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4761 u72 72) u78 78),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1508 29),Z5586,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6516,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7510,Z3452,Z3452⟩⟩,⟨⟨Z934,(R Z4883 u72 72),Z934,Z934⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5956,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6684,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4130 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5253,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2183,Z6152,Z2183,Z2183⟩,⟨(R Z2967 u60 60),(R Z6974 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4394,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1395,(R (R Z5410 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z6408,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z7213,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4786 u20 20) u72 72) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),Z5661,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2526 49),Z6560,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3500,Z7533,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5069 u56 56) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5996,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2756 u56 56),Z6736,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3852,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1136,(R Z5116 u78 78),Z1136,Z1136⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨Z2783,Z6843,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z4218,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z5331 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2238,Z6206,Z2238,Z2238⟩,⟨(R Z3021 u60 60),Z7056,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4506,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u124 Z1452 124),Z5479,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2398 45),Z6454,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,Z7314,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z813 80),(R Z4817 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1644 80),Z5796,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2578 49),(R Z6608 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z7680,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5174 u56 56) u78 78),Z1167,Z1167⟩,⟨(R u103 Z2029 103),Z6080,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2823 103),Z6903,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4286 u20 20) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1337,(R (R Z5357 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u124 Z2280 124),Z6256,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3087 124),Z7092,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z554,(R Z4696 u56 56),Z554,Z554⟩,⟨(R u93 Z1495 93),Z5540,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),Z6486,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3384,Z7494,Z3384,Z3384⟩⟩,⟨⟨Z900,(R Z4848 u72 72),Z900,Z900⟩,⟨(R u100 Z1749 100),Z5856,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2616 113),Z6658,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4006 u72 72),Z88,Z88⟩,⟨Z1194,(R (R Z5202 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2152,Z6124,Z2152,Z2152⟩,⟨(R (R Z2892 u104 104) u128 128),Z6947,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z4336,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1359,(R (R Z5388 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u109 Z2318 109),Z6366,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7182,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4767 u72 72) u78 78),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),Z5618,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6534,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7515,Z3458,Z3458⟩⟩,⟨⟨(R Z959 u20 20),(R Z4888 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),Z5964,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2681,Z6713,Z2681,Z2681⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4142 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1229,Z5292,Z1229,Z1229⟩,⟨Z2189,Z6170,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6982,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5417 u20 20) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2335 45),Z6416,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3228,Z7232,Z3228,Z3228⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4792 u20 20) u72 72) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),Z5700,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),(R Z6572 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3527,(R Z7539 u104 104),Z3527,Z3527⟩⟩,⟨⟨Z1091,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6006,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6752,Z2763,Z2763⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1108,Z1108⟩,⟨Z1925,Z6016,Z1925,Z1925⟩,⟨Z2772,Z6767,Z2772,Z2772⟩⟩,⟨⟨Z141,(R Z4170 u78 78),Z141,Z141⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2211,Z6186,Z2211,Z2211⟩,⟨(R u124 Z2985 124),(R Z7001 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z455,Z4446,Z455,Z455⟩,⟨Z1410,Z5434,Z1410,Z1410⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3260 u128 128),(R Z7267 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4798 u20 20) u72 72) u84 84),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1591 93),Z5723,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z6582,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,(R Z7544 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,(R Z5141 u78 78),Z1143,Z1143⟩,⟨(R Z1972 u104 104),Z6058,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6885,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z261,Z4250,Z261,Z261⟩,⟨Z1316,(R (R Z5338 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2243,Z6216,Z2243,Z2243⟩,⟨(R u124 Z3030 124),Z7062,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4546,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1484 93),(R Z5499 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6464 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,(R Z7335 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4829 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5806,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),(R Z6620 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,(R Z7741 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3889,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1178,(R (R Z5183 u56 56) u78 78),Z1178,Z1178⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),Z6090,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,⟨(R u103 Z2833 103),Z6910,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z314,(R (R (R Z4297 u20 20) u56 56) u84 84),Z314,Z314⟩,⟨Z1347,(R (R Z5364 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u45 Z2300 45),Z6270,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3098 124),(R Z7120 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4751 u72 72) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,(R Z5573 u56 56),Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z6500,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3427,Z7503,Z3427,Z3427⟩⟩,⟨⟨Z926,(R Z4858 u72 72),Z926,Z926⟩,⟨Z1763,(R Z5865 u56 56),Z1763,Z1763⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6674,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4034 u56 56) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨Z2166,Z6136,Z2166,Z2166⟩,⟨(R u113 Z2934 113),Z6952,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z360,Z4362,Z360,Z360⟩,⟨Z1380,(R (R Z5401 u20 20) u84 84),Z1380,Z1380⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3171 64),Z7205,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4775 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1553,Z5636,Z1553,Z1553⟩,⟨(R u113 Z2518 113),Z6546,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,Z7524,Z3465,Z3465⟩⟩,⟨⟨(R Z983 u84 84),(R Z4897 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1853 100),Z5982,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2720 113),Z6720,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3821,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1116,(R Z5091 u78 78),Z1116,Z1116⟩,⟨Z1936,Z6024,Z1936,Z1936⟩,⟨Z2776,Z6794,Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4186 u78 78),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1254,(R (R Z5320 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2224,Z6194,Z2224,Z2224⟩,⟨Z2990,Z7037,Z2990,Z2990⟩⟩,⟨⟨Z466,Z4466,Z466,Z466⟩,⟨Z1414,Z5442,Z1414,Z1414⟩,⟨(R u109 Z2361 109),Z6434,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3268 64),Z7285,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4802 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),Z5738,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),Z6590,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z7550,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R Z5158 u78 78),Z1147,Z1147⟩,⟨(R Z1976 u104 104),Z6066,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2816 103),Z6890,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z270,(R (R Z4258 u20 20) u84 84),Z270,Z270⟩,⟨Z1327,(R (R Z5345 u20 20) u84 84),Z1327,Z1327⟩,⟨(R (R Z2263 u36 36) u60 60),Z6228,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 Z3034 124),Z7085,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4618,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1488 93),Z5508,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6472,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3352,(R Z7370 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5838,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),Z6632,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R Z7798 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,(R (R Z5189 u56 56) u78 78),Z1183,Z1183⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z6915,Z2873,Z2873⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4308 u20 20) u84 84),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1352,(R (R (R Z5369 u20 20) u56 56) u84 84),Z1352,Z1352⟩,⟨(R u45 Z2308 45),Z6282,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3102 124),Z7174,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z564,(R (R Z4756 u72 72) u78 78),Z564,Z564⟩,⟨(R u29 Z1505 29),Z5580,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4872 u56 56) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5922 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6681,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4122 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1204,Z5229,Z1204,Z1204⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨Z2952,Z6956,Z2952,Z2952⟩⟩,⟨⟨Z369,Z4370,Z369,Z369⟩,⟨Z1392,(R (R Z5406 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3205 u128 128),Z7209,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z618,(R Z4783 u72 72),Z618,Z618⟩,⟨(R u29 Z1557 29),(R Z5648 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2523 49),Z6554,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3495,Z7529,Z3495,Z3495⟩⟩,⟨⟨Z988,(R (R (R Z5057 u20 20) u78 78) u84 84),Z988,Z988⟩,⟨(R u100 Z1860 100),Z5990,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2743,Z6726,Z2743,Z2743⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5104 u78 78),Z1133,Z1133⟩,⟨Z1943,Z6036,Z1943,Z1943⟩,⟨Z2780,(R Z6831 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z226 65),Z4198,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R Z6202 u104 104),Z2235,Z2235⟩,⟨Z3015,(R Z7045 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z478,Z4490,Z478,Z478⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨(R u45 Z2386 45),Z6442,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R Z3288 u56 56) 64),Z7311,(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4809 u56 56) u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1638 80),(R Z5743 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2575,(R Z6602 u104 104),Z2575,Z2575⟩,⟨Z3572,Z7625,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1158,(R Z5163 u78 78),Z1158,Z1158⟩,⟨(R (R u103 Z2026 103) u104 104),Z6074,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2820,Z6895,Z2820,Z2820⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4270 u20 20) u84 84),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1332,(R (R Z5351 u20 20) u84 84),Z1332,Z1332⟩,⟨(R u124 Z2274 124),Z6246,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z7089,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z538,(R Z4678 u56 56),Z538,Z538⟩,⟨(R u93 Z1492 93),Z5527,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),Z6480,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z7491,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),(R Z5849 u56 56),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2613 113),Z6648,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,Z7844,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1190,(R (R Z5196 u20 20) u84 84),Z1190,Z1190⟩,⟨Z2144,Z6116,Z2144,Z2144⟩,⟨(R Z2889 u104 104),(R Z6924 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u103 Z344 103),Z4318,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1356,(R (R Z5384 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u109 Z2315 109),Z6356,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7179,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4763 u72 72) u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1509 29),Z5589,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6518,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7512,Z3454,Z3454⟩⟩,⟨⟨Z936,(R Z4884 u72 72),Z936,Z936⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5958,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u124 Z2665 124),Z6690,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4132 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5254 u56 56),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2184,Z6154,Z2184,Z2184⟩,⟨(R Z2968 u60 60),Z6975,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z406,Z4402,Z406,Z406⟩,⟨Z1396,(R (R Z5411 u20 20) u84 84),Z1396,Z1396⟩,⟨(R u45 Z2332 45),Z6410,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z7228,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4787 u20 20) u72 72) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5676 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),Z6562,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,Z7534,Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5073 u20 20) u78 78) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5998 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2757 u56 56),Z6737,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,(R Z5122 u78 78),Z1137,Z1137⟩,⟨Z1967,Z6052,Z1967,Z1967⟩,⟨Z2784,(R Z6856 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z244,Z4226,Z244,Z244⟩,⟨Z1307,(R (R Z5333 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2239,Z6208,Z2239,Z2239⟩,⟨(R Z3023 u60 60),Z7057,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4510,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5480,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2409 109),Z6456,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7315,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R (R Z4822 u56 56) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1646 80),Z5797,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2579 49),(R Z6610 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R Z7689 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1169,(R Z5176 u78 78),Z1169,Z1169⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨(R u103 Z2827 103),Z6905,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4288 u20 20) u84 84),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1341,(R (R Z5358 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6258,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3088 124),Z7093,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z555,Z4706,Z555,Z555⟩,⟨(R u93 Z1496 93),Z5541,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z6488,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3385,Z7495,Z3385,Z3385⟩⟩,⟨⟨Z901,(R Z4850 u72 72),Z901,Z901⟩,⟨(R u100 Z1750 100),(R Z5858 u56 56),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4013 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1195,(R (R Z5203 u20 20) u84 84),Z1195,Z1195⟩,⟨Z2156,Z6126,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6948,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,Z4342,Z354,Z354⟩,⟨Z1360,(R (R Z5389 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2319 109),Z6368,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7185,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4768 u20 20) u72 72) u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1530 93),Z5619,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2514 113),Z6536,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,Z7516,Z3460,Z3460⟩⟩,⟨⟨(R Z960 u20 20),(R Z4889 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1846 100),Z5966,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2682 49),Z6714,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4146 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1231,(R Z5299 u56 56),Z1231,Z1231⟩,⟨Z2197,Z6172,Z2197,Z2197⟩,⟨(R u124 Z2976 124),(R Z6984 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5419,Z1406,Z1406⟩,⟨(R u45 Z2336 45),(R Z6418 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3229,Z7241,Z3229,Z3229⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4793 u20 20) u72 72) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),Z5701,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6574,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R Z7540 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z1095,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z6008,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6753,Z2764,Z2764⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1111,(R (R (R (R Z5084 u20 20) u56 56) u78 78) u84 84),Z1111,Z1111⟩,⟨Z1927,Z6018,Z1927,Z1927⟩,⟨Z2773,Z6768,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z146 12),(R Z4172 u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R Z1251 u72 72),(R (R Z5314 u20 20) u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2212,Z6188,Z2212,Z2212⟩,⟨(R u124 Z2986 124),(R Z7009 u104 104),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1411,Z5436,Z1411,Z1411⟩,⟨(R u109 Z2357 109),Z6428,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3261 u128 128),Z7273,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4799 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),Z5724,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2553 113),Z6584,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,Z7546,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R (R Z5144 u56 56) u78 78),Z1144,Z1144⟩,⟨(R Z1973 u104 104),Z6060,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2811 u39 39) u56 56),Z6887,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z262,(R (R Z4253 u20 20) u84 84),Z262,Z262⟩,⟨Z1321,(R (R Z5339 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u12 Z2246 12),Z6218,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u124 Z3031 124),Z7082,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4594,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),Z6466,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3337,Z7336,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4831 u72 72),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5809,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6622 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3596,Z7749,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3890,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1179,(R Z5185 u78 78),Z1179,Z1179⟩,⟨(R u45 Z2084 45),Z6092,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6911,Z2835,Z2835⟩⟩,⟨⟨Z321,(R (R (R Z4298 u20 20) u56 56) u84 84),Z321,Z321⟩,⟨Z1348,(R (R Z5366 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u45 Z2302 45),Z6274,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7137 u104 104),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R (R Z4752 u20 20) u72 72) u78 78) u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),Z5576,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R Z6502 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3432,(R Z7504 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z927,(R Z4869 u72 72),Z927,Z927⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6676,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4036 u56 56) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z5213,Z1200,Z1200⟩,⟨Z2171,(R Z6138 u104 104),Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z6953,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z363,Z4364,Z363,Z363⟩,⟨Z1383,(R (R Z5402 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6382,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z7206,Z3176,Z3176⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4779 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5637,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),Z6548,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,Z7525,Z3488,Z3488⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4899 u56 56) u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1854 100),Z5984,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2731,Z6721,Z2731,Z2731⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z5093 u78 78),Z1119,Z1119⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨Z2777,(R Z6798 u104 104),Z2777,Z2777⟩⟩,⟨⟨Z194,(R (R Z4190 u20 20) u84 84),Z194,Z194⟩,⟨(R u29 Z1255 29),(R (R Z5322 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2225,Z6196,Z2225,Z2225⟩,⟨Z2991,Z7039,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z471 12),Z4470,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1416 12),Z5449,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2363 109),Z6436,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3274 64),Z7307,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4804 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1606,(R Z5739 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨Z1148,(R Z5159 u78 78),Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z6068,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2817,Z6892,Z2817,Z2817⟩⟩,⟨⟨Z283,(R (R Z4260 u20 20) u84 84),Z283,Z283⟩,⟨Z1328,(R (R Z5347 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u100 Z2270 100),Z6238,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u124 Z3035 124),Z7086,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z524,Z4652,Z524,Z524⟩,⟨(R u93 Z1489 93),Z5510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6474,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4838 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5839 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7810 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3991 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R Z5192 u78 78),Z1184,Z1184⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,Z6918,Z2879,Z2879⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4310 u20 20) u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,(R (R Z5371 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z6286,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7176,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4757 u72 72) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1506 29),(R Z5582 u56 56),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),Z6512,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,Z7508,Z3437,Z3437⟩⟩,⟨⟨(R Z932 u84 84),(R Z4874 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1789 u36 36),Z5935,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u124 Z2659 124),Z6682,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4126 u20 20) u78 78) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,Z5230,Z1209,Z1209⟩,⟨Z2178,Z6148,Z2178,Z2178⟩,⟨Z2953,Z6957,Z2953,Z2953⟩⟩,⟨⟨Z372,Z4374,Z372,Z372⟩,⟨Z1393,(R (R Z5407 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7210,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4784 u20 20) u72 72) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5649 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),Z6556,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7531 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z1042,(R Z5058 u78 78),Z1042,Z1042⟩,⟨(R u100 Z1864 100),Z5992,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2754,Z6731,Z2754,Z2754⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z5111 u56 56) u78 78),Z1134,Z1134⟩,⟨Z1948,Z6038,Z1948,Z1948⟩,⟨Z2781,Z6832,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,(R Z6204 u104 104),Z2236,Z2236⟩,⟨Z3018,Z7054,Z3018,Z3018⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4494,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u124 Z1443 124),Z5476,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2394 45),Z6450,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7312 u104 104),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨Z767,(R Z4811 u72 72),Z767,Z767⟩,⟨(R u80 Z1640 80),(R Z5748 u56 56),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2576 49),(R Z6604 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R Z7652 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1160,(R Z5164 u78 78),Z1160,Z1160⟩,⟨(R (R u103 Z2027 103) u104 104),Z6076,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6896,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4277 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1335,(R (R Z5354 u20 20) u84 84),Z1335,Z1335⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6248,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3082 124),Z7090,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z550,Z4686,Z550,Z550⟩,⟨(R u93 Z1493 93),Z5530,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6482,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3375,Z7492,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4845 u56 56) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u36 36),(R Z5853 u56 56),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2614 113),Z6654,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3637,Z7846,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,(R (R Z5199 u20 20) u84 84),Z1192,Z1192⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨(R (R Z2890 u104 104) u128 128),Z6925,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z4322,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,(R (R Z5385 u20 20) u84 84),Z1357,Z1357⟩,⟨(R u109 Z2316 109),Z6358,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7180 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z574 12),(R (R (R Z4764 u56 56) u72 72) u78 78),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1510 29),Z5599,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),Z6520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7513,Z3455,Z3455⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4885 u56 56) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5960,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6696,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4134 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5279,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2185,Z6156,Z2185,Z2185⟩,⟨(R Z2970 u60 60),Z6977,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4406 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R (R Z5413 u20 20) u56 56) u84 84),Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3211,(R Z7230 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4788 u20 20) u72 72) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5694 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),Z6564,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3505,Z7536,Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5074 u20 20) u78 78) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6000 u104 104),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2760 u56 56),(R Z6740 u104 104),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3855,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,(R (R Z5123 u56 56) u78 78),Z1138,Z1138⟩,⟨Z1968,Z6053,Z1968,Z1968⟩,⟨Z2785,(R Z6858 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z247,Z4234,Z247,Z247⟩,⟨Z1309,(R (R Z5334 u20 20) u84 84),Z1309,Z1309⟩,⟨Z2240,Z6210,Z2240,Z2240⟩,⟨(R u124 Z3026 124),Z7059,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4526,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1473 29),(R Z5490 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6458,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3320,Z7316,Z3320,Z3320⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4824 u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1649 80),(R Z5798 u56 56),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2586 49),(R Z6612 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,Z7692,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,(R Z5177 u78 78),Z1172,Z1172⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),Z6084,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,⟨(R u103 Z2829 103),Z6906,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z300,(R (R Z4292 u20 20) u84 84),Z300,Z300⟩,⟨Z1342,(R (R (R Z5359 u20 20) u56 56) u84 84),Z1342,Z1342⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6260,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3092 124),Z7109,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z556,(R Z4714 u56 56),Z556,Z556⟩,⟨(R u93 Z1497 93),Z5553,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),Z6494,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3392,Z7496,Z3392,Z3392⟩⟩,⟨⟨(R Z904 u20 20),(R Z4852 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u100 Z1751 100),(R Z5859 u56 56),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2626,Z6662,Z2626,Z2626⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4016 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1196,(R (R (R Z5204 u20 20) u56 56) u84 84),Z1196,Z1196⟩,⟨Z2158,Z6130,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6949,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z356,Z4350,Z356,Z356⟩,⟨Z1368,(R (R Z5397 u20 20) u84 84),Z1368,Z1368⟩,⟨(R u109 Z2320 109),(R Z6370 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7202,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4769 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1531 93),(R Z5621 u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2515 113),(R Z6538 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,Z7518,Z3462,Z3462⟩⟩,⟨⟨Z962,(R (R Z4890 u56 56) u72 72),Z962,Z962⟩,⟨(R u100 Z1847 100),Z5974,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2708 113),Z6715,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1236,Z5305,Z1236,Z1236⟩,⟨Z2198,Z6178,Z2198,Z2198⟩,⟨Z2979,Z6985,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5422,Z1407,Z1407⟩,⟨(R u45 Z2337 45),(R Z6420 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7245,Z3237,Z3237⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4794 u20 20) u72 72) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5703 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2549 113),Z6576,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3533,(R Z7541 u104 104),Z3533,Z3533⟩⟩,⟨⟨Z1096,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z6010,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,(R Z6756 u104 104),Z2768,Z2768⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3813,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1112,(R (R (R Z5086 u20 20) u78 78) u84 84),Z1112,Z1112⟩,⟨Z1930,Z6020,Z1930,Z1930⟩,⟨Z2774,(R Z6771 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z4174 u56 56) u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5316 u20 20) u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2220,Z6190,Z2220,Z2220⟩,⟨(R u124 Z2987 124),Z7017,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4454 u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1412,Z5438,Z1412,Z1412⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,Z7275,Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),(R Z4800 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5734 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3546,Z7547,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,(R Z5146 u78 78),Z1145,Z1145⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2812 u39 39) u56 56),Z6888,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z263,(R (R Z4254 u20 20) u84 84),Z263,Z263⟩,⟨Z1322,(R (R Z5341 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u12 Z2249 12),Z6220,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3032 124),Z7083,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4604,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),Z6468,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z7346,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4834 u56 56) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5812 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6624 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7761,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3986 u20 20) u72 72) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R Z5186 u78 78),Z1180,Z1180⟩,⟨(R u109 Z2110 109),Z6094,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2867,Z6912,Z2867,Z2867⟩⟩,⟨⟨(R Z322 u39 39),(R (R (R Z4300 u20 20) u56 56) u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1349,(R (R Z5367 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u45 Z2303 45),Z6276,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z7145 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4753 u72 72) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5577 u56 56),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2498 49),(R Z6504 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3433,Z7505,Z3433,Z3433⟩⟩,⟨⟨Z928,(R Z4870 u72 72),Z928,Z928⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5871 u56 56),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6678,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4042 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨Z2175,(R Z6140 u104 104),Z2175,Z2175⟩,⟨Z2942,Z6954,Z2942,Z2942⟩⟩,⟨⟨Z365,Z4366,Z365,Z365⟩,⟨Z1388,(R (R Z5403 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u109 Z2325 109),Z6386,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3183,(R Z7207 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4780 u56 56) u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1555 29),Z5642,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),Z6550,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,Z7526,Z3489,Z3489⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4900 u56 56) u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1858 100),Z5986,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2734,(R Z6723 u104 104),Z2734,Z2734⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,(R (R Z5098 u56 56) u78 78),Z1124,Z1124⟩,⟨Z1940,Z6034,Z1940,Z1940⟩,⟨Z2778,(R Z6821 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4192 u20 20) u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z5323 u20 20) u56 56) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,Z6198,Z2230,Z2230⟩,⟨Z2997,Z7041,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z472 12),Z4478,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1419 12),Z5455,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2383 45),Z6438,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3280 64),Z7308,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4806 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u64 Z1624 64),Z5741,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2558 113),Z6594,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,Z7553,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,(R Z5160 u78 78),Z1154,Z1154⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6070 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2818,(R Z6893 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z292,(R (R Z4262 u20 20) u84 84),Z292,Z292⟩,⟨Z1329,(R (R (R Z5348 u20 20) u56 56) u84 84),Z1329,Z1329⟩,⟨(R u124 Z2271 124),Z6242,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3051,(R Z7087 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z528,Z4666,Z528,Z528⟩,⟨(R u93 Z1490 93),(R Z5517 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩,⟨Z3357,Z7489,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1733 u36 36),Z5846,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7825,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5193 u20 20) u84 84),Z1186,Z1186⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R (R Z2887 u104 104) u128 128),Z6920,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z326 u39 39),Z4314,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1354,(R (R Z5372 u20 20) u84 84),Z1354,Z1354⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7177,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4759 u72 72) u78 78),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1507 29),(R Z5583 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6514,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7509,Z3451,Z3451⟩⟩,⟨⟨(R Z933 u84 84),(R Z4875 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1791 u39 39),Z5954,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u100 Z2660 100),Z6683,(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4128 u20 20) u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1215,Z5241,Z1215,Z1215⟩,⟨Z2182,Z6150,Z2182,Z2182⟩,⟨Z2965,Z6973,Z2965,Z2965⟩⟩,⟨⟨(R Z374 u16 16),Z4386,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1394,(R (R (R Z5408 u20 20) u56 56) u84 84),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z7212,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4785 u20 20) u72 72) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5654,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),Z6558,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7532,Z3498,Z3498⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5064 u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5994,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2755 u56 56),Z6732,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1135,(R Z5114 u78 78),Z1135,Z1135⟩,⟨Z1956,Z6046,Z1956,Z1956⟩,⟨Z2782,(R Z6840 u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,Z6205,Z2237,Z2237⟩,⟨(R Z3020 u60 60),Z7055,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4498 u56 56),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u124 Z1446 124),(R Z5477 u56 56),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2395 45),Z6452,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3317,Z7313,Z3317,Z3317⟩⟩,⟨⟨Z776,(R Z4812 u72 72),Z776,Z776⟩,⟨Z1643,(R Z5749 u56 56),Z1643,Z1643⟩,⟨(R u49 Z2577 49),(R Z6606 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R Z7660 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1165,(R Z5173 u78 78),Z1165,Z1165⟩,⟨(R (R u103 Z2028 103) u104 104),Z6078,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2822,Z6901,Z2822,Z2822⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4280 u20 20) u84 84),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1336,(R (R Z5356 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u100 Z2279 100),Z6254,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u124 Z3086 124),Z7091,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z551,Z4692,Z551,Z551⟩,⟨(R u93 Z1494 93),(R Z5538 u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,(R Z7493 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z883,(R Z4847 u72 72),Z883,Z883⟩,⟨Z1737,Z5855,Z1737,Z1737⟩,⟨(R u113 Z2615 113),Z6656,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3639⟩⟩,⟨⟨⟨Z87,(R Z4002 u72 72),Z87,Z87⟩,⟨Z1193,(R (R Z5201 u20 20) u84 84),Z1193,Z1193⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R (R Z2891 u104 104) u128 128),Z6946,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),Z4334,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1358,(R (R (R Z5386 u20 20) u56 56) u84 84),Z1358,Z1358⟩,⟨(R u109 Z2317 109),Z6362,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7181,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4766 u72 72) u78 78),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),Z5601,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6524,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,(R Z7514 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z958 u20 20),(R Z4887 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1799 100),Z5962,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6704,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4138 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5281 u56 56),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨(R u124 Z2973 124),Z6979,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4414,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R (R Z5414 u20 20) u56 56) u84 84),Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3216 64),Z7231,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4790 u20 20) u72 72) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1569 29),Z5697,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2530 49),(R Z6570 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7537,Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5075 u20 20) u78 78) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u100 Z1870 100) u104 104),Z6002,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2762,Z6748,Z2762,Z2762⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3856,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,(R Z5125 u78 78),Z1140,Z1140⟩,⟨Z1969,Z6054,Z1969,Z1969⟩,⟨Z2786,Z6876,Z2786,Z2786⟩⟩,⟨⟨Z255,(R Z4238 u56 56),Z255,Z255⟩,⟨Z1310,(R (R Z5335 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2241,Z6212,Z2241,Z2241⟩,⟨(R u124 Z3028 124),(R Z7060 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4530,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),Z5494,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z6460,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4825 u72 72),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1654 u128 128),Z5801,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2587 49),(R Z6614 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3593,(R Z7707 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3886,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,(R (R Z5179 u56 56) u78 78),Z1175,Z1175⟩,⟨(R (R Z2052 u36 36) u39 39),Z6086,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u103 Z2830 103),Z6907,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z303,(R (R Z4294 u20 20) u84 84),Z303,Z303⟩,⟨Z1344,(R (R Z5361 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u45 Z2297 45),(R Z6262 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),(R Z7110 u104 104),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z557,(R Z4718 u56 56),Z557,Z557⟩,⟨(R u93 Z1498 93),(R Z5568 u56 56),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),Z6496,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3393,Z7501,Z3393,Z3393⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4855 u56 56) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1752 100),Z5862,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2628,Z6664,Z2628,Z2628⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4028 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,(R (R Z5206 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2159,Z6132,Z2159,Z2159⟩,⟨(R u113 Z2928 113),Z6950,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z357,(R Z4354 u56 56),Z357,Z357⟩,⟨Z1369,(R (R Z5398 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2321 109),(R Z6372 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z7203,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z585 12),(R Z4770 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),Z5633,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),(R Z6540 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z7522,Z3463,Z3463⟩⟩,⟨⟨Z979,(R Z4893 u72 72),Z979,Z979⟩,⟨(R u100 Z1848 100),Z5978,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2713 113),Z6717,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4162 u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5306,Z1242,Z1242⟩,⟨Z2199,Z6182,Z2199,Z2199⟩,⟨(R u124 Z2983 124),Z6987,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,Z5425,Z1408,Z1408⟩,⟨(R u45 Z2338 45),Z6422,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),(R Z7249 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z696,(R (R (R (R Z4795 u20 20) u56 56) u72 72) u84 84),Z696,Z696⟩,⟨(R u93 Z1583 93),Z5718,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),Z6578,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z7542 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z1101,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6012,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,Z6757,Z2769,Z2769⟩,Z3797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31922 ok31922)
