import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s36055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 9076689904751377694788) (lf 90117)) (node (lf 95119232770189) (lf 1144050655733727352) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1135001672419491884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835670185) (lf 5534689829625983565832) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653896) (lf 9150449851752004452406) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175194321) (lf 9076536751577721241612) (lf 16175194321) (lf 16175194321))) (node (node (lf 3691175955) (lf 1134996726765027356) (lf 3691175955) (lf 3691175955)) (node (lf 1564861) (lf 136353804124246) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1144050653250650196) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968232630) (lf 891813891221798932) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9298275991627431346204) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1130517866820010022) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 7305793448880598712356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3391835) (lf 972891882009526342) (lf 1597587)) (node (lf 131403384971431) (lf 117658213859356) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 9371765740242601426990) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175161517) (lf 972868788104249352) (lf 16175161517) (lf 16175161517))) (node (node (lf 42334217805837) (lf 13087719478) (lf 42334217805837) (lf 42334217805837)) (node (lf 11437512784544503578646) (lf 12214501430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12544308434414017740820) (lf 8855355995265201438784) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415253) (lf 6051198666989325418510) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237595) (lf 1135014319756378152) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 756690504942682140) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 118756382826504) (lf 8389369885) (lf 8389369885)) (node (lf 136905641107641) (lf 8560226080294565445652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 127005338427527) (lf 112155421147203) (lf 127005338427527) (lf 127005338427527)) (node (lf 47834058006599) (lf 8855256902879259574312) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1130517868833275972) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 9076843009546522525732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 14497218640) (lf 13221568645)) (node (lf 7583834159) (lf 123156577386536) (lf 7583834159) (lf 7583834159)) (node (lf 61028331806735) (lf 1135002771931119662) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992568731861164) (lf 972886380290555912) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (node (lf 135802505322663) (lf 139650862661696) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1080973869248528456) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 7305793436785970806798) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1564815) (lf 900815593925050414) (lf 1564815) (lf 1564815)) (node (lf 9298023808193998979228) (lf 9297942725255005323292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114587351) (lf 1130531059214909452) (lf 17114587351) (lf 17114587351)) (node (lf 2056427) (lf 1107986673470193686) (lf 2056427) (lf 2056427))) (node (node (lf 57727112224777) (lf 136352529055822) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259987013) (lf 1080956277062484008) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1130538759688732742) (lf 15638257831) (lf 15638257831)) (node (lf 3178801) (lf 14496874534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 136350985551916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 9298059832039456702516) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 6051198665889813790732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 945853788350218387) (lf 17047249022) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 136901614280873) (lf 139651667968076) (lf 136901614280873) (lf 136901614280873)) (node (lf 123159866687688) (lf 9298122895628379537484) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905775538359) (lf 7231799298206673846292) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274378863047984037892) (lf 1144013272338382900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 9298059818845317169180) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 1130538756333289492) (lf 843877) (lf 843877)) (node (lf 1148555360443678910) (lf 130851950936086) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1044936279962452104) (lf 1117010368419266646) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128107668906183) (lf 810742496161595436) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807751488355205353373736) (lf 1130534363923857512) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 1044949475108126800) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 8781587035567761784900) (lf 1138821)) (node (lf 12684992677) (lf 1144052852273938499) (lf 12684992677) (lf 12684992677)) (node (lf 7181279307) (lf 9372062976718496792620) (lf 7181279307) (lf 7181279307)) (node (lf 9150634525732254580904) (lf 7305577260705321746440) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812293645844612) (lf 10940022812) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460773) (lf 12080234548) (lf 134702859460773) (lf 134702859460773)) (node (lf 16309215443) (lf 8855355989767643299894) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 1107986672799105036) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429642899) (lf 810740302842593320) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 136354475212896) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 2056219) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 88858040197222780681601030) (lf 1135012670153392192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 7084324435803647606824) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 972886382169604132) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 114362497499206) (lf 1409359877)) (node (lf 131404458745999) (lf 138548935098396) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 9298023799943902789678) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517093) (lf 882806691161735176) (lf 16980517093) (lf 16980517093))) (node (node (lf 95118293049483) (lf 13087801408) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 47834326425623) (lf 105558754050112) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305913909) (lf 6125057700878335901710) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478020865789331144716) (lf 864785697394393132) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 6420241642551826022428) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 1130537656016338952) (lf 16980353229) (lf 16980353229)) (node (lf 1121531563521802424) (lf 14496727060) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8486285992611741450374) (lf 112163272949836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9298023796645367906344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 7305793449980110340134) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 130855843250256) (lf 11074183301)) (node (lf 7583834153) (lf 139649252048936) (lf 7583834153) (lf 7583834153)) (node (lf 100949364644900102929465414) (lf 9298122879135705120814) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 1216014783430647814) (lf 15033720928) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 1144024264971288648) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135043461982748852) (lf 107761669537806) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1843357) (lf 1144009973803499566) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 9371756723147742019612) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 16845471756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675216444) (lf 972885281718435862) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101716168335497) (lf 139651063988302) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 1134999473396285480) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130531063778312272) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 135251071254566) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 100067235512366) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12396644407632502292552) (lf 8855355988668131672116) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9372026984762366017710) (lf 7305577262904345001996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007381) (lf 878301993364799516) (lf 3557007381) (lf 3557007381)) (node (lf 1116994424628740264) (lf 16107044942) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136354476007624) (lf 9298276018015710412876) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905775440087) (lf 82473304375316) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 95119098552453) (lf 918834390481076278) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575609) (lf 7896125283639350624284) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 1130494776001740822) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 7231871364596804927524) (lf 3187075) (lf 3187075))) (node (node (lf 7181033515) (lf 1117015865977405536) (lf 7181033515) (lf 7181033515)) (node (lf 114912455598217) (lf 7527091331768779194412) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130537662861443182) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 127557845844072) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1071975471724216388) (lf 1138823)) (node (lf 3154468903) (lf 95667980976156) (lf 3154468903) (lf 3154468903)) (node (lf 15772246155) (lf 9371756733043346669614) (lf 15772246155) (lf 15772246155)) (node (lf 1958123) (lf 81372987424776) (lf 1958123) (lf 1958123))) (node (node (lf 80396297311661228071944203) (lf 13087604776) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 9002857885867424759956) (lf 131953475846196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 100061195911222) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662515) (lf 8560181039900245147660) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 918826693899681832) (lf 14429905047) (lf 14429905047)) (node (lf 2056371) (lf 138554572243056) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 1130485978969063432) (lf 6510321741) (lf 6510321741)) (node (lf 206716307144808) (lf 7674728321559367811092) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 7379481348182792060968) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 138001998348358) (lf 6778560549) (lf 6778560549)) (node (lf 3162383) (lf 108862657576996) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 9003056051943247773766) (lf 2483134469)) (node (lf 1071961176664260750) (lf 98967321215016) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432077) (lf 8855337970971087274030) (lf 14027432077) (lf 14027432077)) (node (lf 16980517037) (lf 1071957875511640072) (lf 16980517037) (lf 16980517037))) (node (node (lf 112711552835717) (lf 13691805772) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505339063) (lf 112163071557696) (lf 135802505339063) (lf 135802505339063)) (node (lf 12617996332616565440534) (lf 1135012667535818816) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028083) (lf 972867688995258382) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663780156267462668) (lf 1080958479508570156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 6641611578635998052380) (lf 12953559197) (lf 12953559197)) (node (lf 6510338127) (lf 1130484879725854732) (lf 6510338127) (lf 6510338127)) (node (lf 2056315) (lf 135249863294996) (lf 2056315) (lf 2056315))) (node (node (lf 2751782949) (lf 1135019269370642508) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 9150485872852442087464) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 13154345028) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 107763280150566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1108013066178445416) (lf 1105927)) (node (lf 3691421747) (lf 105564659515436) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 819754093462863924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 1071975467697684488) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 139651399532616) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 1080976068271784012) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827109511223) (lf 114358739402766) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 319523) (lf 900818892459933748) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 9297978754052024352796) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818512) (lf 16845488142) (lf 193520556818512) (lf 193520556818512)) (node (lf 2089087) (lf 8560181045397803286550) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 136350381572180) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 9372026945722454507560) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 16846028880) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 1107993272821661764) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740181) (lf 11677581358) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1135006070466002996) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 81373255860236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 85767142006812) (lf 99516339626131) (lf 99516339626131)) (node (lf 499763) (lf 14362001492) (lf 499763) (lf 499763)) (node (lf 778315) (lf 139646433132622) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 972867689397911572) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905424130181) (lf 1116999922186387510) (lf 125905424130181) (lf 125905424130181)) (node (lf 581699) (lf 9371864809538799108124) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 8781397866791225835556) (lf 3318163) (lf 3318163))) (node (node (lf 11745452171) (lf 1117024659922944112) (lf 11745452171) (lf 11745452171)) (node (lf 128107668971721) (lf 864785691690139692) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 16846323828) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 15570763880) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 127556503011396) (lf 1204363)) (node (lf 7449468943) (lf 109961632350236) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 819750794927980590) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9298059838636526469184) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 14496661516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153933104447496) (lf 1080971124227833896) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362575925) (lf 139654889193596) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1130511267736879112) (lf 8389369941) (lf 8389369941)) (node (lf 136905775456441) (lf 972886381095862292) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100616656707719) (lf 1117002671837872200) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 810740297540993064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 138005219573878) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 1098997067341004836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 134153707094086) (lf 4630814725)) (node (lf 4362461229) (lf 112161460944936) (lf 4362461229) (lf 4362461229)) (node (lf 8117504253868195217548) (lf 9150503890549486485550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15369609389) (lf 972885280778911752) (lf 15369609389) (lf 15369609389))) (node (node (lf 918828891447050372) (lf 1597518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 100617327796375) (lf 123158187999296) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 9372062987713613070400) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 9076536752677232869390) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 990895282651824268) (lf 1135014320024813612) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980091061) (lf 783712102304301084) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1130511268005314572) (lf 8523604047) (lf 8523604047)) (node (lf 1007723) (lf 9076536757075279380502) (lf 1007723) (lf 1007723))) (node (node (lf 7046766631) (lf 13086916686) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9150503887250951602216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 138003206422598) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9002947947960004640806) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3309943) (lf 16510550134) (lf 4764803079)) (node (lf 16308936883) (lf 11543412780) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434573) (lf 864790090139303988) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 123158993305676) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 1117004865827668044) (lf 123709622509769) (lf 123709622509769)) (node (lf 65427854778423) (lf 127552879132686) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1466531) (lf 1008905279020490804) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 864776895999770652) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 118757188919316) (lf 15101305049) (lf 15101305049)) (node (lf 14093884496544365527102) (lf 114359276273686) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1044936279962468516) (lf 139648916504660) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 110514274869385) (lf 9297942734051098345516) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820840) (lf 138005219836022) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573461) (lf 131953073193006) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1144013269855010868) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211025) (lf 6125057699778824273932) (lf 7584211025) (lf 7584211025))) (node (node (lf 98966516703378) (lf 963877533110681628) (lf 98966516703378) (lf 98966516703378)) (node (lf 516123) (lf 16912449620) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 1144050653250650190) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 972868788909555732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113757855906) (lf 1144014369366499382) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 1144000075715428380) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 16845668388) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 118759605174308) (lf 3482023) (lf 3482023))) (node (node (lf 3020251173) (lf 1144046257687216240) (lf 3020251173) (lf 3020251173)) (node (lf 8560262142083443769540) (lf 918828887621337132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474212521) (lf 7305550239107557474312) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227975) (lf 16510287990) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 108864805060676) (lf 90119)) (node (lf 11611234469) (lf 1144050653250650179) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443753096) (lf 1144008871808450604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063176) (lf 6124985639985762959368) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261111941) (lf 3473791) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702591025317) (lf 105565196386356) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 9371810780636921724982) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 90169349013516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691175943) (lf 1135014318951071772) (lf 3691175943) (lf 3691175943)) (node (lf 1548467) (lf 138552827412566) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1144052852273938516) (lf 2056415) (lf 2056415)) (node (lf 9150697582724241866934) (lf 936849887495585812) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30239724216359) (lf 1008911876090257472) (lf 30239724216359) (lf 30239724216359)) (node (lf 55531042086981) (lf 9372062967922403770396) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 138003206160422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 972885282657959972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 8560226107782356140102) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 123155772080156) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 7527136368864564609070) (lf 14027432139) (lf 14027432139)) (node (lf 16980467917) (lf 8560036922513145774088) (lf 16980467917) (lf 16980467917))) (node (node (lf 9887797112474035109892) (lf 12885426211) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11437512780695877238806) (lf 117659958689846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509764628) (lf 9150503900445091135552) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727597867109) (lf 8559955861018387841038) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 221203) (lf 1144006675268616232) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 8855193845887406506012) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 138003205914632) (lf 15101305037) (lf 15101305037)) (node (lf 136904835801273) (lf 9002947938064399990804) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 127005875298439) (lf 112163272900684) (lf 127005875298439) (lf 127005875298439)) (node (lf 56630687948871) (lf 7527136365566029725736) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 118760409694235) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 127554355527716) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 9003056057440805912656) (lf 10000375941)) (node (lf 4362444841) (lf 131952670539816) (lf 4362444841) (lf 4362444841)) (node (lf 61028197556295) (lf 1144009971320078382) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063197843628) (lf 8560181037701221892104) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 1215997189164187654) (lf 14362001475) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 1144024264971239496) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135043461982863540) (lf 7674728318260832927758) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1826959) (lf 1080959579020197934) (lf 1826959) (lf 1826959)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 1130534357749841932) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 12349259798) (lf 2072701) (lf 2072701))) (node (node (lf 7046766601) (lf 138546787237955) (lf 7046766601) (lf 7046766601)) (node (lf 40136939708425) (lf 1144006672785195048) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 13288562758) (lf 16577847527) (lf 16577847527)) (node (lf 3211569) (lf 127554489745446) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9371846808334429126708) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 6124985642184786214924) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 878296495806578716) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 688206) (lf 136902151184553) (lf 136902151184553)) (node (lf 136354476007638) (lf 9371909871923351961676) (lf 136354476007638) (lf 136354476007638)) (node (lf 140204444672231) (lf 7305586274501646270484) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88255274414891845003001860) (lf 1144013269854871604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 9371846795140289593372) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 9932333076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443547838) (lf 134150485868566) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3154485291) (lf 1135024764781297750) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 8264952087519248678956) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 1130537662458789992) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 1071971072872398928) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 9076734940747651481668) (lf 1204357)) (node (lf 11611185293) (lf 1144052856904466556) (lf 11611185293) (lf 11611185293)) (node (lf 5167996939) (lf 7527082325669036064814) (lf 5167996939) (lf 5167996939)) (node (lf 9150666052579047833768) (lf 7674512142180183867400) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 109962438189190) (lf 10469531676) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702322458773) (lf 12080283700) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 9150503894947532996662) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395719213236274) (lf 12349177868) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145171) (lf 819747502097350696) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 138553498501216) (lf 1564843) (lf 1564843)) (node (lf 1126021967398977738) (lf 1130480481410842632) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440393833) (lf 1098979474081218580) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88859811120685952419553314) (lf 1135012667535679552) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 774711500521963560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149)) (node (lf 3457291) (lf 8560181053094384680996) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 1044953874094161990) (lf 2483101701)) (node (lf 855780147877691534) (lf 139648446742556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13758980237) (lf 9371810776238875213870) (lf 13758980237) (lf 13758980237)) (node (lf 16175112397) (lf 936849886690279432) (lf 16175112397) (lf 16175112397))) (node (node (lf 112710479093899) (lf 13423108168) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907527) (lf 1116998268757852224) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329169461) (lf 828752500919402510) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 878307491996762156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 7084324429206577840156) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 1130538755527983112) (lf 14832738461) (lf 14832738461)) (node (lf 9187586568371679461560) (lf 127553281785876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8486322021408760414342) (lf 1080976068271767619) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 900812290088566824) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130537660042870852) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 7674728331454972461094) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3457387) (lf 134154378182736) (lf 13221666949)) (node (lf 1369129474180087848) (lf 95669054717996) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 100949364581849158054887438) (lf 9298276001523035996206) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 69826572574799) (lf 8781587002582412951560) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11745222795) (lf 15033172035) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 131954818023496) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 9372026963314640552008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 7674737325460087685134) (lf 2023543) (lf 2023543))) (node (node (lf 1843393) (lf 819754099167117364) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 7527091322972686172188) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 1130511268139532302) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1711436586065559612) (lf 8560172038198548529174) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 128105521160359) (lf 117660831105108) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874309) (lf 1144006672785244200) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1130534362313244752) (lf 16577781927) (lf 16577781927)) (node (lf 3424565) (lf 936856486981271620) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785684) (lf 105564793733166) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12396716465226540220488) (lf 9150503893848021368884) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 972858892767887372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704491029) (lf 864780749122306076) (lf 5704491029) (lf 5704491029)) (node (lf 1116998273120780456) (lf 16643981390) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778333) (lf 9372062994310682837068) (lf 778333) (lf 778333)) (node (lf 136905775440055) (lf 6125057704176870785044) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905692598437) (lf 963870386754863158) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 8855355975473992138780) (lf 12953559225) (lf 12953559225)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 11745468587) (lf 1135030259721961539) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 819749695416352812) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915945) (lf 1130538762373087342) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 130856380727406) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1108004268743245892) (lf 1204359)) (node (lf 4228243495) (lf 98966515908636) (lf 4228243495) (lf 4228243495)) (node (lf 1053954476615417994) (lf 7084369475098456277038) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925323) (lf 82472499068936) (lf 1925323) (lf 1925323))) (node (node (lf 9597722763) (lf 11544059948) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 136351522422836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1116992771199713334) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 107213658685480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 139654083887216) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 1130494775062216712) (lf 8389402717) (lf 8389402717)) (node (lf 136905775554793) (lf 972885281584218132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100617059377319) (lf 109964249645128) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907571875973) (lf 7527055300772736909352) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908965) (lf 16846094520) (lf 1908965) (lf 1908965)) (node (lf 3211535) (lf 114360215797796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 9076843028238220197958) (lf 4630618117)) (node (lf 1071961176664227982) (lf 100066832859176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832738501) (lf 9371846805035894243374) (lf 14832738501) (lf 14832738501)) (node (lf 16174915757) (lf 12349145096) (lf 16174915757) (lf 16174915757))) (node (node (lf 112711552966797) (lf 639011) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107859607) (lf 12885540928) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672278) (lf 1144019866924777536) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320629) (lf 8560027918612425900046) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312397) (lf 1116987276527599660) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 6715398554930970476572) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 1130485979237498892) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 7231862349700968775702) (lf 1024123) (lf 1024123))) (node (node (lf 22542605918217) (lf 1144026466477916236) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789314) (lf 9298059825442386935848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927719) (lf 16845930564) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 7674737338654227218470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 15571026024) (lf 1006706695)) (node (lf 7717969971) (lf 109962706092076) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 819754093865517108) (lf 1712209) (lf 1712209)) (node (lf 61030076637231) (lf 14496628744) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 82814444134824463330082835) (lf 16644333688) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107974313) (lf 13690847308) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 1117004865827618892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440148023) (lf 1044953870336065550) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351843) (lf 918841538447507508) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 9371765730346996776988) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802128) (lf 1130494775867523092) (lf 193520556802128) (lf 193520556802128)) (node (lf 14093884496544902529118) (lf 108861718052886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447385737) (lf 136352529055828) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455614661) (lf 6715398563727063498796) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 138004280311912) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 13154844740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025331) (lf 11677630510) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178579145) (lf 1144013269854961716) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 6051207673089068548108) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 107212853329948) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 15033172052) (lf 499739) (lf 499739)) (node (lf 680011) (lf 1117010363385823310) (lf 680011) (lf 680011)) (node (lf 135805995245751) (lf 9002749779680795328532) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99517413499013) (lf 1135007172595253302) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 85767544750108) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 16845553686) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 1117024662070427760) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013001) (lf 864785692092792876) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 16846340214) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 1108016362565845102) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3490135) (lf 130855037943876) (lf 1335435)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 819750795330633774) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15772246187) (lf 90169080578056) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 109963377180726) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879364) (lf 918839882334961728) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007157) (lf 127552744914956) (lf 2007157) (lf 2007157))) (node (node (lf 18790662164) (lf 1116985077504344104) (lf 18790662164) (lf 18790662164)) (node (lf 4362575917) (lf 6641584557038233780252) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 891787497707888648) (lf 6241820701) (lf 6241820701)) (node (lf 136905775325369) (lf 8560181044298291658772) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 127005875314855) (lf 1135017070347386952) (lf 127005875314855) (lf 127005875314855)) (node (lf 1026930679425286276) (lf 9297969753449839362088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007269) (lf 2056376) (lf 2007269) (lf 2007269)) (node (lf 3408153) (lf 1108004266595762212) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 135253218738246) (lf 9463472261)) (node (lf 7583686701) (lf 11274928168) (lf 7583686701) (lf 7583686701)) (node (lf 44535523139655) (lf 9298077843139431333934) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980222125) (lf 8560172030501967134728) (lf 16980222125) (lf 16980222125))) (node (node (lf 918828892453707914) (lf 1335380) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135801968418983) (lf 131954281152576) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 9372081002112122585152) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905641205941) (lf 90169483231246) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237135) (lf 1144008874291871788) (lf 1237135) (lf 1237135)) (node (lf 12684992669) (lf 783712102706954268) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130512367516958732) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 90170020102166) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 117660831105102) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575395639430) (lf 9298077839840896450600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 114360350015526) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3342711) (lf 130857453863016) (lf 2617368583)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 9150449850652492824628) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192090799) (lf 135249057988616) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297257) (lf 131955086458956) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930391) (lf 1135019264605585484) (lf 136904298930391) (lf 136904298930391)) (node (lf 113038991888536552793096246) (lf 130851414065166) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1351717) (lf 1116991674574110772) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 9298023790048298139676) (lf 1564855) (lf 1564855)) (node (lf 15101305041) (lf 138003206012948) (lf 15101305041) (lf 15101305041)) (node (lf 115457101795695841518534718) (lf 1044953870872936470) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1044928033423917192) (lf 139651063988308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013063) (lf 9371729710346070769708) (lf 119311039013063) (lf 119311039013063)) (node (lf 108807456308923179341512744) (lf 1769499) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 1107994372333289542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 103916265447589) (lf 136351119769646) (lf 103916265447589) (lf 103916265447589)) (node (lf 131955422757064) (lf 9298239976024551850036) (lf 131955422757064) (lf 131955422757064)) (node (lf 7584161873) (lf 7231862344203410636812) (lf 7584161873) (lf 7584161873))) (node (node (lf 98966046916740) (lf 1008892084880957468) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007679) (lf 17046683732) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 1144052852273938510) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 9002758786880050085908) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412490009117514285188) (lf 105558351306816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1134992876326518812) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 138001058676774) (lf 1925283) (lf 1925283)) (node (lf 3514795) (lf 1044936279626416164) (lf 3514795) (lf 3514795))) (node (node (lf 4094009381) (lf 1144046259834699888) (lf 4094009381) (lf 4094009381)) (node (lf 7969930299079227113608) (lf 9298077842039919706156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803273) (lf 7674485120582419595272) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 972891881875308612) (lf 77978150488493595035746308)) (node (lf 11611234445) (lf 1144050657881211000) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 1144008871808499756) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 828743704423596040) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 92368171745412) (lf 3506559) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702591025301) (lf 109963242962996) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167571) (lf 918834384776822838) (lf 5839167571) (lf 5839167571)) (node (lf 16175145169) (lf 7305658327697637818380) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838921751) (lf 1144000075715338268) (lf 5838921751) (lf 5838921751)) (node (lf 1548459) (lf 139652339056726) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 9372081032898448162936) (lf 1728715) (lf 1728715)) (node (lf 9372063017957162926262) (lf 118759605043220) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724199943) (lf 1080969474624847936) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412128261) (lf 9372080982320913285148) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 1130531060959739942) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8560172045895129923620) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3473755) (lf 8781587036667273412678) (lf 1089541)) (node (lf 131404458746023) (lf 131951865233436) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 864786791201767470) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980467885) (lf 9002758780282980319240) (lf 16980467885) (lf 16980467885))) (node (node (lf 9887797121270128132100) (lf 12886237248) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437512784544503480342) (lf 123157516910646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1761367) (lf 9298077853035035983936) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 6051207674188580175886) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 221195) (lf 783720904101576748) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 9150341751067296202780) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130531058946473992) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 114359142055956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6715398561535624495238) (lf 112161125466188) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217785703672605851654) (lf 864783493069537320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 138003206406212) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 936849888703545382) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3309929) (lf 9076843033735778336848) (lf 11074117765)) (node (lf 7583670313) (lf 136350717116456) (lf 7583670313) (lf 7583670313)) (node (lf 43435743043599) (lf 1116988373153251374) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135035764260307116) (lf 108860778528776) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1216014781350232070) (lf 14362894422) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 7010591510958326464662) (lf 13422411848) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 963880277192114248) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498612) (lf 972885281181564942) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 122058542596238) (lf 1116999921649516590) (lf 122058542596238) (lf 122058542596238)) (node (lf 4362592311) (lf 7527082315773431414812) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 1130537656284774412) (lf 2089183) (lf 2089183)) (node (lf 1711436586065756252) (lf 7305793441184017317910) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 101716168335525) (lf 138551552344142) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 1080956277062533160) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 16845946950) (lf 16040911047) (lf 16040911047)) (node (lf 3244337) (lf 130853024677926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 139649520484396) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 918833285265195060) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 828743704692031500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946329107) (lf 810737553593761820) (lf 1946329107) (lf 1946329107)) (node (lf 864792845495992488) (lf 14362001486) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136354006221000) (lf 9150666036628746534988) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672215) (lf 7674521155976508391444) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 918820091125661724) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 9933119508) (lf 1892581) (lf 1892581)) (node (lf 1148555359906676926) (lf 135249997512726) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3020251147) (lf 1144031964036055126) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 9297969755648862617644) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 1130538761970434152) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 1107999869891428432) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 114362363281476) (lf 1335429)) (node (lf 846771849111306380) (lf 92369446043676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 810743596075876398) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 972858892499451912) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 109962438189188) (lf 13087506460) (lf 109962438189188) (lf 109962438189188)) (node (lf 6936804533563976614036) (lf 117659824472116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309182611) (lf 9298077847537477845046) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 900812295390167080) (lf 12282159239) (lf 12282159239)) (node (lf 2056383) (lf 139653010145376) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130481580922486792) (lf 1810525) (lf 1810525)) (node (lf 206716307161204) (lf 12349243412) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 88859811084653856798556166) (lf 1135014321366990912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 9150359772062875484200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 16845684774) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 8781541981979301953572) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 1071975471858434118) (lf 4630585349)) (node (lf 1071961176664260774) (lf 94569274638376) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432133) (lf 7527172397661583638574) (lf 14027432133) (lf 14027432133)) (node (lf 16175112365) (lf 118759604944904) (lf 16175112365) (lf 16175112365))) (node (node (lf 95118293049477) (lf 13423370312) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1135012667535769664) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389300) (lf 7231862345302922264590) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7527046286976412385308) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 16845438984) (lf 16980353181) (lf 16980353181)) (node (lf 1121531562716496056) (lf 130851816718356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8486322024707295297670) (lf 1080976073842098252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 7896107275837910876200) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 972885282792177702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 135253889826896) (lf 13221798021)) (node (lf 1369155862459154472) (lf 98967589650476) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 100949364644900102929465358) (lf 9372080992216517935150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 114358336749576) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 15033983072) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 136352864600136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 9372081006510169096264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440377399) (lf 972886380693209102) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15033958556) (lf 864790095440904244) (lf 15033958556) (lf 15033958556)) (node (lf 8523341879) (lf 819740899323330588) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818524) (lf 1130512367651176462) (lf 193520556818524) (lf 193520556818524)) (node (lf 16980549821) (lf 107762206408726) (lf 16980549821) (lf 16980549821))) (node (node (lf 128104447402121) (lf 123158389325908) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 8855401018067335692328) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1130537660848177232) (lf 15503777959) (lf 15503777959)) (node (lf 3522869) (lf 118760410644548) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764670996) (lf 109962840309806) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12396716473473078771784) (lf 9298077846437966217268) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788374702) (lf 8559955859918876213260) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5704687637) (lf 900827138327379996) (lf 5704687637) (lf 5704687637)) (node (lf 1116998273120764072) (lf 16912449614) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 761939) (lf 9372081008709192351820) (lf 761939) (lf 761939)) (node (lf 136905775308983) (lf 7231862348601457147924) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517145063557) (lf 1080963977066709046) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115624304824) (lf 9150503880653881835548) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 972868789983297572) (lf 3219847) (lf 3219847))) (node (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 7896026213243641315372) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608430249) (lf 16846274670) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 1769656) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 14497120324) (lf 1335431)) (node (lf 3154436111) (lf 100066027552796) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 1925291) (lf 828752500516749320) (lf 1925291) (lf 1925291))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 138550545711156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 9298276005921082507318) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 114358605185036) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675913) (lf 1008898686447255592) (lf 1543675913) (lf 1543675913)) (node (lf 1126004373065187498) (lf 138555109113976) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321693) (lf 138001058430984) (lf 6510321693) (lf 6510321693)) (node (lf 136905775554745) (lf 8560172037099036901396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 96218610196615) (lf 1080973874818842696) (lf 96218610196615) (lf 96218610196615)) (node (lf 1026932878649893058) (lf 783718699776720936) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 138004280049768) (lf 16443580645) (lf 16443580645)) (node (lf 3244303) (lf 1044953871812460580) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 127556637229126) (lf 2483200005)) (node (lf 8781505959233624260750) (lf 105564391079976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 918829986730311726) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980418765) (lf 7305793433487435923464) (lf 16980418765) (lf 16980418765))) (node (node (lf 774704907278172292) (lf 1335374) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669479) (lf 12885590080) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 9150548936441364922432) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 8781388847497343172622) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345237) (lf 1116999921515298860) (lf 14832345237) (lf 14832345237)) (node (lf 12685058221) (lf 7084333436405832597532) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1130494775330652172) (lf 6376054863) (lf 6376054863)) (node (lf 1040507) (lf 7305649325995941199894) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241189) (lf 10939433038) (lf 57727112241189) (lf 57727112241189)) (node (lf 963880284776317062) (lf 9371846801737359360040) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1130517868967493702) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 108862791794726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 15973679214) (lf 1543577607)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 7527136372163099492404) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 127552476479496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297269) (lf 13690896460) (lf 136901614297269) (lf 136901614297269)) (node (lf 9076798002144061472918) (lf 963882476215369804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 1071975468100337678) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1368227) (lf 98966985932852) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 7379562406379015110684) (lf 1581247) (lf 1581247)) (node (lf 15101321433) (lf 1130512368053829652) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544902529086) (lf 972891878788300822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128105521160329) (lf 138549404860500) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 7084333445201925619756) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 138004682965102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 936857586492899398) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 99517816152213) (lf 117659421818926) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 1116991671688134708) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 972859992279531532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810733704834072708) (lf 89620667334684) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007677) (lf 16107044948) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1135024762163740750) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 90169885884436) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229502117) (lf 1135014320695902262) (lf 125906229502117) (lf 125906229502117)) (node (lf 680003) (lf 1116978477548552220) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 8633859947400709554314) (lf 1135039058432458864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 9150449846254446313516) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 5460866824533992112136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162439) (lf 15973417070) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597579) (lf 3539287) (lf 134153572876356) (lf 1597579)) (node (lf 91277957943849737030778894) (lf 10469621788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12249052440094493458444) (lf 7896026214343152943150) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517099) (lf 828753600028393480) (lf 16980517099) (lf 16980517099))) (node (node (lf 909820592747806859) (lf 13087703092) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437260579116744491030) (lf 112162400469046) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12544200348022960848916) (lf 918839882737614912) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727597867123) (lf 134149814779916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18790662152) (lf 1116999921246863400) (lf 18790662152) (lf 18790662152)) (node (lf 4362575901) (lf 6715371533333206204444) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 1130512367248523272) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238745) (lf 108861583835156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 100617059360903) (lf 1144024267454660680) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 7527091329569755938856) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876165) (lf 891820483057057819) (lf 1876165) (lf 1876165)) (node (lf 3424537) (lf 14496858148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 1044953874765250640) (lf 10000343173)) (node (lf 4362461225) (lf 11274977320) (lf 4362461225) (lf 4362461225)) (node (lf 61028331806791) (lf 1080959575597367342) (lf 61028331806791) (lf 61028331806791)) (node (lf 1135039063198040268) (lf 107761266884616) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 7527046286980775231620) (lf 688195) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135801968418967) (lf 136352327729216) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 918844280381472840) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 972868788506902542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1564823) (lf 810743601377476654) (lf 1564823) (lf 1564823)) (node (lf 16980091053) (lf 8855220867485170778140) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1130517865075179532) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 9076545764274534137878) (lf 2089211) (lf 2089211))) (node (node (lf 2751766537) (lf 131954482479182) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 9371864816135868874792) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 1044953871946678310) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3375481) (lf 134155988795496) (lf 4764852231)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 9298023803242437673012) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 6051171644292049518604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 17046986878) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703145) (lf 136353133035596) (lf 106115288703145) (lf 106115288703145)) (node (lf 136903762043081) (lf 1144026463994544204) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672243) (lf 135249460641806) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 29140078370853) (lf 1116999922052169780) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 9371810766343270563868) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 1130531059751780372) (lf 15101272273) (lf 15101272273)) (node (lf 140204310388959) (lf 14496743446) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8560118005452542083208) (lf 1008923977362178134) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107132035271) (lf 7084360466799689891884) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 1769595) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 13289062470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 138550143057966) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430988) (lf 9372080995515052818484) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792662138960) (lf 7305649320498383061004) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 98966516703364) (lf 1080971123422527516) (lf 98966516703364) (lf 98966516703364)) (node (lf 417835) (lf 123159664394326) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1117024657037197396) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 91269397528596) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526037914533249156) (lf 105564055699520) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 1144000075715477532) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1130511269750145062) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1107986674409717796) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 8560226109437932765320) (lf 963864884029276204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803241) (lf 972855593964519432) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 972886384317087812) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 1106053) (lf 3178833) (lf 8560226106682844512324) (lf 1106053)) (node (lf 103915460010125) (lf 1144052854756982908) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 9298122878036193493036) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 7231790284410349322248) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 109960357789828) (lf 3539327) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915996881045) (lf 112162266251316) (lf 103915996881045) (lf 103915996881045)) (node (lf 7718215763) (lf 7896125297933001785398) (lf 7718215763) (lf 7718215763)) (node (lf 132507124957392) (lf 8560036924712169029644) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 774711505823563816) (lf 12282159251) (lf 12282159251)) (node (lf 2056381) (lf 131956428636256) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 137997836312584) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 1044936278552674324) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 56628540203047) (lf 1116998268757762112) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 6715389554328785485864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 107763145932836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3539291) (lf 9076734941847163109446) (lf 872488965)) (node (lf 131403384938639) (lf 136349911810076) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 864786791604420654) (lf 13758980293) (lf 13758980293)) (node (lf 15772262573) (lf 91268592222216) (lf 15772262573) (lf 15772262573))) (node (node (lf 9887797121271134789636) (lf 12885450816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 9371864829330008408128) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 82472901722126) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9371702679952213475356) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1130534357481406472) (lf 15101304989) (lf 15101304989)) (node (lf 1121531563521933496) (lf 1044953870738718740) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486322024707362447522) (lf 112155823800387) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217821732469624815622) (lf 9150449844055423057960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1130531062973005892) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1044936279760633894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3342697) (lf 127557308317776) (lf 13221601413)) (node (lf 7583834157) (lf 138549740404776) (lf 7583834157) (lf 7583834157)) (node (lf 61028197523471) (lf 1135002771931168814) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039062795190444) (lf 972891877848776712) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 9961593105863866925062) (lf 15033172003) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361651925158) (lf 13422461000) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 1080973869248577608) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 8781532962685419290638) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1581213) (lf 1135002774548742190) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 9297969746852769595420) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130538755796418572) (lf 1843297) (lf 1843297)) (node (lf 1711436586065756220) (lf 7674728322658879438870) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 128104447402149) (lf 139646433083459) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 1116985074618368040) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 138003206504528) (lf 16040911015) (lf 16040911015)) (node (lf 3309873) (lf 134151559610406) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 918833285667848244) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144046262788374758) (lf 7231790286609372577804) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329093) (lf 819744752848519196) (lf 1946329093) (lf 1946329093)) (node (lf 1116998273120780468) (lf 15033172046) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570696) (lf 9298239989218691383372) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672183) (lf 8559964871516177481748) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 99517413531813) (lf 864791188510081078) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028284) (lf 918820091528314908) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 16845537300) (lf 1925349) (lf 1925349)) (node (lf 9408965512754617893054) (lf 828753601907441700) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154468875) (lf 1117015860944044099) (lf 3154468875) (lf 3154468875)) (node (lf 119311039013061) (lf 9371756731943835041836) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404841) (lf 16846225512) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 13960151120) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1044953873959944260) (lf 1597573)) (node (lf 1433647) (lf 94568469331996) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 9297969756748374245422) (lf 13758980235) (lf 13758980235)) (node (lf 13355992209000575352874) (lf 9076464691784659927048) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 1006739467) (lf 11275624488) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759972) (lf 123157382692916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771729391762) (lf 9371864823832450269238) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 972886380558991372) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 900827139132686376) (lf 14429642887) (lf 14429642887)) (node (lf 1466539) (lf 136355548954736) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1130484879457419272) (lf 6510321749) (lf 6510321749)) (node (lf 206716307161192) (lf 7305793440084505690132) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88859811120682653817520134) (lf 1144019866924638272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840344261) (lf 9371720700947792756776) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 138001864130628) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 9002902910864219226148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 14497136710) (lf 1409392645)) (node (lf 1071952929991475342) (lf 95668786282536) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724033677) (lf 900815588220796974) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980517069) (lf 1044936277747367944) (lf 16980517069) (lf 16980517069))) (node (node (lf 112710479093893) (lf 13691543628) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672326) (lf 1144019866924728384) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434528969722038816768052) (lf 7305649321597894688782) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 94568939421740) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 9371720694350722990108) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 1130481581190922252) (lf 6510338135) (lf 6510338135)) (node (lf 1121530463204868280) (lf 134150351650836) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1384489) (lf 1117004870861127756) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 8855337967672552390696) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274535) (lf 13153894427) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 8560172046994641551398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 1071984269159415912) (lf 7231862348606289805445)) (node (lf 1466419) (lf 100067101294636) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 7527091336166825705524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856700463) (lf 1044953869933412360) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95667109314694) (lf 16107462768) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 138551887888456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 963882476215320652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511255) (lf 108861181181966) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 303139) (lf 864790088998453300) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 9150404801462079504412) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1130517865209397262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1139548161054572732) (lf 7674737329858134196246) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101716168319113) (lf 131952334995540) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 9150666016837537234984) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1130538760359821392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 1044942878038360132) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740197) (lf 112161863598126) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078755400) (lf 1116991671688085556) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 8781316788803793485836) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801187861) (lf 918841536836894748) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 17046683726) (lf 516157) (lf 516157)) (node (lf 778323) (lf 136347495596110) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 7305649324896429572116) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229469349) (lf 1116992774085738550) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 9298077833243826683932) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 138003206029334) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 15772000427) (lf 1144037459110920259) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 7527136367765052981292) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803301) (lf 1130538762775740532) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 1071984267011932264) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 9076843027138708570180) (lf 1597575)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 7527091332868290822190) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8560027915313891016712) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 139650057355316) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045637) (lf 9372080996614564446262) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 1108004264985149452) (lf 16309182643) (lf 16309182643))) (node (node (lf 153933104447496) (lf 1008913530189774888) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 882780298318929928) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456473) (lf 7674737328758622568468) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127005338443943) (lf 1117002669690388552) (lf 127005338443943) (lf 127005338443943)) (node (lf 918844288368394372) (lf 8855220874082240544808) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 138004682702958) (lf 15638241477) (lf 15638241477)) (node (lf 3522835) (lf 1071975469576732708) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 130855172161606) (lf 4630683653)) (node (lf 3154485289) (lf 109962437656616) (lf 3154485289) (lf 3154485289)) (node (lf 13758931085) (lf 918829987132964910) (lf 13758931085) (lf 13758931085)) (node (lf 16980418733) (lf 7674728314962298044424) (lf 16980418733) (lf 16980418733))) (node (node (lf 918820095354028164) (lf 639043) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135802102669463) (lf 117660629778496) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 9371909865326282195008) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 9002749776382260445198) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 1135001675037114412) (lf 14832345229) (lf 14832345229)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 138001058463756) (lf 8523604055) (lf 8523604055)) (node (lf 1007731) (lf 8560027923010472411158) (lf 1007731) (lf 1007731))) (node (node (lf 2751782921) (lf 5637783619) (lf 2751782921) (lf 2751782921)) (node (lf 1035937878814244998) (lf 918826688598081576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798631) (lf 118760543928347) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 8560226090190170095654) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 16376332404) (lf 2617319431)) (node (lf 12148170899) (lf 11543363628) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 864790089736650804) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438094895) (lf 130851011411976) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719529) (lf 117661435084876) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 1080976068271833164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 14496677902) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 107214463991860) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 7527136358968959959068) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 118757188132884) (lf 15101321425) (lf 15101321425)) (node (lf 14093884496544902398014) (lf 8560226081394077073430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 828755251310133384) (lf 138551552344148) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147973) (lf 783720898397323308) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 138005085618292) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359035) (lf 118760544862278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573477) (lf 123156980039726) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 1135006070466052148) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584211049) (lf 82472767504396) (lf 7584211049) (lf 7584211049))) (node (node (lf 85771907383428) (lf 107212853379100) (lf 85771907383428) (lf 85771907383428)) (node (lf 516147) (lf 16643981396) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1135043453861691470) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 7674593213570546450452) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6641602578041397330052) (lf 1144014371850010678) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1134992876326469660) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (node (lf 3449251) (lf 891813892295540772) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 1135039060579942512) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 9298023798844391161900) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 7231763262812585050120) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 16376070260) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 135253084520516) (lf 1335443)) (node (lf 96218744414351) (lf 10469670940) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 9297978763947629002798) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175161549) (lf 7674593206973476683784) (lf 16175161549) (lf 16175161549))) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 12214452278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879316) (lf 7896125303430559924288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159701) (lf 5534689832924518449166) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 18790645768) (lf 1134999476013858856) (lf 18790645768) (lf 18790645768)) (node (lf 8389140541) (lf 7527028272577902870556) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 1130517864806744072) (lf 6241755165) (lf 6241755165)) (node (lf 136905641238713) (lf 972891878654083092) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 819747496795750440) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 1130512371275055172) (lf 1876133) (lf 1876133)) (node (lf 3375389) (lf 9003056033251550101540) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 1108004269548552272) (lf 11074084997)) (node (lf 7583686697) (lf 117659019165736) (lf 7583686697) (lf 7583686697)) (node (lf 44535523106831) (lf 1116988373153202222) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063198040236) (lf 7674737322161552801800) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 918828892453707908) (lf 1597524) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015642742935) (lf 138551351017536) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 109956800561224) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982863588) (lf 91268994875406) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1826967) (lf 864786796906020910) (lf 1826967) (lf 1826967)) (node (lf 16980091037) (lf 9150368772665060474908) (lf 16980091037) (lf 16980091037)) (node (lf 1843423) (lf 138003205947404) (lf 1843423) (lf 1843423)) (node (lf 2056435) (lf 91269531746326) (lf 2056435) (lf 2056435))) (node (node (lf 7046766629) (lf 136347495546947) (lf 7046766629) (lf 7046766629)) (node (lf 44535120453701) (lf 92364614516776) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 1071975469710950438) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 135255500439656) (lf 2617434119)) (node (lf 16308920467) (lf 131952938975276) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192783) (lf 900818887158333492) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192058031) (lf 5534689831825006821388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 17046683715) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184565) (lf 138552156323916) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930377) (lf 8855401037858544992332) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775538391) (lf 6124994653782087483412) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88253503491431971867082756) (lf 1135006073083625524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 900805693018800156) (lf 1564847) (lf 1564847)) (node (lf 1013431976714764496) (lf 1130534358286712852) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 127553416003606) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1044936279962468488) (lf 1080981571400237142) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912455614601) (lf 7527082324569524437036) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 2056408) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 118761215950928) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859493557) (lf 139649654702126) (lf 134702859493557) (lf 134702859493557)) (node (lf 131956429430984) (lf 7527136373262611120182) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194345) (lf 972867688861040652) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 131955757547606) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1144046255204073556) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363702) (lf 882806691967041556) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113556504708) (lf 105558753960000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9150666010240467468316) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 12349374500) (lf 3383707) (lf 3383707))) (node (node (lf 11068316684945203691532) (lf 1135043458626453624) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 1116987273641574444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 78074452492296) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 8560181070686570725444) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p36055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16fc1eb91d58b2e18228e9c6110c81474615a81aaa39f0dbc016838aa39b184433551cb8cfe16ec33551c9894a0a6408951c78cfe438a8ddc377237547168d5863ca38707cc18a51c182a216dc14d818ea377012c8dd51bf82a216e40c751078b82441a8dec871105a152a8ddc3eb073546e60998043224d211e42387baa0d7001c00b906aa36f001c8dac01301ed46ce3f687f6a36320a43dc44bd8aee19c225cc4bd0972142a8d7d131107d46b610b818ca35715dc35f51a98dfe198c2c1514195d62c3c3258b1689ab0de41ec914089a7134c27f84d4a1bf01dc86f51a78b42450a8d2c37720d5468e021813322d9468614d9192908f1f7442385d8a33f16d425683a68f0f20a43c3519d80ce0222166c5c900d60ee2165c2cb06120b328cdc5950e3a18228ccc5950e3e18228c9c1512325465e107866c8f6f1edc3cac8570f29465626083b8a32716bc02f818ea3231a3438a870287670de41d9518f83aa431e1fb808a852f01c41db4293852e0c0c1494be580ee431a5eec4bf07651b263648c5d06522f72364c31f06320c6c5f246c381aa03d2323c6c90ad21b0a321c6470ace190a8c6c30706021d923dec84f0f79462e2d685dca31316940bf5187812602d28c2c5a10d810ac615882ab062906b61ad835f0359460e1ac82c4a3031f74423517f8b5a16bc7d9517d8c221912382c09301711c0638085710e0945ee0aa91798b9606b28bbc35321a945d61bb852307391f6e17f87e90fb545ce2a184cca2e30a8444087d390c61f4a8b7c6ff0dfa0b0c267516d812602da429c86b10a545ae0ab81ed0045452e02c914aa2d3083c3355167802a160a8b2c5b9074b0dc41d2516386e2018c1d3516184aa0c528afc04b01ed45760aa85c70b05456e337878090f70f1c43d51598392171c03481a8a2af455c54a86a51515455e35386a915f11eb603f87ad10d61e0a8aac8430f8b215c3e251538bb645460c6914f8cde20fa406c829101944f643487c090f744f443d807ea29b44c4403514b86e20e9403f87f510f721a43c0480f90f621f4407514983d608aa8a3c45f1475451624d88731027218c409514386ee0fb48a0c041073544fe2c1873f0d26142a89ec37102a21ecc3fa818f0da60e9a89dc3eb0c0521be2dd86048eeb21bc3ba9139905a1532430c8730e1a1dde3bb8860a26f144c3a2438986de0e2289ac0310072399a899c7ab226321a43fa4161829e05823a3c7330e8d44be0338086a2531cfc894512d86de16241e58388a25719ac0f58314a2531a3c285512781aa03da05fc54506c61d9205dc0bb001202fa892c73d0a821be43b1512386ae1cf436e8762a2431cd43678752a23f0ca43a5511d906220cc3f2511b8a1e152288cc73d06ae1d9288bc45f222b192c82440fd8e761d3c346859b0b0503e607c800b01f902360a9803f0b460a0c0e7817c81170234003808a8edb012c1cb476b800a1db43b551138c2e104a1ddc0750775444639e86dd0ec613fc34c510f8a9e1d64886d06510551e76431879c87770de426585c90775442e1b08766a213165c1ca510782aa0acc0e581aaa20b19dc2d485dea207162c0b051018b8206aa87fc25d062943f612a82c6a1f7012c07d50f986720cf40bf50f790d220fa87ac0d502251d9e39e8766876b0de41da50f386ee054c026802290ab1674219839c8ee31dc442a50f1a1d62102877c5a5009a0e62876c8290fe143ae43587ac876b13041ed83b487bb0f74874c5bf21c91ec606b83148ee71dcc3d850e786f20ed2872c379076d437e1bc90de84ef09dc2d186910d8d41a62cf86408e8b1ccc3a24805a0d22012871c6110ccd438639e81ad0b8e172c3b350df8b9a0eda86ec5cb0355436e0aa81aca1b3049c0a650d78d2a1c0a86ac1eb0461434e1bc83baa1a343042a750cf86f217341dd50cd82aa17340d650cb8a4611c421c478f90ae1e3a401c87d1005432634686be8f9b148c21c477d8efa1f323f6c86b0fd9431e2e681aaa18b20ac40bc87d102d430e3d0882c8ef31de440250c1a0ce20b240dc833103520663bb8818a17f1fc441487aea17b1f2c43187a28ec31cf43b050bb8fda21ac42050b9848229b285bc6a7064a1d2285ac6110c7d42ce3e5886310e542c62e18666a15f07ac11650ad8b7a180a306c5650dfd182e30585650c1942ae2b885770ccd42a62b285670ccd429e3bd8876a14b170c37f484d90f621f4426507f864e41fa851d06510d9428639a85390c961d4a84ac3232129427e17882a0a13b0b3c1878234a137055c0ac8314a0eb41d45655099881e142a84bc305045941b6399906c8eff1dfc3e782a0a12b1ccc29086a70e91424e1a2906ea12341cc1b3508f8fc21e8643887a0a11b059c19a820ca1171f843e4c8710f9142261bd837d0a15421e212850aa10b121424f5083890a12ca840c26f20f541fe290874aa0fb095483d4b61863e0c745b0507b83d60cd418a507982421484096507781c6046a83ac24714a541ce83387e0a0e31dfc40b84b2982b0d1c1a28c14a0df0944150506d8a421d22835c5a1073520de3d5866f90d21eca336c66d0ade19ba3f3c77d0fcd1da63b488370ac541a642788828f7f213c3df506790e221ba832c87d10f51e9e43d887d0fbd1dee3bd87a6a0c729840508adca0c3117c298854e8aa7048428a831d025915462a984eb0aa1) (ReplayFast.packedGroup 6 0x202c3f745df907e15862f085610bbd497e03590e690d701ac435525d84be038292dc54502894966207809ca13b0d6484e5257861e0b3a061c0c301150e1e3f68386a4a310641c447938f261e543f687f90f230e242b083a48187019c897800b02260a643c8886b00763e4c0d781cd03aa4944061843f1d5539f60a48a1881873abc73e80c31ed5494656280670f2221ac89780411f263e441df8f868187023c02d821501853bbe75783bf1d591e46777808a818b1e44062524d842a0322777d12f0076010401280671f2606bc92692511dde3acc7578e5d1d5a16b48a987ed108219ec9224eefa4a23e4c033912f008200ec0058113249a00f47779255887e2b12929ce7908323da2777c0251f1639f47c08eef011e10648a987ef0f1e028c0748a8505a63dda928c06721cd493e85d9244a49b439c7c2cf851f160f2c7c0524b8b5a0e92924c05b042a16bc0c652478b721eda406c80d108949162c485daa47b17141dc52219d660f1475751df8e1617628d4ceb307963ab28cfc5ad0cf60e94236d14d08d91ede02d8215031a1edc064516fa36246fa061c0c30f6e06228a9c419225944ee397868d0e593e161e283bf1f09440e91e8eb122063db2890c05d220716e410a907fa0fe45927c6d1031d5e11047c6511fa48216e410a907ea20b42ac37e5103887e10f475a50e1818e1edc0c650b79f120f147ca507f8ffa1ecc0c6487d8b8e06a243dc67b1f1521c62e683b890d716fc1dc48638b6e21ea42bc5150a9921468449220909f170c8d4484b8b9645ba424c5af22a520ee2d7910490670554870442f86ee10ba418c06323bd20a61b8919e829f053c88148278e66447a412c5372241208e2cb913a825b04840964165829e05920afc14f02bd058e0a78162825f04840974131824204c2094c121025104ae090812a870f0dbc1c3438d86de0e320c8c151032106260a88188874f0dc41d3418d82a206320c5c15103151d5639a87548eb71cd43ad47578e6a1d5a3a9c7350ea52086399907e8fd31ccc85b47498e661d221d4c37107511d2e399874a8eb31cd43ac40d38fd2034a3eac7e90fa91ea63f487a88fbb20cc41847898fba1e22002c82900091fee41487fa8c1f213c3074091909e0242400c84f10011f2e43187ca903f21c440f476f90e21dba3ffc8710ffd1e2e43e878a8f9f21f43e7480b90ae202a3c6c86b0f191a2e428868a8c1f212c307481f9092183a2b1c83b0ac513d641384f48fb3208c27a4797904a13d23c5c81f09e91dbe41084f485ff1f6417f40d38f2e034a048c78b012100163b78004a48715dc31f52418b72018c21f83a4a47f17141d951fd80ba47f28dfc063237d0b361bc82cc852f0de414b41ad82aa06b28c4c153231145660aa9158a2cb018c8b2518d8a7a463289ac0352269444e1bd91128edb0ddc3b643b580ea0ed287cc15321f121561bb8854a2130ddc88446998e7e1a620fac15703e91d7e39e875e8ec71cf43b147658e7a1d920d4c1550351069e0aa81a688270dec209417f82a605fa0bec15302f905e60a9817882f7054c0bd41a582aa06921cbc377072d0e761bb839c8e9f1cec3a743b986f20ee2130c15904c1123e1be848e82ef054c0bb506d865641b21ccc37707310e561bb8394858701cc161520b8b92482a883c073220d44961ae9124817f1cf405f50cd80ee4332877c37721dd48f602e80631d5110be2178398a4770c3c18582c68f231e443f54be583922f9291cc04107b2022291bc06b21c9454e0dc9152a46b01ac8e4c5c521c943de308863ca0fb46cc1d2418f8b5a063c87b918a84fb167413e47f580ce0212112c35920f906ae0e4806902aa45642e38221044a06aa3ddc069039247423d9c7dd0f75063e0a883710f661fd40c791c9074d06ae0d59151854e0c52882c1b902a2441410b9150a46701940435231810a48be00480cea2a7054410b867722a548b68a785daa45701041f6919ca453044c0058084a1bb150488542c382aa0b0c86e51afa35e176a913c155056a172c0d35225812e033a8e8c15523a12f762e48bdca44720b4408c87110214886894850b01ba123a90fc33702990e2e1b7838aa43b1c84272521b82a2063a8bcc07302aa0b0c8bc4be582aa2f928d6c15123592f961598be4a4330254285521780e2434a90ac5890b5219dc2ed51bda37a20428e8c5cb23a1484e1028314a42301dc867520fa176462a8c0c7892302176a906d1810f1120f63dd85630fba20f28cac0752329482e1bc807509960ee2887c533221d482602081cd011121a62c684990d5d1e464348790a40f44f41265205807a02228ddc59723751f5e43e87d705fd480e19a8294a4031a3437e51ff835e022a8fec5b1088e0e928fdc5770cd547e601e8086876f0de42df83e5076d47de0aa8be490b71b6c42d87baa203055488051f58dda134a8f9c1d501150e6e1bb839aa3e300f404251ef874a47b606387950ff147ae2b3866aa3d316f430251e78a0a140426651e58076021289ed13d0f65478e2ca8608a3c30c1411544358076021a13ec377008e10d2138c27d04e20c528cac5bf06f20f848ca51df86e20a6c8cf91bf236346c43fd4435886e0e62214c4350852142a8eec4c30225476e10780cea3b31b742c142c185760b0418a485b8fba216a41cc86b1072158a3f8c15503551dc63b887f0a3af)) (q (ReplayFast.packedGroup 6 0x1fa2961c759100a1132960c5190d4a1d2295fc6a520d94af63bb8880a577204c24d52b98dae1d5a150c10505414ade1a682658da21d5a0ffc26503fd4ad6190851701424ace0778130a56342a42dd8606a55f17040d352ad8eee21ca08bd29f022d4aae40087a4a553206c44252a78b9248da952c8730eee1c42951c4130a1521d643a92a19002107294fc7a10f354a760c9822aa53701d487352998b22440a94bc03f02f543ce06a90f2a52b16e40c6529381ae0982948c7090ac10b3603782cca51f0d8c3b1528d8a7a1d8a945c07123914a2634186069d6b126475a40c980de03228fdc57123f54a1e022817aa50b166443752538b4a494a941c78700fd4936024924c8d231a4413052818b4a013479b527f80e60acc3f8527d8f0e014a93dc0490b460a2c0be527987aa0e6a93bc58b220549d62d2804d0739444e04a9112a30316b41e4802b0b164602939c1f5062949c630c81f4a4df15dc2b386c49f13162c2d486771f12440a029c02700a601fa92ac0d5050203ea929c04d073546068c0807e897712ec25a850aa4a31084285511f8b5219d421e911ea49f1574270442f808e10ba8d6c5b32359461e0999186a49b07442cc9247850205f2920c07521d148862c88388a3db16cc01391eca41f164492852098b62009c21e914aa3fb095416451ed8436476e03f915ba2b606328d7c72307e2182a8d4c5bf0e460f84304519f8b9a06a28acd22f010d455633d83c50bb5211e02d8837108d454e252855d09cd447e8d783a4a20b0e2485d85daa20700c40fe8160a1c30fdc01f81d32339433e01c83c102c643c48c550b7849a45542b0507d89ee13427d0c56521c93e6e01f80889f2f15940bd4f8f8b3205ea7c4d0eb1082176a7c1c43f233d3e063f9877302c53de603185b923593dc62c88161217e0e2a79bc7f1035205f4112817a9d7716940be4e8187e6022a73fc5a502f50ede03583b682ef00fc0bb4e73807e0212662c3df010d22ce2d78cc490fb16bc0dd818c90d716e40318217087a41fa3cac5b900c619bc8ed818c8f271624907887a859b089c068c5c721b50326113887c818f493c43d40c586b60b22061c48d0d2a0382017cebb059a00bc0e6806923ca17040d4820f01860fbc1fb83bd1f26031421f805d1f0639fc047841900661e4a062c0d1005f0b3403480c3077a3e4c435843f00ba3dfc0e487bb005e3e842da83a50ff21e540648f37095a2b92017c0c3077a3e4c435843f00ba16b41d287f9059a3dfc3fb879500d2072406480c707da0e7c8f28e730f7647c457288b3095a00bc0628e80818f3e4c21f805d077a16b41d287f90f2a01a40e491e51cfe023c7b880c71f2e083c8ac4f7786a20db23c8c03308321e42403c54d0ede20b23c8c46b1012201c3f691310f213dc602e91fd043247b27b4c0d521f53ae612a828c9cbb172c0d4486b818621ac1668e5d039201a40618eb90109397672e8f769ddf07cc2c14eed9082175a75cc041219e0fe2064c2b30192069273cc56f0c7939761668069219d0b361668eba8f6f170c88242cd9eea030c1de82cd1f2649043fc879500ba10fc92642cd8f6e030c1de8f931cba3dac1f2806b07b20b347b791e51ed219ec9298e7908d6178443d4e5d9f26030c3db8f9100b60f8c1f2806b23ca39fc7ca8e5d011e16bc0dc90e09d6f42a44374e7b8b76164c33f86048ed7164c30240d181860f947c8402f8fda01741b88eed1cf60344047802f0ed539767c4806b1cb93ace03580848e2716542de87130c093ac629f855e9d5f0d7418a402f90f600bc7764ead8b3a18f2755c7a70eb13a962e290d29d430aa40894e5d8882434c2e28f968193083c06440c5811e031443d47b781860ef40d787b707ca3dd475d8f931cba3e423dbc7b71f45397602d911e8f6f3aec7c980c31cba06bc1de87b71ed619ec21f805d0b5a0e94898883f248a3da41f691028f6f3e4c2d781af0f6d39760d783bd07c60f647b68eb10b5e3e0c662c5890cf6176c41f866f249121ae1f18f90859b110486985c51ee1030e7c980c3059a21ac03488711dde3a9475780611ef202240128041007600f47568e5d1d4210647c08eb30b8233148cd8eab1d6e1eec2c684991d720e348d988289f03018483e84ad1d7247447554f7983923aaa662c5c1039a3e0c7bc87bb23323bc47cd8f99095a126466247938f26031a777cf93059a21ac034887124aa3e4243dc03322a521ae75d887b059a3e4c435808a9d6b16341c5486b835e21ac21f91211ee921ae4358f9090f721ec75d4ea9820a0e9a43dc08b24be0b347c981af158a10fc7c58f6b10f616bc924866f107e49142ed8f810b0e3e3c8d38f88908f08540c642cd9f26491c1668ea900d221c4777920924410b3604580c3248e3a947c990b7059a075475542cda4423acc8d4806b059a48f42d78041234e3ae475a80891d6e0a6c3858675035e161c4239192a48f491c93781cd011549be923806910e23e4c7c883c51f45491e923808aa4db0c04167526b8082165c1cc52479eea3e4c92f81af1f2210fc9238f908f6f1edc21f8f90a4d316bc2dc8f8aa4cf095414750e1842a438285bcf931ef2497c8f990b6a4cb01040358086a4c7095c070526184b603827bdcf7b03723d9a83ec0330b5a454c799d1b3074d39ce7398f371e6a3ccc2d6843f00ba00cc83e91528bc3) (q (ReplayFast.packedGroup 6 0x95406253d582ce07829e9c65b0cbe160a887c735221d425e1a99096a7070f149e95377863e4dda8f6c50f093d447e1e2911ea19f16448674793878a1e4a8aac5ad22a9031e1e580c691670f2c459405b80b647b297bc34f25ed4d862979082a5af161c9eb52c78b1e4f52907c45726c146062cb93829f130c8c9634f71866a4b5a750c1bf1f11207e0e091808e7300c4907473780723dc2091c0db1d41034e09180d28d171cdc345460f8e72183a092c739103d02460928090a6f30c9c9bc52b9869a4ae29f3c32b27cd488601c9220a52b018c94a41798b4605e297ec51925f93ad601b8eb4a4f3012c93c5249837249225eec37917b920a603088288867167c21953df84f24f7a9eec5a127b939fe0268e7ea69314b49a4526b87de49aa438c07710e146260269188a8030d843328197215d4ffe28884650a9d4de628f9378a7fb147c1b3908f26f14fee28a83230a9a430c9b64199833201940ed52d5865614843d09067025a4b5483653f98a3203ac195812ca307064c8c152b98a6e4ae29fbc53d06ba1d8a9fac52308ea157a9f9c5330a994fc69f785830e7e096483d53ef832e197c85748578a5e215a9f6c661017d34fe69f850aa12f425c1b653eb8a9a44343ab529d86b24a72947c545251d13d6203851709e94fa618f92c0a7cf1484097517b80de45ea9f2c04b25e5476637191d8a7c70d8c2a280bf0ec619748ec53e184822b2a92dc36324b510ce022820b02fd0a9621384330a150a8e15282f705454f7e06b869090fb015c43e53dd80960e7287ac06721e94f6e30893d98b8a199a8e2c59b23894f5e2d5870b0bb94f561338162a7a7018c88f53d1800e43929e7c49904ce2e629e6d06b21c948b6916818ca79710b431e50bf8b2242fa7c0c59100723e0283fc06320fd42fe01c90be9f033ad41338f80a2d316e4031866f22d206329e4c0390b2205829e3c633016d4f1620c8a9ca2cf005c8b353c3832a08aa85fc389217e05829ccc43d273141fe2dc907ea78318f4058863ea77f03b40758a12a353072c8d453bd887e452a9ddc05710913aa633791311d5246fa9dcc58907114e2e1e9938aa76b0f4c9da53b7a1a21d2a9dac42d21dd4ece02293b290d31be416747718ee221a29d9c59f041605ea8f4c71923d14ec62e1866aa35f1a148d753af807a03da051c0a30f1e1e129d6ca4d01422a1a9cec5a127394eae01d80b6a753164401c87ad8f5a058285dc5d7217621ea9d3c52106561d2a8cfc077233d418e8318a26a74b0b3c1754f83878a3e0a9d1d2770f871f0c1265209878e4822903c217240e46b28e5c4170f151e4601c85910f224a621ccc59d00820fa41cc4791a17e0e22001c419000511ae30891ca814b2b0c50c80a114a5000e1df803308d61e4440480030f1a02929d0c679087a11aa0e3c1c70c094e7e358874ea73b0f9c1ca539ba7364e74528823b15754e7611c824114bd4e6e53c8a4b048e29aa9ccc5b122954e5e41b818ca6cb01249b251d38b3a474a9cac5770c89460602c9180a72708e4529539180c621228f7c05d23dd49de0df9276a3a710b48e9538f80b20e9a9c6c61122b94e2e2ce8398a71316741f38399885a0e629c3c56f0c894e162c9868507e2180a9c1c3eb0e4618229c0c08f01494dfe2ca871d0c051f0e87587c2a6fb0864126537b83fa22520bcc28302f14de6050812e8c3f187c3158582a6ef144c9bad0910e954dce2a186ed022213429b8c52d26921ac49af536f8fa61f8a9b6c515258d4dae084810f00454da62998735024214543b753678336076a9b2c28b268d4d8e0f88230a6c31444987535f8c5218742c1535d8d6a1af42c1535b8a660994886854c996f14bc2998cb6a6b315c42b286c4a6af100c1fd85bf21a509961a68264a6ab02bc09c53538a0a14042685351a00e39241e19022a3a71a048e9534f879a0f2c72a534da01a38f41e89018a697064c11746138c26104a9a4c33f0e9d444e889850aa68f168c0bf534586c24d0e37282338a821d8a117c233061608ba413c51121a2209a9a0c19305954cfe3309338a67b48ec116533b8d9e420a99cc3610ec94cde2e581a6a66b144c3f4533389160382998c4f909a14cbe03781a4a6174c2c439532d8a824462995c32102ba09b2994c59f02f54b5607192d4a64f14743a553258d26123a991c69525254c8638692bd0ead4c7e03981a4a63b167c0bc53198dce1d8a098d319214e04c298dc64d0ea909962998264a63314743a45317a0ca4b7298ac51d104d4c4e35592e8a6230bdc135530f880e1072986c6b90e9d4c2e409849ea61306748c15307800a158a982c62d0c42160a981c34925b714dc96d530186921d5a96ec53925b94bfe43c92bea5fb0c943558748a5f74aa425952f9890a1b3c24f880f0ead4b96292833d0a7a0d743b187650c4a4b9297bc64d0eb14bd612a8290a5e716741cd48158efa2052978c19905894ab628c870d255a1d22977c33d25db14943a752eb880e106a426c5d50e1d19f6426867ca5d30c94859d0b30e914b9e2e381a6a5cb170c07e52e3a0ca1d62970c7a910294b7e3f38866a5bb192c3ac52db8d9e1d5a96cc59f02f94b5e0b3828ea5ab1a6c14852d383060a7a968c40708994b3e0718292a59b170c37e52cb8b920eca402c80508914b2632b8758a58f03a409650b3a16609aa962c87f20ce) (ReplayFast.packedGroup 6 0xd3496e559583823fc275dc04d1d75564e3d187cb04d1564685e826aab1f21dc3bd8f88a9d7002c0098084a7cf148419594eb27cd563600d800d016d562e1a492dca833198ca0c544d8e7614b42a2908906720d7c12a91c321361af49ae944d0cca506aac4d1272ad5561e1488049051d55060999540ab0b004400380b8ab07007400780b48bbf19bc1de85deab030ef4910557f87561002abec1f101564962abdc0b902714b3e34d92ceaaf30d2429c83670f4e4adaabbc10d261155d62cd863e9d5714e475555198bc65462ab9d4950eb155c60ab8155045955be2a08766aadb02040ef556b851a54f40bd55698b3e18faab3c6490ea5559636b875aa80b095435d86b32809470e3a091c2aac715bc31f5561821a041c011555faab601cc115555d86a65492a20c73f2881556e118822b2ab3171c3f8555786724c32938c09724e155568f2803b002202d2aa9d09b2aa314b4a4c8611017d553e294862329311da634e8768a6ab14ac19b9354aa9b47c48f28138aa971a3430686be85431b4c15055498916142aa4bc33701e6525aaa3c79d0235551634d80e3210952ee1ad94baaa8714dc36b92b9090a041497d5541aa7a4a1c146553f90da1d2a98cc35d263154f614685a3052154ee09f8850aa730d6c16352f186b64bc2a05c255281554de147859f28c954d60ec81e100d2436aa27d44f06294c1e08894ee830f0d940a64185830e0614983553380ca0212a98c543028954be37382c8aa5b14d44018817089a13cc259552b8bf61cbaa94d07320d9549e1969504aa4b0cb41b6552380f60462a90c0eb25fd547e2a18111028954762e586fea9d71ea4a7554838152520c011551b8a8a4222a72c5bb29c954662e58726aa2f423c1b3529fa53e047aa88c51b2a2150de09f810d020e50daa8ac79d023d4b0e29c92c2aa27146c18e951181d604b2a87c06500d208aaa4cc73b251e02fc2a285c329315436368870ca9d30b74a61531b86964c6a909c73b066a14b49a4828504e6484c09c426f866a09bca74550b81d64212a84c33502e652f2a83c5730af2199aa64c33502e65322a82c35706d9540e007802101ed46d68f8803d236954062a1810f028953fe00881a4a9fb070c0db8fa6a0f30cac83c54fb89121b7c3599466a9f3150499c54f787ea022aa7ace55037e386a98bc34d262d38fe1e08e3ea9e70b741b654f19c4e06e472a54ef84aa0b12a76c4f9027150960339424a95f0caca57549186561484a4854eb90f21d22a74c20306294f1e9e3820ca9cf179c2c154e58b7a1d9aa71c30f041952cea598e26a9c303dc14654d98a424fe407594d8a9bf172c03781a88ec3181443785bd0ec15376071828ca9b716f437f52ff865641e43d492fea9b34b8484254d7869e4b6a08bc32b022e41e2a6ac2750629534e3e7879ea9a30cd40b980f3051948c60329230a99f095437382c6a99b019c08954cb8fa60a8aa64c03b0419531e1a9836ca453019c91454c580d21fc2a61c35506d9034603480d0a5e3043497854c18f9e1e62a5fc35f20f552f6056820ca9771bb408882c8a973001c0d254b7a66e43340d2807309a552d60c18105054552ce70d81b51ca9528612a948b044a1cfca5054b1868a0d9aa57d07920da515e0719456a95b041436b82a2906715141b18832a957095c06a828ca9530c3c14a54a7863e1d22a52c6f90ecd528e35c9348a6371b4498d54a184aa08941ac87412809527e2e18706a2171994885549d8d7605bc14953e3817e19649f1549b8ba61c42a4cd08901f9525e0b6828ca8e70d84332822d0b96506a419c83328e6506a964c53925914e5e02f9396a92b504c443549382b25182a48c74b214e4f9aa47c63322d952363a081ef0629522e19a81750d760a3aa2cc0b328b15226365928ea90f17f40b381d8a90b095c83d547f8a420caca3f812ca8d30334a3452ad8d4a4ab29aac0f326a9520e0ec806903c1520603780cea8ff429c83647718d121c2c3b85113826e02cc889547d80e606a2a3dc6bf052151e607880f3004551de35f8292a8eb0cd41878275041920ce8bc883300de496a8f5c56523d551ce166883300e60512a38c105023551be18783051ddd51b60ca808103b951ae1878305051d51a60658022a8cf096434c47718ee23ad2a32c28f052201240bd546384b21acc88850dd8dca4372a30c2570045517e331866506c21cf4a2ec33520f6426c12c8582a8b71a9438654598a5604e2a2bc69b052951563ce811ca82f1bdca0b5453a852001c02090d30801514611694490461513619b82552899513e206840f03e951361b0873d0dee1bc47774047808e100a777d09b1dde0c52a25c34521224fa2a24c06f0fe1511e175944582ce076aa21c5fb0d0d510612c8314a87f15a42b28702a87b0c5484d81ef0b0550ee8b380cea87301cc4195437a11245aaa1ac40107f201043fa54338fea496aa18c047073950be00c8112a85b1a4c2c1542b886211f2a14c40307f201ac869542780d20692a12c06524b542060f5833521020832a11c0b30299508604b81f4a83f4a3c9d880bea83b09bc18a541b8a8a1d7aa0cc6650b05505e3788582a82b0d1484854138fce0d9aa08c5452215503e373928ea81b192405f540b86b60c52a04c16f03c1501e0f8929ca80b160c9eb819f058d500e12a8f70a7af1b843758582818b)))) (q (q (ReplayFast.packedGroup 6 0x4c02b7ac10521255bce38b87191fd95bc623f9040addf13fc2af56ed9596118456d56eb88ce2b0ab74c12b2186152a8dec50f0a5e46f4842517184a245c2b73d6e30a9d5b9618f93f32dc7504c41a56e190c2529ab6fc6a50a3a14bc88d882d20ce1d12b6ec5150a1e287ab6dc36710cb59043f2481b90362192b6cc3652ca95b5e2df83b2adab4474ae556d388be2872b68c31906cd5b3e297854ca6174bf4355930aad9b0c8c09656cb869e2ee2ad5c2d72b55554619f9550a99f0b54a67548785c2521a7c1c05d1f0522ce0dc88b2ad3f0c74b4f52c9869e4b22963c035258d4db6191936cabd7097caf5418f80c6063a97cc53725f1218e0318862ad93144c9db56c7866e51e4a49829498270d34609412f863a04bab62c1bf03623eda971c53325c61532b59c4c12d655b0e1a48347068a30827dfce390796393a75ecfbf1d7a085c76a56c186521d22b4fc3272d3d04bea8b812e91ff23dc48186a511fd5afe3d093f8ad7b16841ce56bba14e4c52b5cd6ad14915ade55f8ab12d6b4c5452856b380ea0ee2b58c5cd0b0550c621b9430ad2f07040d98fb6ad2b5a5471c96971c9d5a26b448e4f03723882b57c56507714b8e971882aad5b090c53256ab86120c0414756a981b203dab53c3fd06ee0e3c2c156a5a4ea0ff2b51c349221d39760378e5cad430c3c12a9450ad3f0cac5fb569d879e40129fec32727f95a6e458846111595a6668a81c31b295a56b4a900f078640aab4bc3c11c815a561e483cf1ff95a4e2cf8644ac870cdca3c94932c8539769978e5d23f93fa6288850f15a938b671681c31fd15a469ad8a9ca357166c8d58644ad1f16542cc828ead1b143c9ad568bac762ac2b44c1b703863ef2b43c59707355a16289850f196132d636886d719695a0e8608748ad03299453f8239158159fe28a85110a1e2d9a9f5ca2b16322c5ca908afa977b33aca908cdc977314cc9f54b9d977a2ee49ad8b9ca9fb53f4b3f81b91c3959fea7e8e2ea72b15a49ca567d8c5218bc1ce567b941a29145239521147959e619b949305220a3c0a99478ace3054cb385677912e08e444952978b3e4a5a9c3c565270d59d628985150a222dbab39ca37155e08f4536543d866a50f25bdc5130a2a143c5bd567182aa075ab37c7a126f159b6810903d0792391ab35c59d072950c62ce9430acd30c7c1b3566786020a32b32c06b1f35507613d941c9d5f1cf412a8eaeacc704ec07056619fe259840da81c11c39598670a81bb1ecd597e2d485daacbb0c3c1828294acb70ee4b2cc571091d595e7508f92acab151c0a6565380da01bca77563b94de08e452a4b89ac762e22b23c5130a223292a30d09b28c20c52b1cc827157d2e2653596392c8e2e227dfc219042a3efab28c5710aca1afab27c1831f4959369f4831f2121592e8339314ac9306e494a52d386964b4ab23c2371469591628985110a1e336ab21c139004613e4070547b85221a34a9e947aac831f742a8563bac76292c1218a2eac7f0c6c18f8a62ac7b14bc257542f802250bab1dc239047a28b2b1cc23714a1553e1b1954eac5358a40a256378d5257eab1ac69b0e9d0a9e18a82a7045556ce19895b2a16b164c85a56338b461b02b18c2d705ba0982b17c2db032648ec94e562d8b461b1ab15c59f02fd58a615e8314a93b0b84a4e54bd82d252f2aa9c3630e7a0cfcaa9562786c6503c9a18112ac4b57dcb0f5621856e0b9a15ec2bd2c41588e01d916cab730024adc542da11250b4285554f8e7a426caa7476186ae164c3b0562181b6587e34a8260a5670c8c959561d843e0b3a959c51b25654af695e870ea8b30ceca2c4e49836a3922ab2c34d2ac9586e34d95faac330cccae7c3512b9d585e12895fa84d70c64135560986425822b0ac04904192f8e18c831b17c5584e12d9604ac130944b045611863e1d2ab07c4890a15583636f84890999582e36f86e926095826076826aa27f172489f560781da4212a9ac5650b3e54d225ec5710979581616d9182a73f0cf49cf5603867a0c52b00c5a10d89539e2f994e6abff083430895fd8b3e18f2afdc3232b22567aafcc099082552661b1873d21365262afbc0190026033aafac6a9210952663129498a17b42f47c45593864603a4ac98f88abe70d5cae255f18d2e122c13055ef84ba0b1aaf6c19306b242baab9c3492ae557ae2468698abd30b9c0ec55e79c9a3c9408a8f58abcb1cfc12f8314abc715d42bd8666abc3006400580b6a5d31aac28c80ed25d1577e18c95caaacb14dcab255dd8d361d22aedd59f214e4bf2aecc60121d1575e1959494abab545c7c455d382a605540ec55d186aa0ba41b655cf85b20db2ac8c0ef2b2157360678144a2e304148b855cb86920d9aae4c7df20ca4b6a9a3c1d9268e077aae3c3532b8b0b8c1b655c386661d3aa52c35d2949570607795bf8d5209aaadec5bf0b0556ee242849cab73001c067551f86b6547aadbc33306d956d61aa95b385ae0db2ad8c60103bd56be94e830f230556b6aa387a2a4e3088c9385347807e4d1a84ad0952b4156ae0c9923b268204ec94e5171869a1b5c8b892b8a12f0a7c3ad81810c92425aad4c0e904d5569e15c822aab4b16640be55a381d204a284ac7a910f24252ad0c5211f11567e191851b01de04b2989c52101de4c4aacec7a12b371f84a58559986561484833874aab2f) (ReplayFast.packedGroup 6 0xde4b584d4f8e821cecab4863d041610546858033277101b603681c51b3534f639f873d0b961bf2036c06d1b1934ce0249254824b1cfc39e871b0249347e02a807e8f73140c1bb81530b4a13f43a08509227e362c1e88d830f2a0f54b9a8d891aa64b5c01488450f0e045403f8d6900a21ee2604cc0918fa3602604c7951b12161c1e480592e56013488f91551b0e20fc42285c322621e1c6c5882900fe35a401492551aa51ee626090e688670f0475a427d8e7e1cecba641d18e821cec339867b2796347a036d72f00da34b2092c5c9097e1bf2036cd9b2c5a5d1c036866f107e04941e481af03a21ee43c380572dfe16bc3a0873b2e52176c339827d25ae10cc6a2427dae8e01b4337883f035e04941e485af0bb619cc8c5870900ae366c42487b90f0e5bfc3fd9163094a1cf413e8c090e02170c16990f298131d0439d8d470867082cab4427d8e821cf4333916f1bd507466cd974700da1ee43c3866f107e04941e48d610ff6458c25280572dfe5d1c0d785090a0613f4283827d03a230242198d3e83a31c24b95839f2e8e366c0e881af0e7a0b4c0b38d330e02161c38585cf22aa474c6e74c0998fa30248aa858708663512604c4331a7909f6ba381af231615842c3867b1bae31f46e6412580da19bc41f97470b5e366c0d7873f0e76049413e8c090b4a357c6a5d72b0b4a0ddc0a98d390b0e375a13ec27d181316bc39e8da5079e491490a86731baa4f6c6dc427da76a36e2092c06d0cde20fc3dc87872e8e16bc6cd81af02a61e5409283770b4a5cac13e8c7d1a7109f602b8587181236fc1e896ff07aa09f46a24d399a720f4469dc67b0bb534e63a085090a0613f46da8dcd227e17146e78dcb0e1619dc2ec41259b361e54036866f107e1ee43c39747035e5ca40928d3907a20f3c6d04d398b5e176c69c867b1b4134e602b802d00fd04966cd879500da19bc41f87b90f0e1ed43f680572e8e16bc3a0873b024a0ef41ed8d9f2dfe00b49dc8d3b082a167c1058644824b5ca40d78db3079e1774384855d09d101b602b9747035e01b41de83d1079e0f240929249235a34e463e8d9f2e9236a269ccdcb1b6a4a2c6a74c7d809a4e22604c5871b9a4ed46df47958e7e1cec14187212c6504968d6973a80db366cb168d9b2e8e30240928c7d00ae06bcba38c09108a1e1cb7f883f235a492443e820f1b52352c69c80931b5a46846b5806d2e621e546cf4dad9b521d0439e972d1b5931f66cd9747181204944228787005a5c02092d729035e015c8d685af24360a6443e820f0bb61774339870918fa4b5c852802d06de21f41208211035e015c8d685af24360544b8087830f0e1fb49dc8125239d429639f873d1b5a42946d44c7d8e7a19b46f441258e761cf435486a50d3e158c204812510fe4c6c65d82dd18f958b639f873b050658b26b0c5a50e7e1cec6afc2830d8d302602b97470b5e366c0d791ad2e9630246e5867b1ac20a0c1408de91abe161c01492918bb64834b804d6180ae46b42d283770b5e486c14c87410a12140c27e873d02a635846f5913f1b7a3704b7f90f38866350a6e0c7810f0e44c442291630ac2129438487009ac3015c8d6873f0e7610cc6a196ff0f0e211496b85611bd21c24b194c09ae965d1cb95887d041e06bc2d780572436366c39f873b0b8637046f796ff1ac2302496b8d33086634f46a2867b252258ca699c5a50e821cec14181671a8a10dc3224c09ae8e06bc6cd85af00ae486c924974b2e56170c6e0887d041e37bc6b091a12dfe1cf441f913122c61b4c36b8d3305c2059c16e8c09047232e2699cd33027610cc6974d33886634ca6b0c0572dfe351c03f80291ac20a042194def8b5e1cfc39d873d0f021e1c898884522c619b433985610bb61c2436985872e9a37ba6e0d72b0b861714924873f0e7635346e08db5234219ec6b690f30f0e211496b85611b7e1c24ba6c2832c6543ce03680572dfe01fc69d8029012643cc6aa574b835e015c8d6972b009a5d1c6cd81d12e96170c9c48dd4ae975cacba685c52e955d36b9593b50b9d5d2eb95887d041e1cf42e786810cd95d263a08313061a1cf42e2928b045619c2ba3cd9b03a2379a6e4d72b0b8a37840fb8057240e4ed433c8dc8a2df1cfc39e86fd0dfe129414c916eae8b1b3c6f9516fa2de458aadec7410e7e0de4ade57438e82142428184fd1b5a367c1bc913eae83009c0148d30ae7f009c03f573d9866192c618573b9b7236946ea85c52e555ce66e297379b660f0c69657358b4a49e2b99c4c125351f0612687c10f8a19bc42192950bb2161c6c457318e821cf42e28670ae5f073c6cd572d8b8619c2b95c7410e7e054c1bb85a50b054f663a0873d1af6363c2d79215248a365c33993d8a0ff085c83f57298b12161c6d55727839e022ab92c1b92e47018c916572180820e5ab8fc2df298d5c7623296c8ae3716ec2e381daae33297c5218243157548b62d7922cab4f0c3cad3571781d656b4a88571586925b9628996e4ae271934887571186525b22986c3390a4a4c32b87c0eb20f25c368618856ae170d5c3b15707ae0e40bab84ce53205e0f1c8205705ae0a40bab83ce5307864052b82d015077e4102b81c2990cde46fab7fc0272dfd5c0602b96ff836e01fa8b1c5b922c55bf60e993b2adf35be43ab56fb80d24812b7cc87f2def1e8483c5495a92a)) (q (ReplayFast.packedGroup 6 0x8d465e83fd176e0e243f689f28007000c6a04bb78b3e01b49d98037006634c45d5cd8b1a6d27ce21e85b1046a01b43fb83a500a239ca48cc599087a1d0439d863d0b3208d43a0873f02a619cc48c8829883220a248cccd1197a268c2f28582921f0194739479380ba10fc92545a38b4636ca3c7c78f1232363c5e7478f8bf6179448e85828b4710cc6e884331a1a08d4036815313e61e3c2d186530e121e4c3a0873f0e76374c31e85e30bf6243c2c1479380da142428184fd0a0e1e4c58fd3b31a7d1e3e3c789f308660e7c11a806d163e17441fc8bab0932375a58fc78f0866343411a806d163d27ce3c784331a1a08d403689f319862c7e58f884b09322eac489806d0e821cfc39d81532766167c6a085830bca18f258fc0e300da0c1c27e809f083204e45db80eb163d330e2d68cc30cf6031a661c78f13e601b44258499147927ce39f873b0b461afc384871d1bce1e4c414c06d1051212e03693b31a891e3e3c78795886637423c7cd670f2a1e3a414d3b31a911e5620c87951a6e01b49d9479580da167c6c5478f886634340368a388ed301b420c93b31a61194e2d18cca8867366c6ef87951be21e3c6f98ddf109608d438d8829086606444f98d5c8323369c2c689df1b0a018c2dc815106e21cec39e84991d6a1fac33791311986458c8b285c3094a378438082990322195c3298d010ed2340a219c71b13be10cc6c649df8e7e1cf42e582b50dfd10ce33981810f2a5ca42d6871b046a01b439e89f31a66458c2528701053234448df81bb19fe354c21987ed1082277c1f984e49aa73a0468c4cff9d02343a414cddf0e36212c11a87410e7e1cf44f988290b5a356c37e86ff094a130c14c82b51aa6018c67f91630cd21ff41078d889aa735f46a98d691d6a35be0308f329ab7172c6c685c30b96377c3ca823510961c6c4f988290e7a33fc14c8701094a34cc8b14cff9bbe1e546888063046a33fc9258d339a661fda688cd330f6933fe0318ddf0f2a5ca42d682350322344467f88411a671fb46cf4d118c9e37b267fc73d13be0fcc6608dec90531cf46d38d5d1d6a12643f5866f2262330c2d385cb0b8636146f0806322c6459425288290e01330e39f873d0dfa1bfc25282b522c636124f9c71b109608d40368d8b0502159417482b51d0227cc6928db51b0927ce6968d8d037645ba4efcdab0bb520a614c81910cae193c67f478f90960e7c3c786731b36277c4148dd31ab60ffa414c9df1b361e3c33985b5109608d43ca83f31b6627cc6928d290b121c2c2eb8841107e1fb489884331052343c6998d1093e71e3c6d9884b1bce00b402c85b5046a162466188450f0e070c03f49df9b361e3c6ef8db30f2a16d4425823500da35bc4ef89f30b1236946998db91a52330c41f91311b59330e33982351986175a6d6c5b51b5936e62c486730b6a1c2c24c85d7107e44c46878dada71e12949274da5846a2b1a6b7c5030d96141c1cf84d7249d356e01f8da50b1216d411a808d1bae1c2c2eb8841107e1fb489884331052356c92a8d6e93bf00fc1f9919c8f1f277c4258de71bda1e3c6d94dab9a5a06ec6c64cc3998627ea3c7c589046a01b43a0873b0e7a4ecc2cf863d2ad2352420a81f700660e243f587ef0cde1e3c9c08d51019219b46c6820f2c91277e4f9867713be15944f98ddf198616d4425823500da27ecb9485d71082366c3f68d8b1b3f37c46d984331acd362e024924693e7212c6f349df93be167c4f98cc38f2a366a4f9c06d02a61cfc3a08583001e05f48b3884b1bce27cc11a8677132a0fcc69649f3909627ec0368cc30cee24644f981bb05aa1fc46c64cc380da212c03d96990cee24624fdcde70e1637c24efc5b50d96212c1cf85030a0e374c6d284cd0b3e162411a806d0e82142439f850309fa1cec39e850702a6160c9d9863d1a7e10540198677071227ec4ef87ed0d9e3bb2425ccc307e2367c2cc823500da212c6d58ccb1b4a375c6c58d5b249a364a6c5c5b500b21cf424c8eb50fd644c441483a71ade362c5e586cf178d36ae2cc806d0e821cfc0a985e90b06140c1cf85070d96133446284ad1ade22446c5c1b71b06441c6c9484b99860fc46cf859900da1d0439f8153109617a42c19167001e56946c587191b25362e6c587f105aa36626c5cdab1b15212e66183f10a0e16646cf839f00da1d0439f85030e7a054c6f985bd109636b42c14db5836e45ba6d6cd831b5706dc4484ccb8e7e1cec35f4cc39b3e330c0368599184208d43a083130e7e0c340a98ccb121e160c2e0822d1b423632665cccb0b8206dc6c64ccb8b3208d43a0873f02a622b42c14cc380da16646108dec99833304327865719953306661864d1981368610b8b909b3f01b4a7b8d2c9b1f17a42c14c218b764a2211acc21046a0ef492997389b031c8c2744d0d80da142427e93b3087130861de8c1980da022a41ecd6b02a616946af8d8500da39fc0db8dc884fb1c243858d8f04fa36aa36ad2531b5108d611a83bd24a636ca11ac3790e820c4c284873f0a060c3427e873d0622054c1b78d810b120f3c2cf8d5f227e160c2d385c51b3e014403a807100d60ec468882cf046a34346898d2b1a4e0a6c10d8151183a306461081910ca21b5441e4d9f9b020f3c1de8d2d00da3e6a6c4c7b3032136066f38d6b82a61664ade4d61a1be0b3a6afc7410e7e) (q (ReplayFast.packedGroup 6 0xcb9585c50cf601b475d84950386084414181d108a6169c73f81f706fe08d402b856100fe1e1c4228d4b07aa481c36a449580da000c75d82110506074473f81f72e56169411a81531a3a34a46b58d5f0b8a3494689867b1a4e27cc0dc8919216d084668a81d100065cac10885cd1b8908460e8806d27663644001972b0b4e08d42e284951b2e2e446bd41d19a5a000cb9581d10e820ddc39f85a522ba170425596991b2e183c001823500da08449cc927b28625d02307c06d1bc24ecc9048d40895734b43a0800306ee1cfc2d281d122ba5cac2e0806d1d760a0c6f381c31bda084602c9209223e161c42541d180065cac2d282110956074433c8d250b76349a255c2110ce6000c33d8679095637846ea83eb24a512ae001972b0b4e08d4036873d0b7636149d98d41004e465c4874211846a000cb9582110956169c0368e7f0e7a183c2dd8d8527661254487820f0cda18cc93a460f80b2000cb9585a7046a183c6c28d87087a0e943fc880b274210546c183eb21dd183e001972b0b4a01b473f82350e821cfc0a981b710d637849d985bd0c1e37ac01388630f1e43bc3198bae89570c4c1868d131a4a16ec1168d27087a085c61785e51879084611a82110956344c69381b910d512ae2e8839f00065cac2e7806d046a1cf402c81c309561ab403f80272766183a356c7812e063702307c86b1a8512ae0368d872766482469a4211800608440e184ab1b0630246bd44ab8386158411a84ab2e01158603693b3092912ae001972b0b8608d43c087870cde44c442291bf252a458c2b0820f0da637bc6cc449580061694036802717565d02108c0032e56170c32483710b4e01b475d82631cfe07dc2d282350e62341c6898d2b02a206e468a82831b1634a468786890e164b5c2c387c1108220fc1088853107244c435686af22c6459428c8495095610ec30787968ca7000c60c83d900da0134220865288670fbc045427d9bda10f46e240c7837616bc33d929080071e544148d6b06f2031c3b884531a1a08d4036873f02a64ecc2cf876908664c146af85c5000610646a08d431a6a16249dd400382a620a42cf8d5f1ad6031c00182351b4e21f4ba18d7d04fa015c41d479590521dc42298d0d00da0c4c1868153163e21f42cf86491abe1e541168d7d042e2e4a58fc8291ad60de4063877108a6343411a873f02a600b458f859f0ed210cc9828d5f0b4e17146c28de11723085c4874b1f818e00b4414877108a6343411a8589225a1fb442087950ed22c7c339965e8f2b20a46b58379018e1dc42298d0d0e7e054c0e181b71b0a1da43ca8432818f000c0638d6b1b89031e06388288ca754cc6a640c78ee2114c686806d02a630b43298d192766167c3b48b1f1a16357c33985a9018e344a329c65310fa2c7e1bc877108a6343403687410e7e054c9d9859f0ed2357c2c186730b4e17146a18d87018f06e4063487d86f21d0439f815310fa36a2329c77108a63434001823502a619d4329859f0866357cba181f71afa09f40dc8217216d194e2d487710cea08d42c48b910ca6175c42087ed10f601b4284850309fa141c58f46538e12194c1bc87410a12140c27e81531bae167c385913f1bb12e46035803f00da2e42616c3790ee2114c686823500da1d04189873f061a054c6d38d252766167c6a08d5f0b0610646c285c51bc208b410b8c2d07c6374a5dbc03f1d652e461f1808893e71c2c6958d23024a34523b8c7711ba124661078217233e344a414c0031b891dc60018dc5046a01b43a0873f02a60de46b587711b4e4ecc2cf8d411abe160c0198d850b4e17146f08217121e20a4692490f836e015c8ed477186f21d0439f81530ee221f62e2859f0b051dc60a9877110fa167c6af487d80da06e40e18d1310530f7cb32477190521dc411a806d0e821cecab4843308e628da414c003046a01b4189830d02a636a42cf8d5f2e8635f4116827d042e20ec5c8805707be34623b8c379046a1d04284850309fa054c3b892150b3e357c89f93d91bd658b496b8de88ee320fc33783790e82142428184fd02a61dc42cf8d5f227e361c6f591a11ae20ed46ea477190821fb42c4823500da19dc3b88baf07be167c3b48d4f082a00b41c44771907e19bc3b883790e7e054c3cac5cd26091dc6189830d045a08d40368d8d042e21f45c883df1a5910ce3a0873b2d250236034808480071e542198d0d000602342cc85a38e821cec33f863c811b36cc41484331a1a1da40018db30866343411a806d011a4ecc6a087711a5e168c03680c91232070c4878d12923306e42d14771873e10fc3c98cbd0fee0ff43f693b9006e359c6a48133236906462e38670811b36cc3398235011a379c2d68589217502362198d0d0b3e000c2d1806d0ee236340db8d8d0b4606e469287090b4608d403681b91b2a02346c58de313f635740c88de48ee31cfc064938d134610fc6a840039bda10cc68680030ed31d0439d95fc800710cc6868db3073e246421e823500da1d0439f873b02a619cc9d9859f0c8a000c982899313460ff420c8d371b1602343b48d45093226e2001cdb3087a01b49d984331a1a1d0439d859f0c8a07dc00185a3046a27cc20c81c3037234dc6858d351b16023401f85cb0ed235140be8d4704c61dc24f9cdb3087a01b49d984331a1a1d0439d859f0c8a07dc0018589073e) (ReplayFast.packedGroup 6 0x21643fd916292271cf40018d790ae615f437f89df05a636340d8891c892f136418380030622008400783771b6612646b380fb051e125c39d873d0ae615f435289ed1416244c36586ff05a22634490c3491771244e39d873d14160c1c0018311051e35e41bc837d09ae37cc36889fb12ea441c1fb82d31b1a34b40d989208fe71cec65e899b0d4a26623b9cddf06ee36cc2c68003060e0c444898c2d12ae0a3c4e58773077a32f23b9c4a506ee36cc0018d7900720de46e2857306fa08443f587f322621dcc0b181af22c636344ef927f09ad272e4e9873d13b615cc2be89cb0dfa5d1265ec3791b8a0ddc00b800f010e5cda63ec709000635e4183831104c60a3c39182e1240a379c69681c1219d244e0018d79060e0c442b98017185a255c14782d50e460b846f389130fe230f60da8d8c985b000c6bc8021001e098c13380fb1acd30261bd837d1be2142a5e8c82d20ce4bf24fbc35d299d27ce07596e890c744342a447979812218c3cb487d8a4a1cec43e47978f2e30b43cb89c58a4a3ac24cfc5250f8b14f42af47978f2e1eb44ee88db0f8a22323d6c5270f591e5e4f9879713ba267c2bc85730cce27dc4d889c51416116488a49f78f8a052444649f393ba27da3cbc9dd133e15ac2bc863f06ee148c1bd843901662f44446879711b5267e2bc85730cce15ac31e8471132a264c4cf864b1bda27ca4fbc9f70f8a052447e4c2d8e7627ca60cc9bb11b530264ee88ac97a3266c4dd88ec979f428c9f44bcd8d8e1cba5e0c1bf03623ef25d7c53b099d2eae1a99148849744f41254b998a4a14ec2af4b21895a39d24eec9dd16412e5eb2088769727488c24e4b9187863c62590c37706f25c1a58fc5290e9d27ce1bd837d0aad24e6a8883270c6624e24f4c45f11e526ee3e087f90f2b1e541bc837b06fa26ec4a985550ab20efc6e2850a9377377c1bc837b06ee0df4b8285578ab6155c285479586f20ddc3ca84532e0a0ddc2aa85591b6642223fcc7c106f226ec3fc83cd077e277472249bd879e38fa4ddc9bb06ee40341bc837720061f041de8377078e26f471e49178f820ef400b800f011226ec3e089171c9a0de44f483bf1c8927a61bb8e3c922f1f041bc8377122e56644168551079a0f1c80149178f8201f448b49e1866a059ca54908c8f871f0c83c49dd877a26f24e6d6bb26f126ee4dd88be93830cbcaf949bd802e003c04349bb88a623344dcc8430aa126b60a68919865a5c7a3e0c7c1119a1f163e2891912a715742aa85591ba2422248cc7c51232156c82049199bbe21f629f908890c70de400b800f06ee11dc1fd83f90bfe021241cc25505a24b523e0c7c50aa220e441687c1117d210eb5f882c90731f143ca87f9919a212c2a847958ff2156c3ca47f986ee40323cbc4710f2d1f16456832b0a4220e43e287f91086137426f89dd10c62732421c8bf10721fe4421832b0a4254844f08863890a544407588538f46204c24e484389b2214a3fcc8390a42210c20a8457107620b441e84dd0ff254844dc484390721484acc882d123220f426e88628f8b1f14421887d139a148442589198a9a14c44dc487d88a61e5c4d448438f8a22b441c85210f8220b4421886309ba20f4466486390861484a9089e90a9a14c44e0483d907a1532421c83908a6137c3cb9521135d20e641c845306f20ddc1fc88430bf615f43a1856b0d7e114c3cb8377117e235445886a50f8a407241cc45306ee0de41fc88430bf620e4429c9e92a422732421c83908a60ddc1bc83f907f615cc2b588530c0a07540e988cd08a6049c3a1856b0042003c2be80f70d7e0a4c3cb88431352576c4a9485388a60ddc1bc83f907f6005c007860101091e5e29187969087234422c88b89073210c41c884bab3220b2421c531117120f6298852f137520ee1959067264d20e6290854c905320a44d18465137920a622b845f13591fe64d7845713811f1620c94908f87429c9d347c18f42419c83c849920d91ee634d80e328fd1eb639e853d21111e5e1bd83770872027ca48479586ee36cc2ab90888f1f1c7c36040478076011a156c2ad22a11e0630887718c2a08c23b4c5650ade190236ac0ed01d22c82357cb9901d62c6a356c05900561eb2329c58b0bb5183e19485130e95163e02091a48ac310643c844ab8b1e07f43e19102892b162c0df9154842300e41c5406d8a4a570a001c21100da000c6e342358dd21332001c003085a49d2108c00318fa01b46e841d1865642449d3406d800616940e89143046a1d041bb873f22ba37540e8806d087a194a036c211000649d433d806d1cfe18cc5744235800649d42d281d1228608440368e7f06260c3411a867b045a18cc24a873d17a22f045cb86571ba9125600182110b4a07448a181b91b0508d600192750b4a07448a184d504225cac0368ebb1cfe140c39e85070b8613346c18dd90c6619ec0dc8bcd17a21b3c36b8d93179e0b545d0421183a2000c10883ef07da374a108cc1903a3000c2d2806d03a208446c58495095620f4001972b0b4e08d46dd8d550b7617040148dbd172235fa255c49500da000c2d282111b163aec14181d108a65cac2d38e7f03ee0ddc11a87410e7e054c2558dbf1aaa161c01481c30cf6031c69c8d7f108645743e28dbd049a4df408a820f1a9a35b4159932e8957054c00185a51abe125410881c30f72))))) (q (q (q (ReplayFast.packedGroup 6 0x2332505c17d0d0d26ee0a3958292571dd43a54913878a0f4471a45818a321214076930a82fb05f446681490b0121f62aa898c82cb0594604458182fa233443e85230b0211d4319837706f6560c21c48fd837a06c40df8e2290fb21f40be88cd0f2e15e42b5800f003a15642aa80b70c8a4224479c3070626000c10648e99ece06dc70a487d82fa21f446647ad911a26ec43e88da83571554844417d8f5a05f43248a0b1a5606aa010c021001e007419f852d294618c407d957a835722c449588a882fb23cc695837911d240a41bb900d1ba21eb42c08673001e00741078147016e3a540be89130666531c33f88fd208e1dcc2c4972507fa06ac7dd417d86a615ac010800f0afa0cbc0f594c7041a0c54a0e963102f934ae3d68d029a330b8ca614d1381f604e260ccfe11f960f047ea4a0b8b021b6c47049c98a6227224f4c32d1415274e7d181b91ee924ae28896a291ff0d3488747f38fe64db2479c5810db615e42b9867091d31a042c047f99a32236a3d6c5810c5e18cc3d6888d028e23a446d85130ff21d2a474c5810f5a22340a386db10da419447086490a661d641a488a88ff30c7c194892a8f5b160431785470ff2236a2c0c7ad119a541c4e98580907b3fdc7f8870b1ff11eb6a8388ff11d11606a83858119a219ae2bc856b107a19022c0c66b0b02541c3d6873d11e51606a83866b113a16042bc856b2aa218f2335c88d11d2254ca8385790ae619ac4ca801d001e02dc0a681eb06c21cf42bc856b0042003c2be832f041a0c5431e95b72c6242040be49958c76306247fc55919a123f61bc8377201a40a41e0904691f34d3c9a648e991f21e5c46688e911fa541c00b8cd10ad615f429486bf11fe415a47ec9bb11b623a42948cd12a0d23a63cb847d11d123e62bc85730cce1e5c39e88e911e711f42a28d1291d31e5c46685730ad60de41bb9507002e23a41fd83f90c0a07544d88fe691d31e5c46689dd132a264c22f9040913b0dec1bb852b016610e241ec5290c7d005e36d854506c63344286883d281e5c2c9a186cb002e14a44688d2b118a14bc2a5882b102e227408288a0913b4d8445f40178db60d8c668850d107a503c2a291192686008400b96272e161b2c0a381450182306432488fd11f223a44f4852f020a152c415952d11e520f64548cd10a1a345441e882d20ce595439e85451a26263445888db113a4c9a695c4651161347618f93269a230c64a5849178a2a245a65ec2db268127fe18e971693db0cb468749d38db626c6468845f1171227618e831f0632223446d94a3113926be23e904093535bb423296ea92e30f2471b49358e2e4a3a36dc9ed0db522b6a8880eb253d1f0604f920e8db7160468e95511a3a34443e088ad126a26bc4d889a927d221dc3ee86da926b22b43e088b90a62115c2a7882d106a419c3f38935117e4fa446d495d877a32f24a2c31901da1aa49888366926b1cf44ff89d3063e4c5497e893512ba24b44b88225128a34a61a383669a4f59bc4164d2588ae153a68ed6d90f8134561b1934293db008400b801d0a8a4fb41b196272b9923be2ff8086915b144c28889b08f831f0439e8579004215f400e88a906ae22b446d833311de5414b18831527da18c40fa48ef915a236c45c85310ae6005c47789ed0fe24cfc3308143045d27b645083332a0a22440a3801d111a15cc00b80cf113206a40c188bf2a0603ac947925b13da3be2477c147111a18bc4778d07113a245e2a590c326d922b645c8531115a235468e8547122e345268ec5131a3a0b7444e8d23a1a21fa268ed505066234664dd888c915b22e445688b1080e14c41ab9343118a22fc24285130e66152c415878b024234560a3888c915b151c2c085790ae60de400b800f0afa22b423985fb1a2a5a9c44e8085065a57ca456c357268622b427089dc9a2b098c3a1856b0042003c2be86c701f622fc07686ab1e45344e29590888f831f04681888d1a2314ac6684d0f85be0db23e0cd030c5e22e422d87c111b5343608297169a07340c4584d0b82ba0944ac94d0785a2549a681c457117123be28a851111dd34061b4831499ff000c79b4cd18e7a546a665c51b2be9330eacf92e1093d32f627489dc98fb1b2c8fe4c3d88b24c3a4ccc349133130b619f813894170b447bb4957865a255a4f6c021002e0adc8ee49db8a52555a4ebc6b913970ce414849a384aa0d74a97499ba6fe07724ccc3192b92572a4c8cf73036e38624c6c73b0a5a42224bad08f0259255e12a82d1052124b618f94b0923b095416883510589244e2bc856b0c8923de1708167052523b69bc87f3a18615423b9c8ed1322028449646db8a9a14c44d1458dadaa4fca24bc34f25c505960b2908886fb275c4dd88f682cb377c1bb8db300060c1c1888021001e1dcc24c8c2d1ace03dc07d828f02ca0df40a484e286fb000c6bc83791b8a0ddc6d98573002e1c2416a872305c2379c3f88c3d219d05963b98021001e0ddc6d984991ace03ec6ef83791b8a005c0b284dd18f90596252830700060c443b98021001e0ddc6d984991ace03ec1478c2d1bbe16341bc8dc50e7615cc00b837d0fe60ef424b89ff0d42244c26b8df30b6a1b6c0b287f722c64e3c6c68d2d10b307243f8416586ee36cc0018d7900721cec2bc856b0fda43ac9108165082a07dc32246db8b6a0a6415986db1b1a) (ReplayFast.packedGroup 6 0x63c01a8de7024a37146cd80031af21d0439f85030e76141c2dd8089121a2ecc8cc85831be216142cb8db3036a1fdc8b18d8d0423441c26b96f313bd06d601c87ed21d6084435581628113000c0448d78831f00d46f381251b8a366c0018d79175a02260e581d51b1a34b48b1802b0ffa1e24b8040359bbe04946e280891a5a099c6cd80350e36277c6c681b5000635e42c581251b8a45bc2e193911bd902266cd80350e36277c6c681b5024a37142d680031af2162c01583c922de15942e18ded270637440449153271d02260018d790e821cec3fb87fb21d621140a7865303ee19cc31f4035824a371401a8d2d0792000c6bc8df3036a162c2e8808923161c244fd873f0e76166c35f40898792000c6bc805900564a0c42240359be606d46cd8089006a07240454035824a37146c6806300ce366c0da80031af2162c3a08313060e0ed44248ded006a36cc2b08dd1086a3524106879125321a0420a87ab0ed245a201ac067000635e42c585d1234e37c44fd92d7031e210406a90eb006a359a1dac1251b8a0f044468db2811337cc0928dc50a06141c6b984d7095a02246c6883104cf0f041e28db307323742044c1251b8a366c0e48069175a02241e080411b6506d600181bf1af104960018d79076a04946f381b510f904961da87971ace06bc0928df31b36000c6bc8307061a1cf418885bf233237c414a82670b4636cc24c8c791bbe46543918c750da2358462945a3a302377a1dacd9b1bbe0ed42d18de70b7e46548dd91811ae6359c0ea81151a59168e1da8ddf024a37cc6cd80031af217442c585ab0b4617746b3803521d621043c38dd107a234b48d389fb0cf617623c3cd9b1bbe0ed40018d790b1617746b3803521d621040928df3085a16ac0018d790b1617443a0873b273a27ec2ec86731d5917761da87871bbd168e0018d790b160ed46ef81251be6366c2d18d730bba00d46b387878b3a49e22eec7ab21d619bc42091a125ae36346f881550b42357a01ac0031af200d439f873b02c64b1c1318df10e4246122d1cddf076a04946f98d9b000635e4b5984c10aca487493c8df11ace4b5c87892c6876b377c0928df31b3636cc44a88911a5a168c44c8de70bba0ed46b945dd8bba000c6bc80391a3d17762d580031af2164401c873b0f061e1c875884502c64b5c2ee82631be21c2432348998b7e1c8c9c245a3912234b444a80031af236cc2c880391bbe22646f391951ae6015403f87830fda0e2420a8ddf1b361c8c2df87410e76164c30191a90b4619143398d8d1bda07dc9034899912234b46e88895000635e46d985910072377c0928df30b56031c33d92451b1a21144388787098201fc02a8d729123225444888991bcd15860018d790ac210d46a4489980d6000c6bc9235086a37b47508d48912b36cc0018d79112a379c1e78d2d00d648d46f684351a9248dc2e68d8d0cee085c2be48959b66377c6cd88911a5a0f346e8855d1b0122462df8db31bbe366c0018d79060e0c4403581d5240a466c6b38295279e37c2446c041225d04966cd81251bbd21f686f8d8c90531cfc39e94da8f5b159437e4797835e000c6bc81bd036234b4b7d8d8c8f2b03ac095475d86ae55ba098c32b014204c236ac75d0df91abe1878305051915f60df81fd274515aeb79860a86f33e147c9427d8daa1aba0d5c00f0b3e4e32000d1ef0002452a0bec0e30aa5059618e94b080431b3c980400f82fa0de400788cd0f2e0084293879512a605944c9855504fa42220b2c00f119a00843cb852710fa1e5c26f856b0afa1afc0d5850302c9008600787ad1199005e1a485332dcd003e00788a9002e34ac446802119a22384b8a88db131a22741a486cf1772143c45f402182fa13dc29688bf11b60c7cb8a92ad11c21b2c3af4017801e22a401080171376281200bc01711c100861a488d500425b9446d40219a5622340be898d0042234412082470492226444a8891105257b42a888a11056419495c889d8a862312010c62f004120a62298631113a20a2698c51527e634be88e88b09a57151c00790d89813111c8244a0b869259a24eec65725c526c686193f2932b1bb465e48b98a7a1d7a458c31d2b951dce1ae8764801f05f400789c911c1003e0a588cd132a22c428889b10ee62344007817d0a66153c415906510064bdc44c9177018222e432592d0932b003c0a38995111927262a2911893631dcc0a589b1119926ee0be80be8cd70d44335495d8a664bda49cc34f2e25240e1a990ae8ff352cc47e81c31f451dce3fc877291c7218c13247f98c62003e0a3888d001e20b43d08895064e544445f400f8296233400784530aa11dce0a387f88db70bbc96e466b85a247f22bcc6a52d810df60d981c11f850dee7bd81bf03623e9a1bbc5fb0e5902f6886911a803b0cccae2400f801e052c466837b06ee26ec21c85790a1a14ac29486db017a0df42a6882d0f42419c00e8939120515e61bd83770cd610e22b9c3272a2102f629989c8803b1d2c9d3832911c5003e0a588cd18125a6c0a585790ad61904505801d0bfa30240a3895d001d00766048a0b0af215ac3228147001e277419985730c121c8ca61400f801e007405e87731d29282e2bc856b14161902604c5790ad619045058147001e30242b585ff02f63e4c007801d017a4dec74a4d03843e0ab2604c14b1a06)) (q (ReplayFast.packedGroup 6 0xc1c1b68331036a0cc448dc15502a636340d88d78836b0b4448d890b0afe1cf42ba86ff12461b446f9418d82aa054c0da818d1aed0cc60ab815906620ccc18a495b92fa2554352895a86630cc484d495192a226424c4cf6d03723e524c0c3cb220925f635386ab13a10cc6198832d1112235c44d85212b1e4e9a4b2c15702b20cbc18a496191a6235c353889a92a306f40d88e248ac315848a791a092970cbc006815702a6006c9e348f581d223d2480c155002a007c0ac95390225239eacc959a816b052c05a48ab88ee510a05ac149016903d636b906e816b22ac05a80f513a9239604381da81eb22ac47a88e5003e003407a88ab12fa31d44ec88e7251d23ae00a801b27da033a473c0e91e1a1c6c79448e592aa22ae05a856d001a007c2bf86c701f625440a488eb11ce503c46b85191156258447248ab8d5622ac44448e7816a25440a488eb11ce240418f86ab11ca252cace9512920302d44a8814911d6257c48089730a360d146ae48e791ce257c480961712e5239e473947f11c9239e4a6947f11cd253612892e891d7253447589891abe146c35587a3102642144c08d5b12ca35ae12893129ab705540ac835b02221bb41674b918692266e6ad92fc92a305241dc48ab82aa3bec0a98ef31e160b6c0d8891f18ea248a1dcc0eb01da239205ac0b50aba137c0068015010e22ec2ba84db077215b41cd801f01f605540a988ab12a235ac07588e52692266c390871d2cc22422455c55d09be003400a80870aea136c1dc856d073603b46b588aa9337137c0068015010e14942ba815502a60cfc9a4813917221c844cd4d6b9ad635b478b83cd1e1d35b61e183c71e2135ae7048e07077e382a05ac14901692e46006801b0c6218bc05c40b59112007c00680f5113614942b683230a7e157c05a80e911762e44457839d02aa054c7788ef92e2e22b47358f1300be06cc050838127512e4645d85750ada003400a847111560e6c87288ad17223c4a6b4c0e91e19359e238855e9ac30cf410640b5801a006c05a863b2b19357e475959f12f925864ba89609abb0c8caea4d5b90f235563f396d09aa7003400f815902a653826a8c73b067e426a63cc6f518f1353e22c92d09a9b19843b34d4b8b7e485a562c4671596117c562446788ce116c5744d47832643f26a2cb09161a1b445524d438a26443a6a0c2310ffa08aa69fcd392ab534f61189571114134e60088007016d34de12a93089a6b1e84a894d338bd60772696cbad0ec534ae297899c9a3f122c08484d099a30064009800e8f4f1bd437785828ea70d2496d87a7116110ee39a843b087a1dbc43f8752999b5334005912e8eeb14cc287877525f9330e0f5822b035608324bac31d12ea22c2660c0e32ded31e62a0875e98eb0d24631c3190a425752629c3390e9d30ce29e85250ec62eb43b24c2f863a545ca884bb58d4e5b825d9c51b01de330a101c20304120c52051c74f09ee1d8c84d882880a7023c051805297634e7c31b86250b052eb62e1861101f92d8e37393f6940b01c487349df8c2217142c149bb89be17ec392499d8a1e15324cbc5fd0d0d264e18f944a931b41cc4964953890a14bc25849418e063abc37e400f801e59e2495c00f2d8d243e007943c921b003ca4948e1801e590a46dc00f28c12356007947891a3003cab048cd801e582a462c00f280922fe00794189153003ca4148a1801e51a244ec00f28bd2266007945c912b003c7774891801e51ba43ec00f27c5213e00794a09093003ca0b4845801e4fc2414c00f23b11ff6007938c8ff7003c98247b3801e4f4a3cbc00f27ad1e4e007936a8f23003c9b8478f801e4d7a30fc00f0c3d1e26007935c8f0f003c9724683801e213a329c00f22d518fe007915c81fb003c07e4583801e160a011c00f004511b61e2846d0f2517762ee8ed5087e40b22eec43d08823b322d1c2d521f915862d5858723bd10be2898533177215341779682876b144c299892a8087010c8c3430d8a324c2a133c04b2d0d08466668b6318c6576c66441cd8b820734a6241b5800606fc0dc8d74831f592c3f0412f8a4204ba0c6c1bf036236120afc5c7044e19c2092c217004e243a01accc12e7a30ba015cddf006a379c6cd8723005604940018d790362363410884e4811301041cd402b806a379c6cd8267011200d46f381251b8a366c281850702be16f44ef8829031e363415b85b9099e00ac1da415f811200d46f381251b8a366c28185071be616d40da8211099a135c6c6802b061a48ac69683c7235e3742015c1251b8a018c04480351bce366c0018d790e7a0754696973700560f1c2cb91bb1ba210bc6b38d4903fa057c3d5866f031a46b41078ded0d0619b20afc0031af21cfc39d92c702be37c4131878e876b4604186d18f2e6d06d62728dde831f1cfc39e85bd0df9022601a8de71b361cf404484a504ce063c6c681cb1a7a2ed4ba28bb0831f003c6cd80351bce022413387410e7e1cf40c78ded0b76164c2c181b51339099e3918dde836b129439f873d0dfa5d144cb418f831e19240c08313061a08b46d0418f801e19240c080351bce04946e2874106261cfc186873d045a085c83f89411866192ca738c30811300d46f381251b8a366c0c780891bda16c40da87fd0f6608447bc8d8c8423140c2838210836b458c1d38d8d00c2441c6b94089801e) (q (ReplayFast.packedGroup 6 0x15fc0ac8153058e222419d820d016618f4339835f045a08ac44a867f005635e40c68de71b1a0ef42c5813b245a017c6b942c7858e222244dc361062921a61a481d08e6306c40df8fc28e2b23a40d881bd1c391b96128826a87730d4c4b242c786be354210cc5250abd02d614282e680370d241a38948801b003400d80b50e6218ec05b40b582ae054c05a8d610e6102d60ab8153066608340da401f863a147c0964015917621a400a801f09b62224617952106920d1450088dd0df225ba00fc0151112007c4348219016a05540ac8153120225ac1dc8301058e1be44cd43b982a624041dc892712ee2734123896912aa25b21dcc31d068a52c44c288c886630d6c98340b590d202d41dc8888843321a405a8889077221a400f8331111102d600f80b51aa60cd410c8937048602e448f4219911202d400f8d53066a0c0400a815326860864480893a8433222400a801f016a354c1808335139a0d9429d93430486086405c93f51221007e372801511121c5405a800d003e03dc475869b04fe51fc4c88d1511811b9644486e50d96234c947889a91a7234c458489b940e2804a9089d88dcb1b9400a888910d2226c05a831d001a007c07b88eb0d3609fc4648df30686426a475c0b502b2054c14a8301268602d4170892291372224434889b06921b9446ed28f11b9226e18e815902a60d9c46487e10d361e8483c80e3077223ac14a88f527f20c741b387e10f421f7c832892f12aa26d444d8539260121a600a888912660d241a28a0710d225ca499cc2f13a91c56444831d016a0b544b983450e2a0d9a44fd3310abd1c564fa88888dcb0054444889f016a0b8437287151246003400f89e501ee23aa491c5210a760c742b6800d003e248c9fa839d01ee23ac499834912ea23244978499202924be4d289cd125d24ce4d989cd1275248e49989f90492248a499c349132222c461783350fc2419c410892e91eb0cd447a82471266548449748f593e254844e748d38fc2419c4be489f911222ec46b952111a50cc619a896a802b227c4448947002a23d4198833507710cc6444889f128e256c84a8331128624f4b3b446d887e11b249ec8f5066a24f41a381d092b7005446943b992b60ee4a3f48eb82b2054c9014015913e257c29e9319002a007c475811324b5257e44f83630afe0d9405a873d0ada15d40ac890f0e61251e4a380b513c622244af896113aa27f62428bb2928f227c4a3833511e9251e44f8947126d27d63f087a12a2627524e8c2d31a8d251e123823913ea250c4a3421982aa055c10c95e30459261634d87e119820a4a4b5c15902a61ee614787b90519227e4c280b50aea15fc44f870705aa25ac05a8d53066a266a4b5c153111202d446b890186920c7429089d0913f261405a896b05c2007c00a8901022622240aa8153113e0cd44fe897313c6281c48f86d7020a3ce40d88f3c93fb02d446e899186922642460c0eb13b1227e4c280b512022224460899b06920c741b387df20ca4ae444f49e5926e090c48f4991863a05640a985211192515c4ba496b930a02d44808889063a054c6a983351322278c4b589e50a420d144e8c8c9259e25d24c8c991133724ec12180b9124526461a4831d06ce1f7c83292b903a225ca480c15505aa24024c2c88911ba0d244c281d113f9240648082ca930b23743a988c092fb235c46992bf1175255629e93f4928714f499f493f863e50543a44931a1825b3a494c99b05ee4ba248dc513294d242e1a28c2e919354a41b348b58da61c3244dd51313b11b067298f5d022a3ca205cc8b5121606d445286c104fe02e444488f511ba22c43f08d35117502e648586c105a6227c44981b5114a22d434d80b911ae24b43f090672d82144c4a140b9836a242c36088b504fe0a14006801b01711b060da88b5121615b42bf891b0d82226c45282db0e2a02d444f88c9068a4a3c46e85332da21f943ee899d11751b0636082e706b6354248dc8b5121606d42b681570afe05640a680b50d820b9c39d835b0e9a0c5245ac90b036a246c4948931127e250c4aa888911360b9c1ad88b505ee58dc45d48b5836a00340ab801f2cee1cc469e88b50c92198446e8eab1161255649f8943126224a448582d3113e0d14006801f02b2054c07b88bb052a593419c88d692870524464493f9262242c49f894305a60ce447a889f11ba5a3445d49439236242c0da82e7127e151c0da835b1aa20532434c35b02aa05640888868927f24c4494891b121606d40aa8159127e235c289971511ba23d41b1833705ce226c3f48bb510ee1b2c3ee82cf2d9e0444460493f836a5952498c91b11a524a60da88a4924b14cc3ac491b92160b8405a82db036a226c44f814d04a24d2446b92e9117502e62968139017218bc39848f58e7a0d8c84d43b9877223d44aa49158a7255ca485d6712ba606d40068015010e17fc39849098a5a30b2483c36725be1c3a398c8a50663224c12388ce84330864492893f048e250a10cc219125209044984219847208ec4c241b586aa06d20fcc219042e3afa0dac331036a07e42b6857f0e761b044b08df083f30cc44be82e303f2246c48341f9866206d405a897d05c60b6448d87310e761cf40a98909123e248c48a890b064a144c128834d1a1235e40fc87d72a7d25f6198830706d906d619883071a1e0cc418394f30662) (ReplayFast.packedGroup 6 0x51c4c789670a62271a4f3c48b021203c493149b3968605324d3d28f0986132c81749838a1e14444d349678a260c7c4b3480588be2012228c451117924c628989310fd125fe2a688350fce0dd41b9897f100e0be4179836692ff0bec17a836692f30dbc1ba83731b6236bc403496786ea0dcc00a82f905f6201a4b1c14712fd25662a28158929f1984af6445188a2232a482d4311212012c26ac59d073912be390874e88a3114429b84a516860dbc1b8850f095e13546d18d9d09c20f8c4a78d1689ab1144257850f0a6e12945a18371120a13846db84d5129e3482482c451095e143c29b8371120a253e2a6836f06ea0dc4415882d102e20442588115093924164828db707da346a482c3d507b2348247dc04125e5135603596af09a923c616a89b2895f143c29b873506ea0dcc403445196860dd41b88373095e23ec482852f12b234ac365882b2836200c40b8649096203fc92d80c108a223c2257cd47095e253c5a189ef0a5e14641ba83711996256469589630d9620ac4168817102212c424d80ff020a280c4bc835b05aa47f24acc37506e258f48628d2a929f051c28c8ccb0e662d0c1ba83731306259c4a78959063e14bc4ce8807106a0be4a094967919614bc4b3899c91972d0c465496786ea0dc41b9882b106a205c3c587e709620be417980ff020a0d9c45789669307260c2978d511339260e5a1898313e2279a6a8c5190e660dd41b9882b105a20d43c588110fce0be4179849b06ce261a257cb4306ea0dc41b989eb141214bc4ce882b1006205c25884af01fe1b2c92d941b0182192422889c29a9b060c1514d47aaa6237a69ad55313dd2d7e0768d3482631a94098449b86de0dd424d4b4396be2d0a69ac6a9094134b6a7286029a3f1ac43d948058a720dc41b988049a1f01d48724cc187664b2c6604d098a3e3572668c397072a001c7d04ccb86de0dd497e86ab2289330632e88b898bf0d844af4b5f98be2d7a63ac6a91765317e1b78375117a30ce28d80eb10a6544a616c2f105412ef612a94ba9763089c1674bad869230ba5afc14911152d0e0a588a6940f11649614a019002107a4fcd2e12a212016ac5864b100927d62918d6693e30dbc1ba89e58d4a14648a293e88fb314643ec449b8d4a146424d49e386ba257a3ecc36f06ea0dcc39986a525761f62251c32d22c1128625084ed0945277e099961501f526265e08988840308042bf49d98d36419c48d49d58a6200524e7c8a10289272e56f845715d926f612a92f5052a0b4c94349b596e22ef467649b384aa272a4d2cf8929a641ba4d1c32b2d91266e2fd8473080513be97e830d10ee13bc3ee899c932310b4b3549858a264b14132497d86a2460c9a08193061e1b2cab3822c92ef195c887415986ae0ccc294815892eb0b7c07c497391ea46724b7cfc105363d724b6c1f1013925ae02495a48cfb562c325845f0cf924de49b80e901da2d7a49bcb4301d6317a006c00d126d05660068158877300341dc4969801a277a3d3c00d0f4d25960068bac92c300345d8495f801a30ca495c00d1255238600688e092b70034a1648d5801a2352468c00d11a1233600688cc9123003444848bf801a22fa44bc00d112d228600688a090fb003443e4669801a19a2424c00d1091211600688449053003441447fb801a1fea3d9c00d0f651e5e00687968f2700343c94791801a1e423c7c00d0f1d187e006861e8f1300343c44787801a1e1a341c00d0d0503f600680fc8b0700342c14023801a008a452c20302f516ce02f91c0824b16cc09241b5837a389a05cc1b71c350036006895b0369003605c800d04862292447c53b21a502e644780b912b707dc00648f9a69a23e482383cf1c99252e29d84db27e9252628990d125f9251e1af801a927b1844343493b8d9e4af496d4937819a032c01188d12c2524ce2fe82bf83be00fc0ec42b9857e0ae418a415382a6008c0f886531f2e06a2497c5c7044e4732493c25b26650bfe2bb864083c7078c17f4923878e4ef248fc6e104ba0b22488c53f27e9240628986a710c21fa247ac00b000e044a475d70d26d923a61a485390eb23554443489185aa2242101c00304051e5628d87948263147c09840218a660082077c0ef199523761e589bc91af0c24ad348d38cfe42d2467c5431a3d231619794c691830d846a648bb80163342457c2d5134515b6185856c91530f7c91a4185800635e20a8c1510309225e05688a8908b18b442242a786b20a9a449c3372a8122461ac88c491130c24b50484f8b2654d2137c00304dd19a616a884e8c7b5cac940457f800650722bdc3512b6515d619e94988adb0c4c44843b98a821e9c3b142c784ba1a620accd2d2231055e1ab934282ab144c2878bc8802b5b8c2a6400d912615ec2ba815502ae05640068015065e0ee41638631003619a444b814103f307e476d82151f890b1e0a382c68773055c0ac873d06ae0c52163c8d702ae054c197820d013e52444444015801a224c452801506860b1c318863311ae06344574015802a0b1e44b8241119d006e39d9602802b18c431988af02ae056400d83150676005200dc73d0036235c0c6c31f0a3a4dd2006c8930af615d40aa800d12060ee439e8667028e252a006c8a511260d940c68127058e18c400642c7831a049c1b28015802a05320c6c20f0af615d42b6815502ae)))) (q (q (ReplayFast.packedGroup 6 0x198486e4d7f95ba11945874d7d95ee2bec57c8a8b130a2a8205ec457017a4b224a6cafb155a253454b4d7b8a663fa45348aa7153a25742328862836b06d47ba4d798562435a6bbc6cb2b5535d679481151ca535c61568ad71adb1ecc1164d678026001c07d4d61822a3c326afc1eb13be035c00d4d5b8032035c9394d5591aa51d40f6801a9aa7192c96147118d521c426a8c193059d036e06d822a9a8f44a4b004d358c6e20a2693c25b059d348605680229a3718dc68bc0bf251e1b7445f4d07aafa2342665c0ed023531e635480ed23d92e4e34980dd091d2d0e28a851116d12c1631b86250b052c06169816704aa2c04a054b0385b61ae4a014b018d5e4bc4a6881ed01e2008a135c6a901da09aa57fd0ab04c12bf6a6588808ac715a4921429f8a161a5c247415182a20a7a002c0050ac52bc62ea871095cb17f43934ad78e7e43fa461c849251d0dbe461839a82a30dbc0a8456386de158a002c36f00092ade0f688d0947f11dc51f41cb8b260cbc46281eb22ee240c31081cb0b8251242c1873f05592a8e26f952a951b0cbcae74a7586be051252dc52308e228fe26f87c494430fe42e49428941315747294a038aba4052500c25b114127c61a5906e84af07ac19d835f0c5a5104a8487b3046234f4078948504ae141cb3149eba6aa0cdc12a82d525ea55dc45d88d5138f2284abe49c38a621f62422c621108926862a291190cb249c40fa925b1a0e50ba4a0d4411281262ea4696292bee098247fc3252e39237e1aa89ec91b3095496a48cb8d3644da44ec6a5254a4afa371c6e311710dd619e895e854f227455b82a706ea232c29281490aea288452d88df068e29d412388d891970a9c44e8ab706ea1cf458188cb144223fc4e18a5a91ff0a9c44e89a1156d232e0a483749187002c24742a7960a0a9c29c8ae48f730cd40b382550f7122760a58375854e2bf42988ae4854f0a9c57e83750a4a052c55b889d160a15d452d898b054e2bf40a58ab7113a2c140a488ff144122761538afd11960a9c57e814b156e0c7444e8aff2ae6192c572489d86ea0a9c57e863114b6052c55b834927fa18bc56b4375854e2bf44658b03054e2bf41ba8ab7113a296c4618b050e7a270e47f8aff048229d44e38b01212a2a3411289c2938f2d8c4e1caa3131f0d140e848ff928629d41a388df985e2bc2461c34911862bfc57295d725b9230e44e8a5b1162237c3f0489d854e2bf444e8b051316250c4c7489d975a2bc21bac375054f270c47f88c3054e271c52d889d13d527be31b88be913b2adc57f8ae51356144431d8ad681b7036c44e49ebaaa62c124e3c8ff156e262c4e1c8c3054e554c58286311386143c57849c3854e051c55b8a5b15ca0d2418d89c30c5e230e5818ae511fe2adc18f88c315fe117cb6448c39606144c47f8ab715ca230c56b8d25130720b483396109187230c53a89830c66296a461c8c327da2c124c1c8ff1305230e4618b0293872b5c4dbd6e31a49230e46188ff828e0a9a45bd2c12182267244ec07302250a9e51088ff116e2c0c31d8ad7054e2c1405f928f15e226dc57f93ff105a1e84acf8a8d0c6e22744dfc5c323990a9e47f88b7160618ec56b833d0e765b744db8aff15ca4ffc415906525ee29d40f588030c9626acacb8d4f156e2a8c06082a7118926de47f88b70c622c0a4d9c4570cae5a8a4d5c45f0c965a8a461cab71186261e88e8a0a91ff261c58288ff156e296c4d0c98b27da263e11c8a74930f23fc55b8a5b14420d244c393fd15ad261e47f8ab714b6261c4c5c24715fd261e45b862f160523fe52d88b71606261c47f8959160923fe45b8b03066618bc57f96dd15ca0d5422f864b048a23fc1b68a3f05ae2a8a4c3ca5b2dba288456b93790f4244e24c1c239156d22de510884b116d25fe22f971092f70b74a63437786ee17ec89d86870b861fea4bccd2727fd237e31895991605056e0ad826c91b3250c57f48cb82922882461c533116f2674578437582962bf21b8c5c911850dbe1b78371024e26ca1b9c5312e390dc645b88d906de232c28a812116860dd41b88373100e25e46ee8dc307aa13a40ab84e0916f232c29888b691b3236446f49638b420e5246cc8cb0a660dbc28a837506e61cd409088069187434c1dd807124b522f639d955706721ae427c84f70c521874051882906121a643af865d0f1d229e50087a491171ba436f8582900b07c446846e58ed2473224dc48928cd11461289636886f150c3c98144815f422c37240ab815602bc011436f9116126c465836f028e229c289897e86df1144461888b028e236424d88cb0a660dbc071896311790dbe453888b1196126c40289090a5a1cec299873506ea0dcc4bd880706de0dc421b842b1b4612ec6ce48059306126c46589870a2226ac40289a09307222c24d89831195261e24d88cb12ff14cc4bf49838a6618bc4c1890512f1258e1b783750a1e2e4c4ce449b91162d0c4f7849b12c634d44f5496392c625ee28788bc92cf197463c4963911627bc24d8963028e262c4bf85311385258e44581471116258caa9898e92c725fc29889c72aa6222a3ecc3450029126e4658967130e258c24d881310e64b0417987d90a62051c4bd4987828e261a4b3c8cb136e259c29889be936f232c4f889670a6226da4f7c45113de345446149ef9116351c5048b4313de) (ReplayFast.packedGroup 6 0x2484b658a6a806318ec01840358c720612018c14f006a00c4a8f830d0762116ca2c8d6721ca15c42b286e91b51116e1d880312a3e00d40a785f700a2150ca2c8547098205141a1835f11f24b8a1d8c0b30062547c01a814f061a51646b3833b0756137422d80d51b4a43ec01e80490c4e266c33383b11b06436a1d8c3bd00b73a6476b8fc11ca63e7482a81b300b50c362fb80510a8e191c17380d7069236e427484bf07c24b8c41e86332281053e01a80312a3e150ca2c80b306764d540788da5139e0514866830b0686496446a83b1075a053ca7d8dcb030b189c2c1414f80a2151c05384e91dae2ee49718fc112de086c534403580620614186814f2a3e5164059852b0676359c02891f90bee17e406a8da51ed201246c18633006917e62a18547028a0d0c5dc86cb1b5e135a2fbc94d1631053ea2c951f0a861374b06929301660cec22d80d51b4a04f40a7445ba8b2359c26e951f0a8636b2186c1850062547c2a1945901660cec9aa80f11b4a273c0a2830b1b96496470388d484eb151c27441858062547c0c280d728b2038c02880a71afa0d2497193f30c9220ac41a90650fce314432b8275027a4354145d5df14cd09d62a181451b2e0d7c2418a67061a29f20c2c0312a3e5164059833b26aa03c46d2818500a2029c018945905020a2c059854301e24d546d281450686547c5dc92e30d9618cc8a0883d26b6174454c8aa70cfa2a7a053cac116322c5c57d899315590146289850f15f100c631d803100a2029c13a814128b236646c9427580e204ec1d584dd0282150ca2c833b1b2607ac31c86271b5a2b5c2c140a780a200c42a3813b04ea13a4053427584ea029e053945884eb0504a2c80b30a560cec1ed83d51b2610e40f58db10a121ec206bcac1157e2af454c8985150500d62a38ac508fe40a4726900d078600d2028c0510a8e516409d8031016614ac06b85431b5e18e4313888b09ad07765248a312bbe28d206bc0510a8e516409d803109d2029e6d98d9280a3516409d8031067605046b381dd00a2029c00180d7062a07acafb41dd8a865164059833b09ba134c8fa84cf2c1a4c8c2458d13029f52342fa8dba80a300c4a2c814100a20bb405380d72bee0cec0f58d9b0629029ea2c80fb1b6256e2028d45901660cec02880fb1b0657da028c00918de033a018c5470282014431d803080a3516407893550676053a018d459028200c413a8202806351642a3813b028202cc295803100a2029c46a840f1b55029e0a0813b00620144a7d945901e24d542a189cf00ca01bc2fb80a7149228bc51a8a3b146e055432b845b2d45029e3fc87150e461c642694051a9f6150c26e84d3099e1ba42838de880635164078935501660cec6f885430276050419d806500de00c46f784892882135c379954b05d651aa018c5431bda0ef4a2c80b3067607dc2528051288200c431c86270bda459a028d45901e206bc2a1935500a237b41de89cf0166105409381f7061e0c4c31994450cda17e42f6890f0912133c15283f103ba029c7138e4510d6395a053c0a71d1a4ea474141dd9f2639349d4900c814f5cfc01387830f1a029a0c2c543028a0c2c106414f80e237ac3299440806306bc0ee8271030a35246c68dc51bce00c48b19133029d37be037945901660cec70586271bde1bec31c91669bdf0cecaa582eb1bdd382e31c86bf28ea4e941474deda8b202cc295854709d237b42674e07841a0a2c0b382811c0e137426986271115381e0458079266e069c2e087269bd75164059852b00e2235420786330c72189c2c183ab08fe37aa6f8c653041937a66f48639121d17de037806500220b840ee85f70bd6189ca1d4def9bd20a3a6f6c5051b5736ac6f5d3e5087137a6a2c80b328e9379603c92af07f9371e19d813909fa242412b89cf18de08940b98dc69bc71a9424f4de181e60cec03883ab0ca651043fd4dd9939e31bc0b98dd78116013a01ac66d006a41226eac33b0afe08326e9c33b0ca6373e1068dcd800653526e5c30b02ea08326e4d547105d25c69a888dd12e23fea6e3d1c505d60a4a6e1d02f07be394a6e0d475062936fe1a48c13869e304a6ded4fb075636f435d858303de54226dec17306760a5418795088e57043c3c9865301391046a7d89e7021e3684088833b01e62354329809d0a121044138831527be1cacb79872e8e57479c39585f521d136860548da09a2713e42458d129b7743ec01e83fe8beb17a42fa85829b730b9c7f649cf86be273a6dbc48909a136d607684ee9b6707ac0a08543067636c424595e5119e189c26785c90c72160a6d8c1eb28b20cec4ef4daf8a0a122c87d8dab087123e66b391f921ca43a42b292790c6611fc47c80349b27359cafb8d929b5b18e4313888b09a2134c2448da98d8e36a26d5c63308fd36a639487252bb20b926d3c6a7085d3696087813b0f26194c92c4da38756160a6d0c0ad0f25367e0f5833b13be083409c820309f23674376961e9b3b135c6ce84d098df07ac6374d9d89ba366686f928b215d365e6c884d69b13150c0658d891141365601e89089b2748bc07d469989121a626c8c6cb1241363e00c8d8989164a8a637c33b297931466288c6f1a22324a628c3492da209946284d21815234826c3c6370d8933160358cc49b0b329464e92fd18a9360e0f5820c8ebb4b9c99b875c9b03)) (q (ReplayFast.packedGroup 6 0x142c09a826113ce0b9c3238ff71fce455c6bf42618dea0d8c2a0833b10d61bbc39e856704c252343d348978f1a00c444b81330f064a3c37c8f5d1b723ca44f38d21022a5094729489780621e343c188f9112d1cae3958d9291f34a3c37a86f90a8202fc6dc80f313ce273c8e6489780621e343c1928f0dea1be42a080bf1b72279c435cdc723991e3601881dd00621e34261928e8f1b1e340878111021200c41b187830e7a36e4079865304e23fb23c6c1111b421e0c018854728b2242423e813b251e269c2618ed7208210fc6bf8ab315da2b8c4c98a9e8acf15942b4856704c244aa240c481135241023c1cd1500611cae1b1833b1abd19f66d089ce8c430cec1b181eb288211844f7941a8bef185cafc44618dde1bd458243b181920c320eec3630c42029e31683b880df4a3c37786f5006900c60538afb08c200c40538ae100de18c458984650aa220d43f3882f0f3a0ec456085f7152e0c6407696d12962046c1a38aad049203fc53f8cbd03b917de3188b13067653ec4f38b05049209045248a7f02ce0b846c185eb112d11860538afb014e00c40378aef0a622b842888d25106a1f9c41687c9162e2b042308945152d11865708aef08ae151c9a4873b0c622b04589847d1fce090413994bf14fd0ec629686e912c1029e23080a700623fa49f988350fce01bc31883490bee26ac1d845f7ada22a42230c0a700623fa4037863113ce0d24971864908c217dc0f5835f2a1234f22fbc5f715d2193453845f7935626cc53c446195a626ac56d40a780622ac4299806f0c622aec9ff882b20ca200c0538a992a3e0304559864b1a9d0c2e54c80a7ab2e2aca037c06f061613ba037c0a700de00c41858ac116322b8456884610aa220d43f383ad125a2ab2185c30b0062029cb35854708f2591422d8af915be2b3c1c084612019116e4c393f28617029c018966b0a8e2ad45578ab10702118418543ad85aa2ef2185c47920190a2e19d8315291a07ac33840a780625914145951f08b60a2ca8f806f0062591429980a70a9a1b2c416883520ce1f9c18583ad069259a4208d6d115290eb655a8abf25fa2a0a185c4dd061604f426e830b1b42233c2a1833b082204e427c84fb099a36f4395430b919e150c19d814509a64d4c0c2830b075a348409c809d11a90a2e2a1806f09ba0cec14585f70dda0d6c9b98111119e13e48fa80711a4204e46cf8d928bef0a2c277806f09ba00c4b2280a70d96233c2a1833b028204ec269818509a201c428384891a42098409c831503d6364a145c06f0062591414586cb0dda029c22dcac116322ab418f8345002a0f6e2988aee851701bc4f3854309ba0cec0a0813b09a6061426880710a0e348409c80f30ca6375418a82790e51029e5dc8921069a2a62037c06f0062029a13ad15720ad061627c907c814f5914a8f80a681af2b0458c8b1727d22bea053c0a70a66153441a87e701ae2af40a7cb15125a2aa206bd35b1532282c55540bd962a1aac549406f8a8e02f427481850062151c05e84e90276150c03780710676279cb358d21202a3a6406b800901e6376406740d7ac8a151c274813b005601c4450865308f2437c0a7940b208225bc9e240bd817a035c0c2c64709de19f482b40d7806204ec037854300e2279c69080d701e6371cadc40d780de01c4018964513ce348405e813b0282377c2a1833b1142194c0a7940b0d9606142688de129d902f603783bd0062591419d84bf07aa0f8c1f083db04ea191c27780d70a661534415883520ca1f9c05e81eb051617e48ab89fb107a412c80e905d1cb20ab42c4802d018e3f1a145c4ef0c8e35f4173883d162a1dd454940bd817a0a2c1a492c907635b44544427580de01c44f38d21028201bc1f183d504ea05cc079804e84eb00c44f3806f09820eac2a180710676273c329944104ea04e427e940b0ff6061213ac9e700de01c46e9406f80de00c419d83b108b501be037827481af035c4908abf157a369c54140d795822c6458b8bb5152d01be03780d70062116e7f4864709de36e482b811122ae134c6c88abc87630ec405680311fd2368426989e71142116a1d8cfe90a8604ec4f384cf09a613e4365813901e622840a740d780620ec40568da100de04cc7f484ef0a66153441a87e70a86035c26b848b114202f41a4828b25c6195c105caed151236d457140bd8a662ad45588ab3017a29aa06bc4ef0d9612dc0a789211142498406b406f876202a409980ad00623fa42a181410276279c4508023029e019403786cb09ae0c3424481850bee0bac105862d28ed17de2ff9444876300c47f4833b076217dc09c84f909ee04ec2778d97156a2afc6da8a8289df2bec54b80ed09dd19f68ab85f9962a2a4c3ba8af68bef00c41d8833b026a04ec2a185f903d617dc6c186210006363c4ef45f78a86038c27780311fd20cec2fb8d970916277a277cb1915f613bc54b45f98762364a2fbcac115762afc5418ab10a6623fa1d8c0311fd20cec1d8813909f213dc09d89e709ae371c22dc6cb029d0ec607880f300623fa419d813b0a860504450814f0d96135c28384890762194c6e043b19fd2053c36580f300ca01bc18680a7030a1fec2b285e5073a173c1fe864908a64b8cb518c12861b095416741859fd2053c0538d7b0da20d348a092e2829f053c5608b19162e2bec35296e0829f) (q (ReplayFast.packedGroup 6 0x1fec4e588cb0935085e3248fc11af6085c91883f5076e29c42ee90408bf31a1c13781a71d021fe21dcc34d1c0d0da6274808b1af5084e46f803084030694018806f028e03e42b382010c621cac3238ded0bf10806018832f06aa0db40a382e32b9e13740378631034a159cb6e872b1dfa0804109821725c509d658b8a2b16322bec19588b68467195c544420194fa29cc6da8a66834f3f040d88f9c834b00c40378541223218b41dc412595d62b8c54f8a1d08a22a22037c1a70c76151c23e8c13024a467c01887e900de547c09d94df0a8619ac47c406fa33e52dc9979427034a13a4003807300dd069e0928c1300621fa40d38351040208cc13a951e84030b4410041a78062304c3f48051024a4cdc3ae81a71bde59442e08369107a29ec58b8aeb08be24e21b4c12518260da401847e980620cbcae78031024a304c99781a50022001c1aa843686d30da426ed32f0fd109d60888e5c8467191c09a91571fed0496609803109ba049431d823303f30d5c0fc4233976a388c25b854708fa382c7dd904107ee06e482341f98a8208cc3b2412580620cbca61805109ba304c0188125246209d44f48233265a07e44a8ca691c3a29ea13ac4dd006208060a38d9a824b13740188c1312ea09d46d580511c1604941f88cdd040227a4119932d1bde117c538849715dd080632381351b36455ca2c896b12a104960188c1309ba25d41b48dab077a53c43fc8df1040215fc0b98281046607b40928793022a070c7af4df18c8e04d48ab81c320b909d60288c13006209d46bd89e9246208cc996905503f237c46f7864b14e1388e2a3860b011613a4b4444818a8e13a42404e1da6b629fa70cd6c51f2525d65228a4712ea28f270ac041073925d6a90814714191376018832f0a8e137431d847d096e0d540a3836d13da25d46a1c5671e49137601881570cda0cbcae78c1309ba48c40fc8a7914d229c453f8a7d069a117c3258d4289bb00c40ab8c13176a36ac26e8d7a9c17151c23e84b719b936ae2a3808b158a11fc66e4bb59c1618ec51cca43145e28e4524851117691fa6a8f94ff1b5517a654887e91621173e1d585e90b9d382e5218a2f149205548a389389c0f0d3c5344df194fe08fc58944978c9a125a6f7caa716264d6c58741259dfa3cb470881251ce1366e07c85671bdd304e0188c131bd6366c2a380f90ace37bc31d847d096e3c926f7c647026a37b68ab8f2e9bd70cbca744275826a191c13a4d9b9b3600c24a4ca131452252450f4de9ad9a2a522e7c6e90b9d379e589846515c137960e181b71f85353e0e181bd1f451a0ea2c80b31a9d122e09d85430c7623141a981eb065e0ba413794410c4e18e4106803527821a0c45088cf0916135c1d584e89bc323141a991771756171c93f95308d071a0c48194f92a3935260f5950f1a91364e16e81eb065e1a54b0f95e11b06344c0e28683120535260f58d491b250ee632c83b89ac335847a14dd98106369e1c883fc840353f410087f898a31bcc37d8c5089a7369c2694dd5a0923a54b2b90469ba741247ac8e95208e3eec7c992770b52085c9cb4dcb8a2a4d6a6e3d1a32bcd23e647c84d69b8b14c49684dc187fa49d40ed43a98b720ea2119c66d06ae184411943b986ae0ee2100c369040136f61a88ad6846719b49d882329b53067c6d44dbb844e0b2a6dcc19f0ff531461558c50979714544f94b9f97964d6c5cf4db3875616f42694db18a825292437c40107f6165c4374daf89120a926d6c0990c2518362b4860c9b57547ca5c84369b531bec1654da789121bfa6d2cd6723f136862448da0924f3484099810b8216249a6d0c6f3058d367e0ed971b21b5367609d8d9c9b2f0cbc0f5891906a6141c2a181571b2e04ec6ce84cf0dd24f6ca284d9b865e34626ccc019001657dc21b423589f213dc11a4d97aa3e2bfa6c9ce73041936462b28e789b1b15a42b886069b0f34e421a4d7f80ca45626bec687127a19c25e6d13b179935ee72981b71f812bfe1a9832f22ee2eac57f90ab2152470c31f4aff86a607acaad917700262bfa6afcf1f1c8e04547aa4d4f841a344c6c54d49aa1e4792689c59f041933767dd81b71c99141e28395f106293246289851118753146a4685829827051c0184bbd84a256a23bec0ed0a9609a43be8834976b119449c49efa5922b02421c8431339275e35c89ef13ad2df61fc8041080127ee2a0933e93df561c89349a98d7617bc39749a7868a0d1c534499b95c2115c57749878b9216f4200498599e233bc1328c90929b03ac66e49479a2a2df24a2c45f1521243e5cb92be91f30cf427c84891b0e1d3a44dc1eb128d225e3638724817b455c05e486b863e0c745c2472b8e562bea05ec0bd15ed12062a384808f1b284c3548a268f07285cacf8a828e5728ac54b95db1631188618f831d145100c601896548acf4efc50f80e9151512de25b845f08ae2b6a25bcae908ca2b4a230c73d03d6226a130ce2b036e3e92037c0791bca069c2b2839c806301bc0ee8030826b2c5457b8db5152501be018806f112e04d42a0873d251e02fc25b9112826b1e0c2a380310f1a496c037889709d204d448289090e560984230941a84c300c4310852d0a8e11f41b1873d0bee12ec130942508d60ff2130cd55121104d62a380310f1a496c3c1806f112e11f42a0873d224a4a3c05f84b70bee) (ReplayFast.packedGroup 6 0x2ef66b08e328d5b162c1e486ac8c37186c2094bb58b8e51f25aec3330d7218c44f682df061254da5adc5e50d0d2cae512937914bd07e659581f9006226c622b8511028e01bc4cd89b116012cae018814700de07e428888ed0a66153c41687a11656082e1058a1096571444299854f105a1e84415906500de4b24580ca1d26f2295a476ca2b11da299257fca2b01422992574c64b14f1186e30d831493e714c402941f980620d5c2a087630dde44642e1878f03f127be18d831f17f51a0e19d868293a30cec58049b38a2226ca452c59f1149014e2888d24804f009c029490f80c2243a4dbc4571b8925fe1918bbc850f0a1c6e644a38a6225fa1a8c351094503d61a680f48dab170c36a498180de0a9a4bbc3d924c925d603291e492d707ac94e494986b2274221dc5390875251e2c4898091930c74464490f8b723aa247cc313286d03d608280f491c70d7c69e40c787a2031a465c347069229fa43ac06f14a920f628985068fd3143c10045f98c3a17e2382c31b002917e61c2878909f218a43c787a728cd177618f831d16dd141e18f8014806300c4037968a89370c74ab9420186320052018c03108ae126c0378200893705fc018438586721e243a7438380de126a002c3850706001224dc5071561092e11c824a85d3209c98a84f110e9072eb2381cb093614cc2a7882d0f420ba4595882716ad0ba64dc82e91939072e6528cbb16b632c45fb85330395126e5ae89b919650ac64a380ed1691072e288849a81f749c4a0540318562072c07d80311876324461a85310a9e20b441a90670fce24b460b8c3727d236d461c83ad181500c615881cb01f600c41a3883d04722fea158c1cb01f600c415885dd0bf22f5c6218c410a66209a2fcc5110a62349441a87e70bf20c7c41395cb17b517e66268bd906920c6cb6d45dd8a22177438287e90a9e17a62998aee856300c407d81cb0bd229c428885311a4a20ac41a88030fce0ac443188270bf1218e5ec8c1f063652c22f4c03101f6072c1a385e90e0a20f618f96da8fd320b4833875da62a295a382c239180117a6b1f85e88bf324b45e945e9868e144429889b6842724b455341cb81f600c4b1d81cb14e203ec10981cb14fe14442988d25106a1f9c1a485e906360d9a2f4c0311495072e018821301f6072c2eec511136608e453243f58636572a109d5532ca903ee55980fb2c8e084c2ee83f518451776018853101f6141e55f882714a1084e68a80fb0426326c6568551105a419c98a803117e1084e07d96470a62084c6528ca30a9e20b4833803117de15e464e42138a6203ecb2385071a4a20ac832806f13de084a283c0fb00622afc29896470a9620bc3bb882717ea2fcca44945a87eb0fd465342e9ad3e4de4a888bf28563150ca52951f0c920ba207dcab12caa14b439d85430a0e0ac43c894a3269215bc34d8d8f156614c4288852d0e76152c41687ff1022483c04f890901c603ec00484130a16120c24f8ab485635954283803105620d6ca8f95b90e0a24242ee8d9901f5177619f873b28161874a1042b1acaa00c4158450780624e6a24dc0a113e5122e0758c5887eb0d3c4bb43f190c64b22174c0c11b890ac65598a5115322ac455e85310a220ab456095532c710ab629988e285532ba4538864d15dd092e531892d149d084e6148c2517aa04d4611420ba6f2292a100ca71039708e452b417f9562115c55941358a62209a092c8d5121101260bf8049008a242201dc03b1b2901be018806f065e0d4c1b681eb024a18ec09a95b52b9e27a43418d9a826b04943198125006201bc2a383f1026a37ac2458de0826b00c4037812507e218ec1054125806201bc197835306da07ac092813515ae044431687fb1ae231440cf8311059d04d6037812513f600c4197835306da07ac12581350c5a15fca208d830c621ecc04f96450396095c34384530aa24fac41682130ffe483c5718a1d15da243c5754135806201bc09289fb0496051c31881350401092e037812500620cbc1a981eb1232141c12583530a8623346ce424b80de00c419795c706a607aca80955a824b00c40378547065e0d4c1b681eb041e0d940fb81252b6a352423e84b71ba20c5415682b105523eec66e904d1eb2092c2d94125806201bc2a3832f06a60db40f5847d096e0fd409d81251bd615fc6a48dc704190496018806f07e20cbc1a9836d05d200c40378543028e0494240c32f06a60db43b18d9308c10fd6018806f0a8e0fc423e832f06a607ac8bb8bab0b8e0fd46f594411a92556c73d91f70c22459c2ce83fd09010fd65d591770b8e0fc4197835306da07ac28382e9038a360c30886670e7a15043b184612226364a1f8c32f06a60db40f5815705be571c2838aff06a6150c6cb871b1b390ee63688a14826b5b7409a856726b6455c555947f14290da65559599142906962a094a50df236ea092d6dd1bde0694299854d105620b483287a1024a565c5408aa12b3e2852105c051026a082c298854d105a419c2f4845f028e01442a6882d0f42159c4a495991bd1085e58c95991455084eb488adc84032c5c58c8a97212a28aa0d2cb1715f62a5c5158451155901be0378631006201bc0a396dd065e0d541b68547040237ac4f484dd04260694b3d93eb0a661534416906706d20ee49718bb90c921b2c2fc85e5042e0fc41fb8cdd0c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c037804506ca0fd406580cd02e2144452b8a4f0a62014c1a2882d002a1ffc23c87c1024905c609d833f0a5a1cf41af8db1034a198c11182271b123abc56b803b05da22fc2c9817087eb547c92d80ff00de144452b8a4f0a62101c0298345105620b441780150ffe1e7417a82f302361e2c975849314b10c2e2a3818700890bee156806f0c85011600b82fb2aa60bec037814700890bee2a38017055a11f403780bb05f6030474a83f5014228741858a1687eb295c528830b8aa22f5c4e442fb855a151c23e801724b64a3c261904082e305c40ed42ad802e072e4fd8030826b2c5409a8aea808b2e5c6214017802e266c0e5801718020c6c288858c802f072c0228017055a091c58942ad80de299200bc04503961444156831b002d0ab628885330a9e20ac832836500de3212022c2ad039601bc288830b008a0bec5328aad06360d14b6d42fb8a66153c41a87e72bbe0fd42e794a314990116156803103960c2c296873b00de150c1af85112a3e01140658479002e2bbc2988407002a5ab417c82fb1492201c0c984830f7a142a23cc31b06322932185c06f2c7e144400b8bfa855b5b640e5c1cb096e072c18582ac870704444ca430b828e14445608abb0a66153c415906510060c2ca8f86e915650ab615681cb0a2200c41c18479142e2aec657897888f301bc2888031066611e4ae3877d15fe152e515854b15f51df603785110a66153c41687a116564de41228a0c88f301bc28888ed0a66153c415882d20ca1e84595937916a20914088897d14190e0e39d806f14be294453285330a9e20ac41690650f4227341748a4f2b2e295a174d51f02220d4410f891c855b0e0c0e5806f055a11e42998aff05d22c6223cc827162225e451442ad941e298c53285331345072e0e589b102fd072e288803108f2072c156814707064d24a51869b19761df4416854f0a6214cc3eb477d8f922a6455a960915050e0e0a38ac1028e14cc1c142ad8396051c1568ac08df70c8412880ed2b7d0ab628884790396051c156441d82da0782156cabd055a2a62158c1471581072e23c806f00620d7c288854703961bec597877d0a662bfc0a6841d05611df62a3814d0a22153c41687a126f2246400e877c965f01bc2888b8115fe2cbc2a58c04970301bc28885330a9e20b43d08a510a2224644e646fb80de11e437d88ed0a2214cc2a7882d0f424de45a84b1d855a2c725a8ca27055a285237dc8ed0a22173e52782ad14c1072e03784790a22072c2e78b51105a1bec2a74b518f42419c9bc8b49a62a28a22e7c0310b9e01bc532891900de1444299854f105a1e844e6ccb1141d173e03785cf0df714c429989cc8b9f14442a7882d0f42173c413937917022d441568b848b9f23b42888a4f055a2f6223cc0310a8e04445ea8147195e2f6c37d87912692197c6d4819f0e42173c23c90408df700c403780450a22153c41688110f9214b439d81472a3e032c2a1835f19a61bec0c987bd0a16120c55e8ab518f22a0a3dec5f71692104a37dc147157a2ad45418a3501da1aa49954045867e547c06680cb0222150c1af89e704aa1ef409288d5061a273c8e180450df61e2414a4cd3828e32ee0378a50995f14c42998cae97b7051c1c14bd58a8e05345ed89e9197614c42998bd516f132ee2a3814d066656d44f48cb30a22153c65d882d0f421f244089379142628345138a1f0ace4cac63c849116bd32ee288854f105a1e842a3814d13d201bc507851119633e245264bdb8a8e053403788ed0a2214cc2a7882d0f422f6c658497d85ae25f2659c2d92b9e0c0ca5d4cb180de283c3d0806f0a223e244f48a4c939b300c5bc89cd19f5324618f971c990b294452f958b14ad1ba632586e898875ad455f4bcb86b24582382ca4f0e0a2a625adc65f16b52d760d0822e969307cc11649bd8326495c94e47698a5a1da41c247d79b0232ba3dec73b067e0d6412a831503e2470c0cf819d0f12049446a862913791ba606089b68a972f2c3ca84f125421e92158c1f9066602ec68c8b4901f20ac42a58b26883b02849bc87a50f422004416841c8a974c74374441d8a9613c420e41ff86521ccc9bc80a10f3e1e949f387d70f7a07fa3beca13142a287c506832104a205743be46e982ba39820fcc6b929f60b7c5ae878f0bfa1ba43934031806207e46218515028e286a639cf8917bd31464ce90c30ae530e643a8ae1143614cc2a6882d0f4230e2335c6cb022219aa621c03103f2051c56985310a9a310641687a110ea286c61cc57315a930d62988c25865222da609c2dd03bd302e32692e284eb334c9ad8c8483f3302c13a845703f200c457689cd028e2872605c2751803115c0378a5685d314441744bf796224c5452f427580de07e413a8a7d1496209c2988a7084eb07e413a803102ae01bc5fb8bfb963229941ed882697ef01bc2888533069e443c32b8a57104e2bb25fac551105a1e845ed4bf394c629644dc8a0e97b74de44138a28889b2c6498a8a6484eb09d40a3803084eb01bc018854317b609d488c91250c9220cc2264bd994c22c544e68a26889b15447e0882b17b2200c2988407042a11325edc54300620d5403785511056200c13a91190ec61924261925b018226dc5ec42758aa201bc0fc8bd91056419429892c904e92f6641687a116012f5e4158649100626da5eac7f318e5) (ReplayFast.packedGroup 6 0xbc418f87cf05422c64a518b16851b05c428882a70a5e005418c8a9680370da400f80450a22005c00d828d066e1194153852f0a9a20b48338a65089a1ceca0581f1100a090c52444658036299411c8a7e851b005c022801f06d2006c28882a70a5e153441688350f921f9c1468a7f152e299412196d114920bdc1238b130a922c5c1358afa851b0d1c11c96d117cd006e288833b054e14bc2a6882d1022006c57d820b149208f41248a7f04ae2c4a105c25505a6059c14695451ee1006e15385110a5e1534416906704160d640f58a9706321d2c58c801b04b618c4589824914920fc663788a112d5082e15385110a5e153441a87e7152e232cb684171868a2ab20a9c25506b6006c0f68335291a0fc200fc171008a0d2429983650a22007c25389210dae082c382851127e620b483389210d9e1b2c0a98239262a090c2328949148a528c523446594fa528c53d415384aa0cdc28889210d9e1b2c53082d506b6031487e8107021a119452589492386224414792f52b0e054c14344659366295a105c51127e620b43d089210dae082c52793791429082e28893f3105a1e8449086cb08ca08e49bc820b0486252450644658a224fcc41a87e71162283a20bc6b911fd085e18783050521007e0228511002e119400f82a712421b5c3188aa713562a7a0bec1671b05007e232873b02e2011400b8631003e08944e88a39047a092453c401f8a220a9c9f9882d0f4220ac83289210d9e1cec23c817d12ba105c581821701c6007c50644178e76089459f8417188905f628893f3105a1e8449086cf122e2c0c10b817d1645245e5bf841719f911e611e82491a62089459e44658a660114288801708f2119415389210dae2aac6488aa68faf0c7cb8e821288cb011423c81710a22005c15389210d9e116c58a8b110cd211943eb4903956e031223cc171008a0d242998511002e0a9c49086d708f2141c5554479854e144449086cf08f2240c22d825714f9240e28883490a6626cc2838aec88f314449f9882d069214cc23c8903162a19a453e447984aa1e8419a823d0a0e2c545148a4705aa154c0b394dc82e301141a48511002e05c448b82a712424b8c36b8649150211e43188a9108ca24e41248a672bda28c223cc3490a6611e400a49178a660d2428882009207144422d4171808a14449f988350fce0d242998507082101160228171158123fea0582d50c2a41a4a35480584aa0b4ca4b88d12305152616d81931266003494e88052b5d05c61b48171002e01141538cb70a221cd42a6882b105a41948338c430a92528c55e8ab525b6121417c8807080e2aca2a4c5110a9a20b48338c4310222a0c9a48ab50d36581a17dca5126f2285a0b8c017008a0a9c65b836902e20bea192cc6f001a25aa17dc511157611942a4882b105a419440182fb156505c63188abf064a2a0c12b8a6b02e22aca192c511064a05fc9db48f189c626ba476c22510eb138c6ef48278c962aca1b4c0452ca9085e35c88f0808b0da40a38511002e28ac153812110ae14bc415882d0f4220449bc8a65042e379c57d8045090a03aca8882f5893a0bd48e542179456215c4168631042d0da60a383688fff1b5c97d475d88ae1d744e543698ffe0da429985110a9a20b43d0882708ae2c02413c4a706d21444299854d105a005c41385110a661534415906525722854507882f0eee0ccc2a395b5141a27a4ae78a13263a289c0ae8f9d0d9e3e4c27383f30e1e070c70d48278f424de452c841790221e84288848501d61e549b4841709391ffe1b485330a22153441690670ffe2d2450747ff8f4220ec9bc8a6286d3129c28883690ffe11945128857105620b483287a125723e2455389e915211ffe25383690a6614442a4882b20ca4ae4401882d0ffe2a9c17d8a9e8fff14cc28885491056200c832882d13d21ffc48b8a2505f628723ffca9105f62a22331c663144a28a447f8a128faf24e453e43698c620da429985110a9a20b422b8a1d1076272a1b4c63106d11df6271864381f2159c7944369894e14cc28885491056419495c882d0c860da2374d2db05de0ed2321c32f0c8607ac6de862d0ff61ecc0cf89028cc7245cacc8a948c872a3429984a70a221524416882b20ca190cacc8a1129ae289a321ca7d29ae2c52253c017054d0fc616a86b92916561c3cb88d123f90bee39a84070c96428496e8449094e0be43b74265996a1b3c64041718a22115c1f8403197fa4c5467a4017806205c49a286e9002e1ffa0b8c6430cc6554c17d80170dd205c40378ae104ca0c6c5f4877d26b50996ae587df20ca099454e4663802e01bc37489ef02e2591433142fb802e2b720b8c6e90c860bec00b80312a3e1f5c0b887ff95c21ffc18d88748fff3fa42c647d780de1ba400b912513de2b84b22858c8f830c6c18c8bde8efb143c5fc46e985f6005c5584663953a270c569464385f659522e7cf8918a9152e5ab8ca717de32742998c5085f7051c00b82fb096e31042a84493a182183a1fac82d0f420dce50d830b9f122a1a17dc031028e27ec00b967f18710ab67c4857318cd072e5b68f8918d506966398b2c808b14442a54017802e01140e584b6808b005c01893450089014eb1f8a5714be0dcc53140458062005c156804506ca0bec1858053034a05c4a8f41a586365b6c1238345154d014e18582fb0062)) (q (ReplayFast.packedGroup 6 0x144600b801b085e1444b67882d0f42154c698894c8a23338c2998cd51a5e267224ec5dd093a16345b8449d893a5b3c41690671a625844676449d99c63384299884319a910beb3f842f0036127446f8ab0893b129cb67882d06e71e8400d8372885f006c25383f5085e2ac4b67882b20ca006c24e8b71257227a45a5449dad9e20b43d0882b20ca006c57080170a8e138c19c801b093a1b3c96d94d720b20bbc380951105a2531c61b449d80362b72217c3f5156212745b88b6d16de1b3c21786a516cd1276b67882f0eee1e7441690670f4220ac3e79065093a33ac676907920da038c34d8957191e0414369811d05461c3c03d8181037617446098b9c893b419c3d092b9093a4b6c177812d01c614444f48c8c8a2341b434d8957153912761968ce91072322a240c5cf16ad0fd61fa96ce855b2dbc4988b44834b0ab40d2445785aa236217dc10521050a7605f928f0b86346c8e6428781d256b2125c0bf0cb24fb494783630e7a1a54318831503ea508414e4135865e5412069c1050dae420a056c3390d720b5412a86290c3a54dc3cb8ae481531e5c3934053a982332a018c33506b60b5412a92f52b0e0a3ca46948b050e1e5c481401b802e006c06982fb026a02a401882a70a225b3c41690672aa62fdc123805280631444aa980ad0fc21f9483387dd13e65b3c01840ada51e1b2ca0793ed2aa6144405696cf105620b43e7906704961204431424b925a4c541258bd2815b02b44968bed04723072056cc0704723122054c511002e02a43f287dd2d9e0a9a054c0170036034c17d8135093a554c19d8511054e14bc2a6882b105a200c833845703d6118405680a9051a0304576940d136d02a619d846103d615141b186e715ae096ca0d80a90e8b344c45f40ad8a225842054c0ad01521c1646889ce88af14bcaa9845714fa144429789830a99115eaa9873d08ae1b661208b108cc71cf437389d1115e27dc5da941a88af115c3eb449daaa614449f6928f281e1b2c153852f0a9a20ac41a87cf0fce198c240849d183d12061a384811555198e496866314d11a8653c8a6704922744517466188ae0904553413585f6006caa9813488af0d1c11e82412da2290c4e88a90829f0b4ca77413585f6034c00d8511002e053c18d82a70a5e1534416882f106a419c3bb87e7262a08e4a588135048e090c5558545162229f4523866111824d2c36580cb0e1a20148ab413599ee115c09a414f829e034c00b82a714c614bc530831f116e2962331c31f1a51053e00b8547029e189625b88f0829f144400d80d305f6129c0a793ed14f629f4069852f063e104645b8a72829f14bc2a688350fce20ac3e783470822053c00a883d05e20a845554411868e08f439e883d08222744523449d868a12060828479a13e52c2205c33d081511961b1833d04aa523423c8b94851b0d8c146444d868a30b4a58440b84aa523423c4409868e5b4217dd6d901a50bce4a0927103ea0a76a17925a824b002400380ad02490a3606d925a82ff04144f84175865e05d41688eb881f70cbc0ba82d124cd034e069801b002e03ec153829d0a2214bc2a6882d0f420bea07dc17f01a6006c39e8511065a129c297854d105620b440b87a110220bccaa989c9251e1b2c17a828d26c203fc082925b01f6285217aca1f26f22962179c1470a22129c297854d105a419c3ae8bf517e505fe069801b002e05fc0a3829d854e554c288852f0a9a20b48338c4282ff034c2888017054e02ec297854d105620b43d08811139a4de407c8567143e35947388d63090a472c24e4119837a3e72069c01b0a22005c0bf82f5089a11941538a990a5e04142a6882b105a20bc41a87cf102e2044833879d09022af4aa98abf264e1d1417782f105e61a6c06988f7146a04740db829c81a71ccc40b81050a5e228c28880e302322ad4242895326c21a8424e878b01a6016436c840908160012240c1050da6420c55a446582fe0bd4226965481470cd439e86b90c6e1894051444d828e006c1ab83350e7a144400b8547054e14bc2a6882d20ce113423281eb2aba2464a3994bf0afe510410682dd08fa12dc4448e7b160a34e424087f11c31119600b801b089a27244df928e889b1444153852f0a9a20bc3bb879d105a419c41587cf06ae0cd44f693ed29d24a3c3658631089a0414151811d08ca120652393a7141911960c181bb0e1e29ea226ca15274e2aaa17ac17f0a22005c17a82a70a5e1534417879d15322a0c0828ccb15690bd60bf82f5028e129c297832f00364fb42a284b7089a346c24095d0889b14442a6866310590bd60a38017003605fc153854705ea4a3c07c85671e52138c3128d3485eb1444297854d105a419c3d0882b0f9e151422682f526da2704b858a11142a283436594b4889b2a549d38a1282ff006c00b844d0e960a9c55a846502fe5b7c382474b889a595223cc25506ba0b4c23c43b1a0ce1e84a57417582ce1cf419a940b03da0d7412a948d02ea05cc42488d128360ec492d44799ee21e2437b819b21f911364f4801b002e11340a382a7150611e4382d40f157911e64988465aaa62afa226c01b06d3005c2a3940f0ef90bd69b68a27126228a2146c121090a54443ca80eb05e905c62e18940808b07c45e5401f8cd223b200dc369003e011400b801b0a220a340b882a7155a14bc2a680151056) (q (ReplayFast.packedGroup 6 0x1df65158c2f15f51d9e5408767063e52c43ef87e520ca1f7428996cf1302299c11c8be725922f823b3cd15054e072e29781ca8ebb1e84ad0474b860649b2382cfbf1c8d1b0ea2996bc8bf3034c954956485f323d436140d38a6e034a125c2f9067202fc2fc865d04951bde30b863e80a703d40828052834703a40d1811a8de3175449d41a3840a068c3cc461988ca160a178c2f10efd07ce0f990b081df03bc40a86188dd3103c01146e38d624442350c6230c6a2122334c359137901262cf80488cc30c2418782591a8117e64b385f88c330c8cae0461586464acc35495908bbb4acc97080ee86bb0d7487e91fd176a1d9a2e7c48518e9163607792e12569154e2428de28a970d245e792da8a0f101c3258a06893b4b6c40795ba89030ce44af446586b2064c16d87972bdd116e2fe82e1290e03449ea445790924fda221c6b50f1d0fc61f883b2885f197437144178d9e14dc28894d68817147c0509379255630f21fac2ed17960baa1f8ca050763171486f822e86e7100c2df83fa86d33f4c74584191fcd0c2e35388c885f70cec2304287866a05f2125d28f04961c0a102c2871f11068e27690708037081400f9553003e006cb3f928f0d96068c253852f2d9e0414415881721062b520d1c01b03462a72102c01b15be006c0d18017054e081454e85132d9e20d43f3892d156108160a3801b040a2b7a13ac35713d9081600d8a1b002e0a9cb3a884b2d9d072e289831f0fb106960d1801f0036005c0d282a7291208120d2c275003e151400d81a3002e072cb3f970b0d960a9c29796cf105620b440b87a105f60694318829c85f72d2c17d8b6684eb006c00b82a72cea0fd2102c52f040a313c5a28c550a2a0c743ec420591d62d2c5ab81051a224dbc84941a3803e15140d1835d0e7a006c1b98275066e0954a05820505f20ec441a87e715620c2ca2694bf238607c4320859f052a03cc07887048617098c14c873d2736198435042ad896e26ba102c2052c8a005c00f82a72d9e20b4833801b281e2b7456f93e915a908161b9820484b7118412d83f084eb068c00f9553003e503c00d8017054e2b7456f8931150d068e00f801b002e068c13a8a1b05f21454153852f10ae20b43d082ad063a544c00a834719ae09241238bf904aa1cf4a5f8464855b20b43d082ad06162fbc2b98c9c86170ab417c8ca104aa0d7439e94bf0816308c11f8ba285f302fc947865d0de21e3a156c73d0672502c4e482d1251e186437b88490f12167ca35427586d2007a0e5c01b002e151c27180f91e52072c5a280ed16cd072e07480eb18cd068eb2a96750036005c15396cf105a068c12a82d114360cb496a8ade8347007ca079675002e006c15396cf105a1e840e5830b0559007e00d8ae1003e006c00b82a7153a0086299834d0dae10bc2768bb8803f0be400f873b00420cfc0d1827502a6105a13ac2f904ea006c1028443150e14cc18c95730c962b4a221cc692bbe1f943ee83b1896e1542102c01b1561068e253801f00360be413a8021067e14b439d835b0762502c30a8769070a049410288f9242624246aa81a329dd0ec65588add13322a1a010c3b1004209d400f82f900360d6c221833904aa0b540a9854b2cfe275c63e8920888714cc00d84430a2a2d5c5b58b45063255cc3258b6488875b3c415882d106a41943d087e70902577c1a48c6925ba3192010c27505f2006c221967f2d9e20ac41690650f42115c36780212142326a22bcca316da544c66c4443994233943a98b6a876309d417c801b002e337c64f8b431356333a13ac147002e006c17c8373076209d4b3f8adb2d9e20ac41690650f424ae44ae8b4b182e3e2448c8c4e84eb005c00d82f906e60ec4299844304ea13b428a842f169509d600d96cf1056419495c8c8b0d9e428413a4443991233946e58b6a8763337c0a38c87069a2d0c971864b199d0dce25381472dba006c4f483f4803f591400d82f9002e0a9cb67882b105a419483392b906e6007c22b8c8c803f006cb6788350fce20ac83283b112ba007c6528c3b12420924aef86cb17762524636401f80365b3c4159065105a419c1d8895d002e151c307961117de308c00f801b1b090ec62998ca119ce0d242834373828e005c00d82f9054e5b3c4159065257220b483387a106e6110c1d88457ac2231fa221cb6f194a544c66d43b1a0ce1e84221895d0c1e58445ab848118462fbc12a8225066a000c1d84443994234c45b54373802e006c15396cf1056419495c882d20ce0dcc5a593a719190dce00d82f9002e0a9cb67882d0f420dcc5b78f8913d231b21b9c01b2d9e20b4833882b20ca2b6c4ae860f08860dcc1968457165a19a459b4443ad9e20b4221832d05a20954aae92d5166d110eb67882d0f4220ac83286e903950be67f482f8885f4ae408287fe85f3006c570842f08b6006c17c84432946129c49086cf15b9110e17c83490a66006c31887c100290be629987350036005c24e94a3054e5b3c4159065102e051c65186cf25b6209464e82f9090a201cb1e84431935127600b82a72d9e20b4408801700360a9c9a48147193a1a6cb038c5488b7116c00d8ae088b7127400d845b15bd1446440881921051276217801b028e2ac2217d67f085e006c00b849d0a222da45b896cf0692248441a86cf0dae1f9c5b68b4b2da22d14056c6310159) (ReplayFast.packedGroup 6 0x2bba09ac69f090e1b34129868a81f704d4533815304ea04d40b3801f01f6276c53e81470d9228420b3c01b02a609d409a80fb02ae15140ac82a70a5e051c5088a7d108629ca07dc0fb02ea051c4c08a7f14f62844b6e8857102a20b4177816682eb05d452582a7028e284442b882d0f4215cc5394175828e01bc53f8a4b14225b7429983270a9a20b40b3c7a1034903ee00d854502b21b94153852f028e124c07d85132d9e20ac41688171022212c59f8b3b090a154c0b380e302ea2cca07dc54502b22d0428a8857105a20bc408879d188e1ffca8594710d3603ec60f4493854e29f452596dd09265b3a372c06f14f229f452584a314e109d6372813502a6299c00d8275065a092c2a291190cba4a3c1b18825128218cc4d0484bae1e29ca412c14700de29f44128a7b2a4229ca412cb3f16722ca461a8b3a8dcb04d40a986e51822007c299862f181e051c598884318191b9600f862f11be209415386e5189a312c0a38b410a2a215c40a882d05de1e84a888c468dcb209415388df028e18cc28996cf105a419c3d086e520f241b4071869b12ae2542412c62f11be051c53e806f0d921b963728b29167e0ca445b8b3a8d9329cc4128a7e834b54445394153826a054c5354135826a054c0d286ef1426006c31d8a95130214bc119c843151507be39e941f03de262a0d2c2330a8a04d40a981a50d922a0c5098a930036056454a952115151f062518a888d9304d40a98233034a051caa98c5b0d92051caa98c5d18ae14c445b8c58834b08cc2a2813502a61bbc5418a13034a055c0ac82a7152a212c42b4233826a1f0454b96dd069e08ca3e0c13502a61bbe0a38a8282ef0dec0bb94fc876b076415f962a85e70dc4752941a842b2434ab54167820a1b4c2594135876a4a3c0b382f304ea0cb409a814729d2489c037854709c63f0410a8ed72bee56e409d923101ee1b022bcca0f04762892179c01b0a8a05640a38275065a0bcc2f794c305ba08ec11b8a4285e74a3c05f85c3028e09d419686590af20bcc377861e8dcf2bac5768663aa422b8a2bcc0bf0cb20cb439e825505a256d41a892710af10bce2e1836305e517be5308a0f14b254845314579a4b607d4004958888232c4451293f915e9059e1da815302ce151c0a68337082215e40378363017e4a3c9d885c303de25022bcd39b082310442bc8633003515e6297824b157e294455e8329116e2ad21aec52f195632b41ae88ec8823092c4c09685156614c42a6882d20ce2afc5288abd0af22ad21aec52f195632b400d851328b2153407188af1951059e1da835d0a8e053447b86631066059c17081d908d602fa1aec3b50a8a0d740a9841115310d7616a86e706b910460a983b50bde104447888f70f8208fc55d47c18a5e151c0a68155003604142a694590f8220ba47bc5ef273523c61da88d99a2a0a9a2f7d40f1066236443e85ef05c205bc0ec48d990fa18b45c448a38da62ab2335c6cf169d0ed61da815311b2228c335801b0c5e0d3c47896dd18162892478c14711b32b0455a850f069e23c2335c66b11b20d3cb4288f193ba2aca476cbf1065222dc65448d9958219ae46f866a918308dc506466b9146051c460806f0cd5230646082a691931b3c36b8aa88cd719ac964887f20ce28a45138a0f06524b0450f466b96ee2dd4289935b2d9619ac5a648c1869e230432b96dd25c523061a788c12d9e144c5bb48c19056419496d8b74917b28a43078a0e915f488c2a948a3828e28aa431c509289d21263698c9690732ffc9ad8bea876b0ed400f88390a2a212496488850fba14c4830899d0c5e2bd2424c5150c5e2c4c830882d0f42212431d8a64909315cc57d48399072195c1a7851525c520e62988b1910862bea1dac01f107218bc5778aed06560ed241ccaef069e145415492e2904b14cc42147ff81d6311a372c5330a622de2208c33906c6028c05f954f0dc9092e45e824a82a71ffc5338411003618ec3ff841102a6209441c801b063618ec525483994fe14cc46580150a1e29ca208c7ff02a629ec53e831f14e214c4208482586ca092c9cd47ff904a1ffc00d82390c762932412c7ff152a0c7c289834713aa2a22407c5130a2a2d1a3ffc7ff02a6203a1edc53307b5203e40783652736092c41c850f104920e61a3836504725a044ee8a56904b08e452c48158d9e2ee2407c63b0035200e2a384e320811ffe3ff806f054e14bc1a3883d003618cc36c47ff8ffe0d1c11c8a570a6220f23ffd63f068e2bb4298805100291f5e22f8aec82a7006c3eb852902a6555c53341538482054a3ecc45f15dd1f5e0a987d70a2609045338247149626040e596cf14d220b44ec80308faf054c1208a7c8f831e7483b445b8ae62be20a9c45b06ca1f043eb8b111522054c9cd47d7803618bca0788cb14fa2c6402892e30cae2bb23e0c45b0fae2c443e08a908faf1dfc4d38a7d15561f5c58c8d15251e0a9c36581050fb220ac41a84798f9e1f9c23c47d980a25b3a3ebc021130208e453147c193b6006a3bfc62f0035116e22d940f0efe29fc46596e48eff116ca078513068e1dfc54b823384664b8a3bfd40f0a260eb415396cf105620b483290670472246c34d803114ca4b2452b445b88b62a9c22d836503961d9e4c0939a88b71dfc3b387c1017e29a411e82391466116c52747c1ad864dda3bfc34526ed)))) (q (q (ReplayFast.packedGroup 6 0x12b481040dd8cbe2d7203cd55b061e07c444988e080bb01a4739955b23e21aba02dc8d52ad5013ea7e8f8f0e29000613180fb009e094c0008017094a151c02d921f00b9016e13180fb009e094c00080cd0196005c252854700b60534402870109c6023c82c92111a963a944b7905320aa19dc553405b82760002013c195010201e2000c26301f6013c208805b066e06bc00b84a506be151c27183dd1dae377c09f80330002470c18a80bf251e0bcc3328221287e40bc7e080dd22421b3423e852b004e256a06ec547077a119cb784027882a40bc6ef8ed7024e448436680dd084a394c0138e9880b7501c40240018036098c07d8017094a104402782530a8e138c1ee835f0066016c09f8337035e083c156902f02a611fc1de800082a7005c252854709c61b340a9835c800312942a384e30e0241642da8ddf1dae114c2a8882b105a419483380dd1ca6069406b80012b16099206ec52b21ea533409c80dd210d016e1af83372386377ca5f820f0a5a4d243b483852a76169c156805a8823098c07d804f051b094cb2a40b1894a151c058408f894a151c271808e809f013c146813b04c603ec00b84a5066e01742a384e308223d7202ec35f00ba02fa208c0cb019a23547948337003e0454295954d1ca50a36027801704c603ec14683dd86be129492d82ad028a13dc19b854709c63d7481784ad20b21c043db825526c608bc8e1819f056a06741c288d528f50ab690886e7045d0a3600b84a50a8e098c07d804f09c60ab40a393552afa23441758fec8163139c047cf5d205e12b482c404f809e595202dd02f1dae109c21584232e0a3a64366808f23dd013e00b84a504c603ec1af832d00b6050c027911900bb4a3c11186651281013e196826301f60d7c02d836d009e07ac137820d04c603ec0f580cd0196005c252835f0a8e006c058887511b5013e0278017094a151c02e863b0c49017600b84a513d21c04196826301f60d7c02d813b06da0174252854709c6006c294874f050a0f7202dc32d04c603ec1af836d13d2005c252805b0e7a151488c928f24b6070c33286cb287e03fc47a94bf232205ec14a80e3023614bc3cc879d102e20bc25984ed0a99016e00d826301f60d7c196805b03d618e4a208d4080b7016c027c0170a5e5b742a6882d0f42419c027405b802e12942a384e3055a005c252854709c627a4380832d04c603ec1af836d0a5218ec3a7862305061e24146805d20b241047ae84ad08fe50ac81783bd242217141ef805a87bb151c82c8f2920823d74256847f022a370a146c32d0e7614a43a7863b002e12944f4813f10a2108c02e880283870c3c12a828c834b20d43f3882b0f9e2aec587844d154d05d651992b91491036e0cb85ed03bd00ce18780da802f0a9c019826301f61a2c9f68147002e18bc4f4806f07ba2dec298854d105a419c0ba93a7034a2c62096c45308e6022c2a384e9025a394c6bd81c3220e414a1eec62f16f6059c2f4854c84e72dec139853102ea28f44218a4684e7059c9f98bc28067129c01982a6809f22f42f7860f08b500ce13180fb0d1600cc0a382531302013c2898b1115ea2c3ca908a24809f013c2a8882d0f4217bc1228410825b154441687a116f604b2087cbc9178a128c5c5404f948e28f44dc8a0c80671a2c196826301f614a4019804f0e9e094c35e86b50c46160c09d8273021e36cc1d582e988022df4a9942738d162604019804f04c603ec39d8529065a1d3c09d86bd0c461ad42c182530a860ba44ac81470a8e13a41d5805d04e60fac1fb871309ae141421c80432bcd09ce294832d0e9e1af431186b50b06098c07d804f0a8e13a41d583bd0e7604ec129814706be0f74142827305064ccc18a88a104460e441fe95551ba90f76131955d01f50e1e06680cb06be078426781de809f14a44ac873b0a8e188c1c2804f09d2043e5629040809f098c07d825306be54c408782e90756013c1ee9434809f098c07d835f2a62043c07f82e9028e12e4213804e80bb124c29996dd0a9a20b40b387a108be297c57a85731449013e13180fb04a60f741fe807b2dba0f6c2a69455105d00ce13180fb0d161cec174852912b20cb40a38543082a0d7c2a384530066013c23f83bd0e9e1af435a8623084610b421885830a161a7c2d383ab090610dc01289811bba154480a8ed71bb640bc0b3805d088a0e9c29888070fee143c1c343dd9d6e4404117404f84c603ec1af80332a621cec2948423097100ce2a3826301f611fc1de80cd0d161cec174852912b2150c20a804f0c4610b4218813b070a405474c8f5d07ba169c1d5803320a640bc6b793b8899f087c0b688da87bb36cc1ee84d3099d013e2a3826301f611fc39d8529065a150c1af83e707e61d3c21184312a9222841b682850506013a129c32d12f5059e41687a1105641944c281670a1e094c2b98838825b1f6409680eb173e2f1a096c7d9025a0c9c5c68b8726b62e3a3eccb27163a2c92373c22b215642a42e2856c8dcb1e04aba46cd9dae40bc21f904085e701d417946c9888210fc82a85c5205d1a7e0f892588d17098c07d8547054e005c2a9c4870299144e22f86e71439124e3ec8b12890f0d7c4f39355114255f421b42758ad21594383425396ea4d6c5a641a5962a4d6c55541759452287c5078c25144d059e6788b790ae6300a0a9caed2e2a) (ReplayFast.packedGroup 6 0x11169f6940f10fa0b8c427443794d2104450844318c6a188c3d344118a2a1042212c425091509961328cb90da6320a212c0e901da2d62208c10504090f761b8928e823304645c186d316a50e1e1a3883c870b14bc4ce850f0d52488cb03436d9b7e30ac1a58c82825b1b5c0964177835e05da1aec3592679096e19d825a84cb1294132430f8a36542a186c53726750bd62b4846485e70ccca6342ad84c603ea0a8c34b02a10a360108dd285130d646b8428593be03e213bc6a915e109d65e88d2a84e7028452742158462067c2b641c3adba14bc5098a271a4628a20d3caff15c106965158a13142e266451341a18b92485a0cbc2a90cae2ba20bdca7108be29e20b7c0a104a218520b6d31710d905564a28a8882a7247c165819f0c4618d42c140ef84a203ba096cafd2571046636b866a821f1b4438740f390c25b02078ce332b2a3dfa06ecfdd095a3fe206dc2f515a9035e123805d848a28d202dd5851211013e33d857c80431cc44e940018002006a00bc3c720550006000805d13b6098c07d835f0a8e00842fe82e1009e00ac087848726aa138402d8087019a03740ca81d902de005c397405ba6aa0b841af940903c2077c0cb819500b6005e3598289002d013e13180fb00ba008400082e10a8e013c0408083021e016c359816680b722ec4e3800e809f0b842fe835f2b62502406d81e1032a000c0b689ad066e0e1cabe890d001e1acc44a40218002008416a826301f6017431989190a8e013c04594eb0bf611cc0b38b5b0d6653ec94b94c5299a05349aa805b010a273c017806b09fe519c38d8bc10d9a28ea027c02104c603ec02e863300024fb42a3810f090e4d5402784e101ae03c47c7811881e30b54047828302f609d439240d784c603ec087848700ba000401082d513b64fb4079404f821e4d5413180fb090e000401082d500ba18cc4ed93ed0bf64ca404780f28043098c07d805d0c660004087833702a6022c2a380f104c603ec000805d0c66043c19b815309c24d5409689db054e4fb41af80f3009e47dc06b97090041054e0b386b304b254da06bc54708e6138406b89a90bc6308444494510ada1acca3240f382a60a9a078c26301f6000448c85470aa5016e9aa86330c56016a010ca9b00422b4206bc54709c238b202ec00100ba4a3c13180fb06be518c05f88bf2de61aec68a85450a8e035c170825302de5274397814d01e603c427089cf28da589a06bc05d04c603ec05f80010e7a276c0878337028e4d540d08001251e098c07d96f30d963454a07873d03860554a5f80d683430d7c06580cd0446236a0aad28f24b650cc161807881af0a9c2978155146a035c2a6882b102e4d840828b87048e2e82087c00104c603ec1af854713da053202ec0010a8e098c07d835f00ba043c096c25506be0cdc4f591c31121043e16a812c81631c74149405d84c603ec0588487054e4d54000805d05c2276c0d08153021e1c8c7c781a7039a0462087c00113b6017417080b104c603ec24382a70342054c9aa835f021e54cc0478079043e15fa0d0c1eb0d05043e02e80b1021e098c07d957d090e0a9c9aa800105c2276c0d0892b034a054c04787f500d600bc03482150e36069a10ac1bf02e9054e297815502a615320d2c4530aa2054c0478e8100d226220d0c00100ba02c49aa82e1265105d682f9035095a3d7a0a9c82b20ca05d2087c26301f600044ed835f050a516437240b18002017416f9654811f353ca7a40799bca53c202ec26301f6151c02e825300f207aca11908c80f3017400089db04c603ec2a38079090e023c05886010bd6138439485630e0d02c602e826301f601e49aa808f11762284abe800f032a000424385470e5e55b4270408f8002276c13180fb00f24d5419b835f011e032c066890d238655d2047c26301f60d7c00089db0dc901e613180fb051a017613180fb06be069419b805d03d602cc6e7945880bb06949aa826301f6121c19b800113b60d7c03c805d011e1c9c08788d30461023e13a9465061e0964a4f823080bb098c07d80790002017438e8fec80f30cdc06580cd11aa085202ec26301f6000435d817b011e1acc34d82a7066e0d7c03c81450a0602c402e81a1112a09e45de40b184c603ec115837b0d5e02c406b80e32379023e153833704c603ec1af80ff0276557ca5586af02a6023a087c30f060a043a0d2c26301f60d7c2a3812daa4a0532087d68f28c9035e0878bbe8163451c521408f81c605546e496ce80b7032c066800f12560b840bd401784ee2252000c01b01620cdc000826301f6095c00b84a506be151c9aa80d704aa138c6ef8bcb03e220144688f5d011e016c15a812d019a54cc46a8d74825b0cdc12b93ed0ce60d7c1078145045e197c36a92010ad2415c0bd8f9d034e0a5409984ab1d31016e4028255066e55dc02d408f894a0c34908808e81af005c13180fb00024fb405881470c5e1294380854709c6416402896cf105a419c06b80210d9e2aa2058c0b10035046608c8e528163005c13180fb00024fb42a3814d13d20d7c196836d04a618cc317812d0276129438080b1011e485c5ad83f0825b18bc131812d01f5059e2398b5b0c3d04b6252854709c62dec76b96cf02ce02c482086cd0d9209cc90890d300d635ea058c4a50e0211cc09683f10161054e47a87f5022601cca7e413f9eaa)) (q (ReplayFast.packedGroup 6 0x1e8400d8a4d0ae62a2a02ecc7718f631c436d9510802b006c00a8a1280a3006c0378a968037005400d8b7b00a214cc2a6882d0f424db400a801b00a2287c00a87751451014600d806f09dd006e00a96dd003618bc02885330a9a20ac832801500ba4fec50a8a252b2e287202ec0510a6600542a393fb030e0054b6e80510a66153441687a100ba260402885330036005407d81c30ace283c3178321144a586450f882f0eee20b43e482770f1a056c07e405d91d6005402e96dd0036005402885330a52153441688110666287cb1a960680a3006c03780510f4220b42a8862f0925017600a965480a34db400a806f1455005602e80ab00a20d242998015000220f454a405d80de007c317805c815701bc00a8001152d01760288015000201bc54b8a911516143c4d58a8880a3005400086ee802b005402e80ab0a660d2402840ab80de02aa0acc35f11a2067c84e8a01059d0056037801f0c5e0054299805d2bbe1f943ee899d0fbe419457a8153ab162b8a00ac06f002a02ae57d8db51631005600a805d01f60c64037801f000202ac0a98865296205ea00ac05d063201bc153852f0396143c6da80ed133a0e1400a882d105e0bdc3e4879d02b20d14134811b023e03fc0de8a49163201bc00f80fb02f6188c31a8797197905ee0378aac82b301bc58b415380de124a07ec82f0f3a20ac83282d712fa064c07f952303ad01760a3834b157e01bc00f862f00b902aea8f80cd02220d642958547067e03f43768153095e4dcc8fa88cf26a61224055890921f610e431a86231b4611fa07ec33f06b214ac9a4926f26b218d407e86c504ba587456b405d80ba05ec55d8a99156a0d34287882725c501760ac817b000203ec037801f03de01bc00f8abf0c762aec52882a7070601720f7c06f0a562afc55d82a72692150c93793590c6a2acc3338583222e108c894415982f645c454c800100de007c07d8ab5070a2af455f863b1576012452886350c4609143cb8a350326056416d8619007634ca0bdc06f0561056616d800d1a0e4d020aac1eb06b22b5c3d981eb06b22b5c6dc90ae81f707bc3bf815502b203ec508817b0fe505560a381ef0efe1d9c9cd820100de007c0ac80fb14e634ac41a87e70c76577c0aa420180de056453f41ef82b203ec53e8db514e505660ac80fb03de1dfc100853308224db43cf87a120ca20b4964899d15c508060a381ef02b203ec1a7853300de007c317820083df0a140ac834f01f601bc0f7892510fe1e849b682ac850b051c0378159069e14cc0f78925110a1f744ce8284840310dc028c05104010ab6b6e849714490a1657a827584822ad20f7c6570551056607d81591b6a072e0378afa82b3056403780fb163228acb6e877f26da2c4c3d0882d20c22bba0acc14700de03ec1ed806f15822bec1a387e882ab03ec6148db5184d01be0ac806f27da03ea037c00100dd02cea00803480df0564548815500de072c19d82fb003602cc0f5928f017e1a543a2406f80de05641238a4c80df01bc0ac8a82839703ec0acc15902a905fe1b1940f067a346c94786dd03dd05660ac95530646072c9f68d15281e4a3c15386cb0a5e05fc4d3883c8397072c19182751b6a0ab213ac3232aa6072c230417f934e29f455596d126de05fa0e5c9810a5e0c8c0ac828504ea120c9f6940f03960e1c60d4483850a0c8c0ac898104ea14bc57a81cb070e2a84539832508e7092451e4285aaa6260429783230632098c028801b002a0d1c1428a7c88c32c441238a6286470c8c68a8158886f2afc1a5cdb515690c8e03782a72aa60c8a142c3630e7a0ceca2c81eb0f620a12191cabf04ea2ad20acc06f0a8e05640a642ad95ea078e1238a5882b3554c0ac41c38f062ad20acc1c302b236d457b41c382b252244804159962a098c0e18159251e44943658aab1a221f8c3bb91570e19070e153838515f105660378abe82ab5954037c2ad064601bc0ac815512320d2a0accd1b069505560f1815906460ab40aa854503d601bc19783570e7a0a9c29781c3028e2704b8580bf118a203cb148719044e35242a78079105a2e6cacc8b1a8387051c0ac832303c605540e1434b865e11840f594730e7a4a3c6bc88c4838701bc153852f101e153c4168a952b32070a191c34b000205640f18a91149a1f0454a41598a8a098c0f1854706460564aa984b708fa03e46a14323864626040a388eb082328a46da8a1e8647078c1918157028e503c153841111d6283c50e84a314510c8e1918a61162a2c3c2518aea8647051c2418323212a5b4c23942ad855a0d2e4ac801a84ef287c513827714190ab607d8545055a078c1ab848b02ae051ca07970b22460a9c21b86cb11d628541a5810520de1f4483388bd065e07ba245c48b03c603ec2538981028e12ac2bc8a1089574db484a87a914c221e430744a791d624c40a38a26891703ec0f184839622051c51487d70fe511ce5cb93348647289484a8b0e83df15140f741e3828e078c43e93ed02ae0a9c222862d01f623ac50888c1141d078e3bf93ed01f64a3c36581e3144e240451441e3a7da03ec94786cb02420c8c47582a7130244949b6877b08e62aa41288a7b162a29841a5873303c511ce07d890127f614c457640a985b602a2233c8a3162d1196b12962888bf18ec528445b806a11f2208ca2508222a9a226c5cf15e9) (q (ReplayFast.packedGroup 6 0x392470f401787a2005a226c4592c9d10de1f1925e852b0a5412a82ea884b0fac3054387870e25c446e891288473d5c7a883bf1e95104625d965a87e73f9474484191fa10fa68eb807526ad0e1e4b88387079a0efc72143879c760f1c7ff430d861a4b6a0c4d2c10d4a21cc409830e80a706241c383db03462c4c29b818902962aec18e8053161e084e367838c80a706241098b1107b6052c55d831d15ea068c58984850a4a4c345488053154e5c5c5d980ff0d364bbc3a7939b2e320c0cb0241a38312084c58883db0a7e0d8c3b184812aa61b2c5488a2507d22c3ca078aa7020a068a1f4c21316220624aa98a2506c61204548844d07b72bd40c4821316221494153814b02922aec51295130f461f2c1ed8b1306c615d42408d15224a297c5488b0f0df62a9a1edcaf503120524512814b175a2aea1c6c3492929068e0d184eb0409084e0c48213070f05245124213870e2aec10987e10f42544c57a4213871a2c3c1c38abb03120f6c5898b6304250f6e1c38a0b15750e360c48149144a548457a438b8a4a314a1c3c14b03110e1690580752392506a1c1c2e10e590de67d6901104363b121b8ce511c42086c6fe416d82da2082098c0eb02610d2e1a48d528677137c2388218864b1a9428c96e0864714dc288930085e34ab4178885c861b4aa418643218aca558a158cfb51e7e12b47e442ad84a21aac859428b840e05848b880c2850b0144065816925fe050a0dbcf6f036e385a13bc30329c502261f7808884bb072404640018002351211fc00108d908460008f8284130004463420780022a920ccc00114ed062e000846883130004583418780022b620b5c00108dd05a60008af282c300045474155800229720a1c0011445042e0008a40819b000457340cb80022c22061c0011619027e0008ac880bb01d403383fc804b07dc0d781932bda027c01283bd019a042c0b0805d03b6364487b83f307d20f7c2b4845b21ee36442cd8611205e3f048b487ab0fd6280c9e48ef11d6a3e6202ec025021625acaf6819300ba027c0aa8277028605ac065874b01862282065c0cb11a10586af6809f047d042e4b595ed0bee017404f8277060e064c0128155019a228423e80d90aad03360c995ed00ba027c012815504ee050c19d81eb211a25ac06588a111a21d2c085828502d60332085d5ed00ba027c13b8193004a05544b580cb11a21d2c2e183032306050c1de833b03d642340d781f7041e0a640ea81cf0c2243dc2cd90e30b0a16740c3837101f2042c0b08f93200e410c7c08f2082c305a489a81610f561ebc8768189040e1ce48b48e8683133d2c7d7890f1ffd05a605e8f9e8217042c0b48f87031206640c587b50fda21ec74141998ace3baa0c4d2690b5a3daa0b4d13502c21ebc87590ed108234ec2d785ad1f6221ec742410b9f2645fc89a81610f5619bc085818b0e6e3ee424c8ef682ab05a40418284828725ac0c982db0c020afc0064025abda027c4b58025028616ec2c9800d0c05050e02e809f2bda09dc012896b032608240cc88e4819b03e40614025819a25acaf6805d013e09dc19d8317060607ac84681f702d2064c87b859303b60afc16d803d00f616742c2859b0c223644012928b035e083c14c90e30276061c0a1814f02aa22b41088f8702c21eac3378fb103124a5402f8f4484231cdc1c587eb0cde08448b48f748423081c7b591931e69081e78d90311f023e2a0aac379115a05843d587af0cde43b40aa83bf07960e3420c8e9082ab05547ff8f4523263ea20aac3c5237e3eba0a1cf9302c21eac3378143040e46fc0aa8faa840f3d3c81191931f6505568df83c11f6d050e27289371e3d042e7a38fab121e3fea066c09f08f5030e2e180c3021622fc37e409f80ba07ac84695ed12d6064c1ac894f27de196c31687b30466186412e8ad705160cbc34082090cfe032c0ed8199019a027c0a1414f856228620a1c13b0e961bcc0d282a6813f021c020928b0bee027c54a8233027605340a1874b12b615640a7970510d208420a7cc5b084a4bfc62c40cd83b6066412e80830046234424680f901c1027e0748233010e00f409d814d02861d2c4ad85591e51017604f825b064a027c637896b012623440c98359029e027c2bd80cd054e05240008015161a017454740cd813e25ac0668926813f25ac0aa8335040e064cb1181db03ae0b6c2e88317013e0c84a4882ad0f461ddc58a8a950e222be2190ca29144e284c3538317254a1d1a17dc1110e950ac650d845514390ab6ad18a94825f0d240974155855a18b40aa42adabda25ac0c9809322da4eac0b48285a1ee164c0ed427783d657fa134c6f5221508c62b68230848b1b4c841881b109908fe2c990f684671cfc3a08582840308fc11e8aba83df14944b041cb86c24a320e3c599038d070ea47908c818f00b42c480c6830f0d846d886f9176103ce28c80f282f71c140bd903d079a403a0bdc3d12d39056e0008be281fb000455c8a5d047229da07dc33b0ca63484106401f80022a3c00f8b0a81571b6453e406f959e2bb457c8adf07020e847fe405d93322c22028c0011615007e97e8af280372324233401595720006000801500a2007c00d877f1529007e00a801f00a30144299801b0465007e00a851500a214cc00d806f0a9a20ac41690650f42007c02e863b0a2a0144299854d105a) (ReplayFast.packedGroup 6 0x50c84a805101f218bc0a180e90c62055405d84d31ce1000600e8673000a032c0a180c50002151488c8659251e1b2c069832d04aa0b44a9e88c28003001406581430002028c16882f300a254840b440a38286007433980af018600140658135040e4adc43f9067257e05a2000c0c306aa00140cc834f03f2220444187d30f7e028c16882dd040e000408581831a9a4b4ca5680ff05fa0a9ca9880c1019a195c10e40a38332001406580c303f222043e9887f20ce1e84443834f0e6a0cb40a1812101461484195907925aa1d2407380e5049e0954351869d0fb6081c00081e703d20542051c01d0ce602bc0518168818b0cb4a6180c5018604d4071801d0ce600140a182d1040e0004057834d2df1034e057832b255a05a2062c01d01c600141258284803b00140a18053003a03140698959030e4a3c0b480eb01ea46dc07b80cd08fa11647f340f780a6032c16e828123a2042c3b091f10baa3e8c1be8e5481eb014c0658f0d05ba042c3b085d51e55034e0a18327000a0a12062c143000a032c0b080c5212a0142062c143003a0584074805312b2061c07c80cd08fa1164792401d82d2007410380c3026a014c00280cb014621fc42f92f7033203144f48160818b1aa4578870d1aee042a051c14301d6146c00280cb0f42204483392bf00a2034c39d81430a360d54002835105a2028c34d9085054e547c1989653043e4892051c2d104aa0ccc39d835512ae561c14791b7224e03dc48e80c50b96028c0f986fd19fe15dc0c98f711ab5028ea8f82c11b310076061813500a60d5400280cb02861b441a6875711021ddc00e82a7019a192c051810b02d203ac07a950d1b3219b4354816105ba3fac7f98f09098646dc07b922f2a6103d6129950d0d520582051c6d1109900760618135069a032c368875711021ddc3e9829900a6129438084a501860d34368829905160a84a5688b5020a0cb4378893b049e060434d810b0ba20b740ef8f4121ea0a42002c14d036206a4002814301ea058405180c3026a24640cc82df06aa014c1038117054e03340ab80510c7600740c3847d0216137422641579232066497b887f0f424fe40b441179232066432685f902d1028e1aa82070146055c02882a706560414b8b816881eb00140d881a9040e050c1288053024203d4028863b053a061c0b480c30a3e567cafd80cd0e6a04d43d287a909ea116420388010922106a07ac0e904a21484ad095930f3e41943e781e5054e041408b81ff01ea0a8c06181b31382042a0ffc6cb0dae4a3c06141e582ae0334acb80c2836306a410381430ce602bc0a6835513da0584128931302d106a60a68a8d0009034e7c48160800b001406980512c3206a20b6c2410029034e069814282b7562c0664005800a050c0aa820702b605840d4825100a6033420581870362030c0b68051066605a4b0d8b1e8363014c066840b030e256402895db02d106a6002815500a60576123801482b7237c0a640d3864e1f0a002c14d02860d540ad86cb000a0b64069816102ba17f46598727054e1a6c4fe816882bb058416c815502160574b0c805082bb14840ae9593049e0b2407f820481a70b641aa8919015a0cb41d6832721fa47f402895c5054e41e403981a90a421e8ca8c88130d3642140b4400586aa27b40aa815b040e050c33980050a421b2c0b080d31a16042a069c2e30bfa034c393415b82aa08dc06181350ce6050c0f28199123205840d88005040e14841a682511a16042c171875d02b506c648c816102aa048416c85492c32042c028815d03621484ac98f7d05fa0bdc37586e103fe187c0c341e586aa055411b80c3026a050c1a78209003a27b402881612b421e7c83281e50eb508261048154864f03ac0b44237a7da05340cc8445041308dc08541f9a59203320f2c6570199075e0388ea482b721fc3e89096815f014c0028051029a00549a4869b2aa6081c1a281d70002528c318816102b605a407680af2961075eaa980c3026a4c8498080cb110e528c3f396d102c104d629c80cc820714e41c6410181360c5202dc62f1ace016a01dc1d703b200ec47740d38d3613a2002c00500a102462328314800b014c31784e702d2082410381870a2e051c1aa824b0286030c1a6863102aa028419385730f3e1e943bd9065102e200406982a703f2032c00080cd2e2e04d4203853901fe040c080875b2a62195432880c1083e00140f2809089d342f44bf44e780a618bc1998207030e051c0b08355028603a428f96cd0f461f2c31881551a1605a408586fb2b8a032a160c21f0581119e0f89363013a08ac85490ab0ded0ec61d89236802f59b400b84671c81108e21183cb078a3d120f9c5690f5906d611581f3045d06c60d781f7263902e60da81b10171135e110923a89a7061c0508142899f106443d85e102d512de30893870ce112ce50c8ac7185e2aba255c59102c5129e50b8ab52a422afa251d64d1451125e78c84971e4d0ad60ed81e1056a45ea24bc3c11e25124e2498497208a0efc80b4497878a0f048054493a04e40041e590328917191c07c8567017a3cba244c64701f2159c05e8f0a890717f4045447fa63a375a1edc199002a090407e863107b5063e18d818f06cd11be00a8199047a042a236c53b09b60862234cf5f1caa04547954467878a393a230ce4d087e37fa22dcf932d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec9658497143202940c097171cce39bc7368e631cd232fc66485890cae5c8a056c7430ce600ec057930d00920b942fe805b01f218c431780bb015207244cb88ab1322034c05640e58e8619cc01d80af00921c84986805b0c85034e7938e0d079e3c4a056c0a51cd5016e3a186730076052405740498e8619cc01d80af029201243a18673007602bc342855d0e8619cc01d80af0e5e1cb489d930d01f218c43c785cb268e05dc13e8f0c809302a44cb862f0e8619cc01d80af0c624c3402d84df0116052405680d301f2159c02440d38e8619cc01d80af029218c431780bb00b602b426f930d01f211fc292814b0152178c38e87170f1e1d3caf5830511c62e22056c7430ce600ec05784df2cd5016e3a1867300762714057403b80761494314861d0f2e18c431780ad015214fc0a4835b01f202ec02d85fb0d0a178c2fe91090abe1e3c23f871d0e4657acaf7891f0e9e51f418288e280b700ec0a5863100b60b6c5c4805b05b600ec3178631029202ec05680f90c5218743cb80a90d0e22ac4c8847f01a6157439240d38c5218743cb80a90e761ac43a6878f051207c40ac405b807618c40a480ad0c5218743cb872d0e4e137c26d86b10f1e016c0cd83b4816f2ad44fe8a8280b70a9c393869b01f2022c2b38e1100b6286454289fd158d016e03e80b6809302ec7328e051e0e3bfc1e780a48077028c0a68631007605540858243002900ee056863100b61e4402482db033600ea05bca0d147a27f451840a98e8619cc05480af016e178c3c880d2816f1d0c33980a9015e5864318862f016e02b4340814d01ca2414296833f0092016c3c884af0b8e171401d954d07f903963a18673015202bcb0c86290c3a1e5c270814d0a5a0cfc3c884af0b8e044416540b78e8619cc05480af0c5218c430e87972c321c9405b80fc818f1b0ca1440a98d021494758867f09be1a042368631261a19cc073862f269203e4054931d247e031c49b80a50176022c6fa8e6d1cc2207c73440c78152137c317966b0d020392054c0e709be18bcb35861d0c524c349a480f90d0211b4054812d07e2031c1c38ccd01ee0a9c08280f518321c6c24984ad0ace3c5a07aca81029e03a407a8f1b077e3c5207ac3c501e903de21180f6818f137c073868108da04b41f886290f66197c30e80a90a4a1d3c18283010c5e59ac986934901f218c439d89371536060408b822b018e588c0a14117859a06540a8942f022614fc08b895b2bd505467728ee71dc6084474f412d81ce18a430e80a90a4a1d3c180830309be18bcb35930d269203e4340846d0c6204b40a88387126e060406385c70ffa1b8c33840c7870e06bc0ed83b52c561c6c47a81571dca3b8477380c71dbd060654d8105054d055e7048e011c0620c4707415190e248f40ed80072c5504b607386290c3a02a40964143854e029466681051cbd04b626f8d7f0d0211b429280e70e9e0c04666853f028903de7ab8f4707823d3a07ac3cb1e1d039e340846d09be1ac435b923f0e4218c4986893d0c7e18bcb3583b502ee28dc072c08b070d034eb0c814c816f1adc68f409592aa4f82039c6a505e21c32037c5370425011e072910701ce03d420180470b3a08ca023c0f7220e039407a840100de1314264840302920a940398047016e025442a850a80e701bc07a80e5220e100c20084c9098a0acc07b82a500e6039c86d8149035a132c1de87f1038a06bc069859d0276052c3c0812d27b64354320412d8b3a1e042c1820f0ce62e6432281f704ee226434c82e727ba1c242b38e0d049a42dc3e38e6d24fa3a8a07dc349031d03de159910701ca03d4200806f098a1324201807301ce436c07b8391085204243c988a10d3d03de000910701ca03d403782b300e6039c3f881c521b6034c0d681470212100426284c9080604ec07b8187018600541a480fb004631bc4828155031e014208bc4130c2e1dc207dc0c30692002423380fb0ce605540c780ae81ef011c09b92190f2503d6072910701ea437c04f806f0a8603dc26684f90abd03de159807301ce436c0d6806f0a8603dc3f880d3030203fc365811705461f443e987a120ce1f8c2af84fd0a1a14942918f89025a0b7417086ff0c1a15dc44c81652d6d04b6093893720f2318208bc2b3153503de73e809e81cf039403791072afe17342e580170a86133427c855f013d03960e4808b17ca441c5be825c81a701bc15980730a8220cc134885900de1504883836101a61004265876281a7441c03780f70566034c07280e681ef0ef407ad0df002d039e04f8aaf153605241a284b281cb1504159835705ba50e4134927e81a701bc069854105660d5ca1c873d06d64ce43b182cd044258a2069c06f05663454173406fa422034c88380e5080201bc159818101fe2a6c568812d054d01be88380e50802034c15980ff00de027c4cf818102920a9c0a58a9b159a1b4c15187d120ce039c5aa93a71931039e3e987e316c252c2037c2b301ce441c072840101a60acc17088f5054e027c41983630a8a1cf420087c5133e052405f928f0a1a148c1668221126e0e5cb148317158e01bc54d82ad1509039e03995590586504498f40e58566072491440d3a20e0acc1de8017039225ca062c085011601ac1fc40a3828e000200ec1f901850006000814c800b02ec74540018002058400e80050196) (ReplayFast.packedGroup 6 0x79622e8094838f115404a41c5879a02520d9c3cb012906c61e48094835b0f1c04a41a9878a02520d1c3c30129066e1e0809483330efc04a419787a202520aac5d30129046e0aa902a81fb03f408d4033861200ca0cac3cb099d063e0e086ac830f0d2418641838b82071a0c0d6c306d905fe2bb82f482fb131c5c940898b2e02220bdc38b000105de240800082db4c34000403391ae00ca0b4c0990f790586119895a82bb08cc44c415ba4be5b5c0864159889e13c422541578dbe36da0aacf5b095a41420a8c1eb065e0d4c18a4125824a014a0a6c61b0a15051e51d864b1491050ea2382e6809b169402690df07a60f5400091750abe01de2e68077111d04de09b80ba82734eb450941359f2606f47154125832e0aa43278a7e82373fbc33c8fe0822f17342e0801c821b05ec20180948217118c04a40fd8cf619dc7f140f78a3e229c09540e787420252072c01b054d034e91495330289033629f8000814b18ac052861e81972d6c86940c3a7ea0002057c4d900010296119960e814736bc30f40979222000203eca49147a291c51a854b148901d60a4800080ab052c051405188ea0002022c07d0129005e2008017012900c603a8ea4803f142c04c8144803b0ff41c38094802b5a5404a400f87020252000c0a3001e032c00a803101860d240b480012c9a0142000c00f0196000400e801f06b6028c00a803101860d2409a8255066e1ceca0580450d36029499082a70d96547c088809723fa0b3c6819480808b4d2400040318002554c0b480a3001e032c00a805129120c92007c0a3002a003c00f8001003a05a419b83ad054e00c434d86b900a2146418f874901fa11bc4398813041500c60518015001e066400f801d006208e40aa400f803e007416a825500020cdc1ac91c31122561c00f801d05aa000419b8255051e000c022800f021a34da00ec001003a051c00a401d803a0a9c066881d0fce01540578050803b034c68a801c819b0074a4480cc81c7263468e40cd840e04140b490830a6a0332069c16900aa01440518015040e0d14b2680ca803b028c00e8155018601540288015063e04d4103834d003e000407e838d031e1b5c0c38487054d007606180d300a601540288015040e24b400f800104ae06643ef90650039034e00a80e500aa014400a80af925a081a02ac2070e8602bc02a80a3002a030c06986d7020a0c8c0b440d382ba05541a6801f0c76061c31b873b019a141c06083db0cc252fa02ac001028e007c0008743015e0054103833700aa034c0718247049205540be810a81c7000400f94a3019600541a2873b01c60a9ca3887990f9e03dc15040e38a8a007c073800081a70154000852d0e8602bc00f8545002a0cdc071813901a60a9c073c0e713ce049433e40d3803e0004a5180cb040e1d0c05780150a5a01540718169066e04e41b18345094a041436984e301a61264a1890131e92259409d90d501cd03de00f824f297e039e123815480ab1d0c057816d0331007e051801502c2007c0b4805500a624a4318805080ab028c00a816106320154061834906ce015406180a3002a03963ef906502b501560b080a3002a05a4076801f03ee0c6407282a701ce1f843f187c910221e743bb8d1501961aa45af87110492047c136811b0ba601549d440e78146005407382410331039e0518001003e00540b0831929620924103825b0215039633981610146000400a816901da007c0fb83190b0201440bf80cb0492042c07294b10812081c12d819881cb1aa424287e10fc61f24408877704da128424f949b0a2e42fa052c5370d9e4c8200fc0a3002a058418c80a5054e0394061834900de0d9c06587df0fc24194833801f0076056c02940a582d20584051801501da0c6407280c30692029407383670fc21f243a18155026a0d7cab9838d019a192c3658053015e00ec08880cb0d5209ac995824f1aa2042a073c0e50186028c00a816100a22e440b440e5814a05540518015048e4fb402940a582aa066405182390029027e35294d8812b0254557814b013d025604a80f72171025604f8e7d012a2b3407b8365063a29b41a380a5159e0c2c11c8a8514a6045cb3940a581ee29b40738ad1034618c49c94095813e050c5b18a9b01ca286418e809509b60a9c6868ac6812b050c56580f706ca21f404a80a51351025604f814316c62a6c04a80e5159603dc68a82a7020a4a3c365803b143230545678ac3150a14744d2409581ca286418e809f02862d8c54d80f7029a30c404a84db198e3434153414d8c5621f20a1c0e715a104b618e8d0c822f03d44738a9a81ef039c568809f128603dc0fb907481ef039c04f835f14a62b440a4873d06ea286456780f7150a08944c78a9a81ef039c568809f18c642541a28acd16c62a6a07ac2d30f71039e1a48365096603960a4809e81a71c3442e847910cd02b67978f310e163caa054c4db0076225a052c2e12ce5016e27c96ee809314ec44f403b8e8619cc01d80af0296016c3a18673007602bc98685670e8619cc01d80af261a02a402482e50bfa02942ae8686814b1d0c339803b015e039430e86290c5e4c3402482e50bfa1c9444580a5072a59f470a8477130e514a052c0ad0e8619cc01d80af01ca18a430e930d00920b942fe87251116016c07c80a90a4a1d3c8c683170c5e06bc45586730c62)) (q (ReplayFast.packedGroup 6 0x199a17ec5bb0b26473417e90e288eb40d40cb8e4488e31d2c1734191ab5e5cb40c842cb850a55ca0c8d5af03220b2a0dac359036911be8208e53035a40ba236c689046d11a68db8d5e88cf414c80a81b32081119616e831a88c720a4a0d445d9ca6414c04a9014868f506c0e591fa84cb3d340cc8f5883a301ecaf3819708d1046608c826503a20d1a22bc2eb13c20b9a217c2c90852022c0ea842e872f44241ca9721072e15949e8801688ab003c80241c7838e0522228c389087214041d242c98592114471c81991c81114616481ad038a3ff217ec3a91a2e0bf2227cfbd209e086c769444d8336414a0f2c1e500a5112e1c49098888b052402984591565110e2cd90c888631654b798728885f3f5c7ef81991f9910a621190051ffa06a48074423884640840cd903c884706640d9902a812759448f1400181260002160c2c100010b7e16f8000840f081c000423d847a0002127c24f000100d601a800082df05bc000417f82fe000203bc077000102a60548000883f252c000441b8f9a0002204d2ed0001100e4fa800080b7016c00040498092000219dc33b0001086610c800083df07bc00041cb83960002200c42f00010dd61ba800087ff2a8c00043fd947e00021f8ca5b00010f6e660800087a71f1400043d1a51a00021e7c95500010f364dd80008797267c000406d80da00021e4d2ef00010f1e3c38000878b45d400043c3a19600021e0c53b00010efe26d8000877b137c00043a98a7a00021d3c47100010e962af80008743156c000439b8ab200021c8c52700010e2e29280008713148c000431b863600021c3c02100f200fc96c825511490e0617680fc86fb1554000436da42e48441174357887a16c404c435583b6077c2bf918885fb0d8417e43518b76438a1a3c119068e1d4c42443479a0a1b5c64a42f58292062417a8243067f028450b433d80d63a9209fc13f066319ec029410b8216052200ac3ff00290cbe000801708a605fa196c5930c050ca62ce810c83ff20340ff421d8d0e25a400e4099843a079a049c0990126432a193c59d1c290c8e2428c328217042c02940d78312035c029431b9ca6280c04a905283d7164c856414b852207aa0a4c001029605245588a1b065a2a741918ae1064e014c18d8adf0f0e0ca2191c00102962ac40a48a1b06920c8a196c00102962ac40a48a1b068a0c8a194c24714a90c9e00081491436250c537814b15620d1c191cc2f15a90c6e0008b6315ba4254543873d00a6091c52a8225048229ba18cc24700a50c3633a85a902d620340fc430ba36e47e20a6c2fd0b260d84856814d0ebd0c2682996d7205d062652c8a6100aa29440c48a632c7e4b0443c87e7255a1b2c18495cb14c90c26000928d068659320c4c05514a206241538a6100ea283c52c95130f421f844588a65224a293c2288303149906260c4805514a10bf62c98d2c8313000453082fd14c658fc0a48a0f0312296217ec2fd149a298400083390612293c4f18a65000205243a98a0e8613298417e8a4d0606299498188870fce01d40b28a0e86070d8c0bb42fd800205245078a610b9e2962139c27314290bd651680a114190bce56f8a290142298a178c6770e1d0b9609d82ce801b003401242d1a02a0b44729414d8b7647ac301410182020532100c2010492014a160c5bb0c16181c95896f3058106e692481b90bbd0a6614c8e4a83d707ac80640bd817a3fda16fca0905a2280a11bc5b7046d0b762ae800085b3280c00042d1834640ba031c06307510b268028e470346408214cc29920110b0645c81cb23d50afe34381d700390ab68ad807e852b0a5417642a9853a38cc7f381ad032e3f748eb8ff0854740347268095208d0a8615182a1038a06cc71742a39f9638ac04a8fe0854338a40cb8fce853b38cc7e981c51fcd0a660d181c5204902c639180b085230a440cc81ad1c790a4672281c520050406080850a851f0b4c149428b9c623f8c0d68fd882e305c43b1428987aa0e5a142c31d0636283a140d053032e410213ed01520820714729427784d2510a0bfce5302fe06c482941eb9c9a068c81440b383d60cd4a2080b282ff40a42ae902e81230d04048403589be4fd2006c2db12d605fc0c9800d057e17ac01a426d86024782135c659118509a623b8000827f04fc81f425b974a2e9c3528ba8841708a41054257817607ac69f4251888605ea127c4570cb21dca126c06b23c908f602d8bae847701fc90681f8846f16cc14d885a843b45340c54213800e0e6a0b7c47702dd04c60988a7c818b0314086413194e6284453d8a6f0262292a00fc01f019d082e32d815c84130114456420789be27d20b7c4d9173103be1958329141d02de0b78ab12a9e03bc1538207067e0ce405b8a1682df03bc153816f067e0ce419e8a1715061634528416f80020d8c4af40efa51e03bc34686f500021d34582878f18be2944029823b14d503be00085250a7a05ec9a4874f1506285c180833d0ec6294407782a7224a10c454c816f156103be00085250e9e0cf4528853d06021d8c9a48a1702f62a0c2ee80ef01422a643508ab0840f1a6c35486a5150605ec55f417182e21d92102ca0d047a2842100ca35040229aa03fc3bd00fd07fe1de85d683f30ef42ed418b877a062a0b5c3bd02d507ce1de838883d30ef41d341e7877a0e9204ac3cf0129) (q (ReplayFast.packedGroup 6 0x4a3c01e805507524fb439e8269028a56e404885830f4e1a4c0958a21057e0e6ca12801e812302fc33f8363251e01d49f683a90e7a18a42ce862d068249c418a809105560aec89283b524620afa01ec3a927da00d413480c7015e02fc947836304960f7433f8443019e093c315859d0b3e007401e828f05260adc9188144807b02fc32c8075007a4ebcb5480190205033e09783a9006a092c94780bf0cfe197406380af07ba0d8c03a805527da1cf4134943f0e0604b412c86930712142c152844b054e218c00e831700f65094067925b01fe04743ce80fb0fc652c450a89ff154104be1d48035251e02fc32e8659018e02bc1b18633066a1fec0b8869303da040a096c3a9049e4e549c3917d0e06506a095c2a50739031e1d48269074a031c05f81dd0cba19fc01d40c7879e09a41e59387075200d41d2839100aa4fb405f83630cfe45f401d859d224a366408693af1e5204ac07580c7144d04ae55a8189047204c2063c0eb018e283c11c8a16823f02bc908410387521cf4209849e818f2d045998b3513262cea062c39b020100d613480b10bf600d468a840107fa00eea298855285100d601a82690162016c1ad937300760ffc1e682db056e040a01dc0b104d200d406680c300b64dcc2fd803b05aa133201dc0c70bf602c401a803b179a0b6c06240c78bf602c41348035019a030c02d93730aca031a081c5fb016209a4066814503420ba2062c2690162016c2fd803b019a0d6c9b983a5018a514c5be85710dd648441e685a30d8d03161e280c481ef01d451540358206107c1348497072201540a48035007604b408f80f701d62ad457c812190d22bea08fd491155503de1348103092e143401a803b083e0e440a48055025a04ac3d1879d0bf602c40908aed080e03dc1bf811f00f60432090c2690206125c28680350076107c1c8814900aa04b4095879f02421ccc9f3869b07fe0f340978ac1156a2acc29c84070f16124407b412f820600d40978afb1ad62a5c46682e12d7104b650b8a2b14520d240c64103806a00ec03a8055054e03ec023c047155a28ac4358d0d15f503ee54c8a17157e2ad41958d0c808f011c5148aab025a2be2023c537063e04bc099838c806b01d413480b100b600ec01a805501f628a455f8aab15f20c7468682a706ee23348b98049099e04ec09e8047229103ee01a80b104d203341d28055007603ec5608a2b155a2bec4358d0d1ad60a9c54b94fb04ee18b43fd8969046903ee0588269019a0e9428680fb063e21a450a893f0d360f343658103143903ee06680551532285c55a832b2a221e7c3d4906510f20efc07d864904ed03ee29c834d016209a41d2850d0eb61b2caee83cc806b00ec01a814900aa0bcc0d38273067e0d3407d8a0f185e2962138c27101f1134e74b8b211d1d00d60668034899f133c2e28276899f17ec1348d7c899b1cb437580c68993114c0bf444da05e113480a44a382920cfe19f8a50812702c4317809283f3128c50f416382c643c40fc428595f62b0458c848513c901be142806e89671c042e186fd0d2a0b1224cc499038e111222cd03b209a06b472d444588b20efe02a8ab281d30efc02a844501d22bbc22cc459069211de6178ae288b301d450e40e9877e114c07480cd086e2bac08583cb060602bc03a8a8915c60a9c2e78a1c886f02c410c43bf877e0522074c07500a601542228149077e2bb450e824710761f0c52b87e101d205941248a89153e03d40a48a3b077f116402943bd8b5617648a785b2854303340a240b185ba02c439183bd077e0a8423b92f3086e0a8c1de83bf054211dc979843701621c8c25981c5061512ce25983bf054210dc05887231ca912ce1de83bf054211dc979843701621c8c0d9830a88ef0ef41df800721cd0a8615082dd077a02c4391847485430b740588723077a0a8221cc48501d61e5428d8852866f07140d98e54861738f40cb9018854323ec0cd428b88ea450c0cd413394561b5c50a40b185ba0efc1de82a12dae0a2c26680b11b4a11dc25940b1854213341de808b0bd6164c0e9871d09920e2414580b128d65aac18583372882160c2068133087113361df83bd05425b5c145814a85430a2c1de82a1077e10dc1de828b033513261de82dd09920efc14596d7086e0a82265cf5903663d7a264c3bd05160b740a584c905ba0ef404585fd02163f9a264c3bd05160b740cd44c7801e3fea259cf031dfe066478044a191ea01d48934499838e2bba145c28b077a0b7425084799fce3fc40d48fdc851702248dd8bbd08f224d41de96870b2e022438b82dd09420efc47a813b09324ac4303828b0b820d740924499877e0ef4b4388f501121c5c16e84a12c5e19b4092828a88f317f402a83bf054e01d41de91bb01120dfc23c8499008a3812257c5bb238d12861df83bd076509961328f52893f0e6c2854499946a28341918a3c892f0f0405783a489271a1c49e859d0b8e08cc1528644890f291451a8a49030e28f20cdc19b090e06640d99034833740340cd904685530bac1544475892e11d424981ad1ca9125e823902903623932249c1a908e9121e8069003035240620cdc19b205112063a5840888ff20dc96342138b2e084c874446d8e1611b21d9d0e707661594109447da1ce0ecc0099658851301041444479a3761c74929829308ef01d42b34347868e) (ReplayFast.packedGroup 6 0x1d4b54413f85ba3d7209ac2670d81046e4fc830e822f108489485a101fb0dbc28540d783360b7422640c980a2066a049c2a701ce025a031d1bf2362018a047c199087a10fc763404daaf2025a010c065025a023c02a8075009a014c010809304922aca049c053035e0b042b5941b0c962b04515831d04122bea010c08f00ca01340d78021008a0b04728404d80ca00840268017085a0052047c06500420134047805108dd023e032812c811b0e9c064406585ba015403c8065035e059c06b406580f20084032804d1b4e02c40d7808d05d60bb412a835b114a023a03cc0650042013423a406580aa06bc03280790162045c8ea85bd0b8246ec042809301fa008438a82eb05f60a5208bc065035e01e4026802100a2052a032c1af0162182c1d3842500aa008403281170ed50196058806481fb06bc05880fd035e0084026805100f2494c0a540fd884a182c0c1805500cb06340d7808d05da0bac1ac802104aa0e9c026801d0b2639ec03291e905c9023604683a7004201340d7818d01fa046c0cf819d0ed606bc09a40fd874e008402681af01fa171c0ce8135035e39ea09ac01d0c7a03c208dc35929fa1c541ae822d0b3216f42b640fd835e53f49428714811b0e9c010805304922a640468ab30042013455a8abd00a60e9c0d7886f015e0a9c29a81050489023607e808d04c2060c09a408d8cf23fd2010c1af0042015404680d78c662e22046c02100aa0632042c0b109c901e601a85e50be205c2032c22f06b20852010c021008206bc026807902b6022c04680852a660fb41c7822f00ce1ecc45f806501930e2424b4065845e0a9c03281b5293d019609f811a804301540d780790192035c0328e730041035e0d7815b23fe013403c83f9019202c406b82eb06b20e1a06bc0c9045e09b40d7807906f64a5c9d9835f198503268ff804d035e056c03c83f9016201a48f2841b0a0203240d1835f02f20c146a0862b0c72035a0bcc1af23fe01340ad807907f201a41af80b105da02bc8f2841b0a1214040a2817924520b0c26b82b8834701a48f88e7303460a4c357859b1a821984b3341a385d60d641598144819306bc0ad8069011a47c473991ff009a01e41fc80b10192087c0bc94c903460bac0cf861f01ad068e149859b0d7e18bc07e805282f306bc058838102ce014a03cc15b086601e20adc3a7011501e62c9807902b608bc0e685c106b208c20adc9750836140404583f7080501e63d988bf06a101360d1804d07aa04b2026c1a302b606bc0bc81c3009a0e9c0ee81ed07c601e20f6c3c30a02100a0eec3a70712125c90841c38b7e0f5c1e1840d0bea1daa0bcc15b03460e9c0bc83d707c211420bcc179034505ce12180f395822ad455e8abf0d4a1b3c079415b835e09340d1815b02f201340b983a7015e484403c4179874e007c34385c502ce35f20b9c04d0346100c03b80b882e3187c302415b83460f84026815b00ee100a0adc3b7017101e60ad8052809b06bc0b981a303da05c4026807882e706bc0d181ed03860e9c0ee83af02e639cc0864173835e15941d78d8b0b8a02c40b98179263a0e9c343817b064105ce0d793b30786103c282805505da0bac0b9826f055e498401141dd835e068c1d381dd0b3e160a0f6c3a70b7e0f5c2cc858303bb10349d9841a8387068c0e183e3015e4844a7e41c3835e2edc1d3810d009a53f20dbc0510d0d068e0d7808b0346437c03c41a3835e5b5c2df83c1036e16640d141b78c12053c30341a3876e437c05c41a18b3a25a20c6c1af040105c6035923882b7116c47e867b036d055e1b58d00829f02c4061413381620f4a098c3fb059102fe057823c815316fc196409780aa01d450e80970cc611145778aed27da2acc04b87090c62062411c8a70814f014406180c5072e497c2144097814e02fc09380a9026200d40588051012e0e5a098c0350162014409940a9806a02c402883c11a2a107c1cb8499026202440a780c5011648dc9538565070602a20a7c05121d20edc9208468826300d40588051026104ce0ad81318852120c16440bf814e01d401a80b100a203340618b65072e053c22a8b72814f029c02a8caa814f33bc028807516ea04c467c80bf003e029c892826b07b633cc272859308460c8a053c07516ea04c467c831d017e19641b193ed187e324c686823919e6029c5ff4131826201d45ba4131869230bc677412f803e19c2096c0cd0805040e081812d1d86068c765412d835a071476041039bf637e40cc8df681a7014423d40cf81ce0c22028c07504d2033c06982dd099209a406980cf05ba0b7c02882692211034e16e80cf0d0a09a41cc844c80df128c03781a6819f0e8416e805104d2437c0678d87076e3314454803f01a6050475e810281a709a492f80cd00a2331400492370ade104c6c3803f076e034c28584c5028a35fc10781038ce63a64829857d1f39034e028873b060e0c4c1069386819f09a40288cd10d0a09a423240c78c6200940e182e6818b0e5c08640918ae2343c0ab403da70e4e5437e401f817e19fc1b1928f00ea00f402a83a90e7a09a400f83bb02fa0af4048862b0c5216743168341018a0fe2048c3a9251e007c0be83bb27da45e401a803d00aa588405f867f0cb20d8c39e8269049e1e9ca1788f50256288400e810301a618cc1da401f817e19fc32e865906c6)))) (q (q (ReplayFast.packedGroup 6 0x11ec216806a80f302c41d282c907120e5a03bc0b123e60f041c483a500d700b492082de80d3020c040802280cb0d64693406385460cdc1854061850605ea02fc4b90059016617386c50901015e2c58162809311847224039805200e48178061005a01241f79015047a0164366809701d210542018501075212bc1e190552dfa16c402b802e80b3376c01c902f005a01241f79015047a00a415384ad0952033403a8403074a03a4b11850d0716007c01a80971d3210ec20c89b4809300b401c8b7d0092414ca998fed035e00e481785ad00520184016825d039e3f047ce8495107e19bc8989193020a07a2024d0531dae00e4108902e80733fb401683d907ca0f7c820901520a601240d781c9039e3f047ce867b00fe16bc45980391d32251c76b84150255012601683e520a60f6480a83df208201ac8f2807f1d3100de01683df009202341f290531fda0f6480a83df20821eec7e0807f11663a640958ed6805b016401f8037005a00a404581af00c65c9c0e482dd089a22a4035843520a63a647ce92770f5619bc82a8fc100be46b2031c03f05ba3fb202cc03f05ba00b404581d51fd900fe016808b007e075401b8fe7076e3f740cc8fd2807f00b40458037033601ac0438435007e01647f3923503920a3202cc037005a066c02c92350d0e0cc202cc037005a066c91a905b0d0e19e4029404b812e023c6048ed0806f012c016803723fe01040458977010e48cc034806303aa01dc02c806480ef163c016406580ca3e4478e8fb51d9e40e403b903480cb01940d48ed11e4a3eec8258f9300ef11fc9244065a0ba3b647e18fa31e564b1c2dc884680c700b44bb8037011211e202cc041010e004c03a93ae809700b4b93802d0116074c4bb8479006f0e64016c03705ba00dc014802d0ba211d402580591c9a06cc71e85d108ea02c42729253094a12fc72d90df21ca1fe4713906b08da396202cc029012a065c8068bdd209a01649e6904a80b3065c04a900d24a63e4c0e080b109ca129486f846d1f75012e01685d108ea00dc0148565009602540cb900d24f20742025c5d108ea17242e685c50ae200ac7268e571c4e396c0d986751c7a012c72c85870e160ef403c90ef0ff1012e2b2857101621afc27283950716109c25d402d805200b47268e5500b216fc025806480b300b472a80591c9a01dc0318e4480ef0e7c032d109052101660168e55006e39340158063052201647224063806e02c40168e55065a393404b82971bfe110433f8e56809739342b885c10b7616fc2de80211c4e395c7228459053610f42568062805b00dc0259047005a46ecaf340598162208c04983c1014500b601b814b17ba413486f8fbb21d240340168029008a579c2d9829d1ace1ed4926826321d612ac7c9404b806e012c02c80b1029602a42df81c500ca0a5c76484410cfe406a032c14b0162025c0544059835a00a401b91bb221200ac08a8f1d06fa0192025c1c50616012c3b681d08097071418580370162139423a802b078212d41524037806e010e237827d00860a047294043adae0f041d28389221100de01b845d0d82012c22e8e5320a606c49c5902e806f00dc1cf813505a100de81796d7094a014405487091ca600a47f680450e321c7c82c90570d12437c11b8fc0805300a409f8f588053010c01b8f4d00523d72021c043006e3d3402c8f5f032e06a47098f5305123d7202cc043006e3d349358cd11c2606b47a94043806e3d34021805900ee3d4c0d68e13086607547a1407780b2010c01b82131e9901961c492f3084e0a9400580070821016602180371e9a3d7c0cb81a91c2649947a94043806e3d34014812c806f010c01b837f08a6071413283b71c25010e0328e13006e01dc1f08f5302623d8402c80b1005a010c0468099087e3a9c153867f08d639ec49783a3041e06bc1568f3e8133010c20a809701323cecac087ef1016062a04cc0590086105401b81831e7e16e404c413180b2010c20a835680ef0194021808d006e0dfc229840302620dcc1d480771a9612bc79f8ea71ec2086c220836d14e10196021803707ee04b202bd5812366079a021c057006e010c1fb8f5c8087015c0328f5c806f056c021803682b73d7c03f8e76808719ec7af403788a6132c7af815b006e04ac753823f1ea60f8c7ae403782b63d7c2c48453099610540b588090fda07cc01b8ee9011a10547af80431d4e08fc7a9806b067a47947b081af0619010e02986330085056e22984cb1ebe384c02b802d082a44b42f0816a825701d4b11407f8cf6065202bce13005a07141bf84531eba02bc07480970ce601fc7af801d0b12484479f85af0376015c11d407f87c219fc7a9843d1ec10196229806505123d34265918f1e8501962298f5304ca06a49358f5e805305c41c783d507da0fac1f38da706fa35cc09583eb1ebe0f547a98171082a0f9c7ac83ed1c2601640ad8ee9005205e4246806500fe1e14405867b02d505e628283eb1ebe0f547a985ad02e210541f38f5907da384c02c83571ec20df41cd80af264a123c7b285710aee44a41a38f630ce6161c38581ff02d505c61f68e1302b63ba4014837d07360f547a9805907d63d7c2d683e71eb202bc6b992751e7607042c58923223e3a9c7b085f70a16135440f818f00160e4c33981f705fe123a0adc04b09aa012c1be8d73054a) (ReplayFast.packedGroup 6 0x1a54379849709fa02fc1d5816f011a024400f8035006606dc08f939502a20d7c15094bf04060b34af44037809a010c02880bf07560234057816f0122160c0db862d006e00fa026c0430122033a021c055019a01d4021803500a2287c57b8ab5063a013499f928f013200b44d386cb0776025c09d89070d9a174402f404d8086013457c8075143e048455a404d819a01d40218051043200b40318a1f156a02142618111251e2a840268afa80c7010c01a8af680bf0214096859d00a200b4260819a809700d403790628087017c319803500c6029c04480a301860e6c0438097031210ac33f804300a200b40a590e10276012c04a81fd1d25021e06680a480bf021c061839b0146018c05380b90466017a043c097038e010c044806300a203743098dad0012004404382990206111c26381488187010c0448051085d028e021808900a20214217404380c6029c91b80510085022606680632212022404280c2811303340319109014e02e411980a280c7018c47d8063019248dc2e281b680870224021406380c6494c098803321be076a031c05100c504c60288474825b021401684c105ba0a2a095c051057d047e0288d7c81670d840594115874e3762086c05116b503c6422803280ef02c403b40ef816210c206ec67f05f9033e028893c81970e2c2ba40c5816247d205cc5f30065029e2f380328133033400f91250066093c2f98085014d00d6066814f00690226b99802c809b0c74026407380e60bbc956407d943e28a40fc92ad06860d2436583d1145500d60588035004201f401680890e5a482c2264093880600b2048c5ff006501f62fe803280ef00843974071854e01d4027cab500ee287a022c11b05de4be2020c0331c2a135493a80071b3d00ce02a8093008a02341538041006600d402782ed05d60d64048807127da06240b9807c812700cc028868700e201040228033006a013c17682eb06b202448d5864904aa024c03a80bb012e4fb417a81891d363a0c74e81fb037e096c48a8a48812709ec8e1969280e301040228035009e0bb40288b5b04a1013e049804f00f60104022803306be01c4048805101e253f473f810d023e0072049c07500824fb451a8a0d14922eb451e404f9c660104022803306be01c404880752aaa083c02892971fce3fc47bf804f1d150246028862d16b624f40ae407180ea159c03a80f91e1900e61799063034e03bc29c838d094d00ce01980391a960f04038804507c217c42f28035008201441d2835f0276061404882eb23a21bcc2b68d6c8123011401983e11fd900e6022803307ca0f8401a8075008201441af82a107d2547c0968257008a00cc1f08041006a0f94028835f05420fa4a8f812d05d60f5c0484033808a17c402080930f6600cc111822706be1794119803500ea014404c82eb05da09c42bf83f504a209fc6d082a7017204ec01c86c08173011401a804127da431c05c807c813301040198093044e01141af8fed015e04ec1538045006a01049f6802909660372049c0931fda00cc02880930276011405f82a7019a0e9403a812d043201042f885e5046600d49f682eb05da089409b803d05ea134a049c04507d6179401a807500a2024c31882510c5e02ec176808e812701049f68045015e0a9c01a807d06be17c42f282330126222483d8098809318bc2048169225100ce02280c5015e0a9c02090c706be0a8407f85f10bca08cc01a8075012e4fb402880330092121c0de80cb012641ec0c48243094e019a049c045006a0bb404940cb80ea18c4128931d01f2159c77a40c580a21b3404b40bda536281415040a980a2125c065409980824fb40b98188812b3e347c940938c8e02f2048c051011f0da40a4408b877228aa044c021016244244b1872e8083015403a8041008a00d4044807b011e02bc1538091040a232c617808b15ed024650b8ac114d62af455a834f25b603aca8a8880811f011401a804100ea03340288219011e02442534089808a010403a80890122014401a80cd0432129c047409180ea081402088cb185e0c741b387df20ca2bec53992c9012d02260228035008201d4044808f957a289c57b88cb185d02260208045015e022407f82a7020a01d4028808b142e2b045358ab51532146c075834f12760d6c24e85d105420dfc15f408b91961df43a982048113011405782a7006a010403a806701160224102408b958229ac20b8ab4811327fc03bc75315f5019e55e8a2713fe2bda022c08b00a2010c01680b1010a0444154404180a2007c947808b008600b42618084807300e4820403f80a245f433f8328804302c4010804500ee005c2148041010e019c01f408184ea29ca03bc0b10042011403b807991f6113203bc453008a0084058817e80d7113c1bc809506e10116022929b00590116010806b008a25dc058846680d70f04028847b0162024403b82e105c6008403592a7246e1c942b286c70c7600b4028813b07624e6a035c02101620144035847a80ef022c022c021016201dc022806b87820e241d2802b005a0c6c2629250808b11ec062402180420a9c03591f30ba202c47298045019e28ea03bc0b100a2010a010d1f30162010c06980b123e6010c028805300d6363468a8021028e0b0482a406b8bfa47cc035807908f610b403b40798162010a035c0b123e617f4b6b80cd00f2)) (q (ReplayFast.packedGroup 6 0x18740018009000e23d40fa8123056e0b4c13883150e9a159c05680668007000c000813d008605bc09d862f0c6202ec39d809100660144893967d00ba044c0918023056e0b4cb15800b062a027418b874d0a0a0b1c3c781b70c6218bc008800101fe00ccb8d807b023a1e6c3d085670086024401a80ad0252289a008c043012200d483185670159002e39d838b060a026ca9d84088007000409e86310e7600d400c800b0026041c17383390c3a07d446d4001819a010c048801f006606bc01a80510ce600dc01d839b036e033c00080110032002c00984d500ea57842098ea5003a000c0e781c9003657dc08f84bd005e169c2b285c3004e1cec318850b03ea036406f8157226a0a9c02c826300ad009e06680430122007c00d811f002257dc0018019019e000420980752bc206dc01d839b006a12dcb2888f30a16036402a8035010a115a00dc043012201440008011001613540098037036e3a9400e80330006072404b8075003e00d40868027054e01540318223018e00f403280e501f600e40234003802200640218091019e00042098075036e00ec1cd801b021a009c0668043012200cc1af8063044e0764001859f2d26142c2c186970405006e00880430122033c01981b7003e047c2e195f70322014400980371d4a025c00d82a6804f09443c780f9091a4972008c075004e00440008043012206dc01d839b006e007c01a8033008202142fb805b009207241ad806f059d0126021803700760e6c0008091036e009c04285f700b6033c00f835b02be0b12020c027010a03340008041004e00440218091036e033c01d839b006e00d4019805103ae17dc09596a506fe16748af936703c20ad4322825105ae351c15380430122007c01a81490312159c0d280ad014210e457b4041819a009c0088001008602440db803b073600dc00f8075010a17dc02088f3012a142a020c001008600dc04894312c4604aa013c011008600dc00f8035004e18c41538055030201d408c8075006e0a9c01a8029020a2aac5548037054e03ec021801f006e0c940384027802200040218091036e007c25b80110002010c04881b700a218a40208027219a034400e40278002010c04881b7002218a4020801f006a00dc3808033035e014433980270602102402a82a700ea050405d804905ce02d413182510d6a01842d385c5043a00bc89a805780ae05d2024c0010086007c0088075017602440db8629008200d401b870100a2052407283f2804f0a840008043012206dc008862900821cec067803b073600dc01a8033284217dc095805b01060c5487c8339066657a2008c0cd0002010c04880cf036e00ec1cd801f006a00cc0868011045236b40af80270c620944314878f00920ed40b0833308e1009e021803700760e6c00080111b5a016c00f8091036e033c0af8229006a00cc01382cf004a00f2013c0cd006e010c01d839b000200446d6805b003e02440db80cf02be00cc013969300fe076a013c043003e02440db80cf02be08a40868035006618b4101820b046607640a882e680230334021810d0002024406781b700760e6c01b80350066009c1f180a92422004413681df03b6104c001859f02c2142c3d986690d1e10249ca8bab0285009e0218097000200dc00f8035006601440138631004a0a9c380801b8112006a031c0cd14e9006e021801f006a00dc380903b054e010c00f80350035009e021810d000200ec1cd801f006a00cc0138669010e018c05182510f1e01b4173801b1fb5028e066800100860244067803300a219142ce801d00ff020c4e74063812e009c01b805100c501b6066873b06a601b4199807e810f00dc153407f8d1e1a44080406381120a9a013c043006e007c01a80850e01000606680430122033c0db803b073600dc01980510c6618ac153807f073e04540318097010e04340008089004e1ba40b040018086024400f8033045249c40af800107da0d52043c0cd0086018c01b801f012206dc25e848f010e025c03f839f054e01440148089095a00046f982a48003010c048803300a20074000806880c701fc0218037054e02440db8051012e018c2e1865f2bee022601484ad209a10fc76e4063819a00dc03f839f008600cc3158091019e00ec1cd801f006a08cc2c1811f091a097c28580e101121c04031918280ff010c04881b7006e01fc2e280a30026434a051c0cd008601fc01d839b014602a400389ce8147010c04881b70b8a033c0974099819a010c317862b0c66024406781b700a2124c246863e812b12f42474089819a010c0b3862f0c6602440db803500660144282840f084e007403495eb04be191c0708253129202d49b281d906be089c0a2407f819a18ac0218091019e00ec1cd8051205240d4044810d012a058421584271d2601fc8014095808602243178037003e00d4019903b012a191c4a480e4812b0334021808902ce024401981152bd6273a044c043012240d4014862f006e0a9c01981b7003e06bc01a8673010e40ec08f85c72ca20ac42b09038810f010c00f803500dd02161ad82a080df12f4966406385a6017e03a80f880b70334188829e8077033401d8051074a00dc0218091036e01340d085c528510136021809100a20fe45be8854807703342b88051074a010c01b8091007500de0668051008602bc02d84d1006e) (q (ReplayFast.packedGroup 6 0x1a009c00515f1004616c900c800b000400180530e1200440c48075000a0d8c1ba8a29185e0d14124800b81562aac0128a46800b01d43848011031200140058a2b163230bc39d82f7119658dc00e400b800203341ad8053000605241a48c2f0016004c0a2400b81fe04440c382a6800b0014515890b155900160008003000a014c0a48349185e07e40458a15113618dc0058d1114261984009c0c10a0e2872005c7df0fc641943bb82f10ea900160008053119630bc1208a108007033400984030006004c01140038032002c009800306ca005c94d8021000a072c000939a800b033439e838902fa001400096f303d5008600080172536002c014888d01ae07aca078ccc802f000402980030032002c68a8014800b001400b40198016004c00c8021070a008a010c0010032002c39e80130712009c0998d15004200ac01780ef1a2e00b42dd91fb0b06103416880cd01f900be066838901ae045c03b402b804e006401580d70b1e01da015c00b003200aa016c62708c500ae01080ef0c4e03742314027819a000400c800b029a009a014d28f0015009e00c801300f20cba011c0cd0125002e00080750006002c1a480530036192c29c957309360b2c18f863b1451006e5718c2f1439002e57d801b1632000c00580751456008ca908b1680472bec51595130e561e841d687e1003f0594556401b819a2bec009801b02da0cec010807501f2159c782401b80021cec0018053162e006c03a8a2b185e0bdc1a282472c6e2ab4532801d844a2a5a00dc003119630bc07b400b80020a9c00980030032002c46581250cda006c29b875911061de400e8a7100020904029401d80020334153853700560e240f280e708921014285847d206d006e000866d024a0a9c5778a7f01ce40b4b6b8871140a497c1d9806a801700641538013003600740058aee803b000c1a48477019a0004153853706be014c0f280e72b16192c440888310321de40ac8449018213cc0a280ff0961006e00c8013054e01d40058a1c803303342018013800202c4001801300a618ec00ac2470311004e00080b10026062403a800300a6006400a8af9145230bc12480ab0692291c0598b18802b01d400a80198162122a00ac01500060c7c03a807d000202c40098189002a000c029952108e603d44c78aa0802b00040588013031201d4001805315d62c545138af712524fe4549879f20ca562c1248241162e29140598a7a8027000c008c0010631001e03a8a1e80070154559800100aa001c5608003054e004455e86cf00a6428443f87a1156a01d450b84a70ae6117a008c0cd0006081c05882a700aa2acc005c0e7005a4a6c8174003811a000c088802c800f000c89282a700060154a078abd156a02dc55f809f0011000e02a8002800b494400a4003800a0a9c0018ac106c6001c55e80b107e2008405e8ab301ce3f5a003ca990e12000c5608363000a0a9c0828007157e05dcaa9802915060b9c17c8d69142d001e00282a715321b4c0828073156900160018ac11a2a2af400283a7015e0f2c55f8075142e548455a400580062b040008d15157a014c0aa8ab5016e2afc44e80088007000400180b100a60154559864b0a722a640038021001605b4002400b956a2a0c076807501f23c12002c001156614e41a680530c960012004c075142d001e066834d0676001655f875910fe1e8403a8a1727f22ad2001c00100a60154559864b0a722a641a6875911021ddc001808d054e550c55a400380022a640298abd02aa043a000c043012200cc0288001000606dc086800904a201d41af813b01e20014057808d092e042401f80bb09f625b40344005800e010c00f80350e0200140728ff8800b0334021809100a2000c00081b7006200d4004835f01e20434128800523560e242cd86bf2252109c00e80330392033401a8043000600241af80f1021a094400291ab0712166c35f9129084e007c00387010002024409d805101ca407c7e4905f1dba22cc82640058006010c04b80330012094c153853500ea00041af80f1000e04ec00f80350e0202440db8031021a0944002864900a219cc0058011044259740e7801d031203941bf80f305963f2482f8edd050a06e2008c001000e23d40018043012206dc018813b06be00cc028822b27860724089801d01321352005c043003e00d40038701000204ec001835f0012001404881b70066085c149822b278606acaf581128013010c0038075012200d4019805100aa0b9c00480110176002c0f0814924ea0da2008c035000e015417380750c5e1222005c055001200d400382e700ea014405d8327011d002601a800705ce01d43188488800f000c0218091036e00040198051032604ec0888107253a00c40f888d100d204546e0400580be000406a80432372000c0868091036e00cc028828704a2001416984a1015e023424b803f07224eba002c00101aa010c048803300ea449c9d7841c800701d402a8005054e000c00080ff0086007c01a8009144e28ac0c38a168007000c02a8005054e001c0758008800f001c15340098086007c01a804f15ed001e021801f006a1f0c55f8b150ea62c62002c0510086125c0578091003e01341d5811e8007015402186310c5e05bc153800700060012003c043003e012a001c001027a010c0b786310e7603fc04880350066) (ReplayFast.packedGroup 5 0x1540028ab50002001402a8009157a001c3a880030292014c03a8a17094e03ac005800d054e02bc5598f290c96102c07c905514a205ec13c889b0cd9003602a800500ea285c075800700122af425380030292145c2e78a8302f61a6c022400b8006002a004c055000a002402a8005156a02c409380eb0f862afc0b680f91e51002eb35800c800f01540028ac1000a001c55f8075142e1f0c00280eb1569001eaa98005142e032c5288001000a000c0a4805308162aca002c001000a001c0b6800b00a62a2c0078afb06925b443ef906502a5003e000800b00a6078c0658006800b00140058af6801b000400181490216003c008400b8002001c029800b2aa60d8c1818375251e4efc07c86cb001a091c52b400d800a0034058940f11b2000c05d8149090a14d46ab8d591cd613d413981390faa5bd2006c001000605240298a2708160622005c00b054e01d400980010a6a000c0a48407090a145c0028053001a1cd4ac5887f0f421dbca898a270162376a006c001000e000c0a4805314560c74205811b001a2992005c001019a000c0748007000a0524029800b2a3e044403a80c10026101c1a58a2b162e102c21b80c514ca034c1d581ee8027001c002800302922bac5778a1d02da0d246848a888017002c54f8075068a006a005c0750015003634d83c880170004029800d1456192c005400d8002014ca89879f0f4241943f0958b003d002e0038005144e28ac0b688e91425001e00580070002014c0018149001a347443c87e710ee1dec005812702ca56840098aa101b6092407a8a3c8027000402980030292003468e88790fce091c0b28249048229345408a31004a299a006caf900170004029800302920034a8987a910f234743d087e1048e0594124800b14c5003603a800100a6000c0a48a291a3a21e43f38005144e1884a588249048228545068a11001a091c50740058002005400c800300a61c241b28149048e062400987430e760014550808115f608941a48016802700043848053048e0624124800306ca0524009831f1a3a21dc3bd8021003a544c03a807c8043000c0a480131a3a21e43f3831f002a0064ae58aac802b00640018149002a004c68e88770ef60084550951300ea2852010c00100a6000c0a480150026347443b877b0e12091c0c4824104920d9400e9513004201d450840218006009403a8a0c803b000400180530102009451e40158002006402987090e86001455083c70029006600080190e8600141a2800300a6052403a8a1f0a3e35740b28a8b0fbe0c0c832815315f50066001814901c6004a00bca8b1a12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36055 : (runProg 6 (evenMask 217) (s36055,get4 s36055 0) p36055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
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
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h44 h64 h72 h76 h79 h80 h103 h106 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s36055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7739,(R u1 Z4 1)⟩,⟨Z1127,Z4726,Z1127,Z1127⟩,⟨Z1869,(R Z5486 u103 103),Z1869,Z1869⟩,⟨Z2674,Z6748,Z2674,Z2674⟩⟩,⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z1347,(R (R Z4826 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2082 u72 72),Z5660,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u118 Z2869 118),Z6957,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u12 Z515 12),Z4182,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1484 93),(R (R Z4891 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z5851 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3048,(R Z7239 u28 28),Z3048,Z3048⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨Z1723,Z5190,Z1723,Z1723⟩,⟨(R u113 Z2520 113),Z6420,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,Z7522,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7769 u44 44),(R u65 Z32 65)⟩,⟨Z1187,(R (R Z4762 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1951,Z5531,Z1951,Z1951⟩,⟨(R u118 Z2764 118),(R Z6811 u44 44),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z267,(R (R Z4004 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1383 u28 28),(R (R (R Z4842 u8 8) u72 72) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2160 u44 44),Z5721,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2952,Z7039,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4308,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5081 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R Z6001 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3094,Z7266,Z3094,Z3094⟩⟩,⟨⟨Z981,(R Z4591 u103 103),Z981,Z981⟩,⟨Z1770,Z5359,Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6540,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,Z7555,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R (R (R Z7802 u44 44) u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u24 Z1210 24),(R (R Z4794 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1987,(R Z5564 u103 103),Z1987,Z1987⟩,⟨(R u118 Z2783 118),(R Z6849 u44 44),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z300,(R (R Z4026 u8 8) u72 72),Z300,Z300⟩,⟨Z1404,(R (R Z4858 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2224,(R Z5764 u103 103),Z2224,Z2224⟩,⟨Z2994,Z7128,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4382,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1552,Z5113,Z1552,Z1552⟩,⟨(R u109 Z2420 109),Z6080,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1005,(R Z4640 u103 103),Z1005,Z1005⟩,⟨Z1821,(R Z5393 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6596,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3545,(R (R (R Z7617 u44 44) u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R (R Z4810 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2041,Z5615,Z2041,Z2041⟩,⟨Z2822,Z6903,Z2822,Z2822⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4048 u8 8) u72 72),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1454,(R (R Z4875 u8 8) u72 72),Z1454,Z1454⟩,⟨(R (R Z2290 u76 76) u106 106),Z5805,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3029,Z7178,Z3029,Z3029⟩⟩,⟨⟨Z906,Z4466,Z906,Z906⟩,⟨(R u93 Z1594 93),Z5155,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),Z6228,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3259 u128 128),(R (R Z7394 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z1041 u88 88),Z4684,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1852,(R Z5435 u103 103),Z1852,Z1852⟩,⟨Z2654,Z6660,Z2654,Z2654⟩,⟨Z3615,(R Z7706 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z7744,(R u65 Z20 65)⟩,⟨(R u118 Z1139 118),Z4731,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u45 Z1879 45),Z5507,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2678,Z6755,Z2678,Z2678⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z3978 u8 8) u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1351,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1351,Z1351⟩,⟨(R u109 Z2121 109),Z5676,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z6990 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4262,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1489 93),(R (R Z4895 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z5950 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z7244 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z957,Z4546,Z957,Z957⟩,⟨Z1735,Z5316,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3359,(R Z7532 u44 44),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R Z7775 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1194,(R (R Z4766 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1957,Z5540,Z1957,Z1957⟩,⟨(R u118 Z2771 118),(R Z6829 u28 28),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z281,(R (R Z4008 u8 8) u72 72),Z281,Z281⟩,⟨Z1389,(R (R Z4846 u8 8) u72 72),Z1389,Z1389⟩,⟨Z2204,(R (R Z5725 u103 103) u106 106),Z2204,Z2204⟩,⟨Z2962,Z7082,Z2962,Z2962⟩⟩,⟨⟨(R Z692 u16 16),Z4326,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z5088,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),Z6020,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3101 u128 128),(R (R (R Z7277 u44 44) u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z985,(R Z4596 u106 106),Z985,Z985⟩,⟨Z1791,Z5371,Z1791,Z1791⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3458,Z7588,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,(R (R Z7814 u64 64) u128 128),(R u65 Z69 65)⟩,⟨(R u24 Z1219 24),(R (R Z4798 u8 8) u72 72),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1998,Z5575,Z1998,Z1998⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),(R (R Z4030 u8 8) u72 72),(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨Z1409,(R (R Z4863 u8 8) u72 72),Z1409,Z1409⟩,⟨Z2233,(R Z5773 u106 106),Z2233,Z2233⟩,⟨(R Z2998 u106 106),(R (R Z7136 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4418,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1557 29),Z5126,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6100 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7355 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1023,(R Z4648 u103 103),Z1023,Z1023⟩,⟨Z1828,(R Z5401 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6608,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,(R (R Z7632 u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),(R (R Z4814 u8 8) u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2052 u8 8),Z5621,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2835,Z6908,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z471 12),Z4144,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R Z1463 u76 76),(R (R (R Z4879 u8 8) u72 72) u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5814,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3033,(R (R Z7187 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z921,Z4478,Z921,Z921⟩,⟨(R u80 Z1638 80),Z5159,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6244,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7491,Z3318,Z3318⟩⟩,⟨⟨(R u29 Z1057 29),Z4700,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1857,Z5445,Z1857,Z1857⟩,⟨Z2662,Z6692,Z2662,Z2662⟩,⟨Z3620,(R (R Z7712 u28 28) u44 44),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7750 u44 44),(R u65 Z24 65)⟩,⟨(R u24 Z1149 24),(R (R Z4754 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z1917 109),Z5520,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6763 u64 64) u128 128),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z218,(R (R Z3988 u8 8) u72 72),Z218,Z218⟩,⟨Z1356,(R (R Z4834 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2144,(R (R Z5680 u103 103) u106 106),Z2144,Z2144⟩,⟨(R u113 Z2928 113),Z7003,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4278,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1495 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z5968,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7249,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z962,Z4556,Z962,Z962⟩,⟨Z1751,Z5330,Z1751,Z1751⟩,⟨(R u49 Z2532 49),(R Z6500 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3382,(R (R Z7538 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7784,(R u1 Z41 1)⟩,⟨(R Z1198 u88 88),(R (R Z4786 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u118 Z1966 118),Z5547,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2775 118),(R Z6835 u28 28),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z292,(R (R Z4016 u8 8) u72 72),Z292,Z292⟩,⟨Z1393,(R (R Z4850 u8 8) u72 72),Z1393,Z1393⟩,⟨(R Z2211 u44 44),(R Z5736 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2973,(R Z7088 u44 44),Z2973,Z2973⟩⟩,⟨⟨Z696,Z4354,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5102,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2384 45),Z6036,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3105,(R (R Z7292 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z990 24),Z4616,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1811,Z5379,Z1811,Z1811⟩,⟨(R u49 Z2587 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R (R Z7596 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3840,(R Z7821 u44 44),Z88⟩,⟨(R u29 Z1255 29),(R (R Z4802 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,(R Z5590 u103 103),Z2003,Z2003⟩,⟨Z2801,(R Z6865 u44 44),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4036 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R (R Z4867 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2238,(R Z5792 u103 103),Z2238,Z2238⟩,⟨Z3006,(R (R Z7151 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4430,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5136,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6168 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨Z1030,(R Z4662 u106 106),Z1030,Z1030⟩,⟨Z1837,Z5414,Z1837,Z1837⟩,⟨Z2628,(R (R Z6628 u64 64) u128 128),Z2628,Z2628⟩,⟨Z3574,(R Z7695 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1336,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1336,Z1336⟩,⟨Z2067,(R Z5630 u103 103),Z2067,Z2067⟩,⟨(R Z2839 u103 103),(R (R Z6916 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z491,(R Z4159 u103 103),Z491,Z491⟩,⟨(R u29 Z1469 29),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R (R Z5822 u103 103) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,(R Z7208 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z925,Z4504,Z925,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3326,Z7497,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z1082 93),Z4710,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1861,(R Z5456 u103 103),Z1861,Z1861⟩,⟨Z2666,(R (R Z6708 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3639,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R (R Z7758 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u24 Z1158 24),(R (R Z4758 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,(R Z5524 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3996 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,(R (R Z4838 u8 8) u72 72),Z1360,Z1360⟩,⟨Z2156,Z5715,Z2156,Z2156⟩,⟨Z2942,(R (R (R Z7021 u44 44) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4300,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R (R Z4903 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z5992,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3087,(R Z7258 u44 44),Z3087,Z3087⟩⟩,⟨⟨Z970,Z4580,Z970,Z970⟩,⟨Z1761,(R Z5345 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z6528 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,(R Z7549 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R (R Z7795 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u24 Z1203 24),(R (R Z4790 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1972,Z5556,Z1972,Z1972⟩,⟨(R u118 Z2779 118),(R Z6841 u44 44),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4020 u8 8) u72 72) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1400,(R (R Z4854 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2219,Z5751,Z2219,Z2219⟩,⟨Z2985,Z7093,Z2985,Z2985⟩⟩,⟨⟨(R Z722 u77 77),Z4364,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1533 93),(R Z5107 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6064,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7318,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z4624 u103 103) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,Z5387,Z1815,Z1815⟩,⟨(R u49 Z2591 49),(R Z6576 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,Z7609,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3856,(R (R (R Z7832 u44 44) u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2033,(R Z5601 u106 106),Z2033,Z2033⟩,⟨Z2815,(R (R Z6882 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4043 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1446,(R (R Z4871 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2273,(R Z5799 u106 106),Z2273,Z2273⟩,⟨Z3019,(R (R Z7162 u64 64) u128 128),Z3019,Z3019⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4451,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5141 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),(R Z6207 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R Z3235 u64 64),(R (R Z7376 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4670 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1848,Z5429,Z1848,Z1848⟩,⟨Z2650,(R Z6648 u44 44),Z2650,Z2650⟩,⟨Z3595,(R Z7701 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z1343,(R (R Z4822 u8 8) u72 72),Z1343,Z1343⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5637 u106 106),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2850 24),Z6946,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4168,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),(R Z5836 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R Z7220 u44 44),Z3044,Z3044⟩⟩,⟨⟨Z931,Z4511,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5171 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3335,(R (R Z7515 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1096 24),Z4718,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1865,(R Z5474 u106 106),Z1865,Z1865⟩,⟨Z2670,Z6739,Z2670,Z2670⟩,⟨Z3645,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R (R Z7740 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u118 Z1128 118),Z4727,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1870,(R Z5487 u103 103),Z1870,Z1870⟩,⟨Z2675,Z6751,Z2675,Z2675⟩⟩,⟨⟨Z183,Z3884,Z183,Z183⟩,⟨Z1348,(R (R Z4827 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2083,Z5662,Z2083,Z2083⟩,⟨Z2872,(R (R Z6958 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z520 12),Z4184,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1485 93),(R (R Z4892 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z5852 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3049,(R Z7240 u28 28),Z3049,Z3049⟩⟩,⟨⟨Z941,Z4535,Z941,Z941⟩,⟨Z1729,Z5191,Z1729,Z1729⟩,⟨(R u113 Z2521 113),(R Z6424 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z7524 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7770,(R u65 Z34 65)⟩,⟨Z1190,(R (R Z4763 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u118 Z1953 118),Z5533,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2768 118),Z6812,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4005 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1384 u28 28),(R (R Z4843 u8 8) u72 72),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2162 u44 44),Z5722,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2957,Z7047,Z2957,Z2957⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4310,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),Z5084,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6004 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3098,Z7269,Z3098,Z3098⟩⟩,⟨⟨Z982,(R Z4592 u103 103),Z982,Z982⟩,⟨Z1782,Z5364,Z1782,Z1782⟩,⟨(R u113 Z2557 113),(R Z6541 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R (R Z7556 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,Z7805,(R u65 Z66 65)⟩,⟨(R u24 Z1212 24),(R (R Z4795 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1989,(R Z5565 u103 103),Z1989,Z1989⟩,⟨(R u118 Z2784 118),Z6850,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4027 u8 8) u72 72),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1406,(R (R Z4859 u8 8) u72 72),Z1406,Z1406⟩,⟨Z2225,(R Z5767 u103 103),Z2225,Z2225⟩,⟨(R Z2995 u106 106),Z7129,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4406,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1553,Z5117,Z1553,Z1553⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6088,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3158,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4643 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1822,(R Z5396 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2612 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3546,(R (R Z7622 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z4811 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2042,Z5616,Z2042,Z2042⟩,⟨Z2828,Z6904,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4132,Z459,Z459⟩,⟨Z1457,(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),Z1457,Z1457⟩,⟨(R (R Z2291 u76 76) u106 106),Z5806,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3030,Z7179,Z3030,Z3030⟩⟩,⟨⟨Z907,Z4467,Z907,Z907⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5156,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6229 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3260 u128 128),(R (R Z7396 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4686,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,Z5438,Z1853,Z1853⟩,⟨Z2659,Z6664,Z2659,Z2659⟩,⟨Z3616,(R Z7708 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7746,(R u65 Z21 65)⟩,⟨(R u118 Z1140 118),Z4732,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u45 Z1880 45),Z5512,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2679,Z6756,Z2679,Z2679⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z3979 u8 8) u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1353,(R (R (R Z4831 u8 8) u72 72) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2122 109),Z5677,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2916,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z554,Z4266,Z554,Z554⟩,⟨(R u93 Z1490 93),(R (R Z4896 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5956,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3054,(R Z7245 u28 28),Z3054,Z3054⟩⟩,⟨⟨Z958,Z4547,Z958,Z958⟩,⟨Z1736,(R Z5320 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3366,Z7533,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R Z7776 u44 44),(R u1 Z38 1)⟩,⟨(R Z1195 u88 88),(R (R Z4767 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u118 Z1960 118),Z5541,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2772 118),(R Z6831 u28 28),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z282,(R (R Z4010 u8 8) u72 72),Z282,Z282⟩,⟨Z1390,(R (R Z4847 u8 8) u72 72),Z1390,Z1390⟩,⟨Z2206,(R Z5729 u103 103),Z2206,Z2206⟩,⟨Z2965,(R Z7084 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),Z4328,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z5091,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z6024,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3102,(R (R Z7282 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z986,Z4607,Z986,Z986⟩,⟨Z1799,(R Z5375 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6560,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3806,(R (R Z7816 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z4799 u8 8) u72 72),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2000,Z5584,Z2000,Z2000⟩,⟨Z2795,Z6859,Z2795,Z2795⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4031 u8 8) u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R (R Z4864 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2235,Z5785,Z2235,Z2235⟩,⟨Z2999,Z7137,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4422,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1564 29),Z5129,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6132,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3182 u54 54) u64 64),Z7356,(R (R Z3182 u54 54) u64 64),(R (R Z3182 u54 54) u64 64)⟩⟩,⟨⟨Z1024,(R Z4652 u106 106),Z1024,Z1024⟩,⟨Z1830,(R Z5402 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6616,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3566,(R Z7689 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1330 u28 28),(R (R Z4815 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2053 u8 8),Z5622,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2836 u103 103),(R Z6910 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),Z4146,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1464 u76 76),(R (R (R Z4880 u8 8) u72 72) u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2297 45),Z5815,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3034,Z7202,Z3034,Z3034⟩⟩,⟨⟨Z922,Z4490,Z922,Z922⟩,⟨(R u80 Z1644 80),Z5161,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1070 93),Z4703,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,(R Z5446 u103 103),Z1858,Z1858⟩,⟨Z2663,Z6696,Z2663,Z2663⟩,⟨Z3632,(R (R Z7714 u28 28) u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7752 u44 44),(R u65 Z25 65)⟩,⟨(R u24 Z1153 24),(R (R Z4755 u8 8) u72 72),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1920 u103 103),Z5521,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6778 u64 64) u128 128),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3990 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,(R (R Z4835 u8 8) u72 72),Z1357,Z1357⟩,⟨Z2145,(R Z5684 u103 103),Z2145,Z2145⟩,⟨(R u113 Z2933 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4288 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5980,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3080,(R Z7250 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z967,(R Z4560 u103 103),Z967,Z967⟩,⟨Z1754,Z5331,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6508 u28 28) u44 44),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3384,(R (R Z7545 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,Z7785,(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R (R Z4787 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u118 Z1967 118),Z5550,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 Z2776 118),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z293,(R (R (R Z4017 u8 8) u72 72) u103 103),Z293,Z293⟩,⟨Z1394,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1394,Z1394⟩,⟨(R Z2212 u44 44),(R Z5737 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2976,Z7089,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z708 80),Z4358,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5103,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z6040,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7310,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z992,Z4618,Z992,Z992⟩,⟨(R Z1812 u103 103),Z5380,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z6568 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,Z7597,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R (R (R Z7822 u44 44) u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u29 Z1267 29),(R (R Z4803 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,(R Z5591 u106 106),Z2030,Z2030⟩,⟨Z2803,(R (R (R Z6868 u44 44) u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z429,(R (R Z4038 u8 8) u72 72),Z429,Z429⟩,⟨Z1441,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1441,Z1441⟩,⟨Z2239,(R Z5793 u103 103),Z2239,Z2239⟩,⟨Z3009,(R Z7152 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5137,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6184,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3232 u64 64),(R (R Z7369 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1031,(R Z4664 u106 106),Z1031,Z1031⟩,⟨Z1845,Z5419,Z1845,Z1845⟩,⟨Z2645,(R Z6632 u44 44),Z2645,Z2645⟩,⟨Z3575,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1337,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1337,Z1337⟩,⟨Z2068,(R Z5631 u103 103),Z2068,Z2068⟩,⟨Z2840,Z6918,Z2840,Z2840⟩⟩,⟨⟨Z502,(R Z4160 u103 103),Z502,Z502⟩,⟨(R u29 Z1471 29),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2306 45),(R Z5825 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3041,Z7212,Z3041,Z3041⟩⟩,⟨⟨Z926,Z4506,Z926,Z926⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5165 u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),Z4712,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1862,(R Z5457 u106 106),Z1862,Z1862⟩,⟨Z2667,(R (R Z6712 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3641,(R Z7728 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3722,(R (R Z7765 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4759 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z1945 u54 54),(R Z5525 u106 106),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2726 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3998 u8 8) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,(R (R Z4839 u8 8) u72 72),Z1380,Z1380⟩,⟨(R Z2157 u44 44),(R Z5717 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2946,(R (R Z7026 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4302,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1502 29),Z5075,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),Z5993,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3088,Z7259,Z3088,Z3088⟩⟩,⟨⟨Z971,Z4584,Z971,Z971⟩,⟨(R Z1762 u106 106),Z5350,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3433,(R Z7550 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R (R Z7796 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R u24 Z1205 24),(R (R (R Z4791 u8 8) u72 72) u103 103),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1978,Z5557,Z1978,Z1978⟩,⟨(R u118 Z2780 118),Z6842,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4022 u8 8) u72 72) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1401,(R (R Z4855 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2220,Z5752,Z2220,Z2220⟩,⟨Z2987,(R (R Z7094 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4366,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1534 93),(R Z5108 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6068,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7319 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,(R Z4628 u103 103),Z999,Z999⟩,⟨(R Z1817 u103 103),Z5388,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R (R Z7611 u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R (R Z7839 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,Z5605,Z2035,Z2035⟩,⟨Z2817,(R (R Z6883 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4044 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1448,(R (R Z4872 u8 8) u72 72),Z1448,Z1448⟩,⟨Z2274,(R Z5800 u106 106),Z2274,Z2274⟩,⟨Z3023,(R (R Z7169 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z883,Z4458,Z883,Z883⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5146,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u80 Z2476 80),(R Z6208 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3237,(R Z7377 u44 44),Z3237,Z3237⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4672 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1849,Z5430,Z1849,Z1849⟩,⟨Z2651,(R (R (R Z6649 u44 44) u64 64) u128 128),Z2651,Z2651⟩,⟨Z3596,(R Z7703 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1344,(R (R Z4823 u8 8) u72 72),Z1344,Z1344⟩,⟨(R (R Z2079 u72 72) u103 103),Z5648,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u24 Z2859 24),Z6949,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4171,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),(R Z5837 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z7224,Z3045,Z3045⟩⟩,⟨⟨Z932,(R Z4523 u103 103),Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5176 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6408 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3337,(R Z7516 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1106 24),Z4720,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1866,Z5479,Z1866,Z1866⟩,⟨Z2671,Z6740,Z2671,Z2671⟩,⟨Z3649,Z7733,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7741 u44 44),(R u1 Z18 1)⟩,⟨(R u118 Z1131 118),Z4728,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1871,(R Z5493 u106 106),Z1871,Z1871⟩,⟨Z2676,(R Z6753 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3885,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1349,(R (R Z4828 u8 8) u72 72),Z1349,Z1349⟩,⟨(R u45 Z2084 45),(R Z5672 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u118 Z2878 118),Z6962,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u12 Z522 12),Z4187,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1486 93),(R (R Z4893 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3050,(R (R Z7241 u28 28) u44 44),Z3050,Z3050⟩⟩,⟨⟨Z953,Z4538,Z953,Z953⟩,⟨Z1730,Z5192,Z1730,Z1730⟩,⟨Z2522,Z6428,Z2522,Z2522⟩,⟨Z3353,Z7525,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3738,Z7772,Z35⟩,⟨Z1192,(R (R Z4764 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1954,(R Z5534 u103 103),Z1954,Z1954⟩,⟨(R u118 Z2769 118),Z6815,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4006 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1385 u28 28),(R (R Z4844 u8 8) u72 72),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨Z2958,Z7054,Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4314,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),Z5085,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6008,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u128 128),(R (R Z7271 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z983,(R Z4594 u106 106),Z983,Z983⟩,⟨Z1788,(R Z5366 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2558 113),(R Z6544 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,(R Z7580 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,Z7806,(R u65 Z67 65)⟩,⟨(R u24 Z1214 24),(R (R Z4796 u8 8) u72 72),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1990,(R Z5569 u106 106),Z1990,Z1990⟩,⟨(R u118 Z2785 118),(R (R Z6855 u64 64) u128 128),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),(R (R Z4028 u8 8) u72 72),(R (R Z322 u8 8) u15 15),(R (R Z322 u8 8) u15 15)⟩,⟨Z1407,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨Z2230,(R Z5768 u106 106),Z2230,Z2230⟩,⟨(R Z2996 u106 106),(R Z7130 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4412,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1554 29),Z5118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6092,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨(R (R Z3179 u54 54) u64 64),Z7353,(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨Z1017,(R Z4644 u103 103),Z1017,Z1017⟩,⟨Z1824,(R Z5399 u106 106),Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3547,(R (R Z7629 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R (R Z4812 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2044,(R Z5617 u103 103),Z2044,Z2044⟩,⟨Z2831,(R Z6906 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z460 12),Z4138,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R Z1460 u76 76),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5811,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3031,Z7180,Z3031,Z3031⟩⟩,⟨⟨Z908,Z4470,Z908,Z908⟩,⟨Z1606,(R Z5157 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z6231 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3261 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u29 Z1050 29),Z4690,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1854,Z5441,Z1854,Z1854⟩,⟨Z2660,Z6668,Z2660,Z2660⟩,⟨Z3618,(R Z7710 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R (R Z7747 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),(R (R Z4752 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5514 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2680,(R Z6757 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z3980 u8 8) u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1354,(R (R Z4832 u8 8) u72 72),Z1354,Z1354⟩,⟨(R u109 Z2128 109),Z5678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4274,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1492 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z5960,Z2329,Z2329⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z7247 u28 28) u64 64) u128 128),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z959,Z4548,Z959,Z959⟩,⟨Z1737,Z5324,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3373,Z7535,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R Z7778 u44 44),(R u1 Z39 1)⟩,⟨(R Z1196 u88 88),(R (R Z4784 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u118 Z1962 118),Z5542,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2773 118),(R (R Z6832 u28 28) u44 44),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z290,(R (R Z4012 u8 8) u72 72),Z290,Z290⟩,⟨Z1391,(R (R Z4848 u8 8) u72 72),Z1391,Z1391⟩,⟨Z2209,(R Z5730 u103 103),Z2209,Z2209⟩,⟨Z2968,Z7085,Z2968,Z2968⟩⟩,⟨⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5093,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3103 u128 128),(R (R Z7289 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z988,Z4608,Z988,Z988⟩,⟨Z1800,Z5376,Z1800,Z1800⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,(R Z7590 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R (R Z7817 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z4800 u8 8) u72 72),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2001,Z5586,Z2001,Z2001⟩,⟨Z2796,(R (R Z6862 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4032 u8 8) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1411,(R (R Z4865 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2236,Z5788,Z2236,Z2236⟩,⟨Z3003,(R Z7138 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4426,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1566 29),(R Z5130 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6136,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u118 Z3202 118),(R (R Z7361 u64 64) u128 128),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z1025,(R Z4656 u106 106),Z1025,Z1025⟩,⟨Z1831,Z5404,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3570,(R (R Z7690 u28 28) u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1333 u28 28),(R (R Z4816 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2055 u8 8),Z5623,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2837 u103 103),Z6911,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z4152,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1465 u76 76),(R (R (R Z4881 u8 8) u72 72) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2298 45),Z5816,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3035,Z7205,Z3035,Z3035⟩⟩,⟨⟨Z923,Z4498,Z923,Z923⟩,⟨(R (R Z1654 u88 88) u128 128),Z5162,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z7494 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z5448,Z1859,Z1859⟩,⟨Z2664,(R (R Z6700 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3633,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u24 Z1154 24),(R (R Z4756 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6795 u28 28),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3992 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1358,(R (R Z4836 u8 8) u72 72),Z1358,Z1358⟩,⟨Z2146,Z5705,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4294,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4901 u8 8) u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2333 45),(R Z5988 u28 28),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3082,Z7251,Z3082,Z3082⟩⟩,⟨⟨Z968,Z4576,Z968,Z968⟩,⟨(R Z1759 u106 106),(R Z5333 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),(R Z6512 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3385,(R Z7546 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R (R Z7786 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1200,(R (R Z4788 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1968,(R Z5551 u103 103),Z1968,Z1968⟩,⟨(R u118 Z2777 118),Z6839,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4018 u8 8) u72 72) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1395,Z1395⟩,⟨Z2217,Z5740,Z2217,Z2217⟩,⟨Z2979,Z7091,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z710 80),Z4360,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1531 93),Z5104,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6052,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7311,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z993,(R (R Z4622 u103 103) u106 106),Z993,Z993⟩,⟨(R Z1813 u103 103),Z5381,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6572,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R (R Z7604 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R (R (R Z7829 u44 44) u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),(R (R Z4804 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2031,Z5599,Z2031,Z2031⟩,⟨Z2804,(R (R Z6873 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1443,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1443,Z1443⟩,⟨Z2240,(R Z5796 u106 106),Z2240,Z2240⟩,⟨Z3011,(R Z7154 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5138,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u80 Z2468 80),Z6200,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3233 u64 64),(R Z7370 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1035,(R Z4666 u106 106),Z1035,Z1035⟩,⟨Z1846,Z5420,Z1846,Z1846⟩,⟨Z2646,(R Z6640 u44 44),Z2646,Z2646⟩,⟨Z3579,(R Z7697 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1341,(R (R Z4820 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2070,(R Z5635 u106 106),Z2070,Z2070⟩,⟨Z2846,(R Z6925 u44 44),Z2846,Z2846⟩⟩,⟨⟨(R Z506 u76 76),(R Z4162 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z5826 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,(R (R Z7214 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z927,Z4508,Z927,Z927⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5169 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3331,(R (R Z7500 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z1091,Z4714,Z1091,Z1091⟩,⟨Z1863,Z5461,Z1863,Z1863⟩,⟨Z2668,Z6714,Z2668,Z2668⟩,⟨Z3642,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3724,(R (R Z7767 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1174,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1174,Z1174⟩,⟨(R Z1948 u54 54),Z5526,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2762 118),(R Z6807 u28 28),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4000 u8 8) u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1381 u28 28),(R (R Z4840 u8 8) u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R Z2158 u44 44),(R Z5718 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2947,(R (R Z7035 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4304,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1503 29),Z5076,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z5996,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3092,(R (R Z7264 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z979,Z4586,Z979,Z979⟩,⟨(R Z1763 u106 106),Z5354,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6533,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3434,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R Z7797 u44 44),(R u65 Z63 65)⟩,⟨(R u24 Z1206 24),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1983,(R Z5562 u103 103),Z1983,Z1983⟩,⟨(R u118 Z2781 118),(R (R Z6847 u64 64) u128 128),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z298,(R (R (R Z4023 u8 8) u72 72) u106 106),Z298,Z298⟩,⟨Z1402,(R (R Z4856 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2222,(R Z5753 u103 103),Z2222,Z2222⟩,⟨Z2990,(R Z7100 u44 44),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4370,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1535 93),Z5111,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),Z6072,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7330,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4636 u103 103),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,Z5389,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R Z7612 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3858,(R (R Z7841 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,Z5606,Z2036,Z2036⟩,⟨Z2818,Z6887,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4046 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1450,(R (R Z4873 u8 8) u72 72),Z1450,Z1450⟩,⟨Z2276,(R Z5801 u106 106),Z2276,Z2276⟩,⟨Z3026,(R (R Z7172 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z894,Z4460,Z894,Z894⟩,⟨(R u93 Z1592 93),Z5147,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),Z6212,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3254,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3254,Z3254⟩⟩,⟨⟨Z1039,Z4676,Z1039,Z1039⟩,⟨Z1850,Z5432,Z1850,Z1850⟩,⟨Z2652,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2652,Z2652⟩,⟨Z3613,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,(R (R Z4824 u8 8) u72 72),Z1345,Z1345⟩,⟨(R (R Z2080 u72 72) u103 103),Z5652,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R Z2861 u54 54) u64 64),Z6950,(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4176,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1477 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R Z5847 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R (R Z7226 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z933,(R Z4526 u106 106),Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3339,(R Z7520 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1107 24),Z4722,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1867,(R Z5482 u103 103),Z1867,Z1867⟩,⟨Z2672,(R Z6741 u44 44),Z2672,Z2672⟩,⟨Z3651,(R Z7734 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3689,Z7742,(R u65 Z19 65)⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z5497,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2677,Z6754,Z2677,Z2677⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3886,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1350,(R (R Z4829 u8 8) u72 72),Z1350,Z1350⟩,⟨(R u45 Z2089 45),Z5674,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6965,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z4254,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1488 93),(R (R Z4894 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z5874,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z7242 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z954,Z4543,Z954,Z954⟩,⟨Z1734,Z5315,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R (R Z7530 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7774,(R u1 Z36 1)⟩,⟨Z1193,(R (R Z4765 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u118 Z1956 118),(R Z5535 u106 106),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2770 118),(R (R Z6817 u64 64) u128 128),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4007 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1388,(R (R Z4845 u8 8) u72 72),Z1388,Z1388⟩,⟨Z2203,Z5724,Z2203,Z2203⟩,⟨Z2959,(R (R Z7067 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5087,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6016,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3100 u128 128),(R Z7272 u44 44),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z984,(R Z4595 u106 106),Z984,Z984⟩,⟨Z1789,Z5370,Z1789,Z1789⟩,⟨Z2575,Z6548,Z2575,Z2575⟩,⟨Z3456,(R Z7582 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R (R Z7807 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u24 Z1216 24),(R (R Z4797 u8 8) u72 72),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1996,(R Z5570 u106 106),Z1996,Z1996⟩,⟨(R u118 Z2786 118),(R Z6856 u44 44),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4029 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1408,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1408,Z1408⟩,⟨Z2231,(R Z5770 u106 106),Z2231,Z2231⟩,⟨(R Z2997 u106 106),Z7133,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4414,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u29 Z1555 29),Z5125,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6096,Z2435,Z2435⟩,⟨(R (R Z3180 u54 54) u64 64),Z7354,(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨Z1019,(R Z4647 u103 103),Z1019,Z1019⟩,⟨Z1825,(R Z5400 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6604 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3550,(R (R Z7631 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R (R Z4813 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2047,(R Z5618 u106 106),Z2047,Z2047⟩,⟨(R Z2834 u103 103),Z6907,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z470 12),Z4142,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R Z1462 u76 76),(R (R (R Z4878 u8 8) u72 72) u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2293 u76 76),Z5812,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3032,Z7182,Z3032,Z3032⟩⟩,⟨⟨Z920,Z4471,Z920,Z920⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5158 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3263,(R Z7490 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1056 29),Z4699,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1855,Z5442,Z1855,Z1855⟩,⟨Z2661,(R (R Z6672 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3619,(R (R (R Z7711 u28 28) u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7748 u44 44),(R u65 Z23 65)⟩,⟨Z1148,(R (R Z4753 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z5519,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2705 u54 54),Z6762,(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3986 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1355,(R (R Z4833 u8 8) u72 72),Z1355,Z1355⟩,⟨(R Z2133 u106 106),Z5679,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2927 113),(R Z7002 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4276,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1493 93),(R (R Z4898 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z5964,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7248,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z960,Z4551,Z960,Z960⟩,⟨Z1750,Z5326,Z1750,Z1750⟩,⟨(R u49 Z2531 49),(R Z6496 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1197 u88 88),(R (R Z4785 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1963,(R Z5543 u103 103),Z1963,Z1963⟩,⟨(R u118 Z2774 118),(R Z6833 u28 28),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z291,(R (R Z4014 u8 8) u72 72),Z291,Z291⟩,⟨Z1392,(R (R Z4849 u8 8) u72 72),Z1392,Z1392⟩,⟨(R Z2210 u44 44),(R Z5731 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2970,Z7086,Z2970,Z2970⟩⟩,⟨⟨(R Z695 u16 16),(R Z4342 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5101,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z6032,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3104 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z989,Z4612,Z989,Z989⟩,⟨Z1801,Z5378,Z1801,Z1801⟩,⟨(R u49 Z2579 49),(R (R Z6565 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,Z7591,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R Z7819 u44 44),Z87⟩,⟨Z1254,(R (R Z4801 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2002,Z5589,Z2002,Z2002⟩,⟨Z2797,(R Z6863 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4034 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,(R (R Z4866 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2237,(R Z5790 u103 103),Z2237,Z2237⟩,⟨Z3005,(R (R Z7144 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4427,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5135,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6140,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),Z7362,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1029,(R Z4658 u106 106),Z1029,Z1029⟩,⟨Z1834,Z5412,Z1834,Z1834⟩,⟨Z2626,Z6624,Z2626,Z2626⟩,⟨Z3572,(R Z7691 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1335,(R (R Z4817 u8 8) u72 72),Z1335,Z1335⟩,⟨(R Z2056 u8 8),(R Z5629 u103 103),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),Z6913,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,⟨(R u29 Z1468 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),(R (R Z5820 u103 103) u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,Z7206,Z3037,Z3037⟩⟩,⟨⟨Z924,Z4502,Z924,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6268 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1077 93),Z4707,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z5455,Z1860,Z1860⟩,⟨Z2665,Z6704,Z2665,Z2665⟩,⟨Z3635,(R Z7719 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7757,(R u65 Z27 65)⟩,⟨(R u24 Z1155 24),(R (R Z4757 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1931,Z5523,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6800,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3994 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1359,(R (R Z4837 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2153,Z5707,Z2153,Z2153⟩,⟨(R u113 Z2939 113),(R Z7020 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4296,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1500,(R (R Z4902 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z5989,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3086,Z7257,Z3086,Z3086⟩⟩,⟨⟨Z969,Z4578,Z969,Z969⟩,⟨(R Z1760 u106 106),Z5336,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2551 113),(R Z6520 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3410,(R Z7548 u44 44),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z7793 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u24 Z1202 24),(R (R Z4789 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u118 Z1969 118),(R Z5552 u106 106),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 Z2778 118),Z6840,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4019 u8 8) u72 72) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1396,(R (R Z4853 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2218,Z5742,Z2218,Z2218⟩,⟨Z2983,Z7092,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z712 80),Z4362,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z5106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z6060 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7314,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4623 u103 103) u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1814 u103 103),(R Z5383 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6573 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3501,Z7606,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R (R (R Z7831 u44 44) u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,(R Z5600 u103 103),Z2032,Z2032⟩,⟨Z2807,(R (R Z6880 u64 64) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4042 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1444,(R (R Z4870 u8 8) u72 72),Z1444,Z1444⟩,⟨Z2241,(R Z5798 u106 106),Z2241,Z2241⟩,⟨Z3018,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5139,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2470 80),(R Z6205 u44 44),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3234 u64 64),Z7371,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4668 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1847,(R Z5423 u103 103),Z1847,Z1847⟩,⟨Z2649,(R Z6644 u44 44),Z2649,Z2649⟩,⟨Z3589,(R (R Z7698 u28 28) u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1342,(R (R Z4821 u8 8) u72 72),Z1342,Z1342⟩,⟨Z2073,(R Z5636 u106 106),Z2073,Z2073⟩,⟨(R u24 Z2847 24),(R (R Z6931 u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4164 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1473 29),(R (R (R Z4886 u8 8) u72 72) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R Z5835 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,Z7219,Z3043,Z3043⟩⟩,⟨⟨Z930,Z4510,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5170 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3333,(R Z7513 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z1864,Z5462,Z1864,Z1864⟩,⟨Z2669,Z6738,Z2669,Z2669⟩,⟨Z3644,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z7768 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1186,(R (R (R Z4761 u8 8) u72 72) u106 106),Z1186,Z1186⟩,⟨(R Z1949 u54 54),Z5530,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u118 Z2763 118),Z6810,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z247,(R (R Z4002 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1382 u28 28),(R (R (R Z4841 u8 8) u72 72) u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2159 u44 44),Z5719,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2949,Z7037,Z2949,Z2949⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4306,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1504 29),Z5079,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),Z6000,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3093,(R Z7265 u44 44),Z3093,Z3093⟩⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨Z1765,(R Z5356 u106 106),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6536,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3451,Z7554,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R Z7801 u44 44),(R u65 Z64 65)⟩,⟨(R u24 Z1208 24),(R (R Z4793 u8 8) u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1984,(R Z5563 u103 103),Z1984,Z1984⟩,⟨(R u118 Z2782 118),Z6848,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4024 u8 8) u72 72) u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1403,(R (R Z4857 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2223,(R (R Z5761 u103 103) u106 106),Z2223,Z2223⟩,⟨(R Z2993 u106 106),(R (R Z7106 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4378,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 Z1536 93),Z5112,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6076 u44 44),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7331 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4639 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1819,(R (R Z5390 u103 103) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R Z7614 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,(R (R Z7842 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2038,(R Z5610 u106 106),Z2038,Z2038⟩,⟨Z2820,Z6901,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4047 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R (R Z4874 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2285,Z5803,Z2285,Z2285⟩,⟨Z3028,Z7175,Z3028,Z3028⟩⟩,⟨⟨Z904,Z4462,Z904,Z904⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5150 u106 106),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R Z2482 u128 128),Z6220,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3258 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z1040 u88 88),Z4680,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1851,Z5434,Z1851,Z1851⟩,⟨Z2653,(R (R (R Z6652 u44 44) u64 64) u128 128),Z2653,Z2653⟩,⟨Z3614,(R (R Z7705 u28 28) u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1346,(R (R Z4825 u8 8) u72 72),Z1346,Z1346⟩,⟨(R (R Z2081 u72 72) u103 103),Z5654,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u118 Z2867 118),(R Z6952 u44 44),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z512,Z4180,Z512,Z512⟩,⟨(R u29 Z1483 29),(R (R Z4890 u8 8) u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),(R Z5849 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3047,(R Z7238 u28 28),Z3047,Z3047⟩⟩,⟨⟨Z934,(R Z4527 u106 106),Z934,Z934⟩,⟨Z1712,Z5187,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3341,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z1120 u54 54),Z4724,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1868,(R Z5485 u103 103),Z1868,Z1868⟩,⟨Z2673,(R (R Z6747 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3672,Z7735,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36055 ok36055)
