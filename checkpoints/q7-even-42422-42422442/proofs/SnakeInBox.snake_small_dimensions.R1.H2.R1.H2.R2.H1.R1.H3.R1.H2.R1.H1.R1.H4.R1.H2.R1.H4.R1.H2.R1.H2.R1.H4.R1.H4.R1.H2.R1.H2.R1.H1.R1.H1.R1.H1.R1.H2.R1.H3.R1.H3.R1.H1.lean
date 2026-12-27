import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s34479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 1153040262869221412) (lf 57349)) (node (lf 253979) (lf 7822239228152575868956) (lf 253979) (lf 253979)) (node (lf 864792845361676440) (lf 85221546786828) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1728715) (lf 108860778528776) (lf 1728715) (lf 1728715))) (node (node (lf 40134926082057) (lf 3260777) (lf 8560262135479863541828) (lf 40134926082057)) (node (lf 1035923583082487942) (lf 6641611585233067819048) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1441187619047702584) (lf 1130538756333289492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387275) (lf 6715371526736136437776) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062944631225090188) (lf 9298113870836938735660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668906121) (lf 1130534359360454692) (lf 128107668906121) (lf 128107668906121)) (node (lf 909415) (lf 7969732111551181389844) (lf 909415) (lf 909415))) (node (node (lf 1237015) (lf 92369177608216) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7896161336625625464904) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 140750642962500) (lf 65426780905495) (lf 65426780905495)) (node (lf 25636552766) (lf 2097200) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 1153049059096592422) (lf 1409392645)) (node (lf 1302559) (lf 6420223629252828135454) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 1130537656284774412) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 9002749773083725561864) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370117) (lf 3277175) (lf 1153056757825585222) (lf 110511187370117)) (node (lf 57727649128485) (lf 100066832859176) (lf 57727649128485) (lf 57727649128485)) (node (lf 11953940565910847266820) (lf 1130531059885998102) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986798663) (lf 81373390077966) (lf 7986798663) (lf 7986798663))) (node (node (lf 26939175837705) (lf 94567664025616) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 9298023799943902789678) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906611397) (lf 1098969578946330662) (lf 15906611397) (lf 15906611397)) (node (lf 16309182643) (lf 8707908119275567382548) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1071975468972752984) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293443) (lf 118760544075846) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 140750642249776) (lf 7231862348606289805445)) (node (lf 10773348923201055662084) (lf 9297933719155262193694) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8389107741) (lf 891797947900542990) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 140746615554056) (lf 15101321433) (lf 15101321433))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 128104447385737) (lf 117659019165736) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575462789254) (lf 16845930564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621353597059760200) (lf 738668407435853838) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 100065222246416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055115281) (lf 109963242962996) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309215443) (lf 138004547862576) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 8707908120375079010326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026205551422750854) (lf 7084261378811794538524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 1130537662861443182) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 135255500439656) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 140753461166128) (lf 10134610055)) (node (lf 30239724216359) (lf 116558836432926) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8707836055084459556872) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743109) (lf 6420169578360718196752) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 2097403) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 138548129792016) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638579221) (lf 9298122883533751631926) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 1130537659237564472) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 118758396592166) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462613) (lf 6420241642551826022428) (lf 101715094462613) (lf 101715094462613)) (node (lf 11511025036863824265240) (lf 1130534357481406472) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627905638552) (lf 8559928836122088685576) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522845) (lf 828752495148138532) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 882796790993518630) (lf 1106053)) (node (lf 1269899) (lf 7822284264148849655836) (lf 1269899) (lf 1269899)) (node (lf 516123) (lf 1130511268005314572) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 130851011411976) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869319544422404) (lf 3244397) (lf 9076870048736472842308) (lf 79791760605869319544422404)) (node (lf 26940786663461) (lf 7822203205952626606120) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 747682760361295894) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 135249326424076) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 7895963147455695224848) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026184060971) (lf 1409068) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925323) (lf 1130504672680280102) (lf 1925323) (lf 1925323)) (node (lf 131407344877742) (lf 828743699055116308) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47830836387863) (lf 7084324427007554584600) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 1044943975603830854) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249042656) (lf 127555697705016) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 891813885987192880) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 7822176178857304195102) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 698140415144149006) (lf 2056347) (lf 2056347)) (node (lf 2072797) (lf 7969741112153366380552) (lf 2072797) (lf 2072797))) (node (node (lf 110512261243017) (lf 3219847) (lf 9003074076237361938520) (lf 110512261243017)) (node (lf 31339370061833) (lf 8265006128515753967656) (lf 31339370061833) (lf 31339370061833)) (node (lf 15369674949) (lf 1098963531296833558) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 9529851918) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 7379481334988652527632) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 116559910174766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449698319) (lf 140748629696550) (lf 7449698319) (lf 7449698319)) (node (lf 68727329415221) (lf 108861718052886) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 100615985488019) (lf 105563317338136) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 698134917183275016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 140751985139800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 134153707094086) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 1071965570347876400) (lf 2617319431)) (node (lf 95119098552453) (lf 95668115193886) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 1044920335231418382) (lf 16980123837) (lf 16980123837)) (node (lf 17248821469) (lf 1153022668803866632) (lf 17248821469) (lf 17248821469))) (node (node (lf 1155085) (lf 6346364587667236257808) (lf 1155085) (lf 1155085)) (node (lf 1044928033423917192) (lf 138549740404776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 16846094424) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621353597059530792) (lf 1153012773601722382) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 29139004497941) (lf 105562780467216) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681343016) (lf 123157382692916) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327403610181) (lf 135250333057072) (lf 64327403610181) (lf 64327403610181)) (node (lf 1103514964915290292) (lf 107763145932836) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48929945346069) (lf 9297870667660967264284) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 828747552714588168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691760790363645214744) (lf 1130538762775740532) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522833) (lf 17181802604) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 8560172056890246201400) (lf 13355901063)) (node (lf 10847144912192706764806) (lf 1294366) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 516143) (lf 1130504671472320532) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1153049057083326472) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 85771570872336) (lf 95118293049477) (lf 95118293049477)) (node (lf 33538393350181) (lf 9297978762848117375020) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906183) (lf 137999715532836) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 82473304375316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 7084252369413516525592) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987297813) (lf 7896107289032050409536) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1130512371275055172) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007063) (lf 94568469331996) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288719529) (lf 1130538755527983112) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 6051198663690790535176) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 140748494602276) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 140748628820006) (lf 1204359)) (node (lf 10478164998020038606860) (lf 109961632350236) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548459) (lf 1130522263121756172) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 6125057697579801018376) (lf 8389402717) (lf 8389402717))) (node (node (lf 92918464454791) (lf 3178869) (lf 8560262136579375169606) (lf 92918464454791)) (node (lf 31339370061863) (lf 7822230227550390878248) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231151800) (lf 1130504671606538262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 747674507178983436) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 9297915697060171284496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663117) (lf 1130512369261789222) (lf 1663117) (lf 1663117)) (node (lf 1990771) (lf 1098959680723877908) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 9297933715856727310360) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 1130534361642156102) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248813248) (lf 108864805060676) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 140749836845104) (lf 11074084997)) (node (lf 999886538786652302) (lf 6420241643651337650206) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 738675560569667598) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1153012773199069192) (lf 15101321375) (lf 15101321375))) (node (node (lf 7379454317793297612932) (lf 3441021) (lf 1153056760107286632) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 7896107275837910876200) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 16845668388) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 118756785979406) (lf 16040911047) (lf 16040911047))) (node (node (lf 79724123619464) (lf 95667175669776) (lf 79724123619464) (lf 79724123619464)) (node (lf 8781505959233624260750) (lf 123156980039726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 107762541953072) (lf 1646737) (lf 1646737)) (node (lf 13724904574675183108148) (lf 17181098006) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532423) (lf 7896161310237346398232) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015777091751) (lf 698139315229851656) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 1130534363923857512) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 129756868477016) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 1071975465952673840) (lf 4764852231)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 1130534357884059662) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181))) (node (node (lf 9887652990688889487364) (lf 7084234350616960499728) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 7822203208151649861676) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 15973179502) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 1044913185855242254) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801187861) (lf 109960827043856) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1130511270958104632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896983) (lf 129753378816036) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759285257) (lf 6715371533333206204444) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 891797947497889800) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441764505) (lf 76974940848136) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162391) (lf 17181868148) (lf 3162391) (lf 3162391)))) (node (node (node (lf 22541129293831) (lf 3514795) (lf 1153030368606601272) (lf 22541129293831)) (node (lf 127005338443943) (lf 6641602578033813061672) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575583) (lf 1130512368053829652) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 9076870015751124008968) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 6346391609265000529936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 105564659515436) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 891802896575283236) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 107762072190996) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136348821) (lf 9297861658262689251352) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740181) (lf 116561118134336) (lf 101716973740181) (lf 101716973740181)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585126035516) (lf 13153894448) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 119309428007049) (lf 7084333436405832597532) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288703129) (lf 698139315498287116) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 8781316786604770230280) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 1153029267752779812) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 872488965) (lf 3178809) (lf 8707836071577133973542) (lf 872488965)) (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 1130533258238197772) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 7969732104954111623176) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261111943) (lf 3342709) (lf 1153049061244076102) (lf 110512261111943)) (node (lf 57728185999399) (lf 7379517376979811090472) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 8707754992490189996044) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 7379472327789397770256) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1613965) (lf 1130531060959739942) (lf 1613965) (lf 1613965)) (node (lf 16443662547) (lf 7969822183543728963604) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 7084360455804573614104) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772796951) (lf 138552693194836) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 140754334302278) (lf 135804116164807) (lf 135804116164807)) (node (lf 3195139) (lf 130855037943876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1062957271447273520) (lf 13221601413)) (node (lf 1351717) (lf 7379472335485979164702) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 137998239137806) (lf 4094074909) (lf 4094074909)) (node (lf 193520556802136) (lf 1044909887320358920) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 9298059825442386935848) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023044231) (lf 2056240) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 134149948997646) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 8264952072126085890064) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 7896026217641687826484) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 118757658394672) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 1062931982679670806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7895918115861830975622) (lf 123155503644696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669463) (lf 10402988040) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 140753058881640) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 17181638744) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 1062977062656868400) (lf 9597689991)) (node (lf 1026915284316102788) (lf 105563719991326) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4362592311) (lf 1130485979774369812) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 8707754990291166740488) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049483) (lf 83572547584016) (lf 95118293049483) (lf 95118293049483)) (node (lf 11745452171) (lf 7084360466799689891884) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 16509747227) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108541313192) (lf 8781532962685419290638) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108257235091) (lf 117657408552976) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 1130531062167699512) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805189939383) (lf 11140464678) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028832560988180) (lf 7895963154052764991516) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953542185) (lf 1044920334828765192) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622493337) (lf 78074452492296) (lf 123709622493337) (lf 123709622493337)) (node (lf 3375389) (lf 7969741127546529169444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40133852209157) (lf 3342691) (lf 1153055657374416952) (lf 40133852209157)) (node (lf 127005875364007) (lf 8264916056523206393896) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 1130533258775068692) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 81373255860236) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154255887) (lf 86871082516496) (lf 3154255887) (lf 3154255887)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 1044925283906158628) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484269) (lf 134150351650836) (lf 16980484269) (lf 16980484269))) (node (node (lf 7822230220957885309074) (lf 7379454317788934766616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 123158187999296) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254343) (lf 1098986071620747332) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445872513900345000124) (lf 15838576688) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7969822186296669536392) (lf 95667980976156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 864792845495992488) (lf 10403020812) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 91268592222216) (lf 1827027) (lf 1827027)) (node (lf 3326245) (lf 9002902910864219226148) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 8707908128071660404772) (lf 155653)) (node (lf 1286299) (lf 7896026204447548293148) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 828747552983023628) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 118756383326216) (lf 2056403) (lf 2056403))) (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 8707836088069808390212) (lf 79790579942186610048679940)) (node (lf 1035927981128999046) (lf 6715398561528040243240) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1441187619047702576) (lf 140754333892628) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241445) (lf 118756651761676) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365063) (lf 7084306408210998558736) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262138234951729288) (lf 91269867372582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909359) (lf 8560027921910960783380) (lf 909359) (lf 909359))) (node (node (lf 17044108140563) (lf 92369177608216) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 116561655005256) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 140754334285892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 25636487230) (lf 107764488110136) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 9003083055948826001446) (lf 2483134469)) (node (lf 1288046537603203086) (lf 6715371534432717832222) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 2056371) (lf 1107970729880502284) (lf 2056371) (lf 2056371)) (node (lf 1810645) (lf 1153011673687425032) (lf 1810645) (lf 1810645))) (node (node (lf 110512261111941) (lf 3342711) (lf 8707908156658962727000) (lf 110512261111941)) (node (lf 31338833158153) (lf 100066832859176) (lf 31338833158153) (lf 31338833158153)) (node (lf 1459221260487139332) (lf 1130533258909286422) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7986798631) (lf 8781325797102559870990) (lf 7986798631) (lf 7986798631))) (node (node (lf 1224988445433233416) (lf 9297933711458680799248) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384938639) (lf 109962840309806) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906414733) (lf 1130537658029604902) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 9297978751853001097240) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633258007) (lf 1835104) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 1130534362850115672) (lf 135804116066455) (lf 135804116066455)) (node (lf 3318163) (lf 127556637229126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3342661) (lf 972886377069330480) (lf 1105927)) (node (lf 10773348927599102173188) (lf 6715398556030482104350) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559221) (lf 1130512367651176462) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490649) (lf 7231952413996934955016) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160329) (lf 117659019165736) (lf 128105521160329) (lf 128105521160329)) (node (lf 126458200121478) (lf 13288824902) (lf 126458200121478) (lf 126458200121478)) (node (lf 1621353597059760168) (lf 8781388847497343172622) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1220629) (lf 100065222246416) (lf 1220629) (lf 1220629)) (node (lf 35737416605713) (lf 109963242962996) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 130852286480432) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 91270471270436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1253401) (lf 7822131141761518780444) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1130494775062216712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 1108016360619688046) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211535) (lf 17181769832) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 140753863868464) (lf 11208351879)) (node (lf 10846928735012546469894) (lf 9298113863140357341214) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4228309023) (lf 1130494775867523092) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 8781623031379431981064) (lf 1990891) (lf 1990891))) (node (node (lf 9731940485) (lf 6641530507245635469328) (lf 9731940485) (lf 9731940485)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 747687708499165220) (lf 14564270279) (lf 14564270279)) (node (lf 15906726091) (lf 9003083042754686468110) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 6198808653873847435288) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339638464533) (lf 123157516910646) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 1130538758749208632) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805122822326) (lf 127554489745446) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119307280507029) (lf 6641602571436743295004) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288719541) (lf 1098963530357309448) (lf 106115288719541) (lf 106115288719541)) (node (lf 977398781112287384) (lf 8707502788712033533960) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3359007) (lf 891802890870849572) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 972868784883105830) (lf 1138821)) (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 11584834534455200006170) (lf 891797947766325260) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 134149546344456) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 79791760605869320014209030) (lf 3309933) (lf 1153052359644790852) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 95668786282536) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728441) (lf 1130494776001740822) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547845) (lf 17181016076) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 8264898028930557345808) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189316623) (lf 138550008840236) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 882796796832153638) (lf 1663115) (lf 1663115)) (node (lf 16040935598) (lf 882786895388868628) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447000599) (lf 7822194189957278826520) (lf 47832447000599) (lf 47832447000599)) (node (lf 6936804533563976614036) (lf 1638472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1130531063107223622) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249042624) (lf 134152767569976) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 972878680487821360) (lf 4630814725)) (node (lf 105014031999119) (lf 8264898036627138740254) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227824150015983770) (lf 1130485979371716622) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810589) (lf 8560036922513145774088) (lf 1810589) (lf 1810589))) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 9076870059731589120088) (lf 6198790635083801870468)) (node (lf 57728186064937) (lf 105564391079976) (lf 57728186064937) (lf 57728186064937)) (node (lf 14295801989) (lf 1130537656955863062) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 101164599672846) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956877) (lf 7822203192758487072784) (lf 9731956877) (lf 9731956877)) (node (lf 1071952929991475342) (lf 116559910174766) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7449665551) (lf 140754334040102) (lf 7449665551) (lf 7449665551)) (node (lf 64329148440629) (lf 118757322850326) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118208171532435) (lf 9298023787849274884120) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104703966975552176150) (lf 1130480481410842632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 140754334449752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 1098987168514752560) (lf 4764803079)) (node (lf 125905692598437) (lf 98966650126366) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 1130531059349127182) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 7305793433487435923464) (lf 17248821465) (lf 17248821465))) (node (node (lf 24740957921293) (lf 6420151563962208682000) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 40136939708425) (lf 15570526312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353596925313064) (lf 882783596853985294) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46731190542357) (lf 105562780467216) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215841098488869093392) (lf 1474612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 138005219033136) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298262528114529304756) (lf 108862657576996) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31337759301641) (lf 6346436651858344083484) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 1130504670667014152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 140754334679156) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 135255903092846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1153029269094957112) (lf 13356032135)) (node (lf 10847144912193109417990) (lf 138549069316126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 516127) (lf 882790749048438804) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 8781713103371979554824) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246853) (lf 85771570872336) (lf 10537246853) (lf 10537246853)) (node (lf 26941055082509) (lf 7379562415175108132908) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 828752501791981604) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 8707538824106122330132) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 7822122132363240767512) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 109964048269376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056427) (lf 135251071254566) (lf 2056427) (lf 2056427))) (node (node (lf 101715094446217) (lf 94568469331996) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 140747891343368) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 6124985639985762959368) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 8560118002699601379364) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 8560118003799113007142) (lf 1204363)) (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 1044920335097200652) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 738665108900970504) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499207) (lf 3195253) (lf 8781623065464292442182) (lf 110510650499207)) (node (lf 26940786663433) (lf 7896017203845363302440) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922748) (lf 882790749182656534) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 882782497342357516) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206245908618) (lf 6420241635954756255760) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 91277957943850287122169894) (lf 7379517380278345973806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906463941) (lf 972868789379727398) (lf 15906463941) (lf 15906463941)) (node (lf 7986913395) (lf 140747420860436) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 6641611576436974796824) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 9298122900026426048596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 1130537660177088582) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304157438144) (lf 118760409858116) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 891820483057057840) (lf 13221568645)) (node (lf 999903581552459926) (lf 6641602572536254922782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 747682759824424974) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 882780298319101960) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454317793767399558) (lf 3506557) (lf 1153056760509939822) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 8265042157312772997160) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858438) (lf 11141341222) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 6715425569931664982032) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 123156980039726) (lf 26941189365801) (lf 26941189365801)) (node (lf 1843345) (lf 138001863180336) (lf 1843345) (lf 1843345)) (node (lf 13724936101521842143284) (lf 828744798566744086) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118209782210711) (lf 116558433779736) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505339063) (lf 1130484879457419272) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 1130537662458789992) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 130856380121176) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 1098997064119550000) (lf 2617434119)) (node (lf 125906229502117) (lf 7379562407478526738462) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 1107970730014720014) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 1153029265873731592) (lf 876647) (lf 876647))) (node (node (lf 86321394720907) (lf 7379382255796850196496) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745468587) (lf 95669054717996) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745221) (lf 16846274670) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108541542568) (lf 1062927584633159694) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840614172431630340) (lf 116557896908816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282405043) (lf 9298023804341949300790) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 891813891691561016) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 134151425392676) (lf 7986667575) (lf 7986667575))) (node (node (lf 48929945329673) (lf 7084306414808068325404) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 1130512367248523272) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 630578717843881992) (lf 123709622509721) (lf 123709622509721)) (node (lf 3277079) (lf 17181884534) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133315338247) (lf 3539297) (lf 8560262128882793775160) (lf 40133315338247)) (node (lf 127005875314855) (lf 7084324435803647606824) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292335) (lf 1130522263658627092) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 1153052355618258952) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 6420178585559972954128) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 1130512369127571492) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 108861583835156) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 86871619387416) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025331) (lf 9298113881832055013440) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 1130533261996294212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 13288128560) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828746454143238280) (lf 7822203199355556839452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 1130484879725854732) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810635) (lf 675614714117668872) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 7969885242734605287460) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1409359877) (lf 3211577) (lf 8781623047872106397734) (lf 1409359877)) (node (lf 990895282651873428) (lf 1277980) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564827) (lf 1071941932861472780) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 8560027915313891016712) (lf 15101305045) (lf 15101305045))) (node (node (lf 84122371432581) (lf 3162487) (lf 9076870049835984470086) (lf 84122371432581)) (node (lf 57727112241161) (lf 7822239234749645635624) (lf 57727112241161) (lf 57727112241161)) (node (lf 1459221260487163973) (lf 972862741730230294) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7986864231) (lf 8707836057283482812428) (lf 7986864231) (lf 7986864231))) (node (node (lf 9346855575561) (lf 7822194185559232315408) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 7822284274044454305838) (lf 131403384971431) (lf 131403384971431)) (node (lf 1941725) (lf 1130533259983028262) (lf 1941725) (lf 1941725)) (node (lf 16443662515) (lf 8560117993903508357140) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 98966247473176) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 1044953871208480856) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 134153572876356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 1071964470836232240) (lf 11074183301)) (node (lf 29140078370853) (lf 7895981169550786134046) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 828747553117241358) (lf 8389107765) (lf 8389107765)) (node (lf 193520556802136) (lf 1062924286098276360) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 80396297311661228071944203) (lf 3408255) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (node (lf 126458200129735) (lf 12349300792) (lf 126458200129735) (lf 126458200129735)) (node (lf 9076870068535266164902) (lf 135249460641806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 26941189333009) (lf 100067638165556) (lf 26941189333009) (lf 26941189333009)) (node (lf 14430150867) (lf 138003205521456) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 1153030366324899862) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7896026205551489900690) (lf 1245208) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 135801968418983) (lf 16845438984) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106505241) (lf 140754334580840) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 129757942218856) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 1071984262045827120) (lf 10134560903)) (node (lf 1026919682362613892) (lf 109961766567966) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362592303) (lf 10403086356) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9002902895471056437256) (lf 1925349) (lf 1925349))) (node (node (lf 10537246859) (lf 9297843639466133225488) (lf 10537246859) (lf 10537246859)) (node (lf 15772016811) (lf 7896017206044386557996) (lf 15772016811) (lf 15772016811)) (node (lf 13490512069) (lf 16510050422) (lf 13490512069) (lf 13490512069)) (node (lf 128108407095464) (lf 8707836058382994440206) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 9298113876334496874550) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237829) (lf 1130533261190987832) (lf 121510599237829) (lf 121510599237829)) (node (lf 135805928259798) (lf 101166210285606) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10330573028832560988168) (lf 8264898035527627112476) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953542169) (lf 1130531058946473992) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311307448473) (lf 6051171642093026263048) (lf 119311307448473) (lf 119311307448473)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 7969885260326791331908) (lf 22541666230281)) (node (lf 127005338427527) (lf 94569274638376) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738222010417) (lf 1071941933398343700) (lf 35738222010417) (lf 35738222010417)) (node (lf 6778560549) (lf 675616913140924428) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154370575) (lf 9297870661063897497616) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 7896161321232462676012) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638143177) (lf 1062939682415673380) (lf 15638143177) (lf 15638143177)) (node (lf 1135037413930598572) (lf 135249863294996) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230218758660702340) (lf 7822176175558769311768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 1572928) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1130537660042870852) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445872513899808129212) (lf 15972810800) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 972878684850667656) (lf 9297942725255005323292) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864792845495992472) (lf 16845471756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827019) (lf 9127198728) (lf 1827019) (lf 1827019)) (node (lf 3162407) (lf 1153030367264423972) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1153049058962374692) (lf 90119)) (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 516147) (lf 1130504670935449612) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 127552476479496) (lf 1728667) (lf 1728667))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 1153040265016705092) (lf 79791760533807327459983364)) (node (lf 1035927981531652230) (lf 7084333443002902364200) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1441187619047669808) (lf 10403102742) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 129751768203276) (lf 16443613413) (lf 16443613413))) (node (node (lf 96216999387271) (lf 7379454313390888255504) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062952877763625100) (lf 123156845821996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 137999849750566) (lf 1663051) (lf 1663051)) (node (lf 16040935654) (lf 8707601874500905631764) (lf 16040935654) (lf 16040935654))) (node (node (lf 30238247673875) (lf 9297915701458217795608) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702859460773) (lf 117661166649416) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788950) (lf 972886381565771846) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 210014640652350) (lf 108863999754296) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 1153052357631524902) (lf 4630618117)) (node (lf 1288063580369010710) (lf 7084306415907579953182) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1400987) (lf 1130538755796418572) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 747672308155727880) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001391241) (lf 3449251) (lf 1153049062452035672) (lf 92919001391241)) (node (lf 57728185999397) (lf 9297978760649094119464) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295834821) (lf 1071941933532561430) (lf 14295834821) (lf 14295834821)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225005488064806920) (lf 6715398548333900709904) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 131404458745999) (lf 109962840309806) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970471896088716) (lf 1107976778201088038) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 10066722838) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 7822284261949826400280) (lf 118207768879239) (lf 118207768879239)) (node (lf 34638307581975) (lf 138553498501216) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1130537661385048152) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3162439) (lf 1044943972181000240) (lf 1006706695)) (node (lf 10773348927599370608644) (lf 7379481342685233922078) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953559213) (lf 972862741193359374) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 7305739390291907379208) (lf 17248821471) (lf 17248821471))) (node (node (lf 13624270987) (lf 5756068777307456864272) (lf 13624270987) (lf 13624270987)) (node (lf 828755251310133384) (lf 123156577386536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1646665) (lf 16845946950) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 747675606690611214) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 15944596496403) (lf 9297978747454954586128) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416572945) (lf 116560312827956) (lf 35737416572945) (lf 35737416572945)) (node (lf 1089988771796639890) (lf 138004682096688) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041812513980596) (lf 11006246948) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13745439023113) (lf 86871887822876) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 85221278351368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438565960) (lf 1130538762373087342) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244303) (lf 134156257230956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 7305793459875714990136) (lf 13355835527)) (node (lf 10847144912193109426215) (lf 117658348077086) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 516151) (lf 85222083657748) (lf 516151) (lf 516151)) (node (lf 133056612319460) (lf 1153040260990173192) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 10537279629) (lf 7084252365015470014480) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416811) (lf 100067101294636) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638012103) (lf 1130494776941264932) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 9076870019049658892302) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 6641530511643681980440) (lf 117108525703317) (lf 117108525703317)) (node (lf 64325255864357) (lf 1490998) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 140754334187576) (lf 134705007206597) (lf 134705007206597)) (node (lf 1112522164304265398) (lf 129753513033766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101715094462601) (lf 7084324429206577840156) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 1130537656016338952) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905540248) (lf 9002650693891923230728) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408159) (lf 972867685371478052) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1044926379994775590) (lf 1204357)) (node (lf 10478164980977407000588) (lf 105563585773596) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564861) (lf 1130512367516958732) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 135249057988616) (lf 1810525) (lf 1810525))) (node (node (lf 79791760605869320014209028) (lf 3285391) (lf 1153055658179723332) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 7084360464600666636328) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624304824) (lf 85222217875478) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 738667307924226060) (lf 16443547813) (lf 16443547813))) (node (node (lf 6420178585566483398790) (lf 92368640737296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026184060967) (lf 7822230230848925761582) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663173) (lf 1130511269750145062) (lf 1663173) (lf 1663173)) (node (lf 16040902830) (lf 891794094777827348) (lf 16040902830) (lf 16040902830))) (node (node (lf 30238650327059) (lf 94568200896536) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 138551887888456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1130533262130511942) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304157438144) (lf 135252279214136) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 1044936275599491120) (lf 9463472261)) (node (lf 122606218043535) (lf 92369580261406) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 10403037198) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 8707610875103090622472) (lf 16980353181) (lf 16980353181))) (node (node (lf 7379382255801213173892) (lf 3391869) (lf 1153056759033544792) (lf 7379382255801213173892)) (node (lf 57727649128457) (lf 105564391079976) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404100) (lf 1130538756467507222) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 107761669537806) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956873) (lf 7895990169053459496976) (lf 9731956873) (lf 9731956873)) (node (lf 1071961176664260750) (lf 117659421818926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 183625824419854) (lf 101165472088112) (lf 183625824419854) (lf 183625824419854)) (node (lf 68727329169461) (lf 127553416003606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 7822320290746845429784) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 698136016694919176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 17181491270) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3342663) (lf 140750776483888) (lf 1543626759)) (node (lf 99517145063557) (lf 98966650126366) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 1130533258372415502) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 7969876220142187741192) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 80999653353768227677749252) (lf 6641512492847125954576) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936279962468488) (lf 6641611587432091074604) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745223) (lf 16846225512) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608430249) (lf 891790796242944014) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801155093) (lf 7896107262643771342864) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681310224) (lf 7822284278442500816950) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327403610133) (lf 17181138992) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041811574325428) (lf 118758262374436) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945346057) (lf 6420223628153316507676) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 882790748243132424) (lf 1515577) (lf 1515577)) (node (lf 123709622509781) (lf 140753998102555) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277077) (lf 17181818990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7969885253729721565240) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 138549069316126) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 9003074032256896827400) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988677) (lf 9297861653864642740240) (lf 11610988677) (lf 11610988677)) (node (lf 59926672416805) (lf 7822284272944942678060) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 882795697320525860) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590572) (lf 9932505108) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 7896161332227578953792) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2072701) (lf 17181229094) (lf 2072701) (lf 2072701))) (node (node (lf 119307280490633) (lf 9297933718055750565916) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 140754333794312) (lf 101717107875993) (lf 101717107875993)) (node (lf 1558296054108602394) (lf 7305577260705321746440) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3522847) (lf 1153022670682914852) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 80273610948740) (lf 3359031) (lf 1153022670817132582) (lf 80273610948740)) (node (lf 121506572181645) (lf 9298113862040845713436) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 1130531059214909452) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 6789140484234552836104) (lf 8389369941) (lf 8389369941))) (node (node (lf 92919001325703) (lf 3277173) (lf 9076770970644182138950) (lf 92919001325703)) (node (lf 57727649128487) (lf 8264952085320225423400) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922744) (lf 1130511268676403222) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 891789696731316236) (lf 7986815079) (lf 7986815079))) (node (node (lf 783713206245908614) (lf 6715389541134645952528) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 91277957943850287122169870) (lf 7822239238048180518958) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810629) (lf 1130522264866586662) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 7231952420594004721684) (lf 7852679251) (lf 7852679251))) (node (node (lf 84023517546408279781031942) (lf 95667712540696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 123159530176596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1107994370387132486) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 127556503011396) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 972885277557686320) (lf 10000375941)) (node (lf 999903581552459918) (lf 6715389548831227346974) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389140541) (lf 1130494775464869902) (lf 8389140541) (lf 8389140541)) (node (lf 123160269340830) (lf 891787497708060680) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 7379454317793767399556) (lf 3539325) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 16845684774) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 129751902421006) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 7084360451406527102992) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 1425454) (lf 35737416622125) (lf 35737416622125)) (node (lf 15034024080) (lf 108862053597232) (lf 15034024080) (lf 15034024080)) (node (lf 139104664576213) (lf 882787994900496406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782145159) (lf 9298113859841822457880) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107859607) (lf 698140414741495816) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 1108013062084804712) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326217) (lf 134154915053656) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 1108004263508508720) (lf 4764917767)) (node (lf 810742502202318980) (lf 7822284265248361283614) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 16980091037) (lf 1130538755930636302) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 7969885227341442498568) (lf 942183) (lf 942183))) (node (node (lf 95117487743115) (lf 7822104113566684741648) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 16375832692) (lf 48933166948361) (lf 48933166948361)) (node (lf 1049465172316979368) (lf 1071934784022118414) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657363) (lf 116557896908816) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 1130512370469748792) (lf 119311307530389) (lf 119311307530389)) (node (lf 13798700558169410289718) (lf 135250937036836) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846101) (lf 7379454319987958022172) (lf 48932092846101) (lf 48932092846101)) (node (lf 35737953558569) (lf 972862740790706184) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441666201) (lf 8707493781512778776584) (lf 119311441666201) (lf 119311441666201)) (node (lf 3326231) (lf 747687701318516772) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852209159) (lf 3162467) (lf 1153040264211398712) (lf 40133852209159)) (node (lf 127004935774343) (lf 7379472340983537303592) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292319) (lf 1044920335634071572) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1153056753664835592) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603766799) (lf 7084261372214724771856) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 7896107278036934131756) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 972867689868099620) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484325) (lf 118757188632596) (lf 16980484325) (lf 16980484325))) (node (node (lf 6641530511650192507012) (lf 6641584554839210524696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 117660629778496) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002018649834291348) (lf 1071964473856475204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141304224719037) (lf 14496235568) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 972861642219094152) (lf 7895990175650529263644) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288604825) (lf 698140415009931276) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056413) (lf 8707538817509052563464) (lf 2056413) (lf 2056413)) (node (lf 3260709) (lf 8560181053094384680996) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 2483101701) (lf 3277113) (lf 1153040263003439142) (lf 2483101701)) (node (lf 990895282651873420) (lf 138548935098396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056383) (lf 1130534357749841932) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 8707601867903835865096) (lf 1843421) (lf 1843421))) (node (node (lf 92918464454789) (lf 3211639) (lf 1153052359779008582) (lf 92918464454789)) (node (lf 31339370061861) (lf 7896026211044618059816) (lf 31339370061861) (lf 31339370061861)) (node (lf 1459212463588810756) (lf 1130522263792844822) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7449927751) (lf 1153040261258608652) (lf 7449927751) (lf 7449927751))) (node (node (lf 26939175854093) (lf 8264916043329066860560) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971407) (lf 105564793733166) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810573) (lf 1071947981182058534) (lf 1810573) (lf 1810573)) (node (lf 16577880275) (lf 7969885233938512265236) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 7084369463003828371480) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508519) (lf 123159664394326) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 1130531064315183192) (lf 135804116164759) (lf 135804116164759)) (node (lf 3260675) (lf 135253084520516) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 1098986069003108400) (lf 13221666949)) (node (lf 10773132750418941878276) (lf 94568603549726) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4094009373) (lf 882790748645785614) (lf 4094009373) (lf 4094009373)) (node (lf 23623114844) (lf 1098953083654111240) (lf 23623114844) (lf 23623114844))) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 116559507521576) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661167575174) (lf 16845832248) (lf 117661167575174) (lf 117661167575174)) (node (lf 1908841) (lf 17181032462) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622097) (lf 105565196386356) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309199059) (lf 127553751547952) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 8707836062781040951318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7896026202252887867526) (lf 138548666662936) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 738675560167014408) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 1130534364192292972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 130857453863016) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 140753058463792) (lf 11208302727)) (node (lf 1026919682631049348) (lf 9298059819944828796958) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592287) (lf 16845537300) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1153030365385375752) (lf 1990885) (lf 1990885))) (node (node (lf 11610988683) (lf 6198808649475800924176) (lf 11610988683) (lf 11610988683)) (node (lf 1053937981860438154) (lf 98967589650476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119310502125765) (lf 16846340214) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 8781623034677966864398) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 1179664) (lf 117108525670547) (lf 117108525670547)) (node (lf 1089971177462849682) (lf 117659958689846) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510599237781) (lf 1071957876786708536) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805928259766) (lf 107763280150566) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330573028832560971784) (lf 92369446043676) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339638497305) (lf 1130533257969762312) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622395033) (lf 6124958618387998687240) (lf 123709622395033) (lf 123709622395033)) (node (lf 3473693) (lf 8707610890496253411364) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 8560181070686570725444) (lf 40133852274697)) (node (lf 819750800968704134) (lf 94569274638376) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11806208975238779568176) (lf 1130534358286712852) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 90169349013516) (lf 15906709733) (lf 15906709733))) (node (node (lf 81604190059559036492267526) (lf 6346436645261274316816) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 846771849111306380) (lf 116559775957036) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14564270217) (lf 1130533259848810532) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 17181081620) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 7895963151853741735960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 138551351017536) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254295) (lf 1107993270875504708) (lf 65426915254295) (lf 65426915254295)) (node (lf 9335178535360133824700) (lf 16375513136) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850651272) (lf 98966515908636) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 833265998702641304) (lf 738675560435449868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (node (lf 3211559) (lf 8560262117887677497380) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3457327) (lf 828753594659766310) (lf 1161938600137375748)) (node (lf 1269907) (lf 9297978754052024352796) (lf 1269907) (lf 1269907)) (node (lf 516139) (lf 882790748511567884) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 129751499767816) (lf 2056395) (lf 2056395))) (node (node (lf 79791760605864921497911300) (lf 3195245) (lf 1153049061109858372) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 7379481348182792060968) (lf 1384489) (lf 1384489)) (node (lf 1441187618913452080) (lf 738675561106538518) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906676933) (lf 134149814779916) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938927759) (lf 7822176171160722800656) (lf 96217938927759) (lf 96217938927759)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 614411) (lf 828753601303609382) (lf 614411) (lf 614411)) (node (lf 131407344877742) (lf 9002758786880050085908) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650343447) (lf 6715389545532692463640) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702859460757) (lf 117661166649416) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1130522267014070342) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224555201) (lf 118759604551736) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 882806686598234160) (lf 2483200005)) (node (lf 1288063580369010702) (lf 7379454321087469649950) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 2056363) (lf 698139315632504846) (lf 2056363) (lf 2056363)) (node (lf 14832803997) (lf 6789149491433807593480) (lf 14832803997) (lf 14832803997))) (node (node (lf 110512261177481) (lf 3187075) (lf 8781713147352444665944) (lf 110512261177481)) (node (lf 57727112224777) (lf 7896071247040891846696) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111478853765) (lf 1130534358420930582) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 1225005488064790536) (lf 7084333429808762830864) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 855780147877691534) (lf 7896161322331974303790) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449698375) (lf 1130538757541249062) (lf 7449698375) (lf 7449698375)) (node (lf 68727329415253) (lf 101165136543766) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (node (lf 65424633159703) (lf 2064508) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1130538760896692312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3416479) (lf 130855172161606) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1062958370958917680) (lf 1543577607)) (node (lf 99517413531813) (lf 95668115193886) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 1130522263255973902) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 8560117987306438590472) (lf 15101305049) (lf 15101305049))) (node (node (lf 7453250302387237781643) (lf 6198790635077291409424) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279962468516) (lf 1376296) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964805) (lf 14496784472) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282128667113555558440) (lf 8560036925811680657422) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004465171) (lf 7379562399781945344016) (lf 29139004465171) (lf 29139004465171)) (node (lf 91880723694654925561987088) (lf 117659824472116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 138005084799024) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 101166076067876) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 31337759301653) (lf 86871887822876) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076626847213796245654) (lf 137997836484616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438565912) (lf 140754334629998) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3457297) (lf 135255768875116) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 7969876246530466807864) (lf 11208417415)) (node (lf 10847144907794660253702) (lf 123155906297886) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228243487) (lf 137998641790996) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069))) (node (node (lf 11611021453) (lf 7822122127965194256400) (lf 11611021453) (lf 11611021453)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512009) (lf 90170355744804) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1153052356020912142) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 6715317487938654404632) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864341) (lf 138550679928886) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 891820488761327684) (lf 121510330671253) (lf 121510330671253)) (node (lf 2072827) (lf 130853024677926) (lf 2072827) (lf 2072827))) (node (node (lf 119307280507017) (lf 7895981168451274506268) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 1107970729612066824) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627771322520) (lf 81372987424776) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3440927) (lf 1044925280483147812) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 1062940778772693030) (lf 1138823)) (node (lf 10478164998020038606868) (lf 9298023790048298139676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548467) (lf 972862741059141644) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 17180983304) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432583) (lf 3482023) (lf 1153056757691367492) (lf 84122371432583)) (node (lf 57727112241189) (lf 7379508369780556333096) (lf 57727112241189) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 137998776008726) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 7305649320498383061004) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 92368640737296) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026184060943) (lf 98967723868206) (lf 61026184060943) (lf 61026184060943)) (node (lf 1941707) (lf 891803996086911014) (lf 1941707) (lf 1941707)) (node (lf 131407344877742) (lf 972858889278455828) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 94568200896536) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 138551887888456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653084887) (lf 1071965573368102982) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304157438144) (lf 17181376568) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 1107986671322202160) (lf 10000343173)) (node (lf 855771350710796430) (lf 92369580261406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 16845488142) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 9002758780282980319240) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454313395251101828) (lf 3416479) (lf 9003074085033454960744) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 7822320299542938452008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 108861181181966) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940489) (lf 95667175669776) (lf 9731940489) (lf 9731940489)) (node (lf 1071961176664227982) (lf 117659421818926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843401) (lf 138001057775664) (lf 1843401) (lf 1843401)) (node (lf 13724936101522781667380) (lf 135249997512726) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 100615985488007) (lf 109961363914776) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107957927) (lf 1130481580922486792) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1071984265065775208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 127557845188696) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 1044953867785797680) (lf 2617368583)) (node (lf 125906229469349) (lf 100066161770526) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 1071941932995690510) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 8560172030501967134728) (lf 843877) (lf 843877))) (node (node (lf 9887580933094851559428) (lf 6715299469142098378768) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936279962452104) (lf 7084333445201925619756) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166964745) (lf 15838961772) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108474212521) (lf 972855590743572494) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 29139004465157) (lf 109960827043856) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 17181925424) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 127554355527716) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 6641584557038233780252) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953558581) (lf 1130511267736879112) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441764553) (lf 140754334695542) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293461) (lf 135256305746036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3490145) (lf 8560181064089500958776) (lf 1122313)) (node (lf 96218610196615) (lf 6420241649148895789096) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 7047258149) (lf 9003083039456151584776) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611119757) (lf 6198817656675055681552) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416781) (lf 7896071249239915102252) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270277) (lf 1130511269615927332) (lf 14564270277) (lf 14564270277)) (node (lf 1639370194860933164) (lf 101165002326036) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108525670533) (lf 85772107743256) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740197) (lf 116561118134336) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436585662906428) (lf 12348489776) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 119309428007061) (lf 6715398554930970476572) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288703145) (lf 698136016963354636) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827037) (lf 8707529810309797806088) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1089541) (lf 3424567) (lf 7969885243834116915238) (lf 1089541)) (node (lf 846763051944411276) (lf 117658213859356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 1062934733606715404) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 7305649318299359805448) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370119) (lf 3309941) (lf 1153040265150922822) (lf 110511187370119)) (node (lf 31338833174537) (lf 98967321215016) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441906360) (lf 891797948437413910) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 1107962482066325516) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 7084324422609508073488) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 91277957943849737030778894) (lf 7896026214343152943150) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1941701) (lf 1044926383417786406) (lf 1941701) (lf 1941701)) (node (lf 16577896691) (lf 7305739396888977145876) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 95667712540696) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 1736788) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1130538759688732742) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 129755526299716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1044942872669356080) (lf 11074117765)) (node (lf 8191210140077751713934) (lf 7084324430306089467934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 85221681004558) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 972852292208689160) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 101716168335497) (lf 109962437656616) (lf 101716168335497) (lf 101716168335497)) (node (lf 118210990497927) (lf 1269808) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 7822230214356251344912) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 138550143057966) (lf 26941189365777) (lf 26941189365777)) (node (lf 1728595) (lf 138001997414448) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 972859988790083606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6715326495144419672198) (lf 117657945423896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 1130485978969063432) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 1130538761970434152) (lf 53332287348809) (lf 53332287348809)) (node (lf 3457291) (lf 135254426697816) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 140751984590896) (lf 4765048839)) (node (lf 1026919682631073957) (lf 105563719991326) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564735) (lf 698140415546802196) (lf 1564735) (lf 1564735)) (node (lf 1594336947366314084) (lf 8560181037701221892104) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9731940491) (lf 83572547584016) (lf 9731940491) (lf 9731940491)) (node (lf 15772000427) (lf 6715425585324827770924) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 16846323828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1049465172316979368) (lf 140747018207246) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 9298113855443775946768) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 7896161326730020814902) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 1130522266074546232) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 17181212708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48932092846089) (lf 7822176177757792567324) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 1130522262853320712) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493385) (lf 5460875831733246869512) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424537) (lf 6789149506826970382372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133315338245) (lf 3228003) (lf 1153049060304551992) (lf 40133315338245)) (node (lf 100617059360903) (lf 7822194198753371848744) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 1130531059751780372) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 78074720927756) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080514063) (lf 7379409277394614468624) (lf 2080514063) (lf 2080514063)) (node (lf 103915460010125) (lf 109962706092076) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 1130522264732368932) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104127590573) (lf 127553281785876) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822122132367603810436) (lf 7084306412609045069848) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131228) (lf 15570108464) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 972878684850667668) (lf 95667980976156) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7084382990303170461848) (lf 1130485979237498892) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810587) (lf 90169080578056) (lf 1810587) (lf 1810587)) (node (lf 3309861) (lf 8707755005684329529380) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 6346436652957855711262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 1098963530625744908) (lf 1466539) (lf 1466539)) (node (lf 16980386013) (lf 8781388844198808289288) (lf 16980386013) (lf 16980386013))) (node (node (lf 92919001325701) (lf 3252619) (lf 1153055658313941062) (lf 92919001325701)) (node (lf 26940786647049) (lf 8264961092519480180776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459221259681832964) (lf 1044920335768289302) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7449927719) (lf 1153049057351761932) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854089) (lf 94567664025616) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 105564793733166) (lf 105015105872015) (lf 105015105872015)) (node (lf 1941645) (lf 1130534359494672422) (lf 1941645) (lf 1941645)) (node (lf 16577880243) (lf 8707836061681529323540) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 7822239225953552613400) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424767508503) (lf 1753174) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 1130533263338471512) (lf 135804653068487) (lf 135804653068487)) (node (lf 3285391) (lf 17181474884) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 1107993268392067120) (lf 13221798021)) (node (lf 10773348927599370633253) (lf 94568603549726) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 8389107757) (lf 1130511268139532302) (lf 8389107757) (lf 8389107757)) (node (lf 23623114840) (lf 1107960283043069960) (lf 23623114840) (lf 23623114840))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160357) (lf 9298113868637915480104) (lf 128105521160357) (lf 128105521160357)) (node (lf 126457260597382) (lf 13154607172) (lf 126457260597382) (lf 126457260597382)) (node (lf 57731139051561) (lf 6125057700878335901710) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14161207443) (lf 7822239221555506102288) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 7896107282434980642868) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 138004279394352) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 1153040261929697302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7896026205551489900678) (lf 138548666662936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 1130493675550572552) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 1130537662727225452) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 134155988795496) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 1108016358136594480) (lf 13355786375)) (node (lf 1368103) (lf 116558836432926) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 738675560972320788) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 8560262102494514708488) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720901) (lf 6346382602065745772560) (lf 86321394720901) (lf 86321394720901)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 2097307) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1153040261392826382) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136283283) (lf 138548129792016) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 1130534360702631992) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928128694) (lf 108862791794726) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 84122774184073) (lf 92369446043676) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953443865) (lf 1071941932593037320) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905638600) (lf 639585917098639368) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3490077) (lf 1153012775078117412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3228009) (lf 1153030369411907652) (lf 40134926016521)) (node (lf 1035927981531660455) (lf 9297933724652820332584) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11806208975238779568176) (lf 1130537656821645332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 9395634188) (lf 16443580645) (lf 16443580645))) (node (node (lf 87420906365067) (lf 6420223621556246741008) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674276) (lf 116559775957036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012041) (lf 1071946881670430756) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 7231862348601457147924) (lf 909419) (lf 909419))) (node (node (lf 7822230220957885309060) (lf 8264898033328603856920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 138551351017536) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1130538759554515012) (lf 65426781003799) (lf 65426781003799)) (node (lf 25636552814) (lf 16509747248) (lf 25636552814) (lf 25636552814))) (node (node (lf 237595) (lf 7084369465202851627036) (lf 237595) (lf 237595)) (node (lf 864792845495894168) (lf 747682759690207244) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1826971) (lf 107761266884616) (lf 1826971) (lf 1826971)) (node (lf 3227943) (lf 8707836070477622345764) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p34479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ee0df8011037548ae1ec9222a45348a49158f4f05463e22915c2a7055e3d1a914ce051bfa0a946fb5227806e0952912c45d2345488e4cd83df16793ba67748ef51f0e071c7954ee9a4463bbc0e78ee8a44707540e48f268e9b04dc0ba47478e9a19743a352218026036c87b521f8d2e1b1a18ac2d106294876347825ca43715643055219817a03c290bc7170e8908d6209840d0c6208d290ac4730781484e09b81b8a423196432d8706a1d343a418a520f90522212906c02305e20902905c13702f5482605e810c8ec71d9c3c6475f8ebe19843b15107840a441c305415d82ba482245ec6b70509209e237915c902f230c2058837104d0ea61d488bd114a205a904c627090d481e3ae875b077e169a902c3b90b4d0876101821ca40714f439148939152224a900c0bd021d47fe16a8014a3fb0e7413451fb88de12328fcc3070e1147de02b84b2a3eb012402b8e5a912b223444a51f386a610aa8f8c413084a0bf28f7c26923db1c2c3d651eb856e1acc02e8280a3d3021c3f8c7f123cf22a43d7480d913e20328f2c6c523c7099c8f0c70b10f520264538808a3bf021c8eec845114e1eb28edc0110026043a8ecc2d3064d21564528854a3af13dc8eac0330959474e33287690e3a182a8e8c6a70da522b68a182448f4f22b43d388690c75473e3f791cd914e21128e5d1cb239a3d8c1448f4ea39b0a8414a8f42a3973d147bb828f1eb1472602d80aca38f0c9c38451c58d4e1b428e1c6b30cc946f63b491bca3830dcc21551bf8f7a1fca8dec7190c1546ee1b1866f004e090a8dcc66d09a61b1a8dbc3e10ff6229c40c51b585a6030c08651b38e7e1de28d8c13702ed46be1198477022946b60d08633046d43be23a90eea347468c31d51ab8402118c0c38224a353080423380fb044d469e39d87350cc9469631e91a3890646864378871106508ce10282328ef7183c2de8638892f18a43bd417f8ece1de43bd87170d0a19920bcc179001a05fa24ac0310d1a0e0415e825a816b125c2068494816702d400480b28f371ad425f4799800e1e6c3cc519980d246628cfc63d233b1e0c8cdc8b710cd1f5e45287d6a333168c35a84c2a32f1a0c15a86d4a32b0ed415c8282a3271a4c3644071809604840388f728f9f19bc12040718242011c79281210092010c7ac86b9097e136c0388f708f471e8c3e745658aae159430551918d5a0a0a8bec3bf22f9463e0618319021946361ad842aa3170d4c1e15189a2fe206a89ec8a710f5207609b81bc80e7223440e40718d7204840388073008645e42618f770b4644f47bf5187807e00528c2c53b0c15460e26f91768f9722a43e5518198a2313c305484190ca21028bfc8a90fe145f638b8760a2f7165427184bca2f313948bbc6ab097d45d62ca84e3098126b62a589aca2e704e42155171826e45be01d838902f51fe62c987608f4b1e943fc40c78412031a42fc88d10bd45b6062810e968b0d9c5a251638d720ca23f6c24900291eae3f6863d0f5621ca3f1d1630fc543ae37e832c90a343ac428516b8dc21c1289ec695227945a635c84bea2cf1adc1415165826e06da3efc6210fbd458e45c886682df05bc0ae8014a2c305640b48014a2bf198c3a2515d85a60cb210dc6270435456e311856ca293452431e51598d72130a8a3c203228d1f3635c82848f3f1e7c3e651578a7615ca8aac83d0f7b227c3de47cd8f9a054a8a2c2032289213e45c884ea2a722343e64889913e22228a8c7670ef5453e454883aa29b1ae414148579172215a8a5c7db10d1452686d886890b321c442c5135840644d28a3c62b228b111c10e5143908221943fb5141888a445a89fc5c9107622a442e50bf8c5642fa89ac62d226944f6000913b8cda127c3639139907622a443e5137840a0824087513588aa0872899c813114a22c2898c6af0e0944be1698328a25b1aa436846db8cb21d7236cc6d90cb21b6a895c6610cc61c12894c6590cb61c123d4c7a91165449e06486eb222d4496357875ca24705cc2558574a2431114246511f87ea123288ec3f12195446e1e5841f06614466075821ca22f0b4c181494f929e0d0c57b51158a16182a889c411065144463b384530df21df2887c059015e002c087510d905a1f6e45787daa217112c16982472212147c17f5109848e112c17e5107827e08ca408c82d115e2042882c36f21fd440e0a187250add44061a990ff85a6112c21550fd83fe186410750fba1b620b287cc44d02c6121a87bc21d043211340bd50f587da07ea879c6190edd43c60b581fca1df08140cf8232a1db19fc36848758d1612b2386c7ef0e17229c3fd41158e16197c38641138226003c08a48358f5620d23cbc79710ea195a874d0e90f0543ae44788bea1d322fc403c88f100d439e5aa83cf1685439609b8014a1c7081411a50e18a7615ba86fc52f1715437612682caa1b722bc45650d980b2043a86bc82b21ab22e43f150d391821fae43887ea916f22e445b50d181920c0a867c40f078543361f790cb88861232864c45f0905431e22582fea18b195c43d88a710e9430e24190c1916e22e441550bf840603bc3efc45104391ea63d487dea17b198c32d84550c5a121c10d877d02c61d2210dc20302ca086a243c203043512162438403090942ee0ff86130866083a85cc20108ba089285bc0a903f942d637484250c15) (ReplayFast.packedGroup 6 0x47ba87bc20321ed446634c931ca17b19a499150b58d32478a45cc699263522be02b92ba91531dac85a48a78ed642f2452c4cd25dd228602292fa911f0e7495f488d80924b3243cc053255521de02b929e90e3015c964486f88f248aa432c7672365218e3119122841f07fc10742278402089a430c62b223108460ff8210841b07fc1064229840208a2112c2010449088e1008222906f134c99647e1906e1f823e4c8370f9120a6438886e8f6b20a43da47a190ca1e82425c86510951efe43287be8177223c05d47c7911e1f1a409c8a51025208645788208f3b22bc3ce45ed917217b240ac8b91029209644688a08f7722a43dd4795914e1e5232bc8790cad208e43b86568bdb21842f6482190c617b2205c82508151ede411840a8f3b208420540bb8f6e02ea003c79d000d1e563ca80068f431e8400352b984064ae299ac6b1097548de0f89236a4f7015c93d5299899e4a62901c7692405483633a920ca35b08148d644978ece125a8ddc2a5237544862379120a2f701a48bd517580d245d28cbc6ad232d463e031918e8fbf080c3ef4141840e0502391c7690e45085e10182168433080c10c421f8406087a374c76b0dd11de63b387788eef1d9c3bb4231840a08c211bc205046d08be102822e8efb1d9c3be50f3888243ca8b3c06722cd4b8e35a92e2a32b019c8ca47cd80d61f32888c62922214cce20f841907854cc629d85a4a5d3065c00a48a389a6228a182c699263209a2180c30108220c1291ec4e1097d48e602992e9247248f2985c4d326154cbe3cc887ca65b00a4985532b802603c298ec29526394ca602f913d8d6212fa1e4c4eb0b260f223fdc6970ff644f490f510188e64402990c2b700ba47ac359831b06424c82993c35f02f54c9602e82b7252120164148804a6470aac362530585324c12422c5f10b491fee3fd884504d212cc1cb857703794c8614183af875e10aa8f1c29523260c348f141938e2616041d38192a63f1abc3ad531d861a4792938c0c50221228e01491b922724c2a3eac29924e1064e0c9875511461f5298dc299011a4c668f086c6a62f002c0885167877e459a98ac66d243d4c4e3cc8846a6230edc987c6b704fd48863159220a4631ad49184853915e214a986c35f02a54c2e3369256a2b301ac8ac521b8276182a2b3c56724354c261888266a60f19ac36353058d324aa2981c11b010d4a263429288a603006c0e98088a5ff15ec25952fd876a453297dc69925994be6060860aa5ef019426152f58cda4bce34986c4a5e3048404352ef8cd6487a8fec7170d1647f2948c6b72521483e3da920f0d894bb690787b4a5d7479c04452e9826a07240c952d183d64b42973d1ed01054a762cf929ca5cb201432b882910f1491603492448aab155430552e380d2168c260523b80a648ea970c6230add4b7e35592dd80be12fa95fc29700921a8c95f52db8b7a26ca443c8a9110d1f0645387c0a5b30bbc33992a6a5af20241a552d58026045a969c1ed25a300bc05852798d0249e244cc8050e6220a444c52798ac249e240fc8b9103e102a949c6ab25254b3e0e9854d0b914b361499276a5971c5c3ad52bb8af60a5c35292bb25930e6c93d52c783da4b1601780aca5872114453885b0b914b0635584ed097d4afe0468713257b1d5445188048aeb077c05845718ae217c42ba483b80ae20ea95dd26b09654ae63138218a56f19fc95ac6a90da54ace30085fb0b494ac620f8326869b099c1a6880990121fea957c46d0782103c24652958d5a0aec27c9294a55b20e43e8c8a70fa14aae32792a9873609a21b8c37b06e210aa41dd27324d602322e5c83b0a9622a442e85caa54f1b7c37752a5870605e2951c1350325491635584e924894a861838110a53f0e9c927927b24d749ac42552938d024a4a94ec5990c154a6e0d381faa533012c93943bb87760ef421548a39052228a44dc8a711354a5e35584df252b1a0436b51fd8ad20e0c3a4408d8d4647f2045c08b00020232949c4df0da14a461db8282a51f007c250528d83c22072945c6a70e114986930877305a644243a352898e2e1dcc3a152878b42182a942c2db0855479e8f3883aa507084c0be5281803e497a93fc6a3074e09a293ec67f0e9149e601e9278a4f71a9413451958d5a465293cc4f5095947be0e5839b23de022a93bc30b04cd49d61838116a4e71a842bc84b2910b2214402527187360d9c8db923ca4df15840bb526da29e211a935c865100549a633486c6a4cf1abc3b286630e1d162e2c8858b0c1549968e6887aa4c70c3413352618ee61bec3318742a4bf19dc2a484a08b5b13848ea45ab8b5617e42d6525d80d645a292dc5d124b314ec2d452578a96128292ac68b0abe475a929c0470326000c0445251874e48f2442c829110a1b0a927c6a10b0212ca926d21f0096220c925c0890f6721943d9524983ce016c05843c98d6a017c26043c7878e105c1e452478cfe1b5a44fc0fd0ffe1f1644f87c4a48b16542605243801a00240db5241801206e291fc29704ce47b4044523d8d32014c134523b826a071c1cd8269032648e640087d3911a1f4a91bc2c30a0202ca1cac065097d0e461ca840f07214536035914ca46b068431985a8a4670594313856ea463164c25d522f89e21a04368522d886a10bc2188ade837f06fc77781d31f0d06fe0e881d71de9)) (q (ReplayFast.packedGroup 6 0x1cb43b7458590b21612070c3e90919035607080d4a9331ab436840d581aa0052a4bc687095952563a78181078d1f7e31087df090e00d406c8155002944ce21d91330edd524e29f8140a9230a34806548f820a0c9aa46c2fd0d12096aa45c3f5012a07eaa44c4410c321bac3b85487848e521c3b982fea90f091c1c65485888a5192a41c53b0b4d5206392838ea8ff18bc2e9864ca8fb05ac1c7547b80c60052a2ac2bd28a951e60738302a8ef18c487747858ea60d443c2545d88ee5172a3ac46b0f0251ce8698226a8e31ad425d546f8e061e0aa36c753173d51ae0a4820ea26744cc1b654698f062144296546782e2121a40bcb8b0b822e5a3c2c8170f0951962378492a8c711bc19654618c424d2aa2fc7530f0151663179458a8bb041c95f545b87ea02d2a2cc5cd0c99515e35386d4a8ab00c4058485990b22302a29c6b525b951463468256a89f11b41f190caa89b00ec12a544b83021d3c1e2544984da0c9aa23c68304ad51163109144a887188410e538b80d212f2915c46d07d612423f4c7c70fd1477602484cf0d4a02248ee84b28f6f19ec9e445078d0613b60188258874b0a749e443a189da48aa174c045023e020a170c1d1278a1fc40454215826e078c01a938a831f00d40be8203042a182a05dc7af0f5a45fc38591cd048249ec25982e905c20e941d0818f0f6e1e6428380baa1cb018487254418d4a099a8f4d3c9024247a2a1fc7b3011550f609c835ca877018c93054398ac645ba96ac06125aa0702a1bc01d024247a4a095435a4c20c8c0d98116a867075c038c08900e2022aa18c06522794f6e35393daa5d7007c0eb92eb24bd4d462a79350a85f453ca16c01f27f51576031855ca8571a6436354298d3246e2a13c4470919509600d84d524ad08f61b1823ca80b1a3ca025423853e19e41b4808328431fc412153f780764fda993c67b264d507e31990e2a83b1314368541b8e360d72941c03525055066347803f2739505e01d868d0712096aa0ac5a10985504e33793c8a82311b488e53a58f664e92373c69709a20074337940285bb1b9c16e540f803e0222a06c6630cb61d22a05c66f0d264e9c9e45303803201149815409826e0dfc0bd540785624bf226ec59509ba48faa02c03f0959500e9078086a80316342c3860aa7ff143430553fd83ae022a9fdc66d093d4fe601f939e8ad300f42b4539f856a4e7a931c69f24c54fde15f868327eb0dfc12d53f380d6460a9f8c69f11194fb61b293eca7df01a48bb53d78d564f5a9f1c69f0032046c9f153ed8cf2090a9f5c67b093d4fa628486e8a7cf0d4c1e25189a3120f829f2d15310011b5e34084f50dad4f8e18893e1810e4f7e8f68266a7bb0a1c36c53db8d061b5a9ecc4fb0db14f5e272839489d31aac27486d6a7ab1ab436b53d380ce4e7a9e8c6b905010bde1bc82f6a79f017405853cd825a4c5c05647b98f2a1ee406851c983ce47229e5c059025202f495053c980460bac12053c787362a8a9e2c02906c6090a954c05325514f0e2ca933aa7831a3412d538da71a21f29dfc35308e60f129dec5ef0b514eee32c84bea773196412c53b78896445a9dac16b21c14ece0cd8140a7630a541858a86a75f016c0f280b0a75b0b04018805d273d4eae3418258a75311bc86653a7a2fe21f4362523d8d7248f29d2c8830d914e8e015867b24ae0d8c9d0c8430f4a090a943c59b250d0bde17b8254a73f1ab4341939d85060a0412d910104b123de347825a91a72534469818911ed4e6e222848d273310641815397806613cc05753958d1e09629c9d2ff0af64b0a989c13501720084989539180b607940555313a6264bfa9c7c03104a94e368bf8242a583017c9604a9d879a0f1c1cd8a9ca717158c0bd538982c64e1e226862b090d4e1643e914f093d4c9e01584a10486151c99353838d320a6c133530180920a6c98053558e164a8493d801326a94a8635280570e164a84133538192b2256c2d98954a4c30c8c35982848abb0c8c93045558aba155297fc05525fd45f635b917ca6ff0fac24648218c762084434537d86a60e2a9bdc755104a22029bcc5b912b14dde16d8664a6eb050400a53738afa1d5205fc6e7017e0b729b8d1390d81455633980b9004a0bbc0689155093d4dbe4dd85b9173d4db62b5817aa6d744a48e853698d4e4d9e33e86d2a6cb18ac9a553638c3e1dda9b0c7db21754d7e208821ca60b014c982535d870615aa2e5c5cb106d4d6e35884c2a6b3186c2b6535790f6487a9aac39703794d4e0af8140a6a319dc2504a27831612ca4bcc97915620624513534f8cda4462003c073000d4d3635486d6a697111c243534988e208ba9a3c35502814d1615d805d015d4d0e35492caa53f4a7c7f58fd7052a3f829a0c62b04311b2e93684b28d931b2c32786c8a67f18c4118533d90f61b022b4c56910e94cee02f84bca457017c91553398a16031a679ccf119e6182a88dc47322354cde3d08802a65b013c185869904cd4c8e33686c4a63f21ec361526ba4d649ea98ec67d0da14c6e17183610f394bee33586caa5df034c00a52cda2524712964d12b263d4afe31890e2a5771a9c8b552ab872e1d9294fd29f1fce0a447ed529f85320aac7ea52618d660a02926d153000d48fe35c84c0a4571aac26052078d0a49828f7c6b7240d478e024923ea36713449265123852e) (ReplayFast.packedGroup 6 0x7340258c57195350f40bc83831951315e63792fd18ad55561038203007605da948d4330cda2ea45e480252aaa0a1c1508295177a2f04948883724be2ec4a0b8be2a5234a445f3869526e15556aaa86950d322f9c5e0929105622ef4a0987f710825542aaac0250cda081c10186c7114621f45d8914f22fe128492f87b70a8e2f8c5de83832aa700ec0be54338cda081c10182ab28661b1c451887d1106453c8bf87b32aa62ea45d880250f6e128492f8bbd0a8e2f8c01d838902f950ce15586910d2655543d7916b286555568a79550aaa7007c0eb8071011550ce5ef8c1b003e50caaa8c6930d2219b4aa7916b17bd553e00f849eaa9b1b848e1535d840e080c2fb860502ee4d740ba554b839a01c2aa4c207040a16540dc55478d2a1b1aaa1c04b0546550aaa2c2972a87075c04453d58d0213d49ea553f8fe2020aa9cd539241905160a28cb6aa7b0d8c5384145828a333aa9ac4e3227954ae02381c50105506605c811d01a1203e3258492828b547c0a294191771202e66184c9199505165fc880f2a3e005c090952b1016012c0a29403189254b418383231a2e0a4c352826727c21ff4265917f1ade483401f8cf8a807012c33482ad09a21a5ca014145809604841778017017254d4a9e8d6f007e00f467c8c75053e48343f787f30fee1e543de87b3019a0514041553d8242132c8aa55358cd20ab42688697241e4c0a405c0172a7a04841778d89055a54fc3d787fd10160d2c1839535007a31bca968c41265a0ba468781c503a21acc1428c971aa70ed46a9553f8cd2182410385ff0bee1814104914f22fe483467991871ace135c24f553d8c1217dc35884bf09b614929d2d3a5260554e63fb87b300e154de353922eaa57203c35386090bee48bc2924ceb841208141918116901f17dc304951f0bfe18144548425083654e4194880f050e54ac14f82ad055233ac2925521aa42222a675c4210c0a00fc67c953d19d554ae4078287084a106ca9c83290bee17fc30486051152547c21095372a6a1264a9582a1053a2f645e4953d8d5a1a0494886650e4613c492355358c1217dc29254198c1217dca9a480f884a106ca9c832d060e547c1048205101e54f400b94192a7e2ea40198031180e305c5fe867306960904aa0d17f101554fe177834b1016221c8bf92d9241a54aea95803f00662ef2a95cbcd006233b2a0cc6090bee54d45ef480f884a106ca9c8329065a0c1ca8f80172a56305c407867504821fcc406834b084a106ca0c832caa7b04640874c87876a490a407c0170c1217fc2fb8605182e2ff467f81212a7a0d2c405880f110e1ecc96c8ced007a317c643807101061314025953e990f081c10281c303a207146758c87076a06daa9cd52b2a7232baa9fc39519e554f634886b90d5a33c467c804b0cd21344a015539aa6e54aca9c82872a4e0a7c15082810d5a2f62a9cd5392a56334460b920d0fe62034a998209040a045c616553baa5a04c2a9cd5372a3e54ac6688c1717521b7c5fe8675002e0a7c12087f311121bba951c047038a4a8aa9bc5f70c12547ca9ac0330a4954ce187811d06955456356828099f7164c1e24c1799f6545460b4cfb85d60bbc67d5531aa620c3c1858d1caa6318242ff85f70c0a30cca97c30d230154b61048205022d54ae30482070bee08248c38524a7c308241028117226e0c1c08c93e0aa5311742405527aa4e0a2414f8bc0aa4f338c1498bbcaa4b194c3615523825a44daa90c841093d547e10382090029547602586972a3719b4a01551985424e9c3e75517a2fe21f4361551585da2ff2a0cc119226d022e104820501160ba408c810f17dd4b0e0c4822290cb18942278864a4e715e4961927287ef1ae4035941882e305c40b283f6aa270e0412b551184da0fb4166550f8b7a2542a86c61328d5542e89a8035291d54260d581b10029541e29d85cf0ad953361c494ccaa0b1cdc39e8664aa070d0403d8126a9eb0b4407c94f4aa0311d431981b3046553fe33086590e9153f630994dea9f711d40cf822ea9f318cc0d08230a9ef18cc0d08232a9eb0cdc234870321d153ce23a81af045d53c630994df229618eaa77c61329be53b68a5863ca9d703dc11387e30c7d1f263e48872a9d31a2c2b484ad29cf03ac10f54e58c0217ec2d454e3844e53863f1863aa9ab1744a6a54df887a032c10854dd84da0caaa64c4550ef1154629c85b50aa1528631694a0a91f18b4a64500388221034137948e9fbb3874801829b1fb95336346825c865f18b4a66432b865e106419554db82ca4ae2a5ac44d2969536613683c6a9af15245c154d582ca15b2a69c47304da4cce9998328a9a306940fd54cf8d060972a66c1632991532e0729134a993115424354c788aa44d428f8496a98b039410c54af8c3e52baa61c46f065153062a18140a97f11bc88f54bd888e4dfaa5dc02f015d48ae2248787245552e62248787092522c622183f10921215642a88b0a96f11ac3c154b582c6085aa59c68904b152060a19480a96311bc88e54af8f0e4542a56c13b0e3b1c742a2543d876a019c8b2471f8e3e50f2a32c44328c943ae07990eaa9571a2412b54598c365162a54c26d0651529e12b94a58d1a1a243be54a381ca451aa50c45522a1527e22a821aa2671cb4899485590aa1542a4ec2772429526e22f8780a6ff11b49bf48598876))) (q (q (ReplayFast.packedGroup 6 0x32dc28b83a5252224640a28517074a252433e84250836203ca4c832895bf32fc2658cc29257104c20d848c901f24640a28517074a252433e8cb715be54eca968413083624ac494880f0d561b42407c413083635e4407853495bf54b465b8131123d252665b8425083614c4586832d1b862b7c48fc92f12920cd448f4adf996e370c212841b065a104c498892baa621ab414082b909191b768af86fa8cc70ae436943a592322f7c212841b074a0ca4a968bad0a5645e45e843a5996e24640a2867d17522c3c37d86dd0cbe0824103801512562f34212841b074a0cb458686d50412081c0a2867d0df6005433182b500822fac90381730e890e9601282812a5a0ad415c8bad177a2f2405c811d05d619ec1d28acda37e0342495cbcd17be109420d892b15be2eb4196830f15992b7e9eb8bd10d3a2b7c15c86d5161b14c489b4adf95be0ad49304adf97922f8c33b8025082610845de838d05d60d941d28adf0fde1fdc3cb88410e4e128a566cbe30826108414082b505722ef45e4838d05d60d94566492b979a2f8c33b8bdf084a104c20d85f7084218145e08329061a54b45d6811d009e2ca401d892b176215cc1c78b0d17912ca65e08bbd2a4e4f24386926292572f8c5e685f70c0a00ec15f8bb10ae61b542a7853112552c3e5e68bdf0cfa109420d85f70c0a2c3c8ef8bc106520c3493a82bf2a264fdc5f18bb10ae6153c59452758cfa477c5e0830d17d61dcc5e48bcd0bee18145f192612a3e00ec1268bb10ae62c362a78367161949862098421288e547c01d838ea3bf1ab40db4b0f97be19f45de8b0f177a1a4435686ab1782549c5e8830d00ae1edc8b1c70d04cd2c3e8b18b0f0f6d458e33d80250fee2104a0e849e9af335e426784cb1ad535e66b384d51b092ff600e801917f9354e14f87b699d700eca664919811624646654bb58096477c94c4b0f850e1b4a4a3c6a70e09246695d8144836f0ad4369408b828a022c0db8517098a44f424c84d909ae13446bc449997a213245e641b78116131465b8145036e126426b84d1128e24646688347055a145c6768c3d05d6504caa0953292330ab430485ff0bee18146798d8f0cde504c3499516893306dc65b8ba917be2ef4349866f0542545ca0941b78116131465b8425040e106c1049187036e2ea45ef8bcd0d2613242698bd117aa0d1c5d6832d09320a1c14a93d1178112661048207002a00ec5d880b9230e2f34012866d22f62ed40268135265e1b0a0dbc209040e461c2628cb7055a135c2688c071ace00540db8347884a106c1048205022e458c1ca41b7807631ac09080191aea1094101841b065a30f405c8045061e2a2c4fb824d161e051c0a487990f5e020a045ccb7040e082424c8bb9055a022c8c38ceb003204841a38919036e012c04387b31106354a8b4d2f50a5630f26a9ccd125ea32fa48cc347177232dc24c82ad198e109420d8209040a138c48c84bf0d720ca4692c117026106de09080190412081c8c382ad040a363c6b392f50cda21f4441914f0f66128403880870a8e070c02480472aaa343c64b8c6f036e07446a943478932022c1a38bb9196e33ac0908019028a0ab4692953522d61a443598d0f00924f840438c410f5a1c2c4504d258932022c1a38209040e461c35e8d851a4a44f26c0c6b10e0935e66b595351acd0d1e0a286e1177232dc24c808b19d6048400c8209040e461c34482ad0096021c3d787b10f661eec406888322d235ac90f866b1af2360410482050c961dcc37d879305be11e4a0c834724ea30f28b4cbb9196e12640458ceb02420ab400c951c99d7303c65b814525da4a924a3c517180d022e65b8bb9055a126435e814501160064090894724c245a46758cf4a2d3138c55a91690591251e34b804b0dce021c3d988832646145c676408b996e0ab46078bfd0cde0074045894725db046489b8dc2811732dc15695351836246434981190d8a4bb40455261855a1af430485ff0bee181467994372816012402280471b1e343c6208c970aba498497ec3b5059d33ae1569437281601240228da11a2633ac622408b8116021c0e1804728654a9615692a5040e08243449187002a301c00b803b17e24bf4045952b038650ceaa48bf4a5fb1ebc3d9914f11064d4497a9323183e306c34a86990dc2308c5ff871723854a9610382091816251c34b804b230e301c00f951aa52304845fc494797fa302c373c04b0dcd246689b84e3196e1094209841b08420cb46e18905125254c435c8285247e45d42c983c505620fa417e8947066a24626e1c11f02422fba6aec057223134861509412893312646908cbe9a4b051428186b122d5348628b8144893332dc24c8144995332a435986af1a4932a66e186b71a39315e02584b289334a4415684990f5e1ecc8a788832aa246e224cd291055a007ca19866d0932453c43e92f52372551c90f86910d32315c6548c0b1b1e36546879303076e50ec6204ca98b6217fc3028209098632a469285a91b86308ca1a930318a532a68cc916b1836552c6524c57a2d6357224cc2ad003e19b424c88370942497c2a38cbb25fa048403880870386315c02482031a424a946304c57a5fa01c40e681c3040e082462b82b11952010400a4ca98406081465452fd84062fc460f838302f2070c0f08089008e2fd262bc203040a048403880870386) (ReplayFast.packedGroup 6 0x2ff48f8808b008605141d288030f66021c6c7831114de228458684d717a1228669e84d71a610e9634f926304ce0c4461b41178836022c032842500d60c9c0348043028a01bc4d88ccf022e0b3467a8517074a350c6988d03186e34f460084d727c50e964d883a51142313c6248c33269e30f2450cd070f5a1ecc3858883175a22849f88dae975b345c68e92f51a150e964d88ccf0a2e203c6c78bad09ae35ac6858c93074a228463588030f6654aa5d6cd8f101e304c64f8d17175a35bc05c84d51a51363e62484d7187934a60c68d9b0f5a0e94a958c749a0f4c0c5fc4117822e34f4600808b00ca30dc0358d03008626c46678d2927c6341c6a14d2989ae49d208bc08b08360194212806b064e051403789b11a0e54c408b4d078836022c032842500d60c9c6678cf58dc2339e35887089363333c1438cf51362477c6738bcd011601ac1438cf51362339c5e6808b23be018c68382ad189236242958cf91b5d341e67a89b123be0a1c6738bcd0116018c69a8c370a56350c67cc6b322d5339e67c8d3d054e339a67cc2ad053e33e24d8c9b1177133d66c786ad19ea0a1c33e8bcd0116002412d89b11772341c1c093ab1a521b64888852f0f1134a64d88bb91b1e1ab46944d07a40e341c681520785260a5c6964d8f850e4d9a5e6c037179933d64d88d85050e33d26c2d5271a06339c1468bc4997700f49034bbd99762ef45ec4cbb9976345c1468cf899770a6c1538ce2977b2f041478bbc97ab069c0fb4bcd8d120bec12c49b1997632cc02e89b1196e2f545e64cbb936232ec1488cb699eb19f44e64ced8252022a4d8ccf513620a1c67680a12a3d33b6676809b2a3d33b667680ae99eb26c40f281f1050e025c02c805d00be49342ff86050b4e109420d84210cfa4da49a68331079633d46599433188236546c78d8506220e9c2be8b16a86733442958c4518a615ec1d393138e062c5a67acc2919ea325a4d8c287136233c402c805d00be016c6448c8d1852325c14a8c9f26d233d62958ca499e3022c016951e936326c40048ced805a022a62fc6af0e1126c64d8812f0116024c02e82870db249324d8c51703020a1c2ff85f70c0a02cc05584c509fa13fc273804300b201742d3935d0ada50cc62f868904b20bec6768d6f18ea36244d88d9a99db1a6414a8c37180234e469a931318c9317e30285f70ada17fc0c085a718be33b467889b119ea0a3c6cd4cf19b120a3c6784ced99da0a3c6b74c5f98ea0a3c62f54338c0a17dc2b685ff0302169c6898d0f1a1631844d8c57b0a9607244d8541d860e1c2c13344e9857e13a2a09c2930616072c1cd82e923da098a9f0c70d04814f46097802d015d4e9e103820900d60052997c68309d11f0614680868f2b0dfc2b7418d8f821c2c13180fd031a1e52985c5dd0ba612ea976cc1705e2339a973c66905361b1296bcd8f194a34741a38da09a9b186422087709a5335341498d28a54b435c24052919996135c268928b8a2e359a93ac5171a6135ae26b84d91ad549be03593d0a4c320b423e4c9b8b76062464d524d996e332c14a8cb2a40f081c101926ea3bf477c68182ad1a2d477e149829b1a7946fe0a2890e86973484aa0834a9a0f0aa46835197861a4b5c931515f87820a441cd8a829b8749340a94cf38a2e0c0a63dd139260d309e24c8bd88dab19f436a48af899e22ba1a3c1cd0af647720a2c08b196e2fe408e8121185a01645dc408b8116081c1048145006200520a2c1450a2e32fc65b808b028a145c1a3828717f2009465782eb0f6e1fcc3de9419184d2f8e015867b17c61eda613d523185929d6246891e901729d440584c909a6361253acd671ade13346b5480b99e636221a3cdc308261094045951f00620bf4017801718f6309c65b915f17f232fc62d82eb1a421fcc3fb880d10824c2c66384fd14ea202c89e834719a254cc616515f806232ba6e1c08b2a3e00c463d8cb7054232ba6bcc80b197d33ce2638d9a98f7332c613c08b17cf13fc36c4be3a286127a5efcd210cde4e9a5eac0312a3d2f4660982eb19f12c365868c06979b32bc14e8cba979318242ff85f70c0a302c1758cf2975b31241858d1697531b849454b29840e08240198014961b0bac6764a89aa7e08f2540c67d2389273635686d29293479c24e4919810e47b493147ed80924b9c9314117826223fa045c08b022e332a1d2c207040600ec1bf81ef02e9045e48c8cb7028a1094209841b0cfa0e9417e811717be1fb45868bd10da60ad4194852b2a5a2eb23f6cbdf0412081c8c3842508361ab435586a92a3e2f04194824900760c349ec8bb117ce2f445e685ff0bee18145ea85a50ada152c2bc8b26822f104c21283a505fa051433e8919196e106c08b832d1292273427d87ed232e1b54a9886ab150e0a4c58749cd996e045c212891908360cb44e686ad0d5654c458787ed05262a2a4e6c949196e045c6e184251232106c1968209040e104c1d282fd230e203c0a2867d040617dc3028b0d0fda0a04a98801504a200ec2b68b0f052601244e68a81010e2a243d681510e1631ec9f88c26961f3474687852b18652c36103820909ca005412486d49293131436c87ed882610941d282fd040e08243f6480f8032007c6034117882610941d282fd028a19f448c81168cc71ab433141178412109420d8205022e477c19443a5828a)) (q (ReplayFast.packedGroup 6 0x144c290860a880b1a14aa643ad803e19b48d986970cda487c00f887d10f6453c8e684a10b6a315a1d5c3ad080a0eaa60fc01d0cde46ca60dc1392835304e0249382981719b49b892809807139c9e84bef8d120be412c4bd1a29e45fc9934bc98cd21b025dac4f925bd2a06015867b094129d602d813703be06f24d8c9b114ea0ab414d8ec494eb3b441498ec6936337746ef82951bc125e66ee82891bb525367608ec5051a377a496c18903162942484c20704122ed2482c77311e7192c3c448d389a2135c6b348cb86d2090a43bc39b060906de03081c0822f045c5dc81b710ee01646764877999e29d443b8bef00be145c65f8cc7098e330a43bc1b714ea26c46678bef084a17fc20d8605040a017c049805d00b6024404783270b4e2a1c4bc8876836f333c5f781b714ea26c466785ff0c0a017c02e8099012e016402d85a717a2106c2128327040a23fc46388ef1212062443bc92d191906de53a8ccf0bfe181443b808b028a017c02d85a7036e232c69a8c8d1a7223cc2bd894c919726c453a88770116051420d805d084a016419388cb036e017c2ff860500b6169c667820511e624b4482809511a524b6644830b185123ce28b880a9197017c2ff860500b6169c102892911fe24b447980951936232a0dbc8770116017c2ff860514ea016c2d3841b00ba109402c8327028a26c46678a81036e54c45e482c111fd06de02f81b69793022c02f8059083601742128327028a54c46058929125a12c45e44bf98cf600ac5fc4a75980629d402f8cf0980f061c6424bf5815a02bc0f882c694eb045c5dc8c0717ea29d466784250836145c28f8bd10116017402c83271836304c65b4c1b80b230b2609c05d1af232cc9d8830b012224a2603ca7519952fe69a8836927412fd627e8c0294eb045c53a8501177129d6667867d2932333c33e91c5022e26c4212841b06522fd45fc8c0300b254c443b8a75180e302e0a284250826244c47f82c105f929d60a2841308360b7c36c8091058629d2603c0910db1300e08b8bb897ff00ac33d824097f32fbc6674bf5978a33c40dbcd351a8601642958c36822f333c0db81170a2e2b7a5e8c51f0289045e0db84c5199e045c587c6ab263906de66781170cfa06dc3558bd0836f06dc661480f8c9e127a0dbcccf036e145c28f880e836f333c28f81b6874b0ad45e641b7999e045c95d8bf5009626c40a280870f5a1c2c0458cb7199e045c33e8bf9161e1ab40338bff0c9e1a7460d91e9036e0e925ffc04b010e1eb48e684b317fe32942bd84fb1b412ffe2958c2909f615ec6224bf98096051404387ad239a1c2c045806300c22fe42598bff24c6322427d857b1a252ffe045806300c212bc27d92d697f31a743528d1c97eb333c08b8a81009626c40a280870f5a1c2c65b867d17ea5264587c4af161e54c4a204bf58096051404387ad0e16022c0318cd124c632ca5f8c8cd03a2492c3fb4bef8a3e022a4d6c1d313590b8633d82e0919b19ec9e248c5918a23340a588e2918b05440a688c497a313943684bb5806e00525d6c11f010d2c3600491369233007c97a88a18cda4e1208bc11710ef147c66741179362333c04581450086045c450806310ee4a4448c8bff0032021c3d988830a2e2eb248cc9b1011622840318877199e045c948891900c2010c0a28699176a203c00c801b1802302c5fa8b0d18362fc46ae91230cd6300c8fe8c1e976b1a640458043028a26c466780870f5a1ecc385888327062ed41868517264634c25dac08b008626c40a280870f5e333c28b942f1ae924660458043028a34f46098d171b5e006448c4877822e333c94888a1199e1b84045806100c6045c0218145136221dc5da8c0b1a1e325c00c80870f5a1c2c9c19251060e317c6ca4bb5936205140458043022e22840318061199e1b8443b8bf91362006404387af0f5a1c2c8e68c85199e1b849278bb527060c1c62f942f0a2e35f25dac6fd199e32a48b548779b12304c68b8c9f00321a9443b80871b6a1eb4a0e8c5e961b304c5fa8bff1846134443b48a1822e22846c48c0b1882333c58689b12749228666781170116010c0a289b1114213445da8bd10032021c3d687b3239a220c6038bef189e145c8b44bef80ce30a437e8bee980f022c0338ccf0a562fbc67c8ca497fb1acc3824bef8086493c5f7825f1952333c28b916b1ae92fbe4d8931497a313444d88ccf17de341c3d7914f0a2e203c9fd8c06976b333c5da8517101d2ed620d8425064e01bc045806d0d2e134402181451362333c30485ff0bee181410280870f5a1c2c8e684b30aee2f4461b8c3324c649ec8c083970dc206ec5da8c5f18a52ed604387ad0e162ed40468c4503d230ea5e8c4d10d2e022c02181451362021c3d691cd096615dc385841b084a0c9c037806d199e08142958bd11a86340c370927b072e317c0dd8d49176a023469c81e91a592f464d8932d022a2c3a450c08b008605144d88ccf1a7a304c62480191142021c3d6870b17a2327c0338d17111b1a944464bd19892022c08b806f030201b42958daf0d6645ac66747098dc21c22586c4d72515228626884cb0a2e35ba1d2cc310a5633fa08bc06f011601ac08b82c9083601942128327008626c46678cf50a2e0e9468b8ce31a062ffc4508d0a874b022c02183a51a8636bc67f8c1b1aea228626b9436874b) (q (ReplayFast.packedGroup 6 0x8baad4d59500620e2aad3c6610da5569622191faab470a6471855a185b2036c99c559f81e655da86cc32906560b6486c559d8dfa03cc195559b8b9e14ecaccc4a522b5565e34286faa87b50f43c15473a96e11aca395595871655fc12c55938d121bea942c76b2509564629d85cf2b1f188c252856aab1b06bc0d48014ab17561c0338326ab13118c90e43a388ca326c1d18224a4eb1da493a5587865a0c9c3598282a30b188c8c255859c0a37e41478df685bb002408840c381860b720b6c62b089a05b2ac1c7170db61d0aac0c5430c154a4621884829da3343c22682030c564e244308d8f25223b42a11c46b21aa22dca11557f87161a341c7516b86a645aa980c38d0d124c02769c2c7059e01741424ec19da60bc4760557d8c521df2abdc6ad050955e602c80aaaaef18cc11b50fba1f6120aabac47121c555ce31981b3046d55c635a875caadf1adc3ae552d88e24472806c2a5201938aea9683c49c4f389c70882a51c5555b630185f50ad9546ea8d8dfd1eb60a6c7c455678f222192a48d10d09013f9e30b95669fab18b4a4783830ef9384e7098fe7292238e2709ce1305360a9c7ea556b911221faab4c6170866559e0a5820eaacb016402e8326a93b068ca4e55598ece112c8f882ff0bee0e043be436f88960dbcaac4e139c260a3c712455182961542a19c74f030250caab1c44121f950a62359429296d55867b6839d1f1d557e73482a11c45532623594c8aabb38c472082951cd1556e1a983c0a1671c0c859555985ea10aaaabc23300c2438a10bc0ab2a8a00bc10b5555915622dc69e55519eb23aa41888f7aaa971e242495549861a3f2aaa2c02d0155550eaa08bcb05562f6aaa0cbc71a5e0abc69f553ba36a48241815539805a02b2a98cd651b760abc5f6552d8d6e018c140552780b2549c055552b8d521d72a93c00b0219548e921805b0155547e2358d3d032250a2a8ed51d05460a5c7a1551d9bf20a2c6fb551baa360a6414b8e04aa373d8c1578df89fbf405471882a31fbd544e02d81bca9930b4c193912f01e61bf4a648226a9d3017414154e78ed21992a6ac2cf058e017445e54cd805e0e42a64d0d3296d52be2a6876ea1ff11dc87f533d8f2e4cf2a4cd30f0f9a09f403385aaa90f11641eb84808757062c3a983aaa90310d43b7547b8ec63382a35c74f1935519e3c88f8ea8bf1e442278496a8970f9c5ea5449889e521a8b1c05322c5511e02c806103e9510622e921ca87b45f44615437a29a16aaa1ac1a5096e16aaa19cc9b2853434c11254239936512c112541d8be21804292541b8fb60d0c4168482a827117ca0950eba96e43ac11354158c1a43e216bc76b05ae10aaa09c8ab116a3216642917ca5d30674974540b80b202ba077c0ef042d4fc60cb9492a7d7091c16353e983fa07dc02d80aea7c7174429d9232a7a7081c1aa90fea64f186422093d3041d119e085932682db05b4a7340f581ea119c11353d38f5243ca9e2d0e3017a495a9d8cb9d0b6a2e529d2d0e30186495a9cac743071d4e160ad816d00294e0e8868482a6cf435c2415351872233c42b8534fa1ae089a996d50904654c9e0848014a63b055c00a53158466441c0de53038f263e02391c3570e454c061c6838f25cf00ec12c52df86aa005296bcbcd07254aee0b59206a523056c00a4a79868a0d0c53c528ba6ee10aa940c037243149de8868484a4eb0d5c2154229832208a23b0c65d0cb21d828f8c44b23e1495e11990e3249f0184088524b802606f291fc05d04f94416169844b022e441417e5221889a308a90ec0f7044d2c161a18b04a40f12942ed8570a3fb337c88051f185fe47a61b7842a993f189c64f518185ae4fa28bec835090145ae23a842a9a1f11346875169832208928aac2d9186544de30c94dea247058c226821e9da311342434ec785a60bfa762c29f23d137860139422987b11bc61e43ad89920eb2605c4d9181526b626a89ac8fdb0a4c3f64ddf8092504a6e1c69925cd36d602495449b5f133caa14da1804654e26cdc2a1286d365615a93d28b97134c2e54d8f801648825e4c693179136263359546919719e44654d7d8a7653526bcc01b2a55234e08e91548933234c24c4d75887251aa038c01900e135be14c94289ad71364980423d804e08f26b3c2a128151b9e15386e69a9300a492b4d43809e49da3eac1c70fa934f6232945e985311046144c0380be300a69cc02b27d534d602b94409a5b1a34a8948598c2a2162694c4d52501347601493509a2f1ac4a0a4d1383c250f2687c62728cd342e2cb917c85ef00dc17b44dd80d21372683c2952659340e02a924e99ff11c495f48618406218260dc44704351486344852086ef0ddc60d4cf1807e4e52676c449295d338e31694c88a0f0b042834cd180d648fa65bc03f243932a623894f6994b18c42ec864c993f121c10e80bd02dd326e2358780992f110430c87db21b6083ca4090f2992718540a58441041d32361369214991318aca744c85a1aa22dc112839f0f011f7e22887de98d70394a6d4c118c2618ea607cc11181e182a629c2270fd20492627c44d0435312605c80211b8531160c48224988316e431f4c3da226123a61dc63b186f466c3c04c3388e65122618c19f08ea0f02616c329065a02f4a3d4c298c320842611c62b0439125e37c84968a4300dc17d825c8a27) (ReplayFast.packedGroup 6 0x393472a8e5e8983196426045f38c0217cc2b75697889e1df2542ca85118130de61b863cad2b29fc1a18910ad27105c206838cad23117c8d2568f827605daaa0c62d0ef94246848954086ab00341aa815f2b294d4e29f9352acf301f40ed55439bf63ddc14d8f58a4070d5c901516b840a45aa848d54305520ab46ac50818866084283dd07b2102132c8484e558992395283dc4d109ae41ea512d4f1138123be51288ef068a59e2481c435219123be48188eea767150c9d9568dad1a279419e89e0ad1b0d0c19b89f0ad17069caad56898d0212b27eac44f1fa92dce308860f16e52dde3a98b76a1af435c9485687886610c44f5568594c216cc532500b8c26183c4eb4fe5889e54143be4fd9873a2a8a714cfe520160a3471b4e199fb238a41448e189fb30a7c1498fd8ad075384a94561787e605acb0b56818f56088ab3fc24d0081038e0718014a6a70d549a9567d8d1213b29d9c355276559ee22e8482acf323c419f8a24a4071ce49015651aca216e42e18b86acef33c42b683890ad54de69bc88d8942b1844309860f14294c7601a931caceb3ebc34b8fa0ace7105c2068392ace300bc98e80b0acdf00bc1c9565b94b2596c5174dd1823e04746e854e1886610c421a89eca69f017c01880aea3d31f8c1124feba9c208927edc45d269d3f5e018940a9c4f0de48f4493d95c224f4a7889fe9c37014c43b4e159c363f5c70a828f054e389a7ebce1b055e0a647134e159c2a0a6c7eb4e1b9c363f6c14582a31c4d3f6e809828d1c8d386e7f58fdb052e386ab36c9830b862adab35c597046559563458742936f244c4db85b31365593620f84110725543eb2a8b76a7d719842a24b838b7e170c5c152df834217542d34a1f80c2018caad49038686287a19cc3391205406e96f842a9ecf0fcc9f54acf861e0c2c7b34a85905218f2539d50f12a9240e542964d120629ca542cacf150a0d044934a6f861e0c2c80d433994de0ce2b34c6610cb21d0a87dc43521f65202b33c9730b7e2982b32c0e51845598e22e96618c7a1f8c1134a25944a28dc1a088f4acbf0a5469a565d80320484a01565b87aa2942b2cc9a90b7e2dc2b2bd2a5044d240e1998337120559562d98b70aca71174a715651936e16dc4d7564f871e1c5c9cad57f2729244e2dc85bf17210ce619c8913067e23fa537c343067a0d145374923886210d4491524b801e492a19cc335067223f2b26c33b0666245a875c8b721aa0b4c23990eaac970044004817c86270ccc1688312ac371c94b0d564986a2587ab23c1a304ee0f1ab22d143119935ae60991ed1ad5590e34687449afb189c6be4bf1803e2fc2b20c0890fe209020dbc0610371004e00981b6ac7f39fc6fd811b1d510b7600582dcac7b002c004810eaa27570ca89410d806202aa009c01300220432b1dc2c7058a02a4368563986ca0d8c788563787e6093404f82c4843309f491f806703e5058631581610431576e0cc95daac6b0fac05a563383220ea2b18c1a500b207ea996c633265903be22880eeab9b111423795ccac5f0f645bc562d85364042b15c63324b1573e23995ceac535144a559227196e5134ad5562784763d12b12c31120210db6217836c843303ac10c5623886a1dc2b10c53b22b5474e35a91d2ac3f0b4421b879cac3b13f4963561b82860db2b0cc00b002605ea88dc0f3223550ce239826d08d63234a1983c2ac170ac417e42498492582ab0bc5db216d5856229842aac1b188cb068524ac271a2c3a4561180260044088560f89560102b06c4a50a69582e07682fc8e431c842a1835cac13114c37c95c12221581e1ad83c2a99309b423994c886d70d441b5560584da11cc897543d88be50f2b01c4e701595806af98782abff53dc3af55fd9f023af408f8e0eabf7435445b90eaabf31bf43bf55f78f125212070c46d01c1125e22984968f53185c3d48858abe71104af955f587b652446ba556baad61bbaaf9c8bb118657c687e917c96631c0c598511f88e2447aaf7c18b075157b62388445092557ae86a88b72b6252dc07995eaa23706043a786fd223557ae37e8330abd311bc07055e78e2e1d72af2c6ab0cc955ce20783c4a65711d4ab95283806a4cac94155e38e2e53fc3ae55e184da446a99bc057266e34d2999c47304da0fa4af087eb1182326ca5b874f0dfa4ccaaf0c3e908d656c411280f303025776aee8c32abbf03dcad855dd883e323287ec44121f9576e1ac8c8c81870c740614e2b806a48621d4c4650ea60ea469e46dd8d0a1b72618d4fb033e38ac61855d18d125742aecc277064d575e1ac842aabab0b4c88b82ff006e574e341825aaba300c412d55cfa1aa22dca11841f21d55736169912711761f9487555cb8d060c0287ec7db21b643f41b390f28c2f10e430b8151041d44ce30c81512265572622c8480a24f110430c87db21b6449a875c46b21d545a62319168ab8f19643a251279852449c3b84813807e23da3f3c8130fcd5716237848eab87003400880aaab830c0c17f95bf806e4f02adec03b23612e7601b803507151cce5b1875317391cbe28c8f828ca31ccc328872eab7700240bb55b9871e00ec1c655b7865a0ca40319200ab6b11ac11255b3889e1cfc312877cab6311ac11355af88ee124aad6c4ab02e6456a10bc477042d56ae31185250c0215ca865c4772195085e10b810b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3e334866b2dc25b5a275c2c11999029e16080a70e1e13ac6c5470f814e0b0414396f10e160acc68c8d3f239a015c69a927b23ee498c18383972dea15dc9338db089d7029c16082872de21c2c15e8d590566346469f84eb19421da43878c4b0616013c6a18263011a1a441cb96f91b6d1c3e16082b3057a029c69f82872de21c2c6ac8d1909d632840188427083a5bcc194870e89d71dac02992a90736498c348826323f236c2053d6f1239a1c2c15e82b3050e1dac20e84231972597c43e914f014e0f049b686991a0e13ac68d87690bfa180c6488c2b193a016441d8cad2dba32642d380570eca498c3578ca6adbb1dac30384290bfa17d435a91d32dd21a243468c9519465b74655483b993a17f4301874f073a20ec2d4826519320c349ad8ca689d7341c34c96f7192230acb7d8cad073a49ec1328c99061a13aca188ca6adf70f2464c80571a6a47dc93183070aee499c65356f78d321dac68dc0532552494413392631abe358c1838c5e814f0a1c15982bd1972597c43e914f014e1a4434c8d1b2dd5029e14396f119721c2c3b480a726da09a41cb96f52dee1ad4b7cc5a30ec95bde8e682870e16498c134839704ce0c1c3af876b0aee12ccb7b56f5857a32f414396f10e16023466e536d856632d268dc423083a0acc15e8d1b078600c43b587690bea180cb7486651a1a1a341278d231a3a318c53a81df026e16549b64d1b8ed6181c21485fd0bea1ad41e491d32dd23454344868d1a1a346cb6e8d22814f029c8cc96f4adef317c6c856f585665bd2053c2b3014e5bd6662805719692c4e6aa80571a11029e15982bd014e2c4c65a56f389ce50c2589ccbd073a3372387c05b025a139c08980ad29ee4e2a053c423083a0acc15e83c32de232e4385876b084e029c193870f1626341c1868ce718a12c4e3b58c35061e339c68f470f89ce2c4a053c2b3050e5bc438580a704ca32d2053c2b319721dac18380a71a4e0c346738dc4814f0acc65a82b3057a5bc465c830d060e108c20e83c300b6226cb7980a9014e1dac3b48111249615dc25a87550cca1c3c389868d1b815bce15982bd084610741e18b54a78713ac9e156f185660b04143887b2de234fc68286990d8e49a43368d410a2e34cab78c2c105660a1c15e887b2cbe3332b77c6590eb55ba63b587690d1e1992b6ec6710a92126ab2fc76b0c0e1da421485fd0bea597c97d868f23a6199434886b12dba42f4b71d1932647145c6de52fb8ed64bec6a892f51b02357a97dc76b0ed24bec33286910d624c8c8c98d76adbf36f497a8d72a5f71a2434696df0d324bec69156dfa17a4c1c6df565fadbe5b8cb758115060e5bbcb749307217a597c6c68d691b2635bc6c389051b31597e98390bd2cbe200c42591f70aee5bc46b98d7b0ed61c146c186af120a35fc41d8d6cade3015c98390bd0cda35bc45c92c91f8e369c6e789051b915bbe3b38d652ddb437c3c456eb8d2e1a6468856e99a225b1c68656e38ed61da434786650d221abcb718d09217a5b9e28b8d1aadc75b8cb6e90bd2dca20ec28b8d8cadcb145c7e356dd9ac6551c33496dcadc75b8c6ab8d6324aa36246b056e3a17a4c1cb6d92552dc3145c6df56dfadbe464c6c856df8d2e464c6af90bd1b7a5b1c28b8d76adbb145c6ad56db8a2e367ab6cccb51972341c61756d78cda19ac6bd56d58a5e50123bcc4490ef15b4e02e82b7015d5b4614a805723c95b3e1768240ad9b221468356cb80ba00c415980aead93191ca0056c78cda132490f56c58af21a843aa51e58d3247927a1d585054e0a6c7a1564188ba4692adfc0f72cc53d6e3188471046522b600f86730941224e33d88ac848b009c33c824490f30bb414f964090bb0e04adf481b8bbe151c24d4655a72615ec32a85c90e62224c42e457580b600bc2ba481987360f8440c881b0e1621e240dc81b1032224c3858f5a8843108420d83c08b3f167ca3851b78caa1cc23ffcd4328321ef43ff4fdfa36e49ea404cfdf052e0a2c711434990120d22b61c05901594bc600c829325e11f0600e87c0ad8301241498086a3ef1a948fb5521804a548496c4f5b8e6219549544f479e8e3d6c1468dfc950b2a14a4d519b8c7a466c64d56bf8c5e520aa5dd64b29755af62328c36ad77188c2b548ad915a128aaddc0112b755ae60738300a287450c251532d88e24cb2b5bc18708c63faa3bcc7870ef1438630d85cd21c157be1a895eea8fb0d4c1f3947cad6b11149bf56b38c2623aab58d1a10c7d5abe1e7847ead5b1aac25d56aba33618fab54c6f50e761df242ac8590e5a2152b53c439041d307e1538c1e9b5f00746d74d8f8406363a114c4630451576e1f695daa7e305649f8546f88d251ba652c61b1949232e01388ca8cc719fc331550d8872543268bc0691a2d5a9621281170dd6104c18140bb80ae02ea3fdc0570ff54d560309354831b01340c6478588ca1e1254ec1811539064e02b81929c53129c9a980149c33386471456a392c616e44ec519da33a18eab50c98f0b722c0a96dc5c325b55a7e21f876ead3b10f4108569b881a0f12b4cc19902814ece0ab93b2a1a3325c614841f21a12da62d98b68801f003c00480f0a3d347a431e563f8d72199273bc8690c793746b1f8dd11bb2048473b4e45a2ce1692721ce430992391272fd069099641ba726d07b1c99395621991a49c9b) (ReplayFast.packedGroup 6 0xefc3b252a18aee1da468192a11afd31ee660828718f61344a16536d8ed24a8263dc4d10d2e31ea950c6b70eb54a3e01d94089b9f1da46e7524f90fa1b22127c24f1969439e3b49570849f029c1278bbaa18b132468e4dcf8d6a164c3ad4c2585f6564a247c66d09ae4a3a127c24f0e1621ec8738699091e0a1c9918c2518be1b0a612c48f2646093c385887b21ce1a64b6b82870d85093e02490e7091e0a1c61284c509ae13449918dcf049e091c1f790c51a6635a4931924ea18b317c60983070a2e597c34c876b0c0e10a42fe85f51a6e351c6a091d3258e352c6a2871318ce1b7c8624dcfa542373c69952a1a4c6373c6b4924fa58e35da6e7ccb719cf109c20a8dce98bf19a433596e0984b123c3b48767249e439c612936d281e0124143848f21ce309465c88830f664bc443d91cd24c6341c34c8269072e304c1838d77187e302405e8c5f24a232540308ce71ad247dc950857702324a34043801b18d9339e3b58ce698bf35dc3b58c5f1afd503e8738c2526da4e56a17887ca6db5b5c143942aa6471da43b3924e984b309465c524f8702590a612c2870092498c8738d072dd2304c183932311061ecc978936d0d621abc6128c431b2e3034928812b017a493c64c4c25add20a1c87386990092498c991887b11061ecc978936d0d5e473413491f70a321d4c612536d8a323072991c2870092498cb7490e7091e0afc6e1936d0d5e4c8a9b6cdc30092498cb7493230d625ba46098307022a1aea963c76b084e107435891c7a862471a873c48f057e33326e7c51919e52d865b0851918292d862138415019233ca59cc7690eb61d742bb839724d5123e24780a70599123e9638d651672029c20a85fd083a108c3018683263e226435486cd0d4e0f0c5b08dcf0b4a064c2478cbd21ce26bc5aa83d716d5439e3b484150ece108c2e881e32729373e0c98b55170e1d4c6e74cbda1ce2daa5b0c423083a0f0c341931f16c250149b68cbd1b2d4db62678193084e10542118dab24f2157c28b8519071e0c0c65b4b6183262d846cc526ba4d647da963d2c71aca029c5ed868309d62f0c5e38427083a108c35486a707862fa4194936d17c14c7e3b587692bc94c4e3b58607085217f42fa8d7f23a635a26b2c1931ac94b1e05386bd0599499eb738d0c9173012445c523b8ed636028fcc4d7281d3206024876b0ed25ba433286670d1a32048fc92670eca164c91d526790ee32b291dc7690bfa180c3ae85a8a3f332043b48ca11b6e35c46d981cb0eca007c04485930f5e346e6ce914f1a5132063b48c811b6e35c43b284d50b263672640c76909b2135c6bf87f91ad9319e33486c29673108c20e83c1014e109c2fe8603059a03bc59c86a70d560ca42d78c671ac6349c6a58cad1b8a0e6c9334c67883a108c1e08c67190232f6213841d065234dc688936d1b213206213841d065232046458d1f073e16049894c81873a32046538b19061a323a640c39d0b022d7a633c427083a0ca421183c11a5e34246488d551abe31661d38581258d2d866c184cb17d92ce605382cd11331a0c275c76b29cd064e20a841d0ece12343c540ef8ed254aa053c28705660af405384c509d647e407794530326108c20e83c10bfa180c394c5a70ebd0f266ab84cd1aa9064e26283c903265ba4a0292550ac21ca46aa8d1116c23262394c3c90326158492a870f0d5e5bac211841d07821d7c2bb85d10e5234146978c672476323a394d6eb110a1054211838f11321ca46458c631a46071c1b3899a913334246af8b1324c51ca602b8871191e498c6534193884610741e08193099232546868d51073634cc68684270ed21074892832924ce35da0c9d6eb1aaa344464c8d69263e4c12077d1f909d6029c26282bd05660a1c20a841d0ece32f468d80ef03263664325848d0f1d064e2648cc081df17f430185af00621054211868f280a49542a38561071e097407781931ac6349c6568c810faa37220c9c41508460e3cb75841d07821ca46848c911aaa31a46b083a70b0204d40c98b390292280a394d6eb0e52322c6888c631a460e7c2c0836716711ca61ce87291956316464c866b06ce1c4c44c927a8e534c1440088250e5216045b0cd930faa31c2394c39d0ece48ec5b08b390eaa1ca463f4d1b8bfa180c2d796eb084610741e08c2b1a36361c6aa8d111932365c1cd857d16bd32f68fc80a7098a17f43018cbd2de316a499d52c7861a2c5a65ec05f23f213ac05384c5056600c414384270c0e17f420e84230c0654d41948cbd258e050411980150226031c28c8cdd2db2330434a931f8e1619b498f56dd8ba64cea65ec2b30846107415e91f90782029420a841d091a32f44dd92e396ca0f5c5bd51f9814e13148fc92e32db716549c552e3814e13148fc92e300b613ac15e82b32db61314b7884d3227a5b72b78c423083a0f0c68a8d571b4e0e745b256dd884e10741948423078635fc6868d511a664db46bb56db884e0acc20e91f92dd21ac419482bd082a145c28c848d060632e4b2fcb09166a0cd45bd536d873a499e1868b18a3f30af405384eb23f220ee41d8cc4a3f313140189267280a47242b091f8a4cf33042648cc4a3f300c4213841508461a3c92a838f04ba039c6794d1b899a34546ab8da72db6015c0468669110930ae61584c9099a35b2615cd8709a635a241dc4cd1991)) (q (ReplayFast.packedGroup 6 0x13ec354856b17ae16945f488918a9215e45c847958d06029c3b48767282e4f642c9d56d0e85086610c84c50793029c36c439b8c96093e3b38788843333341278219198a13445dd4219849e13140538427082a00c410c83c92ba60954409825b0d12164c6c58c2b073602cc35fc12f06050e6e02e805b1932344402c8c430bfa1074211808f03e20e6c6aa4593814e0f2440980312ba6086402c805b00ba13142c9812f0166330420e8427064e13242638d3f189634646ce830b03e21cc21e4c24f098a029c2138415079202cc0978cc50d7e13246608cf319e11afe127821900b2017402d83c9014e1314059812f198a109c20a86bf1942141c1818517192a131c9ec8c9c8d7f32d4662841d084e0c9c3b587690bfa108c30186bf189630e434186650d521a9c1e585af18aa316462846bf998a1dac3b48ccd0d06199435388908793107410c80590bfa016c11b805d049e1dac21387690846023c35f8c431a2232641e48d8b0d0619941938d370d520c2c1e58d97074e249407b8a428793086402d824f1932017468880591886023c05385fd083a108c1cd8d5503e20f221cdc237079a0a641cd83c1120203dc51146bf8432070c1af805b00ba1afc26684c914de0f345b08b17082a108c64e879519292d8620a84231a2a34343cac1ed0f292c5e1cd82991fbd29be20a8423079207c40f68d510f2b49541c743c9849e13142fa860318560f24a0284950f291afe10c80590d7e33343538c2f112314ac66947319942346420e842322be356235fc41d084e086402c805d064e023c053876b0ed2199434182531a7e447419c4219898a029c01880af084e181c10c8521a7a2309210cc0a70062131405881c3015e093c3b584270c0e1da420a85fd083a17d42118603002a04cc29093d1025a164c1af9671028207940cc95a92afe561c18186650432145c61587311b0e367469d8c0f1ada311c6ab8d150d4e29bc01280b90d7d1cc63988d11181a310c6b48c71009e152c6244731898e302461f8d0d1a6631b46a8802101720c2c35fc291266d093e262824f162e029c018805f01624d3c2138607180604b406380150b264ecc99d4593814e109c20a825504b61a241814521a4924b4c0a0424f8a421d8c1278d710ec6029c5b08cf0849f148426284d90d7e093c156829b0b26497468645938d1e0bec682455f80d654d2127c0a70ed6181c21485fd0bea093c678868f10265ba4a0282df05f6474c1af86910d62151c2c98baf1b4637142af8dc10e261cc4448870b24a245ec6534bafadd21a4436180a719e20b7c43e887b110e1c2c95385fd0bea1dac30384290d1e474c28b8fc71b3e49448bd8ca28b27499c68f86df2ad6319a127c0a71ada2ebc6bd824f1a1a45340358cd1072e44f42bb85931aee35fc34986c30e264dea127c69900921b0c43d870b04d20e5c8bd824f192a0e9c6bf4baf895e029c3b58607085217f420e85f508461a3499182fb23a64c4c1e18d511fb2343235fc521098a1dac30384290bfa17d433386bf0cd20bec8e99267175e24166b696d71ae624146c14baf814e10742118813280a317c1c0855f0786355c7ec8da6962f14845e7884b814e339c67845218ed6109c3038769085217f420e85f50846212c33684d717ee0bec8e986650d221ac4290804300d2019402f84b9176e0f2c1988baf17862fa45f083a706222c5c13586ff0ea24b92290c84b09ae2fdc17d84c509a630145e187690ed6199435885fd0bea181c21491d317d22f5c053841d084645ec5db83cb074e2f845e18427083a0ca45e382950a4130163b4876b0cca1ac417d80a7084e181c211860300624d3c12c82df180a49249698141002a0354612c12d018d301608c8da3025a311c69d8d15052a013c8cb4bf79096134c26b84c50caf1a3434486590cda0e549dd804300d201ac02f8bb717862f5c5ee8be5175e1a649638be10dbe0c4432b8dcf17d1195e38983a70cae2016402826a9507029c2138607082a300c05880c7060600549d9825490971d8c666481d86be02c40e184270c0e108c301812d025e312c60a80c7009e0054b388133028231dc62492490a9636723b1c683263d14861868a82849f1da435a87f8842b453467d8cd0814f093c05384c524ba1d8a053c215014e093c15a82870a411d9602381cb23f1148666693950d91085666082150a42093a3b1c215198914863478cc505f71dac3b4963e814f029c5dd42758ed61d9cac982fb175600949fd4215814e2eec10a824f056a3332139c415083a192c2468762842b093c143876b0ed21a5c26882150d1e470c13992692dc509ce290824f042a5ba413a8273050e32e4268869710f6473462b857711061ecc0258765003214645fd47658112021c0e181d10396048428c8bf3103a2fda290c24f042a0ac469785190a2e3014b2e8d5a842b093c1588d6509a20a1c10a801f11425b1a10acc7b1af608540e181d703a2072c6b68c6d192a158c8b8421598f635ec69984d10d2e012c1438521042a315a290c84d10961ed4441808900e242f400d8c091ae631b41c48520842b15dc63d8d7b0d1a093c69984d10d2e012c14392a1192a1d946bf92991ada50246048c2511061ecc044801b18da0e2410a4c258ed61d9c85e8c251ae5502626887690032048403894030f6635cc44191932a9a35da3b2c7690d6e) (q (ReplayFast.packedGroup 6 0x15ec2d384eb0002086434b87071a1234342a4827280ab000c02a87071a120aac682470785320a54697405580aa322c14a8c8e80ab00c40538427083a4e440968327022a201461a852b1a3d000e00086970b62180c2fa856b0432029c001805525fe212441287070a9215346bf8c6d0e265b141cb839f29d2354432c88f28e0f15ec2fe84af0b62180c2d28b9080ab17f425780010b62180c2fa856b0006169401880a7084e107402a86b7195a15e427546b780ba4e441da812d0b8b561c91f44eb8ece2e845c8872d0a9215345a3837f18d9015600085b10c0617d42b5800309d60aac02a44eb8bfa12bc2d886030b4a358c4488d5080ab2d846a540038d2e000410c80a7264a459c00192ff0b89000e05386b729d20e5c30184af0bfa00042d891670b4e4c943a782190ece211c424914f0fa6217c38380550e4e152492f800309d51c9e3ca8d508e0f029c8b393250b8b32441558c8e89d715ec2e28b93032a18448cd4273839e4e4a000c21909d61c1c0008b1704e635b46ab8bb71aae369c3358697095e1da42fe8603260e21f443d914f0e164734862954f18e62f5c55c8057260a0c148fb8c9d0e2b0e5c2bb8a7484e72c5c00082190e2a13f4139872717da19ac34b930710fa453caa78d828e4f1c5427e870707924242293c5270bd909ce38382728e2b2c5c00084eb04321d9c670864b17122e3c33586970c2218e44338869116e436c3c0877f080610243b886df179221ec29385ed0e2a1e5a000cb17000219b4334890480032c4c43e887b229e2ebc66b91cd09d61a343938001179635fa607c04b003607440444bcb8e161dac3b486650d6e1abc6868d7710371c0c69a4001814e505c346869704321da43b387430a8e12842478001002e00a401284b304b22ecc5f9857709fa2f3440d85d918492c4e5d786970e0e086460786c70e4f029ca0b868d0d2e1c1c27582190ed21d9c60c8d631aa231a401487430a8e128441c91cd0e4e342c9b68c910aee015425947278d2e12bc10c80a7083a108c5898d0909660a6c2bb8bcb0ebe1c9c1e04c19855632e2607c2191ac21b1c602c2ab1a8d1c1e60793230e0e0e6c6e54a6f852a351a383c4eb0e0e3372426c7690d6e0edc3ae4805852a32e2383cc0f079208643b5876907363064602869714de1d6c3ae85770b2e0e5c1db8c3f00ae30e48fb8707109a0c1c4024c3f9a1a318c6458d1d00aa1b2a537cc0f07361adc69586af181e4c8c10c83c9073630646028c39072e1d7c2bb8a6f23ed30e66079323073630fc61c4a6f94de211a61fc7fd14df453c5374c3980ae303c99196d70d2e086493d826b05361b0443e914f18722e2c68e84fd179d30e63818c7c980b35c463b8d1d10721c2c8e68c390d221adc3578d191b62015c8fb8577180a1d7a61cc7690eb61d742bb83b723ee346260cc3c90432029c479837f03de513432c868907fa0edc6128c1917b6346459c82931a7d309627e86bf016530665f68d2b05362ce2607c4eb079212bc10c80a70ed217f43018d9d1ada369c34b93231b4a303c63988f30cb21d6c902875c981f12bc3b486030bfa47bc68a80571a3a20e438591cd23ee15dc964875f1b4630161cb870304d52ae68f78d14951f2ae4557872d151d2fde018837f03d6570c0bd4be98cda1b0443e914f09352ede1558d3a975f36942c9c68d0b252e16a908c14962f0f246664795855634ca275c4eb07363322393c03109fa4922275c4eb079208643b58dbb1b8e360c3368d4f022a1c1418386b32da234aa275c3c909d6196439387951b5608640538b1726462e2c56384fd2a612c5e35083c90432029cb6b8b8b158e1b0427e887d2a62453c4798a6f9b96360c8628c8291e700ec9fa479584321d9cb76472787921c9c6ce44eb8ed61da427586648e4f0e6c6dd44eb879213ac34686890cce1a8410c84150bea1c9c6d68d731b7e1b0443e887b229e47348628d030a5631e46518c4d0076078c09b8061002a02f460c80250942151c10e91b08e4f1b7c1e484eb0d1a199c35082190f2a0e6c3b38b8b174e173c5cb8dbb1b961c9c99e47958d1a199c27583c904321d9c3ca88f31b751e5636f86a10d8221ec8e687970e261d445c28c5709fa2f92275c6a1079208646ce8d6d0cda13ac344868d1b3e369436f871326790f261e484fb0f2a1a0c2578219014e1dac3b485fd083a17d4211860314de1d3c2d285930ad62d845d78d6d1b4a2c5c63993f71aae0aa456187530cca2a8c35683c2962f153c68e8839239a340c64e8b1715792ebe1e484fb14de1e54341859316c217f425786030e9e169410c80a70af24a644238849229e217c5db8baf1a524b3c6a893f718d92ebe053879514de17f425783c909f6180c3a785a50d06164c5b08579176e4a64423914f043235ec6b08baf27ee152c63f4bb785522b0a5d7c01f09392d8630185f50ad617f4257874f0b4a34cc69d88911a8d2c5e14982a91a2a46546ab4a6f879213ec3ca821914de12bc3b485fd0c0634cc6bf86a923de2c5c6864a6f8d06029c95a8a6e962f0a4c59c4a6f879213ec30185f50d06164c2b58795014e352c6d38dc90a9213ac3568abb0526349a2c9c0a70ed21d9ca0b859294873704a0b8c7c944731e4a0b8dbe8f2b1e54480c4ff07911afe21384150d7d1e5634184af014e17f42fa8603179e1e545f286d90da6) (ReplayFast.packedGroup 6 0x6563b18055247636c46b8801f000a19cc10c80a7084e107469f9521182a00dc10583b724de1ae48a6806b05f60cb461684c3072e12fc346812b240204cc2bb81ad09c636cc1108ca11b3a011c0ca92ad1a510ede6ac8d3f1b62109c20e8d1906521a7c186873123c645ec0eb8d9c8417015410587631a7e48ec6d88d710432029c213841d26460f246d98d19065201241869263150e1ff42718d1a84171d8c69f806f21220a4c1e48d1880ab000402a820b1ad248ec6bb420b80aa082c0008cc50ed60e7c6c08be0873f139c9948cd284171af4000821900de082c1db9323073e364c2fa86031b0e140c2b594d6876f000403786bd0432029c6aa82af073e140c55a439f87363662105c055000a0864053820b264648ec6e0801f0cd20e7c68f88a11b850e7e8a68397076e371434a87130d82302c43d8da31136138c3aa857719a1085614d804923c9082e02a80050cd2082c27184eb09c61af410c80a7083a108c6af82af098245d410a83c1194e347c54c839f1901130635c86b51a3e22e46e2420b80de015435e8219014e424426086990d2a195c8a786c911061ecc1058d571a2a369c3b291671939195e35e806f2122086492744c18d7a01bc8488005043213048a7887d24d1130635e806f2122001433482190ed61b1444187b3041636046d1420b8432007c6948837098236d41058cd680ab015465c420b814e1a34a0b820a8983029c6a88d571ac220dca0b8c68819b00c437e8219014e109c2fe841d2d96502c0578d1118860cc402d8311125208dc07b8a4480ab001437580a700aa0334018805f09ce4d3c09686bf1506130412c40cd80aa1a4c00286fd0cd208640538427083a03345e782ad0d8a21ec44088830e161f4442f87b30b6a343493786b9229a01ac17d83c9072e12fc261868d1aa2138c2bb8d7b1ada4b3c0eb8c6d00e2494c01d8c09192a04dc61645b5861a304a1e4c0a70bfa180c35c914d00d6501c1db84bf0986138c2d440cd80aa1a4c00286690432029ca9080cd07922eac42e8be526e21a4c10c80a71a3a2ecc47985b50a922fa22dacbd709c6195a1e4c2190cd2548434986eb014e0ab497a887d229e22b42a383c910ba335c10c8c0b1a3a317410c80a70ece0dfc54784e319910f2610c80a7084e10541818d2d184234745f9837f2899033606682190d7a424497a887d229e0014334849a819b086435e909125ea21f48a78055014e109c20e83c9019a138c5eb88370a922ecca0b8be48793086448c420b85f6318a066c6fd0e0649741948a8680ab00046624005800201546b48d8d014e00145e9967d05be2f3460680250b6a362c69b82190ece4fec41e87bd2832310c0968fd70a5e1e246cc4005814e2f3460680250b6a362c69b82190ed60ab4090800525ea36445fe8d1127f6479cb6040058cda029c5e68c0d004a086443e8883229e1eec3d983c9094201c404382df0a8e070c0028047019a3264105814b2b7a31c22dacd37014e2f34606868904321dac3b4890117a616d468886ad0cc916d6090876b05260124b6087ad0e16498c4a38d9080ab0864053876b0ed21d8c02a8d711b5a2f343448c1505f6199469f80251a321a443588db1061a164c5ed803100be139c9a7881d04b5164e149812100924f7cb6040558ed6360402a44eba4ba4b1a214d25f227246e202ac05508520bec344925d09ce13aa214ccb904eb0a5465a405580aa09d21e4c219014e52cc00b93fa84eb08640538427083a35cc6bb8d330d120bec6868329061a42d4543804909ce2f3a02ac2190ed6181c21485fd0bea015413a96df25ea1a2417d91d325f637149918d891b8109d6336821925e6351202ac87b0e1621f48a78219014e1dac30384290bfa17d402a8dbd179a1a2460e82fb23a6009468f8dc524a2329c8bd8da3106e497c521405590fa453c3368219014e1a4c55a84e309ce0154aa7827480ab029c6cf8bdd106e302c5114003804a127a000c0010b62164c58b8697000600042d883c9095e086405387690bea1d9c301856b2dae1c9c6bd86c710f6220438591cd00e64bfc64a87070a9a31b402a8503179e2a3c94c8c5706be0dfc6bf85770b6a35445e583e10cb24aaa383cd7b0b62180c2fa856b0432029c20a8423155e140c018805518da1d2c3838d508e97109c20e86b7272204b4b6c4727962e000c00083ad0b62180c2fa856b0d2e086439385490a962f9463f8055237232ac43d91cd25fd1c9e00085b10c0617d42b58003014e2af2383c38f06ce2a42001c0010b620f242578219014e1da43b380030a061c1c6b88bdb00961c9c34694172ada31dc3a589ad03a6152c1c081f924e635646db829722ce3462393c3c90e0e35c400180010b6212bc28182190bea180c2b594d71b651c1e0018707179e0ab46994707879200042d88003014e1da43b390910e0e1a34a0b83812ada1d2a383c0010b62180c2fa856b0792000c25785030432535c5f282ad1a8d13ae5ee82ad1a81000e00085b10b260f240018ccc80ab016c01880a7082a17d40ef810d236204bc10e4003800216c430185f50ad600c410c80a7084e107434b96d7000635ec02a92ff195613ac35b8a6f1a4513ae00184ea80ab0864423914f1a9231fc02a84eb980a358202ac0a711e60dfc5fb86890d7e5132001c0010b62180c2fa856b095e17f400180550302)))) (q (q (ReplayFast.packedGroup 6 0x32c46178ca70695148602f93cc860b3384182839b10750c1665c84230a42331465a874f1972108c13a8ce10ed21d9c02b8ab70d6e1d4c1828b550cce1c3c1f287448d6f17f43018b8707361692290c2750002337465a85210cde19b43348cef0a2e33f2290ccc5167235743578cd2884732e40ca8ce108462eec670925d0a421364268839b1b0d148665c8ce1032a108c290884d073617160008cb119ba3314664866f25324994aa3452180020a841568bbe8847213400082b70e961adc21180b303e232c466e8cc918ba330415086951145108e21182b70e96180c5f2814100ba4f4435b884d0ed6109c30385fd083a04b4290801501361714643926f23d616bc6488c2b0c961792643c32d04f21c122e2c05d084e10742e24be580ba0adc213841d076a07949d78c87247e2f9405946b7856e1d2c02e84270c0e1074211860300664e5c35b852126e932b60008ce899570c4402791e4992332446698ccd1ace2fea653c6070bfa17d4301830b2a5d328634b8706993b00045df82ed17b9326692e82c8992b0c3400c85929923000465843318ce600ac1769518832b065415c86d8832b3384000876b084e105420e81950d5632541cd93d7245e1b643688331050e0b0c33e82ff197232746508c9909aa368c67b8d151b3e141c0248c90993300046868cef1aee32646b94ca1883a109c1988cb519a60c345924c9d80022f0c5df8be117ba326618682ed15a5325635591c699230bb48cb419599c20e6c0ca4c8f85120a7c5e1494780023414674828d178d06563b5894719c2323c66286d905861d9c2fe8415084e1dac0008c91032a107419486030b4a32642588b2c832b0004213841505fe180c2fe85a51a8a2f846d18195192a133c57a4b2d8e062cb264cc703164532560008d0105da36f2648c67d0df6147c17e4c8f8bfa180c0778c8f07720e6c2d34c8f8ed21d6e354875a991704bca9c434b823a0d2a641c02f00b6077c0564c818866184ca76821098ff14ec2e6856a973b11cc169835322024f4c10496a5173a005450f95d88d830bb436048f7807e33c49db88f686970a84175834a81c7035c0714c7d81be4bba3b2c983152e0f6c55647638eca1d8a63dc5232c261df263cc6892a992426484808a9293007c4a4808698ef00349204c73aa8631cc70282931ec531ce15682951bf131c61ec833f090931b621b845d234a31a619f8ac698c751bc86991a898bf0f9c9df4857868a12123c0c5811f411dfe1a192908b0711d40cf83e727cd149e08394fa881314e4307863910ce22dc42b87810efe160c204852698b31174a754bcd88be18445e64c558df256ca629c791092d3146309863b234230fa626d36110d1312e083847722b9311e21783db0901311621a9224988718cc4254c3f886620125f8c2a317e130e631b8790959f03cc5674c358b023dca612ced72c4a4182610c46f225d2b3e5679550983f10f47f34c1d88d6311260cc07b0682314a60acfb31f4214ac7584bf3a53e2fcc14e82a10512404a5f9cbf305164032606c1f103ca16aa605d57326fd30263399520980b11a438180f928d12ff63d3877097af109c5eb4bf788ea08ca5f9d007051e40b25f6c3eb22412fa6222911e9097041c4254be5820e561a5edcc1f1ead2f5e00082fe97a710f41778210979f0004213841505fd2f3621a91a2979706247984bc98c2610ccb204bb78c2210d4b204bb3a34212025d7c6230ae512461f18490975700049ce4b9384760cfc7f04b17962e397c7234b91873e3bd25c2c455043d2d8631594c4968f113c1c74b179c86134426b90649627132c7024ab987e202d254cc6a304d52a4631992de951f18942b64a83a21a083a537c435290d0f061a983e308da0f02522d14b0c7d290e234919c944f453c69c4a23aa3a3d1a4ebc3b71e551e563ca9042939f18bc2d349ad88e2507a494d0471fc60bc474a491988de4762482c6752d9d24061768bfe917311dca7b48ad8bde121a44dd07b099e136426a907c9133131c2668e4e912700ac449489189a6395a443cf931f42132c701487988c647a2365c6cb27f5212e23b90e290930f9cb45483d88ee08ca40ec4430925201622f84808fa31c940a193268f7b153c25147978cea21e23cad0550b023cda1d8c0290cf60a74b2284a2875f0ec41d746e5825e5512370c6e10dca0cb23bcc39d061a09923b2c14d0292275a3b1ca91139e052c4ba474b80ba4b42398c11b01051bb602386ec8e4f1c2c8e68a2704d11c1e33786c48ddb00740e582a301111b0633a888722fe1bb411f876d06be1d1235fcf4d1eea0a7c70146578c621932283cf751c06047c75844c18e7e51f21fbd4772bfd0f263428773242d000e3398002876f0edc794857d1f550ede2bd85791e5d0e7e1cf8ef10a923be21cfc54d0a963e6a17dc0b5091a11243c442198c3e1de2105c03f00024e9c1fb4001909600020cacd911b8a15e46d140cd8c6e1e22053c0490526465a02ac8f325c100160f880b08003000410c80a7000a1bac02a8195019a362c6b88bdb0ce632e46018b85073d033605386830ec62f4c27f850728ae1afc0668d90832b015400280010432029c0ca8d691b1619cc341820b27ee4c8c6388d931a3a20e436986910d4e1aa46c88d970dbe1c4c3cb420b8002029c20e84231aaa226435486ad1b2e34441e182971fb1) (ReplayFast.packedGroup 6 0x2ec26485191f3902ee744866f0d4a015c1448cd91aea383400e8da50e1622346098ebb060e04ac05e811100c23cbc39380bb01113696337887b0d8935d6337828926ae331638593cb1a0e3aea38ac6a5051204bc0968e891d760bac01187fe84d309a477d88cd27461fbc3fb8fb7239a21048fb8a810aee151c0f385e284d31a9402b84eb0ffa211c134871523ed21c67d5828910e20b0c91b8fb70b560edc55848719e5e0a247c68871144e1ff21a5c34b23da30aa653d1cd23ed2f7e0e981cd1df62ff47974aa988aa5502553c3eb0ebd2a562568a938a2a14342a9860a951b0e049e049db89aa4baa4bbc00d001206f23b5c031279d015624a82bd00a90e361508bde81b3081c06a96a4800f11cc169832704ee1dac06c915d071a32d437e8da31866039cb52842b088a001ca2e932b29f6276c5658a8d12ee36944ba49db93a6276c22f8d652d464672546c619154e2a3454a8a9308be16e48ce4aa78c32329c6ba8aa9198a2a9a6d3d50d198b452c6624da588be5802003c47305a60c9c13b8cb50ed6039cb52842b088a30cc55682d31b4630cc6d28acb08e60b4c19382770ed6036461989df08e60b4c193915d04ee32d437e845d072e50a4a5b9423118257cc3ec882b0fd630a4ab18c3f2b6202e409a8021038e0f8402680069b4b0b4c6198a2e8ed711cc169832722ba1da43b59129238532d6239840f06b20d6c06a8cb49b4711cc169832704ee1d9c2298da301aa081caeb4da388a61d9c23982d32d4a463465a438d88960e326cec43323453666219882b105a43543ed90b90392083a109c213250521de029887685f3000417c4d0d8ba234323e0c0010f81365e10290fe8f7b00a43de4899899e22626cac04925e1364e1e995ee98cf1a4c6334d9180024fe26c6c0011b29362e000939e985701246154d0581923412451c5cd114533363198ccc98ff186c63f43058a020c12260c44f09811d2e15b874a9b1307849474d878c525aa26c1c67f242d09161b482449aff00049d646f38de646026bdc4e7265133960008ce4977f00045df40bb851202ea6bbd557262921de14c8876953b097c54e436f80020dba6b8c0231d890b8615182e09adb00047134d698b8618fa6b3c45d0efd35963088aca97672ecc31d4d6388a61be4a3c4d2d9a5a3b9c18590249ac31d9cb0a4d5f879a45f26a5cd4b2a510ea61a883a8959b1c0c7e6424180462b341204d5986a258ca567cacf1ab1357602992631f9649447de4d5b9ab64044147905c9ab70a24150902086db0f3c1a8836c9ab33a9c75b830d1d51355e227916a9aab192c7c04d5183d20ffa6a7c44107aa120269fc7251a7d34261f28d089a9720ac86a88b71a81346eab08fd288a3114474280e981d2346c73e4d478c2252026a2c433292255a26a0d5b12b3a52da69fc14321c134ee45b87829a6f16fc59c4d2f8c2243ea5c2c62d17090c2645b881f06121e0a696c6fd184a0c3c1868ec88f2b0edc3ca4d2b9d22374c1468e8c910f3c1c78882951e451ca639488869a4f3d0cac28f63051a3d3a691c5791f591e763ce92609a3f10e4afa4d1b85da39fa68cc363237607548c44d158f224542688cfdb090911460748f5105d63de2074c2f105de3d1206cc47305a60cb4101845108560d641ad8c7901b203a400a4d0d8e7e4ed2685c6ab25ed3426136918a9a0b045c37592ec9a030cb4aa6832697af1be43c44b9d824a1f2431e44059132392a1c6c353173a1da40008bd7080a0e3267ec471297133ee952822499ef0acca744cf382d64382677c45d067a4d9c07a4ce988ee4afa673c1890b723faa66bc477020e08ba669c7ab2bbd33063e48124890f111c31094431982121a666c543035616a2662c5b9182133067ad8bfd19fd32e621980cb28365a723d3c60f0f4e216263cc2d318f132d6169915d18f30c9c88b8c7905f92a0e2198a83187d32c686a90b8994f117c21786192be9324627e8e0e990f1f6c86d956322061dba62ec45f1875312600e828d00924f8413442f985ea0be42154c2f8142025c00a4c2b8526498a009c013045a49c42b240d185de03425fec0bd006a43925fdc4d527f92f96871840d04392f861c88cf12b552f461a1927729bd2f0e30f863108aa121ca21950b257e08cc05e90e4975b01145d646af838a1aba5ddc06509792e1e68391ed05d11cc602280190e612ce6307863a950f558c6248c28914718bc99847798332068c071469b8d360a443bc48558d32012433782a3003a215413488a301120f4c9c6942a914719bc90748558d3219bc1519318909b04b4a05483b8cd646dc98347c180764e7a394c7291c02131c6ff472989aa133c7c8470f8c222ff235bc61510a91abe00e8047011117164558521916e51ba275c13703be00bc5e84427879e5722211c5fd0c06439c39441958ed217d43b386030e8a1d1c345856c832733840ca8192860b017415d92d284eb1ab415d94e8832b09d40ca8ccc84eb065467080011972108c13a830500de0b242908427073613ac3b587050d5e1712213c275084e10741948a870d6e1c0c68f45218736148235bc30d19a5148626c8cc8869701243e04305860a065465c842309d60d2c213841d065209d40008bc305922f841868a8a8697108c65c85fd0c06514c1a581e503e25bc21a5c427083a13ac194852100be322c0008cb517f6)) (q (ReplayFast.packedGroup 6 0x337434785ad09c2016401f884d025a143415e80ad267609040fb85a10a761594970418d804e3d540688ebb04563f0477d8cdb19ba383400d820b068e3eac0c684c509b250147db855b0a1a50045dd418d9ed638347e0818d071a1ac47e543479c1a08ac7e08efb0036145c1a38fc6871b1a64024830d2232164c3348af6841708ac7e08efb0036145c7e3820b1f560d1ea01812103a5082e0688ebb0d72063626d8394804f034475d822b1f823bec013818d09ba3f1c105887d22fe34842918e88841738347e082a1068e082c7d5434781763dac7e082a10d720d1c1c686b906461c2226ece0d01763dac7e082a1004e08e448287f722fe1ecc43e820b1f561ae41a387070d5e1a4c7978fcb0aba4bf4a1d4347898a0e52105c4d11941063605d8f6b1f820a840c6917f10fa082c1a38faa8417018c91e418d8542304a068c18d01a213cc70640d1831a13140688f5504563f04022811f1b36082c57b438d9f961a4c38343478cde1a5c361420b84563f040688f5505423bec01389050fee1ecc05d8f6b175a35e437384d91e5e3eac26e8fb6831b03447aa822b1f823bec01380bb1ed60634744820b047b49747d5418d854219bc0c6420b8d2e0a8433785231f8e545c48240d19df6034401081d38a323a22068c68f007e336c0e98e0d01a20acc02e820b047a2eaa068c22b1f823dac68387fd0f76145c28c8fc71d12047405c80d083a71a3c01f822b1f823bec66d8cdd023e0d1c0e881c503a63e347978fb7071a3dac68388030f665b0426284d1152a3eac2c6938a871b0ed4158940700ce0a0c11ecfab0d6608f21a3c347071a136c7d5438d855a2e1c7b5811f280614ac7e38cf91f950d1e1568b871ed6047c92e8fab28065b92115cefb04563aec7bf83471f56137c5da8e0d0036047c9f98f6b01760a4c7aa803f2306501403485471e5e071409a8ddf1af23e343d782bf0f964c34ae943479efe08ac75d8efb0a323a24010826984d23dac28c8e890172047427886810a2e3f1c06887bf0fee14ac7e59457050e0ad49068f5484d3146474484f10d021a9428b8fc705de1ffc1439457047b14ac7e5422b9df608ac030805900ca018c7978e0d1f563dac1a58f551efe006c09a81c50086002414983471f6e13d4a02854704d23e3415f86d72ba61a9c1af8fcb02a64f94931422b9df6336c11e8f551b223dac7bf822b05820afc7068f8d04d3006c1c685191d1204843f68268845708f47aa803f04563edc27a8f7f19b636447b591831f56015c9d582df0dbe3f2c3608519109a3a247068121232d1b0614882930d811b7e35386d68d833834002c0051f1908ae8c18fab1efe08f47aa86c11c1a336c6c88f6b05263bec0e9801b009216c43408cdd068e47742678f2f0aee02243d6870b185634d493d8fcb060e0e5c96a822b045a13c4a2b82bf0a2a14340fe8d768d8300fc16084f9109908f677d834b1ed63dfc28c93d709e23a247d586c11f6e08f470682bb0066213211ec2eb004e0a7c09081d3009637840418fcf0f5e45fc11e86631f191b061758027252a383414f812100964f5415c8f8d15120e360eb81d11f6e49e477d434b81763dfa120c4e10ba22eea074c2ed1f8d02ee0748e0d01763eac1208f9d176a3f0434c866f05120d2cb668eba869703a470680bb1f5635ec7e582411f3a145c7e386df176a00cc270805f051208e412f884d025a0e541638bf5015a4cec330865903d607942d68f2f0a76357497086c10ff909061208ebb005603a470680bb1f560a249eb8d7b1f823f2c1a587cf0fde45fc385887d1aba4bd479784d327863eda1a5c2ed05d61c9a120c02b01d238341208e89009e02ec7d582891af63f2c93187fd22fe0e32120c67b05120636175811d01720902074c0bb1f5600740748f9d0e2a3f0435587b709aa3edc8ba93d71e5e3aec1a5811f031a3a223dbc7151f8203a47ce867b003a012405d8fab1ae23a241a587b68e2b03a47ce867b009202ec7d5869909ae0cc438a91191f8e0c1c67a8fca81d3012405d8fab051203a47e08cd924c6341c7e58ebb09b650c266cc01d0ffa45fc609cd21120a2bde74485231f8d21c69eb8faa8f6f4f5c75d434b81763eac144834b071b24141c6471585121a6426b8c130e1636921a5c30b0092336c66e87ef0fee1c2c3d98267175a1a4426284d51f6e144425d851d28010636015830b05121edc05c818d0fdd03a605d8fab27ae3aec1448bb50a323834744801d05d603a4134d5371f9503a634f87fe81770a2402b80bb01d209a470684cb1f3a146474482eb024254dc8cb8fca84d303a426280bb0d4a015c14482691f3a00ac33d84c71f6e1c5491b8f8d06961ff48bf93c9120a1c9e744838d8a3e3f1a1a5c2671a864aa41838ebb1e5e016498b91c884d302ec34080e9098a015c14485170a323f1c744920d0fde1c2c93191c51f9503a605d82390696383427f82691f3a145c28c8fc7060203a457b426981760d2c70684ff0e2a12bc144887104d23e3416181e501650d2e05d86a500ae00741c68e891ae204842c9867506960c1c7e38ba91f950e3614485191f3a0e3441c8d38871b1a9402b870b24c6099c7e58307022902ee7e087270d4a0e3405d47279f821a94144823904be131426884c9099a38347ce8fb70e2a02ec0198bf51a4201643f78ebb0e16350a05dcfc11d12) (q (ReplayFast.packedGroup 6 0x4c7ce9345020232d411e84af098e16ac5588b3f04762bd2009c0191c1a008c7e08013252a3daa009cf7f00e2004c0118fc124f23edc00c8e0d09f2053c2ba83b70b563cbc05d8f5527ee3e341488a9c829f008c7e080191c1a030e160818c8047006470684f3004501c600c8e0d176a13840118fc08033030c7e081d31e5e00647d580692305006600980c31f82053c7aa93f71f1a336c01e81d31e5e36347b58297026e49e47db81d719ba133c1158ebb00c22ff48728e89018a006403891dd0f5a15dc385927b072e0704116856709e25012115c14f1eaa030c7e08cdb002600f40e98f2f1b1a3dac93c8fb7099e4fdc7c6829703ae3dfc446811f287e200a0e9c01301863f0493c8fb7029e3d549fb8f8d03ae01bc0c081fb03a63eac2d583b7115e3dac15a897d04170aa47bf41d38026030c7e09279029e3d549fb806f030207ec7db8f8d03ae1a0401e84df23064fcc2b484ad00223dac7e78547052e20641af8cb7217e05d20a7c0c31f82053c7d593f3028d053e0e9801301863f0493c8fb7099e012c00e834b1ed6053c79781cd01121ebc3d6917f239a4bfc34e8fcb04163aec1348f7e84170c8c7bf8ba9120a3f1a0a7c34b1ed6004c0618fc124f23edc8ca8f8d029e3f3c278856883a70a7c7bf414f8cf200746d7836505465082061c023098a004c27785190a2e3edc7448fc701863d541538da1038607341058f2e8187030c0a78f6a8187008c26280130d320a6c06181d30f5e1eb48bf91cd094a13bc26d85190a2e3edc7d58e891f8e4bfc9068f2f1b123d52105c137007a129428c851521ee46c20e9c023098a3dfc6ca81d281873dfc01184c51f1a0abc35e806f0026146474480c31ed60b3434c88551b2a3d543d994170455030e01184c501863eac0258d9b1eaa053e7bf82ad01863eac0258697004613140098cdb0d1e082c7c6814f1f96146474480190242500c0438fc70f66553444193071f9e33ac38d82f906420452115c883260e3f3a0a7c2ad0d2e008c2628013029e3edc0eb919310f6220c8e687b325fe14ac0388f2f01d23aea105c2b111e5053e277802281d32ff474440c389b6008a023c2ad1efd008e009803d0ad23f3c33580c3008e053c0118e0d01d23d5400e93ed22fe21f410594971f8e319c7e5822b243e3eac035913c845713642688fb70abe3eaa105c0e91eaa011c00985691f9e030c0118e0d003a4fb48bf887d0fea22541b285470ac220ec26c8fb681d3008c706814f002615a47e78047018619ac01e94050a8e158492e8fb71f5613640eb8697272646cc4d78f2f003205640b580671d12005406e8cb68047053c009803d00ba008c7aa868f280a0acc12d816b0161008e1058fb7029e011c06180130ad23f3c335822b002615a47e7836527da08fc0118e890a4603a47bf422ba2fe21f4452823c8417004c2b48fcf008e030c335803d0ac25014a4b8f7f1eaa3f1c1768365047e1fcc8bf888910fa5494377414f9ed6004c0a78561280a06361a58f54829f3dac0098047018600f47db814f09b213347068fab00be145c6bd8fc71f96319c43d887f0e1620349828f2f03be02b4645812d1d123dfc75d82ef2a65053e02386bd002615a47b586991f9e030c335803d19b63374983887710f63cbc3858137029e383402d81df002a1fec1058fab1efe341c75d850b177616842b3414f879a2adc03782cc808f030c00985691f9e19ac7c680471eaa501406885470ac20af41588fb71efe38347b584d9009250ac88c887b1102220c7e5870b10be1ecc6838d951d763a24a188bfd17be0edc2e440479f1a030c00985691f9e19ac01e814f031a0d2c7b582b71efe383400e80470ac2525c7e3890505da1fcc8bf888910fa1bbc32986c4808f053c15b8e0d003a3dfc0c680131f6e08ac7978047039a366c3cb8af6845700f409b8d1303c2019c1da81bd002a18cc105855924ba1692105c03d1b1e46c20c6c14f028e0adc1058e0c829f053c706834b1ed60634105c4d1047906360618ab6829f004c3a5814786963daa061c013050e030c7c680d11eaa0a9c1478e0d0e963daa068c68f11e5030e1438013007a0abc15282991c1a3d547b5876b0d1e50140b5825a8027004c7bf40b7a4ba3daa009c18d09e6004a013c4951f19004e1058fab04563f0405b8fb7099a004c2bb818d004e3d543478efb280a09042a380551f1a0aac0ea8ab70b920acc42d8ca71ed502de0688ebb031a009c7aa803f04563f0405b8efa802706340138f55007e034475d822b1f823bec00980b789ee49547e7884d025a0af415991c91f1a3dac3ea8f2e800b0a1c155800480270634279820b1f5608ac7e08fb7099a1a5c0c680271eaa1a3c01f80d11d763bec66d8cdd280a151c31182410ade01547c682ab03aa09cc7978ab705663dac02b90b51f96030c65b90bf00b226bc5088b43014a051c0a78013060e448499b8cbd016e576c00a401392a22c94009833d2d6a2daa061d405156e01641af8247070a0dd47ef80c3135e10ac1cb80a5064a004a120c0271eaa50142a3820b1f5608ac7e08fb7099a034475d818d00b21a3c01f8efb0a7e155c8c38fcf017a19ac74492b904820af49d7825b01623cbc1af81c30ca909067e08fb71f9e3e3415581d506ce2adc4d78a1116860294123895101962be2105c18d004e3d540688ebb19b6) (ReplayFast.packedGroup 6 0x13f42738fb71f5610a46a492ff1f9e3bec79781df09d604dc8b78f54804700140098f9d00323f04336802b1eaa0acc362887d229e00a477d94171f9e000c24d854909fa3eda002c023000a3832011c019008e3f02002c0191f82030c0028fc700463dac02e81471f960a1c00c8fc119b6337434480312cfa3dfc12d8bab17de0bd415586b91f1a3eac1b783af0a5648fc18f8eba804700640118fc0828f3dfc14380191f82336c66e82ad052a0a841558e0d1ed63d547c6803117de4c82002c28700323f040098f9d1efe0ab414a82a1055638347b58f551f1a001474488d318123aec2ae8fca800b12547e7805d0006336c66e82f726423f2c00280e989ce3eaa002c0191f821a4c00180131f3a13f43728fb7038607942a493931e5d000e00c8fc10006383402380e91efe220c3d9887b0e1600147d580131f3a000c706801f00323f045d68ebb28620e547e586b90b6a3daa002c0131f3a000c70680191f820eb4b638fb710fa453c2478547000903a60098f9d00323f04336921f0d8e3eac043c0191f821a6405b40058d2e012c43d8883239a1ecc62b91f90aee070c2f140038006001455b4003800a021c7d580031ed60acc7aa80191f82004c7ce96c7144e21f2002c0191f820014061cf5505423dfa002c287010e000c7b5805d00323f0400980311efe0aac0028f8d1f6e12549d7874b076e15c41cf85ab17010226150800500623d52043c003016d01c61ac94c0800700647e0800300470a547bf400380263e7400c8fc11efe000c75d866d1a0e1c2c43d942a8007000c7e380191f82004c7ce834b1eaa00c4426812d057a14d47c6851f1d1200949fd914f1fa621f43258d6f1f6d000e1a58f55006200647e0869900263e7433686c510fa21ec8a7870b00063a240118fab18060af47bf8f8d1a0e4c1475d8f2f02522ff48e48efb106e3eda011c0131f3a00647e086990cda1b1443e914f00063a2443d8cc51efd00660118e0d17ce008c706801901863daa011c0191ed6004c7ce80711f1a008c26584d51f563edc7bf80bb1eaa1a0c274402380e23e3400c8f6b010e008c7aa8683057e3dfc61591d11f95021e00c8f6b031a200c3d987fd229e00647b580711f1a004c7ce93f7057e3bec68e8fcf10ba3a246ca8f7e80e300647b5804900263e7400f829700463d5404380710ffa200c8a787b31b6a02247db81c303a2072c77d8f2f026e50e47e78677093d021e0098f9d003e00647b584cb09aa3eac7db924527ae051c797407180323dac14b804900263e7400f80711072210c8e687b51b6a02240438fb70386072c08c80e91e5e49147d591f70aee4d52038c0191ed60a5c02480131f3a007c0a7864f0ce6099c0388fc6829f004c24f8f9c828f3dfc6ef8eba81d33aec08f8f7e80e30c1c00c8f6b175255247bf4023828e00660098f9d0d5a006414382bb056a0ae47068f551efe3e3400f8023098a132c26a8fab1f6e49149eb8f2f1d76072c17487af22fe4fb48768fce8047004c7ce8019056a3d540118a270f5d008e0118efb00263e7400c82bb1c1a007c15c8f8d1efe0ad47aa8287175a1bb475d8f2f17fa2f8c744402380263e7400c82bb1c1a007c15c8f8d1efe0ad47aa828703a203a43fb87b305d23aec43884cb181d00667bf814f1eaa008c0388e0d00263e7400c8efb023e0a7c75d93d71f56132c0258bf117f23e343318fce829f008c0388e0d19b63dfc090811f1d123aec01b80631b1503a615188cc8047053c0388e0d00263e7400c8efb00523dfc0e98ebb008a008c42187b505d2021414f84cb09aa3d547d5932f1f6d008e7bf81d3029e01c470680191df61ab40098f9d01d23f1c36a8023098a13ec7c681fd05c20aa44638f55074a04c2074c0711c1a006477d86ad00263e7433994251f6e13ec07441d3829e01c470680131f3a006477d802927ae3eac265804b010a1ebc8a78d1d1f9e19fc4e6414f80e2383400c8efb03a207147c691951e5d01c600c8efb0d5a336c6bf8f5500e23a240a78ebb09fe1b547e38f7f05e2004c7ce802928321efc3fb9247048a3f3a0a7c0711d12004c7ce8cdb1afe3d5433d86ad00323bec2ae8f7f1f9613fc36a8fc725b2222c42080e9a48e1ef47e7407180ba13fc9e8401980321ab40098f9d00e2383407484fb09ca3edc7d583b7009646547c6820b13b63f3c33f86d281d303a49ec8fb681d301c470680131f3a00642bb8cd11f56132c35686d51f8e336c1db919500ce3e343e0814f0416075c7aa8ebb1b4203a2038c0190aee0c1427f83a11f6e15d41db4019803201c470684ff0e9501c60098f9d232a3cbc011883f10be4f643318fb71f9e13540e685490b91008e0098f9d27b2198c7db8d291f9d00660388ebb00460064706814f9f1a082c11e86ad0daa3f1c7bf80131f3a132c00f8bad0f5e45fc480852b1eaa4f6c7e54071804600647068f8d0d5a004c7ce8cdb00c615743e08f7f1f96082c7aa93d70daa3eac7e384cb00961a7448091cf0965008e01184e51f55008e00c8e0d009613140098f9d19b6008c031855d0f823f2c7aa869d0966289c42340239d76006470684c51f1a13ec7db80131f3a007c7bf811f05522fec3d787ad229e47344078c568033006427f857480330174a8a86ad29d211cc9df83c509fe00bc02e86ad29d20d6400a951519b635fc7aa83051f6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266e4cd8014953b16fc46c49578c22183c4ab4a8988be311a540d5d31026140a3f4c7e9052d2916660863e944f13f42778040940718fc3e4812693b712a4b5d499ba3fe4ce24bed25d286244ba4bcc1a718bd109e21784269117069444548f386b23582469c05f2c0522be1908996915b1064aab91fe914b18cc23b90e3046606ac23348a18baa50d244ac1a529152236530872d1499222e0cd80148b8b171442c4889833605540fb48858baa005461794d09107019400a4881a8a616a243fd45324b121f63d580f48eb70b4c89083e92c110d6e1ad875a90f70044004817a90ef1d7c423800290e309b41f6960690df03dc688485b88ee2f0a364c6c9064d1b5e4db86d690ab1e44a63484d88e652a2423d46d16b920ee21a90fd2a51208e87e8c3e8047065c0aa8022903310e4108480f8c3a19142978494901b016c0e04809806607f23ffc6eb28391fee07591468fc718f43f195888fe71f6c86847ed88e2509a3f4c2af2b451f564fa8a0304c227623b4c76923191bbe377888910451f3e03e81248f97073479847c1858602ca3dfd5b10f731fa409147b79f3e1ed63258f928f5f119cad047ada7a644040de479d965a3f323cbc45f19711dae1a182728e4f042c64f415da28e21840ae80db2b1a156a38dd1270e2b21a405b45f3894a17942f9470999022f2408e96628e0f11bcaa546ed936e17847ba46e7a24e21a2372c40f18611b8e45b946a8dbf11dc6748233032e119a36bc5e11f711b2609e86c88dab117c218946f066a430a364c06703790e8e3ed83a28d8f117419a86c5a1ae46a230cc72525c10e8e22086192ac6084409a80210f710956235820121aa22dc1d1881e804b0954a2880248d830d4c1f294328d5f18643ec88ab17a63532134c26912051a762a690f28d130e04863467985b25632337c3e32b4919b6219819119f519ae37191508b4311c431985a1135915760b080db01d64ba42ae4663813e576c04a80148cab18cca84823686db20441b645c9896e03aa291c4550b9232242918b848ca7069489a80eb81b603ac00a46278cfe19f455443c584361034a7b41b18c4e06c4a84816f078913ae5b080e50c5605840aa84ea8c9f058c9d994b518fa069404781f48b9300f42b49497155116b62e885ac8b6b0d8c7c345ad8f1a3ee2291c523155116865fe82328b27150c0d5815b268d16360cc81a318f913ae10e840d0abe08bc5f2819d09d64ba22afc1030abd15d6a7d85150abf03fc00a455da88e08ba2adc47708ce08ba17ac51508ea189c11790e3035217ec63e82f509e9145608194f289ef184431d44f582de4ae2275c5fb05e9075e23881d7269513a61d3923889bf187c3c3864c89bb436c3ed95631a7e43ca023c62f008d12ce8b08015095615b224fc57d193512560c9860a891f169c214c6b507290ebe1cb83ae880f00cc02f80ac878b129ca8343af8ebe1d4c00143ad886a54a20eec07b07ba07721d2c44323e50e3607c80f7148d0dd61d38c4886df56cc39f92d686cf117c16884310f390a5e83b8e69052e40821a5c47304da0ca46a5841f079a50ca1a3c86f0ec90c961a98b4686430a8c2f58c04860b1bc433242f985f20f4c1eb8b3c85f3266c1e789a885ef187c3be42f598fa4d7c06342e996922e543968ba4845700ac11542e788da3234a6c826d083e1d3cafc832885c3067ca7d81f301fe040c8b042b5880e0b9c172938304210a8e2348703233d0a3e64985bf148909ce218969084d320cc41480b68497041c19542458616013c13142418e264dca11fc1292a8908f6159876a84572a0433d93a080a7014c93f420b8d3e32520ebc5ef0465074e4bc8293053e3afa0e5c6372605063623490e8829f3f740a7901f051a399a0a7c2a7051e38b20a3c44f0e9103a622696648187202480a8fed051a392205dcd5b1ead02de308863c810f22dc86a8087044902263c58fcc810f525464d40478a7617342d4402784963b1a012ccf1007615c200cd14d1c89004e1668031058d001e3358e1a800b49b468140039efe001400c8fc100263e7400184d71c1a13247d5805f09a63edc2628088800b00647e080131f3a000c2648fab098a021c336888500323f040098f9d0006135c70684c91f5600147aa8f7f006200946bd805f09a63edc26280270b2a3cbc6ae8f6b0d725b2c159839519ee49bc0588c5f000e4e3a013c0191f82004c7ce800309ae38342648fab098a4cea002c0251f1a000c26280131f3a00647e084c91f56021c2698fb709ae383400281e703da3cbc77d91bb0fde1c2c95480b6800b000c26280131f3a00647e084c91f56135c706805f19163a247bf80191f82004c7ce800309ae38342648fab1af63f2c262866d0009009600c8fc100263e7400184d71c1a13247d58d7b1f96017c2698fb7098a19b40f88c8b1efe3a24a2a8f55000b4f2405d82eb0fe63dac40686b92a660e5475d4003800638340098f9d003e001400c88a11f81008e4568232800b001400c86c91f81000e002800300323f040098f9d1efe008c7b580bb1eaa13f42738fb71f5600944528d6f004e3f3a012c00309ce3eac00c8fc100463dac34c8f7f000a004c7ce887b008e33140128e888047000c00c8fc100461a5c0744023804600140098f9d003244ec7e0404780263e7400c8fc10cda21f48a784a10a8e21ec8e680050006) (ReplayFast.packedGroup 6 0x3b489088a517ae4504169846f2b6e03b422282ff0f1244ac89491112ab2449412d8749056214ec48c91db2402043403280611ac217fc2d7410d88de0b4c22283fd06ba44ac61095b72c1503d624b810d1952044c5c085d501ea111431b8789158e4444278937f2932472c63980312782025c9d988e6821b03d424b8445021a044cb0882dd040a18cc23893c505e622b42468d6d05f9043631b8b8101ea125c2228577135a06fc236944f091a04543c48ac70de61be48889609083e04340da926f2622000c1bb85aa836b0f2c3ab8759256e199434691ca821b06d460180ed1ba20434180420d821a472a0dfc497135a18dc5c080f50aee1e240df9499261e0f220dfcac722221be42228b7d132a12349cd84190192582486395b3282e06fc037820d080506fe0df88ae932b2b1c5be83fd070256cc8e5830109fe0324283820d064201ec4ca4b7d89fa13ec63944f18c52444437c85d509ca13c495b9435256616ac292819b17492a3e19d8b3493e714ec54747c9930616fc55e46db8cfa572a25ac4b50d5216aa28dc5f10bde169a201c38d02450bce2388ca92a020ff424641ab8cba1b6a07ac497088a06ac246847102262e042368419082e18dc3c48115289242fc12486f922221bcc18180c901ba146407a806f015213f42738c15041a566c0a182f281eb18dc3c48577080603d42ea8bc28807173c28d40f5880603d2091c63f0f92048a3aec5410eb9264e29d874d0e4202b243ec6b52bcd1d36019802f0ad91c8602d805f29051b3630886131439146e8d384b50d9a140a036c4b700d906b692e9453078d01c60d6807089130b345c382c48393047c75641ab839206ac1cdc5cf170106ae0e4849709120e6c0d5811307ea18dc2f383ef07d215dc3c491110807578c1e4c00306ef0e3402541ab888a18cc4d69557046606ac9e282dd23fe302428d830285ab3ae47be811f1c15072685f849709120fbc1fa8637039214ec29a959905aa044c16e86330e9a08ca16ac637092e11141fa81c90a6a14ec85f95990286564424483ef07d226b416a809909ce45942d585a7079217ecb0680c905e72fc416bc61314350b5629d95992b220ddc2528dd10a3e03b45e7874d26ba05d421582d700220bcc5be878905921b348d341c98392044c0e4849709120fbc1f48445040a18cc92b93c505aa0314390830305fa146c000860a83932e0426290bf092e0fbc1fa82870c6e26b407a806f056e13fc15e8789022a1be418080c9041a3ec47d7866903910836b3380f70f7d03d607a86130c1e27ca0e4cf611d6232ac7d940f58a0e3744b3380c910fa18f4433886921aa1f6c07a8211041a100c21c82250392264a609cfaf1ec20a547ba4b95972a414a3f4d5ed092d0a5e14b87e91c920a6c80a4c0f80c601641664c0988e218cc1028233265a03142c541bf837e379c6fe81d51c053016302872097232e447da854f1f252fc631e886710d243543ed820d01e92f0e44581fa9753081c8b94b7d8f9a22f42d547218c061c8421549a7887610e45074709ad760e248ad449798721c2424b886517e11a765d48fc2892f30e45e190bf0c6e125c34e85351f7217544d3469d942a18f443487db21b62dc45068b7f0d3a558a4d3c63f10d21f6c5058b6f16fa324c4d345218c76148443346cb8c4a3432025c4c509fa138c27784fb1bb23abc7568eb300961a8400f86ca97872f0c4ae4c03836a06b44734bfd80b204325fdc16b2b35276e3a089da97eb14ec2d2806924b12fc629d85470e120d7c16f86370f262e04ac884a51f3e224c2e7959907123d5a5e1cb3d0c2618f44348bc30e12112c21986370f22442c24b9691068a449c5644bc3967a10cc309863d10e620d45e14bef8d5616aa5e1cb3b219127ce19089f2967b42fc50d40f5938a03d44fb499b8c523f92384c63718a62cf44cd870917021f444b04b3d8e1242fc475499ba17e1c244cd88eb17de5acc31e499b92761c265c0870913362cf43098b5d8c7a21a43ed8bf12d4d1c264cd8709167a184c31e88690fb62f0a59ed0bf0e1228324cdcb3d0e132e0485f899b1436184c5ae87090c7a21a43ed90bb17e3050cacd47098c261c2431e88690fb6185c5304b5d8c261c24526499b9702266c309863d10d21f6c85d81432b36266c309863d10d221cc41a86371696314c3ed861710462e6a548d4ed0c2d266e3198205170242fc31b8bf10a76173c5ae876708a61894305899b152248d435a87910cd719ac0bf499baa02266a5aec5cf0a7618dc3c68b5d246a1d3c542861114392fc685f8bf117ca285431e886921b6284c42c8a1c97e342fc4fe47d1ab221f44acd4bef90d21f6c30b895497cf184c6694be58c6e314a5efc6130e112f263078a129787185c5b84bad8c22184c5074bab8c26183c5044ba989923eb25d2c0ed11cd2e56787854f2069123e0d08633091e48d25c3c6830da12e0631b853496d7255430b88ea96bb54041fd82f91f1d2c4e5ae8b6b09922c4a5b5cfa309ae38025aecf911f2a13446ff4b47840e56025a1c033007a07d24cdc3fb05f2519a473c99b01ba0052462c8c511ce23540a48936964b1a8c33d837485f32c9417c8b50967f16fc5954b3b867a2cd2592c2f913420f6c59d4af998c624c257bc45f10ce32144394af58be24ef255bc95512c21cb449d4ab18bce3ee254eca9d12a9)) (q (ReplayFast.packedGroup 6 0x27aca7a88ea90c716e4413d6ab28dd1686315934b0b4208723e4c471219a18e443189b7170a1f244d682d10666209a431c5b10e7e35bc431855f135a4dba689d1110df2344cb5c4d7f88e2110c31b954a97c3436c3ed84411852558c3b880c902861bac5f04d798c6635844d6817302be157a4cecd3d133935de30982a28ddf1c0c309919e8ce319c43774d758ba234426b8cb2f05322c6206fc0df166935be9a9815f027e4b826b0c6291ac1336623a835329f60f9c0cf8c310a2a33626b0c73f2b6614ec28991569abb0cd44f440df9aba037c23c8be482072d9469e8a1681bf1b5458440d3a1f252d406f80d30205357623c86370f1e04545664d119a22059c68881a1013607d26adcbd318f9353eb598d2d234610c446f4d4b8c6e517a697c02d24312f263098bc892a310d4b59895126f2468a4a8c4352d6618dc69791a30e4a16dc9c092bb12a135262c08fac9a7f18dcb2885e51f711e5e30987969a7320a43294d2d8c263672259c62309651de63bc8d0701c534a69138cc49a43103c0a04caf99962ee41538cae9a3b3984851829b2031346603481b881b31d9c6d19101020a036268ac1fb070607d2689c38105f53446a7c93b30abd040e97485f10bde08cc11884170206157c98e81409a1b07cc05295a88f0b10dc16887849a13321425f4d0786b20564a494d03a6d646541254cfb970e22ea67cc0a521e933de39f959085b70b6c8984cf5889e3452662ccb7295614924bcc74f12f12d266628b4893371bd44cd4ce78b5e0b3a66ed2b1079516be22a862d294a16ba66dc48f29f10d5e20f83571a011cce3af873300051e16381878499b303fc0528cbd03e50b8605283ed05c1035616980d498071dcc98046e38dc6300a06accd70a4e11dc0838197033a291406a8cc086d70f3c1b54cc5ac5e2b12660c0a5026132f60ab8167002932d61f695dc995717449984ca78ea62682128c2510029259646a83431315258e4b183d912c9321e2208c86991b26141ea89a292cf323425d4367866a0f3c1a883668efb0f3c4b346f788a61bdc33f877c99433dd47bb84d31ee1327e2008bf107fd325614c89a0991b2eec64248f385a611cc4794c899dda152c7ba44059c9a226c202499992d226940a88998990b1ac492e832a868f0d1c4d44a87826a2a1a640c3cd075931f6308962298cf16e423287530b0a17a461d45859a7a062c2c244918886124217ac2d9002905be28a82f501fe327c27a816f081e037c63e958d2925247e37e94d2867b0cf448f4c5f87ca556a629c3e326f91b5e31b86d6989b54344754c4985b22fc21c7c41f08220e3a33cc67922d530ce1ef8aa48b0b1d4c2c2494d929a23e25bbcb7716a12916083958b19ad27be69e946f13dd25362358ce68d5f34f452842b58e06292212ac45f0bda10d4a098255056a35322f6c82b0d5e4a4203dc07b068229120e7c4330c2611740e7863b176625347f545378a6e17b21d2c3a506320f02173c3e905cd30961eb8a04982b18dcafb43ef87de5712165c26d0595300e45b90d52b6a35040c0943697e311cc8f94bcf8202041400a45ebacb25adc5a841cf88662f3c2f595290fb2073c6584bcfa17610cc2f581d52a512f0e1ff965b1f1d2e9665b82c88ecb10047c783dd8eca0f749114461a7a6556437586f7022e441493a80d5020a3402130c46104c20c4a5c3c4692c912e164c785bf15fd2e0e1b8942692f7296c2e1897292eb258c4bd815112e92df6a778ad4935f2e0c96d89ae95e359ac7dc494d838e3132336c4630cd90dbe227836e8bd7184c6cc41d383a6253219ec33d0bd521c623988708ca716cc59c43af8336194a1a3c479068d0e9623683a4853315dc1d740078532001a4d3c42f134d2ae606e8b9e880f1384203423f80b208fa4cac4731a111ef633b87bc9233117467d44098b661022457cbcf23e122b622c8d4e90a30a9468c476383861d8a413c0f30319116e22d845d148d1fce308843517651fa6309843317651a4e1eb86928ebb16fc50946f388960dd2359c45b066a4a42349c4332b9117ae58e833715e10cf61a1833d15a916be12e803b006e2e12278c73f0ae512d62e7925886eb436c1ba4403880623e224bc6ab0b4908361068c72880703ec49840dd81ba25721e4c2a71fd10dde7ba8f610526380a1bad4890fe50d7631386d0821b1a8c1ba40dd892e0374a42810c861b0ab41499020853f0ab414f900485e7188c254856c821b0bcc06e8497088a0c34af6835d00b2549c086953b157257421aec49701ba57b41c68ebc861b0c3408980dd2bf90bce06e849708f20b7c1868113016a045475e8f8105e63f32187cd2d18490c3606e87e885e70a1c187811f1c1e0b0c15b8fc31eda1a4c1a48d4285631c0c59a42498eba16aa0dfcd210d260c348b141b5896a1b4a086d1b524120bf207ac3f50599037631b849701ea04340da8ca901ba3084031920117ae450206ec637092e03d408681b501e652c465482d3088a1bf43c48bd7222258248a082ff0d1a09241fa80dd111644ac900874900ca17442d59125037e17ac296885105cd06fe31e8867116e0b9a0dac82712321acca5882d3088a1e248948bd722564444b04914105fe1d24619824907ea09bc06e8cf70ba2458444581f8821b125c07a82d30c6e0434890944f07d258243c4410d892e03d431b8bd72282) (q (ReplayFast.packedGroup 6 0x3e3c116ce0f0552047c48741d9810a2ddc066408580a20d7c6258a1e80a318dc3c8835f143e4ea41af8a1f040a18dc1278051010a0e9423b81d90c464d4c2338173095608cc2fc84f10f1107660668577136e18dc2f0808500a21d7c79580030b023e848ac8d0b18263d841d38aa0810b4d24028c35f143e014408393a903b1014622180cd0aee0d7c50f84770c6e02148668c45289e1e244bb828f00a21cfcad994b3072629d4105c51f026101461af8a1f08ee03342bb944f219a2914ad28d03049618dc2f089b70dda3e84b3a8eb100a2082c18d852b1f65082e08c8479060e3d84609834c83b30d7c50f808502163b441168443019a15dc23b8637091a513c9469513037a07643c486230ece1cfc2f9910683b303342bb944f12ee0d7c50f810b0212110c23b82050c6e17844db86ed1c06332480d87ad063a0c6490c8fb31ec23a0c10584c50a6902161af8a1f2752110c066857706be287c23b8637010a343c28283cd07c655d49a485f90f121d7c0c089772496544c39f95b318aa361c07894b30e46254c6808dd1083e5acc1c9863b02864a3443580670fae0cac0ec936b18e6231a042c0cd0aee26dc31b85e106be287c23b8221040a0c1c31f8867102a14141e683e326921bb475885350f12544c2628e030a0e033c04282d30df222ba067d1470a3e3f52042c0450aee492c4bb91b101e23bd4741801b017203f43e187c50f761ec406780851b2a052c1d5893e8a0b0d7c8658a1e851f107c36440cd8b260d7c50f80cd1886513c43b40cd973e14142c984430b422ae41af8a1f0c6e1d740798109021614d42e780cd07de1aec147863f10d21f6c4dd88e900f62c222e7c5cf2b361a84427452d89f613f4296428f8d7618fc43487db13060a3c55d89df29fa324c53f428f9222241c14788dc9897110cad7484f82be0052296c10b021211dc10282cf0a5a0b32282c5050ebb26b42c945058c6e14d467b85931572141422185a106be287c35d863f10d21f6c31b85350c6611dc10293a904662bc4ad28f750eba304c7d78319054235b47a6475d89fe46541bb46bb953a2e14a77875d12dd14b618c824d2035092612485a68a0b18dc1af8a1f0a6a16c427184fb0c7e219c427850487df110c1f7450581e618a43b38633088611dc10282330b16165c28285090a1e14b4b4b8fe50dfa1aec18c91c12b492bc680589df15e2260260fd4ef131d2bc6578814b15792bc64ef820f087a29f22c9c59315e2307c31b87930d6314c469f424b820e11dc8ac824b064e44ac89486b126ed31160838477040a0b4c2258c4b01ce49d463c4c298dc2565a60fc35f1886287a44fc89f04d52bc62c9835f143e310c588459585b24ce22c9c9bb06be287c5cf8637114a005c23b85930f2616542d885bf172e1a8629d95ac8b2b18cc119863715e23ee400185951f5a1a84601c53509f613bc26284fd1f863e7c70793fb24da315a2c9c63306be287c23b86370b2608cc06e82050ece18a467a956718061d7454e94ef1709300e31b87911f72143c2c5459388ee164c0b684672b4219525c1c63d0c2226fa081c57702052df66338a5096ef15dc588c6370f222c4259fc5312ca12c4643286d68b7b16f45c54a4199ee14d247dc8c92d6e245221ac8fb086a29024e4c32111e110d6a7789c886eb112c21a886910e6357c1ba4ad582d61744a254a878c22184c4e449c38c26183c4e14a63917651ba52bc6110c1e298a50fca1f1447318c59a4a1f817e29a24f3c2ad1f850cd652b83351479276657b863c8b1b0d4c2268163296a16346864997844e214e0268a87041d1f3e1f381a70eb20f1c35c85aa8aa3184462240df8ea6102205fc0df017e1544588952d163d154605f80df0aa22c4458f844308e218dcaa5899701d211c431b8d1313f2214c3e78ad490a711c486684432b6621944298d7106a60f8c60148538ece08146bc47cf967e184c31d88690fb6307c5954551817e2c443e780bf132e276450f89e7217e2ae450f84430c7e21a442989f918ce184c58c835307c6325c59b911118aa1c942a88b2a93cf279c4984a1f8b722cba4f3c9d913ce18fc43487db143e27e24f3c9e71ae1287ea7e8ad493cf287c76849d98886168406e89f916fa24c23e7c0bf01be2c7a091c07d0f9e0bbc09149d18cc2571a05fc0bf16951b96372937e92bf0b74b61465390d2194a2f9c6010be51ffe6148d4d01921ffa2f9c6230be615ca4a9c5b12b1e5942474c95f11d2324c4a9486392da1f26a78898c8b0b16e44d440d3a756288a05fc0df017e1614a9680d286270c4c4f340d38c6e1e4466c811501a61d7c2f4cb772165034e0698d111aea16c45d585208b0b02fc06f952d10c50cce2d994f0862b16dc31c42618b66284a05fc0df1aee02fc6b7896f170635bc23886371afe344ca278471219a1c0ca3788bf100e27ac18a80f3135a11a418982610b7211c4866946f118220a438189d10b0a17a43e4431588d20c5419989dc8fab1d4c502426184c22812189c7d5062627626b7d4a3170703a450640bf9aee037c05f88638642252a05fc0bf12de42fc46c94f5131d02fe2218471040a18dc4318d0f217e3b44315934b043a16844db85e12aae2e7c2fe8a1f0ebe1c0c19080bf1b1242aa05fc0bf1705287e23883e3143e53ca431c86301ba35ba431c863173d36263a989429adf) (ReplayFast.packedGroup 6 0x26632c865b1335012e025854706be02ac04c85b1037a2e7c29d8b81098a5644252959b1f3e1c241c18f571f1e08ac14e8f80813302ac0258fb9073601441af8a1f013203c4136847318be09940c4d1db036d03c65cf81bb192a24b4798409980a2012c055839b173e34fc26284a51f3e3e041af8a1f28ca23bc11680cf072e337c6708547060e18dc31a80f11dfa057c2b185551fa2142c33b80150936010c13b88391eda1c2c13582630d3e02647e640f1898a00a424e88390e1626ec1cb81891e6203c47c783b927220ed40018e0f1eda012454c40f181e2074475e95791c1d08b62a3835f002e31dc0b9849d1e623bf441f813503121e7a067c1bb17963252055c04b015618dc0668789289e033c5cf85b91929033e31b8a408157012c055863700a20334a278b9f037605dc3c495b30dd6045c1278635019e143c2aa40cf80a20d7c50f8637009603349d4944f01562e7c64a875f24061e24ad984431b0e1cfc23780cf2966593468080f30c7e219c86a92c316f9033e64a873f2b66343c028835f143e58f41ab836f052e3744b59894c8157012c31b8a410f1102669b5912904b202ec055829e80db0d04584404b8c6e012c3c886d706be287c7c080991f7201b423980cf04da26542cb8c5e819f012c31b87911f0202647dc85e70dae15dc9ec84fd09de138c06740f181e20aa41558e0f0a023f0a078c90f023e324204cca9d2cb20d0c5c2406d8c6e014402587911f72179c116806d04de026436b857701e211343159387043a0dfc900805909f60b22137c63700961e4402886d70aee0d7c50f826f01e2480491040998c6e014402587911f7208b403685e70dae15dc078963d23b6363c00a84fb181d01b631b85e700961e4436b857719be33841af8a1f01e211343159387043a363c9c2826f013201b4288858a845b18dc02587911f72179c7c083ff1f1e08b456382a9053a383c5fe8f56845b18dc025879107fe3e3c2628f810dae15dc1af8a1f1d7a03c40b693871b1e4e1425b8fad052202ac11642919f1e3e047b6832b052249ac89591251a35012ea27804b173e01440dd89b70c6e17840bbcf2b125a3252078c6370d762e047dc84e309f613bc27e80cf9f5a3f0c7cf8e0f0d2e007c601407b81a6546a025c35f143e11bc2218493009618dc06787888097012c1af8a1f08de0144a2793a901e2463c35d80f30c7e21a43ed8af100f6235c60f896e80f718fc43395fb13860d5403d8a3c81e30d7c50f80512752012c35d963d158e55e463993d906ed012e1af8a1f08de110c24986370f12012c067c35f143e033cad2404b80961aec43188d680970d7c50f93a90c6e1e24127835f143e11bc221804b2afa1bac37a83572602045c1f1842b019e0d7c50f82d90c6e1e24abe86f500a21aec18e825901e20e4c0bb95c306350c7635d86370f1255f402882970a3e0c6e6e883788097513c31b87890e6e1cf43b9824f06be287c237844300a20c747ea838306e60e0435d832d2982012c085830d23a22b1c8e5831b04f653a4657842a80971aec19680092b0e4ddc00485770c6e18fc43687c7158e0cc4195956f0d72000c2d585350096289c064834d06f35acc1aac8f92d6e25021a6d50301ee28f2198d1d106360832196d2432b16548c16c80f11ba21144b5988fb11e10c7631b835f143e11bc17d430da8c60cac13d937685eb3934202889b1132224214fc2f5053e557a17ad05d0792390214bc0312cdd0a3eaae830d2c5a4172144c0672321093612694cc84971d3c204410b85ea561a055c05d01550336ab3878c81870a645034085852e4eac061405180a20214085824b050e03342bb835f143e34fc36b84c5094a151c9a98f9f08ce08ac1268f5684970d7c50f8051010a042c0848287019a15dc69f86d719c2131425285470c463e7c0de822b1f723d5c126846721ca04fc2b98385070214b2085c10b06be287c028808507de0a1c0668577162234fc36b82650a62092a132c99504da4b24195424b898a0d7c50f847721c617ec6708f81045e15dc31b897724960a3c6cb80f1094a58347458f9f0dc2564c5f18f5683b30f94aee41bd8aee4dba042c0850217014406685771a1e1b5a042c08500a203342bb835f143e11dc10281d90212042c69f8f810dae13142a381bd04663cc471493530bf217bc7cf8467002e05cc77e8573026a092c7c781c702a6454c41f849c849733841af837d193e0e0418c8f571eda0a2411541bd80a203342bb808506be287c0ec81070dae151c69f84c51f023384085810908ee08143d684a51f3e06f4125958d02e63bf41328f8f06fa0de41da8fd11eae3db41448bf884cb0ec47ab928100623a2c70781210552243a125c3ff2a2625dc7c78e0f21ca0aa477e81d1130106f61028ce1021611dc3d685470212041c18381bd072e45acac6831d0632005c7e68f6d093a1a7c41c870b04d6099402b820d1a163eb20dec3ff06aa06f20ecc1d900a203342bb86b083b307640428051019a15dc1af8a1f08ee18dc69f8ebd1f02438c36b822f0bf217bc125832d08220b64ac68173094e0cc42b6432d9f020c9c19683b526d63e3c7e182ab158d0cc62528f9f06a60814670910108ee438c2fd85ef0bf213141178f8117e24a1416c958d02e615cc61487410e7258347e4866509f600dc3488fc306623d5a125c3ff2a26)))) (q (q (ReplayFast.packedGroup 6 0x2464415860f0862215c48d4157868a0cfc48a40b1868a02c20a0c0f72cc101ee00283f107ce0f3403d8085810a18ec43390d501e2252cac48b5081e318ec439883508ba2ecc42b892280f700141f383f101ae01ea067d5bf1286248c066c191123101c65cf863700e216ccb42950f27022e6c0668bb680e301ec038808596e631644ab407180f618ec433887321aa20d48b48b5101e211743f9807080f723bc52b863b10e620d40788a58802f35944878a2f2b7e2ab2006c0d7000a18dc00b81fb03fa055c0b38ac7010a057c3b3844f015600340d2807b0506196435692e7245102165638005002e07f40b1816721e207ec7dc8e0f1f1e021406782af0281033e23981a70922033a0afd5a50f19034eb4285b32a3e2d62055c353293a04cc65e400d8382003403380d2802f001400b815f065e02ac2ea8b8082bf0014a58815e802f001431b847306a652740b98767089e13040998cbd064a1cdc0f981a70bbe131488e8353000a52740998cbd2b2a005cabf937d08e60c1c0e1863712124a2c34882790f22383c7c791e31ed905ce0028473223a057e31b87931c1e3e3c7c082a9158d05061448fc28267082462440f181e21212006d2292a36019c0e08283001a4ee2097d0bb11d503c6b2d83d50aa22d9a06bc00501ae03c4085ccd7033a065c293810708ee026c052810a81e3035c00280e999ae06740cb810701c604c206bc005271211dc00280d706a6067c2c183e7293a485413c94f721de53ec2fc8109197a07cc0a0855b00624b2c1c840e79a7a2d6a06cc5d5014207e206bc477000a53dc05540cf973e18dca8782610b66117c309938119722bfa066c341068a2bca058c33f124102ae5cf809d85322814028cae729de250a002c00506be287c0288637013a0364337878d0cde51ec8fe409d8162027431b8793000a0d7c50f80510042112c16980e70156442418186eb07fe3e047c789a9191a11ec63e9413134102c6002835f143e01441698d62813b0014028835f143e3054ad2846f08960b4c3b3846080a3001406e835f143e18dc04e947b0162440466f80050c6e1e4c0288c55136e331a058c0051572008464a409d800a2ae4010835f143e19bc64a40518f2631542f04021800a112c1af8a1f05a6014431b809d0f125214058802115720374a3d80cf19be2fc2010c0b10c6e0d7c50f8005013a1e24a42844b05a6039cb52910905fa00045f88c9f019a343c7c78021039e3092010c0d716fe008450640d7975a5adc31d8b530dce27fa066c1d1000a0d7c50f80e72d4a112c16982fd00022fc431b809d0f12521405880cd08be442406b86110fe65adc1ef8aa281af02c431b835f143e001404e8789290a112c16980e72d4a0bf40008bf1019a442464f8b9b0a62183c2f396b7186641d2066cb730bd502c631b835f143e0144002809d0f12521422582d301562ae4a3d8cdf17e22df2055c35f143e0144002948508960b4c07396a522120bf40008bf117850276169945f22221be434495a48127467461d94e322363faa048c2010c76219c86a846b233a30ecad895b50afe14a44104071928a2ba41a08aa48097184c50640218c46170c2dc85b10c222e7c29d87d1190e2d543f291aa800b024c0db8d3f009603a41af8a1f018e01447c080050b6226bc4bd862310ca1a8429d86cd13b600840558091013a4d4c0af8071030215b4097851710f23a2c7e482ef15c902ae36c966d016201740784021836e012c0748005012626bc43286cd00a225ec7c0835f143e383c01082870a8e031c05580f3020a5a0404e818126a502ae70781191d7a04c402285191f3e13544a440218db2279cb364005800a024c0db8d3f0c6e014402580e906be287ca328ab10a7633843118fb91f02337c0638307025a04bc75e8e8b017202ac1438091013a04cc9a9815f22f6165c2c58efd1f5a480c284850d00424cdc2b98f6d0e8209c433240ab8db23f0c055829505423db411e8f56815727745348981039e2aaa002c04b012606dc69f8fb90c6e0144558800501e618fc43390d52b6229a2002ce0f0c46151c66f8ce1041604c47e485110a3246142c594011f3e163c7988fad003e19cc00184cb000a1282049c637037a02ac1af8a1f0096014431b80cd0a62594404940cd8156188c31b853b045a16c43c495b30e7e145c2b540c785b2040428580d7018d024e0dd9353049e03343c4875f088611bc9d495a52b66361c90186eb0de2199408b826302e60dc416c8015020a08ac13d820b0d4e03c40498ac30bca05da131c73f03764d4c13185310bca15c47ba81771d0633c458182eb1e99098ead9836f01c604141ab422d86be287c31b822d27521e42116c35f143e18dc12780ab009601440668789088611bcad295b31b0e33dc37586d9022e08b49a9826302e60dc416c8015020a082c3a580f10c7e219c86a88b71a8228b2131c73f2b66188c28b9156845b56cc375811719ee490c9d7822d22ca0414105422d8e7e14ec6b0859125c102760718015095605cc04e967e8457041418640ab809602ac0e8c531135d02ae31b80ab037b513c3c840ab815601440dd86370bc21d7c0018177108d02ae31b87910f1202641af8a1f289e4ea40288637036e179c36c8f7501563ebc07882ad0542380c11e8f4c836f14c402540f1a39613b463940ab957a2ce443386e31459) (ReplayFast.packedGroup 6 0x35c080816d08ba01340b98ba709ee16c40fc8181217243540af417388ba21a443987db21b620d49488ba70c22588c5e98a1a809b04d40a090b9030207e42d88b0b009a27aa080c3f306a609b4aed949d2c6e0054080915482db2eb40b1c63d10ce43545a7916916e9035ea5895668177001400680a507e6005c627816b0ba21b2c05d81f90302035c22e90b921aa05045d3815f8bda286a0a0c1350f55035e00294b1002e313c36580d701e32eb431e40d790ce435485c822508c62d3a069c6192d3d00360068017000a585c5c0408598722192025c61313d5005e002801702be035c042814114ae012c002801702c6113400683f301a6294422c80f1147e05b4b42863a81e3035c00b80850096050400680f102e628fa078c00507e603c20b9c45902da295c31d416d90e620d43bf88f880970214025415f82c62d82078c5b12766058c226816d0c56087c06d80eb111603c206cc0d915cd034e1a9964f1329021600b80d7000a02140af817301a60f9c2c640d381a621da0b9c0d7001a2e7c36080d282bf02142d88005002e058c22693b30c9e00341f9862b043e03ac0d280f1812a07e2042c005002e2c240428b7b282a03c20a9c6110c1e2c020a0c005065e005a097caed0b662bba00bc017161103668b48b02802f035c5348017143502c630989d8802f2e5c0a980b1089e1d9c002812f0b6616f45cf814116ca0d4c1f38473034e005c05580d92b290506309843113b104be30980f188ba10c431d8bb310ce0f3457b95cf16c902ee2398016816303c405880f113d603c457f8a15017603c40978141009a39dc22087db21b652bc107404d88ba110431d96531fd621a402687db042202e41d1412f961603c606b812f138e04bc0788a1501ae057c0b98a6102ee21a459c4177887a1f6c86d969d0ee20bbc5e64173800a52c409780d714b1057e09780d714d904be0788a15000a04bc50e94b1141a18ec43490db087e1dc443390d50402117491296530fe642e419f82e501e606044ef881f03b20e64502412f81e2001409794b1142a10f431d88690fb6436c3b88bd3039504be50a80f1025e18ec21e886708ba1fa41e68af72b9e2d9a097c00529622dfa078c0f1024f035c53440f1943628545d380f1010a00145bd845d0bda22dc12a8c9b12f22d92078cb970b662e7a05dc0bb01ae28fc038d4ef138d005e1368848801b001400680170ece113c03880f10d9618945cf90f9013903c64ae8005002e0cbc002800d002e1d9c2278071024e2f2409780f082af098450c4127801a01bc06b8a3f145e271c1a080cb29fa1f743e3812680e30d4c1f38070802f005c0a9c08516f505060428af2826b184430989ec825f0504a778463140903c63f18ae68177285466940b181ae28fa042d4b1000901c605595a88097035c00294b114b1005e00b93890009005e23c800d000a18dc00b85b1009601c422e8085276602c40b5853b0d42188c5fd82f32cee02bc0d2805f00ba07dc606878d121e4d3405d40b188ba5acca7088eb124229cc617890f067e120c415882d21aa1f6c113908101e603242ca4085973e243c4b080b112a101c6038804ba9c2021422e8bdf0096120c067c82b21aa5102042c0d7138e1e5c51f407b8e4a4d4200bd4e1002e5acc03892250c7621a43ed90db0162244446e8d5b11f901c606b88f8802f316400b404b868a0d0c4e5401788f2003406b88ef150e18ec434887321b620d424283cd2cb610d463e8d470dd61c940028353293a01bc5018b9d019203cc2ca8cbd072200c46788015283a5a62006c005001a0fc403d894b00e2001400683f107ce005c02586cb00f62d44231832f1756050203dc071000a012c197800d079a117403d85b1010a24842188481123220b40c087db03ea050c0974085800a005c02586cb065e2f24adf807080f711743f48c5911be353c19f88dc80e3001400b804b0d960cbc00683f1079a035c4e18176809700149c4804b0b62001400683e707e20f34038807b02d607d40c08085129600140b581f503022eb4067887929de27fa067c7e315c10216a70891880f701c40258005001a0f9c1f883cd142a06dc50a85b129c25a0c48c882d03021f6c0fa8143217656fc4754071800a00341f883cd01ae033a025c005001a0fc41e6804b00e243e4687860d010a01ec55640858c7621cc41a80f1090a0eb4b4a4071802e001400683f10c6e16b40258005001a0f9c1f883cd142a18ec43988352d060214556404b802e001400683f101ae23bc0389389009501c600285d11ee9012e002800d07e2035c1e68070802f001400683e707e20f3406b8b9f002e113c197804b0b62033c09a816b2b661cfc31281f50ae215bc67886870a7e0e4c0e08417288e0d5a09ac5b304c2543c3368b58819f271c30981768097001419783f1173e0f9c1e680cf026a054c49e84630322012c7f5415388ba1fa450281912d0e246209ac73f02d6151c3b683f107ce070c1af88ef1efa3dd47768dfb1aa2006c792813502a61e8c44b8650819f2b1c03880cf175618ec43390d522d22d42067c45d02be055c24287e9106634e4500407191de270c31d8873106a12140b94017800a00341f883e7079a035c5cf801700e2343c3668177019e06de5a887e3129505de4e388f914b22f4451f4173946e289447a415f88ba45a40c890d51fd6)) (q (ReplayFast.packedGroup 6 0x2e84069c6330342174429d85a7246a034c43e959081b3005c006804100f62cdc05f84eb143a2d9c0ff846906a234f445d961f161501ee06c800d002e010405f84eb0c6e0454080812708d201ec6548449165a447c3c188bb117e201c18981ff16be2e1c581407b8f2201ec0834127801a005c02080bf09d62d9469e88bb143607fc085cb871611041e3af87910bd1040600680170082045405f863708f21e44080879d00f71d9c311820500f504060b98b6481b3003400b8041166901ee31994f70342174429d85a7246a461420686b50cd50106311884b19ae041c08580c700f617ec0ce819725d2078c07184ab0082330466240d38a76336a03dc84b19ae031c2fc819d032e12ca00bc07b002e049c06c94f5165501ee011807a802f034c03d81c3001a18dc3158161004602fc00b81010aee18cc65494f9034253dca809611081a115c10e80eb00c60164032878d028216c412485ab0cb21aa412e8fc31c1e2f6c7d641418c6e1e3400687470c1e0504006922d18ba2ecc7e88e0f111e3db2080c01700f6008c05f862b01a62e7c2d9853902ae04049a581430d6e2cdc2d9860f0a41040608085b30c1e117c3d3919d0e062cda0abc9310b8a25820a0c60f0f4e148459041358e0624ba00bc07b0046034c00b8b9f195253e407981350202249c48b82d10e060cf40c6413580f6034c00b8b9f29ee115ca8094f91952058489a80db25d2523c0aa80eb004602fc307842f026a16c40938bb323460f3c1a18ae6826b0194b1885ab079a1d3ca4d88c3106a0cf423f412781a6257200bc0230b66183c00b4101963e53d4579402382c2008c0cb87af25d1008e23b855b0466055401185f91a41037e3968fd081a713ac03d4085a9de2bca03dc0d3010a01eca778afc81b30c84568407b810a01ec4aa40d39426021603d860f010a036454880bf08ee049c08080df033e034c3a78409173d049e0068ca9126a53bc56c40df801a049c06f94ef15b5037e00685b329e2037c56b4127824e2562080c00d173e24d41998ad881b3021430780d9152202fa06cc0850c1e01ec09a819f1522117c307800d01b21e5c5428e550e9e0d140808a70826b183c09a815115060f3c028413588be183c00680d919722b7206cc00d127502160af8085017e183c03d80d9028232a40ab816d0c7621a486d885901ae04d44f6416d810a183c0ab863b10ce22dca3789ef13e9036630788e501b223820afc08508be02fc21784790c1e01ec0af968d2349057e46f86d511c104061f694d8810b22e45cf860f117201ec0ab809d010a283423b819f0496034e1f58c0a810b27ac006807b010a10bc0cf863b10e620d4638845f18ba20143bf874f079a536446e408593c61dac471407b80f602fc50d86130872034c0cf8475010a0fac08085b10c7621a43ed820f028607cc05286e4820311d4080408581a6286c03d816d0c26021405f84390c262cac0cf86d50e0650f452183d90b6233e453b40d3943607fc03d80bf02da034c654815f16ae2bec0978b2682bf05b414c8b5881a707fc05f81b702be034c58d415f817e057c1e7817682bf53dc22b8417034253e43098a830fd2050c2d894c102be07d20dbc0bf03fe06dc58d8aed16da1e145a641b783fe06dc5ab8afb06ce2c9a0dbc17302ef2b8c36a8b1482e734f4860842682db01ec05f81639436185c3ed88690c1e18f20afc09b0abd05064f294f513e104d647694f513f504be67d946e824f037c4994101833e33e40fd8c3101360d642ba40f187d60bea074c78928b5036665481570a41035e224937e81a7034c531408583fe02fc04294fb2a02067c23a80f3163e11a43818783117622fc46088071052035c168961f062e0d3c5ba8b6f04be092c1e540d7825e18e2042c0bf03fe2c7404294f708ae1c0c3c188bb1182034c41480d70a621dec5754085963a07fca3788bb118220a404280d281af2e1c5a740858a620212069caed170e2d3205dcd5d13ed021631c877b16d101ee08580e8809b1a9c244404b86be287a00bc521166900361af8a1f024e005c0028c4f1436005c1af8005189e0034069804b09820f9c02694e10a8e070c30980850c7616c45d3807b01ad0216a7088690fb603c2026c9eb026a538422e835f000a05ac2a381c3010a18ec2d893510e4a2c2c3b7807b009a22aa042c13529c21174433886921aa1f6c85c822710a62c2a025c0d308ba02ec006835f000a005c627854703860214a70804b01b220ac41690d50fb603c45b29169142d03c606b8ba68097034c1af8005002e313c04294e108ba02ec0068547038604d45858141009642e411385b100f6214c4f54085800a005ca58808481b331a4948404b81b2012c31d40d990ce435406c40d3800a005c62794b101a613045d6863d002e0014a588c4f001a034c26083e715e62eb443490db16fe5a7c3928be11415034e05d8005002e313ca588a0d0c26058a05dc00d06be001400b8c4f0a8e070c2e886cb15aa02eca7080d3174e01ec50d80d78c2211742f6804d809a32c203dc00502d61f6c3f0882d116a5a0c6a383cd00f5034ea70845d0a8e04d40a090b9044e2c2c4f48ae514f6214c88688ac8177001400b8c4f29621b2c5d6853b0ba205ac5798b7f01a622cc4148005296203c2026d0d5132d00360028017001a313ca58811902d618dc1f980a50176) (q (ReplayFast.packedGroup 6 0x2304414863f0b8614c4529424f885e0f6c15a943c849708bc06a8a2312e508eea76950c845f08bc5248321047508f630989c6847723e4117c22f166908c631b8854845f0c8457c413388960f9c09980ab06a64df4a4e8250845b05dc31e402590d21294012422ba17e002a042ca0d1296369c55c8084844f26a45068b710016185c55c82258fb6194a10fc8d70686263210ec00b131253c44b44017802e2c2a108d1271409083ea8687db10d2184c31e420b871a100a100c6ad078d07e607b87b92b1107ce14c89428373016c0dc41e387fa02d20ecc42f07b20d1423e41d19e9a16d477a41cf881e5a6a0e5c4bd2716019411741c1a5d208c20dec149029a28220dbc0d5167d067606a89ba832f03544d4418d86c2065a0bbc43910d257c443940d580160674169863701aa11146b1870681ab06740c6800b01aa184c5bd8a69086605dc31e419d831a184c1518b34833329644118a6c832f11a4184418d967a002a0bbc86715ee43ac5b24041808212ca055c3e70155042e217836a820f244c9d840e9888e168205dc20711e500860e18020810f30244d6407b89de2a52028cbe5001501362ed84a52d4e20640a180c9009a481c3428050804b1f6c86d802480e301c4309800d146628ec5ae8a3880e3184c0bb400b80162c22026c5db240e566429e8744802f53bc4b0400b802e14c400540258ffe321a005c00b002f01c4a77895c8017013431b802501d2009402683f5020e306c00b800d089203848fd800a804b02ec083808700e2009455a8613159201ec3118ac10ba2042a012c087020e003431b8025168208ec3c496291ead009605d80710c26021c083800d0c6e1e245a5823b00f63d5c5cf85d1004901c60268071020d021e02680bb020e00342248625294e01c45a586d9158e08ec5c58f4f010e3d342668f4b01ff49748e5408788d6184c2d885d10c763fac61d8b9f10ce06442c08b651e960fac92e808680e3306c50d403780e223e2005c00b006d019e894825c806f029416782c50d5a0a14008800900ce03fc6c386d0801702942248d8704ba002c00480371a4905de6698920820f041c5cb4173875e07ea0b6c8a101d5041e083816d0175041e083895c82db183c6694163a1063c7c2a790a882bf51349c781fc820f0134a51810682a753fc5544107972e058c08341418d5e2992098c1a721e904be1b684592d5d01360268b7a81e30fb4165404d9612013405880ba809b01344ae409d88be2eca026cb7b009a59942088b6102aa0584a6580e518d6027422e812f02a603c40799660825f59942088b6102aa0584072845d01e203cc5e7822721aa20ac3598b34813b005c0268c6b2996295cb32842d14d6452404e40f1a67200540478130813b0034446876e809b02740788613009a03cc2359660813b02740af40ff83f607cc2ed817c81e3283404ec0f1009a027407986132cc50276078816d013a03fa080c1991a0d03c602680f101e6117411390d5105604040978c6313c104be35989f8820303cc4f5845d044e1fac46090d5105600342189291067e27f42138a0513be52dc37e834a819f22ec3f28869028218ea026c017009a040450680cf17ce252a085c46b0c2607fc8cf863d2cc2219c43485290a6e321a080c017009a04043098433021604bc5ef8920825f003451989c908be28c431e919f2d2221cc37e88ef106a53742138a3482170404085804d001a04bc04ec61303fe18f443488730fb620d485d809d210104be5ef893a821704043cb8017009a23e2080c9eb01e202c402688ea819f28dca7788f48163033c6b3407b8b6e0242026cb7b161202ec02686c7166901061048040809b2c2450d80bb009a01ec0838613173e02c45b2812f18d901ee298807a8177005c534404d809a040422e810b0c2602ec4fb86c513d1042e0268101020e10bcb2f92248203013400b8101138a116c696404d809a0b5c22e863b1fd621cc0c08835020e10bc2138bb3079a0f64085404d809a005c2988a5a809b18fc4398835098a005c0068a4b147a109c6388a4f145a0294026416d802e28fa0afc01714b1055e86a88b70283127cada404d84da54441f6804d065504be0d38cb4816310cc058412787b22e4a066c3cf0199042e56395dd16c9041e0068b4a82030cd452340ff802e003452640f1802e271a069c9c10c2e295204dc17d040e486a028d41d22b50106311860b0a1612ca00bc017008201440068637173e53e404d80d30ba214ec31981a10b4e123c03281112b22142c05e86dd2c19026e2e8853b0c6606842d38477235a123c03281090135034e2e8853b0c6606842d3925b0d6a08143b391850a12469cac896bb091e144cabb840d2af9027621b845f04e64c6c40240518082005c31b80510436536c0b2840f081a4fc42ae85db0a69014602884710c6e03c404e40519436034c2bb8041002e18dc028819f29f61e445c08f310bb63ee42bd857d1f5a000c35a92f681b353b410740d3872e0276020809c81374584acc407b8b6e2e2a020c017001a13ac02080bf0136034c03d8b2f16be286458181ff025d01ee00b800d0136034c03d8041017e1d7c06c8b650eda18dc3a98d3d11761e246e6810a81b32c6469e8611118220a429883151645026e31190ef29f614540cf82e10bf603fc3bc8d071a5200548b0809b2c1d01ee00b807b01b2) (ReplayFast.packedGroup 6 0x31e02584450dce304204ec4390c26012c04e870f0c761bac43487db2a1a206406488d922821f2204ec6130c7621a43ed950d137d024e06380918096021404880930c2618ec43487db2a1a027422f8c5118ba05dc8ce83cd07b21d3c37e94d313090276309863b10d21f6ca8689a881230214049809d182221cc41a86130096024422f8c5118ba05dc8ce81d9079a1d3c37e94d3159502460498027010a184c0c68c1110d21f6cb53814310320324439883521b6012c00582d3020200844d3847301c21c3c87986eb0e4a56ac04884ab0332119caec88e681c302145bf409d9822252c22f817712c1024e042809d0042012c072845f143a1b345e687f318ba46741a283cd0e9e1bf4a6989de810b0384042816f01a6184c31d88690fb6543440c80c911b253c44c78093009505be025800b02de184c60888690fb62064064809282df002c06e875f0273063401087d500050216070802100a20214309863b10d221cc3ed88352a1a039ca788be5043a109c4c340e791a2109c46740858042039c31f8873106a2a2404240e780a20422070c0e70272034c309863b10d21f6ca8688d929e203844c7415d8042098c4e2413981ce00845f281390c2618ec43488730fb620d4a86815d049608720aec6130c7621a43ed96a7103254344398835105210e40ff88c911a2117c628929106c20b8c205413981ce039422f802112de5ac462340e78096002c5f68050813b008447540938df24502013c0210096009c50a809d0c76219c4348873116e1f6c41a81390872024ca8688190c2e34f4064899f01ce002c38790fd0dd630fc8a08b4c813b00840138a15009618ec43488730fb620d409c84392a1a2064b538617019202740f988c50e1e43f489b86eb187e262c8a08998813b00840138a150c7621a43ed81390c2e10e4025800b018e057422f809d233a05dc1ec86fd2c0a2afa0aec021004e285431d88690fb604e4a86822682730084509802700421e9c50e403787b61df2013c027006e024c069c021143500de2bb8021045d009e0108027031a024c01b845f02ba2e7cb59950129d6270a049cab9031a0084309863b10d21f6ca8696a70c2e2314a78898a806f009c0c680210126183c5d596b312d618fc433886b116e1f5c01b4093804e18ec433886b116e1f5c09c809301a600de0108a1315720084025814d03ba2e7c4f589df26660b9c0d9803681a7063408440938c7621ac3eb88690fb60634010804b173e25a4a8081bd01a60774235809304da274a09cc02110d21f6c5b54027804e117c09c800b02de369c11289651a5905be010800b02ba183c05f896a82bb117c21780210096317404e919d0e9e0f341ed891f12c504e60108bc900960b4c22f919d0dfa5814b044027804e04e46d3822511aa2694a7880e1131504e6013802102f215dc01086370bc2284c084814d1de90426010896e81c3112402582d301c25822072c0211419009e025857700a2112400582d322221be4a7f95c1004e4b2c4388748818f012c5f6800a8043031c11580211695031e0ae822b02720f6c23c804b0c6e093c08482310f1e031c5448833105214c431e863f0c22170c52e40c781ca031c0b7966516c23e3c27a900302e10426127815d027208ac025817b01ba2a244158833116e20a4a4d874f046209440848d6903622e344a78268836318cc0d884b482130424ad042518c7a18445354231846204e2127c13904562a2441988291a6e093c05b8b98849f08ac09c8a89106620a469b817b02ba008423c824f14bd05ee1158139151220cc4148c41173d0576115813907b610bca94882b116e526c3a7943d0dfa012c22e965701e624640c08479004218dc3c8847903861d947c795e107f504e61288b7b294608ac09c815d0b72170c5cf8ab901d209845b2835107a62c24534817b171509860258b0914d211ac99980f718322b1a0bdd1ab086e1f9c130415d84a22dec115815d16ca319c5cf80e914d21194a75415d809604e45bd815d04c904e611581390b7e2e5a09ccb7b088e528c025846f045618ac01081c30c6e099407490bf2696451c4308b9f02f6482c6c98139269208cc2fe8ba906321fb45b283e90796489c10b874f0bc21afc2048aba84cb29a4128826388d653aa130d59b2c365642128cb7b29462572127c6330c56080c31b879119c65284a7f8685281a199428791bc82bb111c0ae424b88be1dfc4c7423188f208c2115c22b1375012e0258b34831b002c06a8ab8817f5ac4544404b8642063402580bf04960944127882704ab170c2988a1084a3092c0c68469009602fc381878311761f6c626424b8096092c0c6846901d2528c4ac87030b725aac3c1424b831a012c05f824b1436093e234950d0fb21c0c69d424b822a18dc12594cb0f1e2b32125c18d08d2012c05f87030f06230c41a8a8912950636190818c847b4dfc117c2990ebe000c3ea822516b10636117818d28de2304414863d0c2625b20f9c9710c2e26d20c6c18d0016111406a8ab926fe07ca0c6c321009602fc117823d049625bc309818d0c79092e06a895c847b11a411e86ef12d108f606a894a831b07fc217846910ce21a443987db106a5a9c241818d090108be190819d04562362112c2250c2d012e5118a490096288c11e846914460ad48cf404b8096288c526824b144608bc12794a328de))))) (q (q (q (ReplayFast.packedGroup 6 0x1401b801700e10276002807185d21d1c7e840378f1a005ea47809d03de527c01b8523217e005c0388021016e328204ec037293e523c0058b9f0f22338ca508685013a07b40ef80c2813b002c5cf817300162e7c85f948f02aa00dca4f85232a1616bc89a862d0ece080c673809d01aa2c5ca0080c1002a01ac70a809281ab00149148ab2819f338ca7f940d02fe05b201bc00b173e1754a478155226a00dc0f585c9019d033600b83cd019900de85f85af00162e7c06a80a9006d035689a950b291e055444280c10baa18b43b3820303f64a1c067c5190a0500de04e8017006e033c7b74037800a24e401b891c81a753fc1ae40cd804202dc06640cf800a29e2066c00510de299a063c35d225a2fba061d4ff0e921c5c96e85aa817f02a40da40b7800a2c1204ec005169101c60028b88800f3dbc7ac8f251eee32840038f7c80971e2c3264023800a2d8a005d38900162d2a006c6310dbd002e0118c1b0096111c01394bf013a121c006800b172e10ec396861500e22d92005ca6d1596002c5b3409da97a008e025809d018602dc0118a69087602fa05bc0c30eda1e2c04e802716a2252c69e88bb1182436c3f5885916e2329405b8a588187027401380c3174e012c42d8a69085e02fa061c09d004e012c5bf8b511296216c69e8a59118206443f580f7044502fe0668b6481770d0c58440b781ee08a204ec027009602dc04e876d0f161d1c06f8b96816f11cca3b8621293e05942ec821b29b61e2c208864d0bf215b4919868b0e8a44acadb409d804e51dc5348b7b004e012c5d3895d226a02dc58485af06860274b138ac6816f11cc16987df299209dc56395eb07b220ac42b409d809615dcaed83ed01d60254a4e964706b603c2049c005158902460028b06810b00145334071aaaa1dba028d135291e0554075950b0c62036c0e0805900c642fc2d7852f293e121ca3b83f905920d7428f8152809b0014599404b966a257485f94f5161100de093890a804f00145d14021800a256a00bc00516f100363c394c680170f446ac400580160034026845f000a034c1ba80b6800b013422f800b000a063401086130122002c006800500960b4c06a80dd002e11dc0138b648043008401b8a1c809b002c002818d009a1844049800b001a001402594b105a6035406e801708ee009c5a7404d80160034002804b05a6035406e801708ee009c0c694b1009a184c01b809316a50136005800d000a012ca5880210c6e517c507403780160014006804b2962352a013c44b22d6067c1f3858326da556a00bc00b000a0634006804b0896009c00b8037009a449c45d86ae809b021401bc00b001a00140258021002e009c308818d0896547c10880ce804f002c0068005009652c431b802728be29aa013c00b000a005c0c68025aa3e2d9200bc04b0016003416980052962112c31b80170f1e337c6708bf0802f1d9c05d813280172d2c013800b002e009401b85b10c46184c0db853b013900de01b820f002d00de00580d5002e00943d489b2804b005c0058051041e03544de40178016009c0108255006d002e02880270b62002c0698613004a2ae45cf80c70c46005a012c6130b6215dc2dc89b72ca226fc31180251705002e0388051004e0084025800b031a037422285b70d9a02fc061871b171e01343ec88b71a7a4dfc5b340c3831a002c2228021047902fe010818d0016287405b844510ce22dc69e937f1409005e29d8017013b321c38a407181a6184c0288b7b174e117c116405181a6184c11d819d013a0144025846f004e02fc069861301ae2ae4063823b1572030c29d86290c261d9c2d8804b00e20814319860b0a12142c31e88690fb65a9c0a189f30ade12ac8d3865508ce542466686b5290501c630988d700e2334c4bd407195721314a77807081af16e465396bd134102fe04e80bf1572034c309823b183e235a063c0210d75030e4ac94ef2d4102fe04e8051004e008402585770b724de44b794ef0eb6263a04ec09d004e0634028804b00160b4c06e875f0272184c37c960922822fa406488190fb222dc0ab8140813b035c028409388ca02463a98c3680a3024406980510c26117c68f819c8123014406986130476065a028c05101a6184c013809108be347c0498ab90c26087c72a40938aee4de43cb8be52d4102462c28b9f2cb210e43098b812b36050c06c4027804e034c309863b10d21f6ca86819c810b00844e3403781aa0422013c0850122024c01386130c7621a43ed950d006e027406387c911b10276309863b10ce22dc46d89a329e234f455c8990806f184c31d88690fb65434439883510ce22dc01080e7006e43f4628821d133a2ae201bc9ab13460f3c6284027804e021404880bf013a184431d88690876436c3b78725173e564455c886b0fae21b43e3870f009600dc2378093004223ac50289eb12de057450883d32cf20604acf8122817f0214048809d0c2218ec43388b70042040a04ec021143900de0498021134e0274308863b10e620d45068021006e201204ec02112e202fc5074093809618dc00580930c26304443487db1032032404e818d0126304443388b71a7a21a406190fd18a22d42061c18d0126304443388b71a7a2d9a04ed14117ae5212049c18d0042024c0c680210185024e308863b10ce22dc0814091810a0244049809d01a5) (ReplayFast.packedGroup 6 0x3ae0758f2c80f301e45c541f389aa2e2a0f6c4d71715078e2698b8a80ff01fc5c5407780ee2e2a03ac075171507762dd8b8a83b313445c541d7899e2e2a0eac4cd171507062658b8a837b13245c541b7898e2e2a0dac4d9171501062e88040816f0a1c05b4145a2460512094c1c307b903a60948d2e809f013c07441b38232030a081c681020504160829696836317045c541af85d654f20a3d151028e1dda020c53b17ea49640cd8040835313fc091407180e2275a0cfc2d3088a11bc215419dadaa0c020ccc0590a5e322a07cc0f701f22882070c62f01c101f603e8b8a832f124c2378112832314448c2406b8d7201ac31784c2831b0d1419d8b1c82ff15347d7417b8ebe045c001417799123dc20bac7291715036606c8ac682e72d2c1ed8b7a82e30004a02816f8a1a46120b6c2c10db105965798787161505865c5869d1f3d05762588b8a82b736244ac41579252055c74782ed1d31055e17582ef1fed02060408b8a82ab01a49ad415396262e2a0a6c2f51715052e0628882828b451400b41438b12178a095c4452baa4da433e812a8283110c629413d83863aac7588ead1d6607ac06f8ea082732d2c5d3872d172d04ce2e981f48217042c4088426825f321496e412b939a3082093c92d194d048e16186d8822f51b45b240f181e22b2a087c65d2ddd042619382db0655041e6728cad05262efa082c61f004d03c655e872d152d03b62398cdc81d31a7c98440e38292053450940e1908a193206fc54b01e1037637a830481b30f7c5bd40938c3e1bda032d49710ea55f2031c62f0ba6137a01cc4e725b9006e40e81e2801f0824103809301c22c3400a806300b2003c237842506524ea4b5281170dd618242fb85252a6e2e92007c0390126038458682070406082400a800f022e1bac212841305fe091c0ba806300b2019408b86eb084a104c17f828722420afc28c8c5b177232cc65f8cc315be332c00d86a52275024e1038093020a038c0454093882611bc24681170dd600e42128207082611bc183847901ba0b7cb5282ff01da08fc42e8909185a01840318065012619bc129837f01b231846328c6f17620a4c1a48d3481b30dfc42e80c90a3247440528605175e080c10280d90a5e260c06f814b11ba275403e8c2681bf241c54d8a29155e01f40fc4093ad4a03b408b86eb084a104c17f82070406181418395d51026096c0ba8093175e199c06f876312e9037e6308c751762126410a40dd841208140878425040611bc0318059001e0ca45dc8145022e1bac30485f70a4a54dc8ef890c81b3081406f80dd180e0362049cd85016e00244844039804e03a41fa83eb01261b6401c943b249a2b1a01cc093084a11bc1948b8b01d20fd404984130db20fac103820908de018c8a680150116124c01c864b101503a623784130919024e209846f091a024c070c1050256022a049c3f507e2045c3758207041230bc212841304062c3400a806300ca02dc04982ff2432051447e8c171a0a3002049c3f507e2081c1048c2f1502177404940b79b0a574c052d1df17b22f0414a8bc4804303a405b94a3090e42fc052804d012253d401040a5a17e048c9a48471046617bc8a280bd03ae00d4a518b9f0016121c223872708ce57a410b80a502b60c6491385e10212041c0704123835206bc3fd40b7890e02da084ce1901250296238844704060294aba8233027a439421585f52695029623884470bde17f45d4934a811f023c0528280820713e48ea410183aa039a078c4d3227e20da075cfaf0af63e8a002c0051661039e00285ca81cb00142e340e1800a26e206fc00512fd03760028a2a81b3001454f40d7835644b206ad66921d9034e2ee81fa819f192c28140cd9dfa3cc40e28e0e818f383c3e58fb88187188487c80168183122436c40bf881a4e6205bc0050e6502763d48afe80e30edc3c08002809700142998ba2806f58e47a2401780162e7c00b80370ba618bc310804a80a3382c7df8fb51ad63da201bc017291e00dc0f580b7293e115489a862100162e7c101862f0ece42fc288860b0a8231ec0aa85d321be147c07588a7155258c402e94ff0e0a0cac19e8ca0806f002c5cf8203002e18bc3108767226a14443058541293e115402880370c4e1d24038405180162e7c00b85d3034201440fd4037802e44d422a803700e3147c17b4037802e523c01b83cd293e115489a862100162e7c101862f0ece42fc288860b0a8231ec0a1872529fe503405f807101762dec4378a51147e02745264071a91e002c5cf913502aa174c1f6870521be03ac17a806500d60cac19c8070817f02fc00b949f281a53fc0058b9f0ba618bc310948f006e078422a913504061d9c85f85110c16150463d81550b5e03041fc8c99049103060058b9f0ba60fb438290df01d60bd4032806b06560ce4709890e817f14bc00b40bb81762dea04ec437025d01c61c68ea8806f005c0058b9f0ba605ca00bc00b173e005c03880b7018202749f18d7d1b062ed46068036816f002c5cf948f03da077c31380bf018d01c60058b9f016e0304038809c81831e3405bc017293e02dc3c880d319c502dea478155293e44d422a862d00162e7c3c880ce80e305942e8816103ea4d0406d888a802f01c485f800b173e005c1e280cc80e3002c5cf8017006f0594a6d85d1111207dc0d280ea802f)) (q (ReplayFast.packedGroup 6 0x30407480030ebe06acac187172bce18bc90b861b0a7655bc354816b2c2e15b40b882c681d3009c04e83f5016a1e1c00780c10e9e045c074811d082a110c11d8746823b0fd444a862f016a1e1c246841d04761d1cb348ed3048e1a346758743216e150425f85a481d30fd405a8787112a03a48bc88a281d31d1cb3480d5050a02a485b83890589032e07882d4813b003c5478ac680a31d7ca2c853b00a2181c40740518ebe14ec30d862f0c1601440c8850f017d01463af853b0c5e186c30580630356447404e400f804e11bc88e94b9001e1234209841500a2186c0bd862f0a76182c11d81ab013b485c2868c7e80a3009c237800f091a1044890822d2972447406081190e8e014407490b703fa025404f809d019604747408e831cf215345a2411da432518c68492cd22520132065ce8724321464a318d09259a086a04ec09d0196286a04ed121016a11e44f58165013a2b72074c02708de4484246911d0232084c11694b90e8e04e404881191d0e04740908eb91c16027c8ed817c80a3009c23794b9223a1d1c007848d0822448411680c1023204e402882131d0e0484705852f297501467c5815f1ea60a740fb81fd2b1603a477c81af1d0d003e116802708de52e488e830701820fd40968159088a0b4c095817b0c5e30140a58747001e07d400c8c7301e2014477c400f888a0b4c2378c0507ea0784b2585a92b0e1c7c211800f033d052e0ac844505a6009c237911d07ea05ec60280c1032a0784118814a832b0b4c9ac88130a320bf20acc02708de52e488e80c102b208bc119819513a2579c0bd823b8c5e0102119d0e102f508be0ac83f5025a009c23794b9223a1d1c11780c10122046470582d50242511c9008e8682b30fd4096822d004e11bca5c911d02320784118814b0e8e382c16a81211c563a1a0a5c1e107ea04b4013846f29724474060815902d205ec31780470356108c90b8cd502960b52118c3f5025a009c23780c10e4a08bc0bd862f008e31fca4184db0d6a14641ca8dd0845f009ca5c911d027108b6013846f297244740608c1b088e5114a138747297e04b409c8e0b1f6a14bc28c81f31f35030606080ed8bba009a060c027018203b432580b481db174c06085d903e203b2115c4ad02a503b61f883f507d62e7c553800301da020c237807f29721d1c09c8e0a8017002c5cf40c1845a08ac113822f07da09b4a8880c10d521a9ca69422f804e174c0bd422d958e0d145bd422b804e192c2e98b9f2dba08a60ae8fac81f70fcc0964091812203ec113cb3b16f5052e30d853b2906052c30540fb812203ec0c0cb35066e2c2208dc11b15a60d04545411b866e0cec53d40fb804e3d6c0c08ca9173e11c4a96947701222fa4222848d079a2cd419d8b4b07522a82076cd7100060cec0414091804e11dca7b947702f501b60368a7d06862aaa042c21b007a2022041c75315450136256821a804708a4b56822904563d1401186ab0da2013435584bf00125a24719867b0056497471293ef1be62f1c5e2867f1c7a15240428091010638fa048c549074e1a8c120889d229e128a042ce3b0db6374c1788afe809b1aac25f80092d1249749f7857727ae07cc81c8f351a6634c47659009009a073414680831d2648343f887308107144428e929c809b007481c8f35201240fc33a828d074e1a8c02987fd100245fc412824304821d541af903d0e2249f2011c2290d5612fc021925d27de4f5c1158dfb03e60134b1580470106146479a8ecb2012008c81f4083808e151c2bb8301010a02447a2801d05e23b048078fc71e72046c14681cd010647b402940859a563a4474b8e7b00a607341138800809b08a4949853b2d7619fc8964023874e021401180fb01da0132115cb0f04533dcc0eb81b71c66145c7b981d7036e38cc28c8f451c760c040eb81b71c6614646e982f11611089e42f80e4844b18bc8c24223822604440308f5a8443014c1d392bc843b00242564127824e000a0fcc7e521aa1bcc4158c8082a337f47c381cd1e4d04f6310800b28fe2e7a096c0270a5e015602a8027025a018c31786d907e207aca3083eb03ca07c41e68b4b14362d945d38351027a514ca419133172d04f6a308a1b158e0fc45a580630c5e0fac92c85ab0e8e04e45cb914d02a2221a096c05503ca07c499d8aa700e22e7a02ac02703ca083c02a933f025a07e4a05405580aa29a2097caf528fd03e61cf8b9080ab083c36c820f043a00cc01381f10a2e012cb6980f90a3217e40978301033a204c1298054825f33c409740f9843a145c1078033004e5b4c28c813d041e07c401380f9043a187432681e526762e7c038851900665b4c28b84a90442015411142218aae08841f3875e84470c040974221902604bc888878a843b087410fc20f0db1087607c820f03e24cec10d40f9841e1b64013862f03e203e40198517009614649cb96d30e4204f6b6a819d025f11448e58a7a81f3012c10781f10db2086c92e805f227a15dc11083cd221e4d3c09e812f01f1086e10d8fa31f5e06dc7ca40f9959e472c07c88fe8437086c0ea81e31f21086e7d081bd1f25085ea3f82158be22bd4a2989ce84233ac475781b71d59083e2978026840f3ff47fa81b71fdd080e81b9045036e413a0ffd03503aa40ca0c6c18d12b907e60f28027025a18c4119847705ba4cfa096c12d267d) (q (ReplayFast.packedGroup 6 0x5b0c64592c5049a56ac2f181392a020be483c404599fe08d417b878a805348048b6852480474b343c582f7081a444a00fc6cf023214d432580050d060b1400f8023005202ec021c46f091a4b3488940298d9e14d4002912101261e2a011c11912be044c1138be90301007e32c86cf000a1a0c16292dd0d02084200ec25f0d9e046429a80f3003a44a4195401d81e60e3467f8226800b19f416180050086007400f811f1c0d007e021800500460c2c00f40238cfa007415c8f64803f19fc33e801d1f8a015c14386670d9e19fc33e8683058600a400e93ef2d5a15dc15c80050086008c022801f014e128c41c870b1a861a8c08340a7850e1b3c33f867d0d060b0c15c80050052015c021801d2d5a4fbc32c84bf0046333c2a3854f014e328c79e8eeb03de21ecadd85e706f65b242889442814f015c2a78547050e1b3c33f867d0d060b0c014801d27de5ab42bb82b9000a010c32c84bf004601143408163014e3ffc7829231046207bc43d95bb1f8e0f941bd83a72cca24920b1c7ef0e16014c083cfc724623ec2053c547003e196425f80110aee199c6a9824306be1cac0278fc70b3e48c42cc8d9f02c63a6c288818e809f1a8c11040459bea39b473092311f8e00d635187130441008e32e866703e638747168df51cda00ac2a484a310721c2c027824500a639ac1cb91251f8d007602180570052001415c82c30d060a1c011801d1bee37e4480870d014d00760118683003a08cc7ab401d8086001408f804500ae007c0118287120200743f787f703861c2c420804300ae00a400282b9050e029c7b6864b0069029e32c865d1a86091435183970ff2000a011c04300ae00a400282b90d061b3c32d802303e6047c7a68f6105da029c6c08fb28047015c00282c30d0619fc33382871bee380c70585490056008a021c05700524f5c367804303e63ac401481910086062c9eb800505721a0c7528ea705da029c0834191a7ae19f475a410780521b3c9f7804300ae4f5c0028683246208c49088ec31d463b941768b248087015c01493d7000a0ae416186830cfa19fc36786590cce0a1c6ee8ddb1bc6379401589010fde1fdc3858841097e010c25187bd24c615246eb8231020d062e01493d7058637643678057003e07cc01493d7000a0b0c341867d050e3a9475a8507120203043fb8841006a192c75e405780524f5c002868100ae072402b8029000a0ae434186810cfa196c7cb8f491eba0bb40538d811f31007600e953f1209015e16186811bfd00a602b868100523e4202bc681058600a46ff86cf03ae015c34080290f6a009a02bc02905861a046ff8f910cfa1a040148f9700521a0c3408f490d0200140148057050e007448287ef0e1634d461583072422422a02bc2b91eb900a6367802903820ae47af86cf005207040028683050e062c1178fa700ae1c34615418b8cfa1b3c0c8802880af24047a54029858600a470040358d9e199c01a40298d9e06dc014805705860ae46fc40358bce151c251402990721fbc014800505861a0c33e86cf0cce0a1c0c5802b17fe240412193c909463274730835f1baa151c0f7887b02f2586401a85110bc6179c31080150c822d1a0c5c2c31bed015e14386cf0d060b0c0028057036e00a43858d3524c60c1c9088e1f020f00ac00282c30cfa1b3c33382872422398c73581ef12021fdc42084a30a8e179c3258e728053001415c82c30d0619f433f86cf050e08ec01481070316396c7178e6d120a47d43f7870b1a6a498c18392111cdd08ee6f68deb1bd237bc02b802b120a1fbc3858d3524c60c1c9088df0820f041c2a7800505861a0c33e8e171cb20da41768892820f153c014800505720b0c3418667050e128c41c88430e161e944658e1100ae34d493183072422387a011d1431209001600282c30d061b3c0118f74800b1b3c0838231242208cc6aa800520c108ce325802684634f5c15c92cd065508be36792cc820f1b3c16180270c961a04083422da53a51c210ac78b20ad084e113895c8407192424a418b9ff20704710411d831604720ffc64b0435076e20982f6835f4e2c0fa419fa71605320cad1ed0e610066317914d0032273a0c8c1c11f4905967078f9f02bf07047d640838ebe000c69380831585056670181d51c01052e30e8026813b381404e8e028257009c2e981a707ce08540fd41218bde17c490285a4823b077403e81da820f410482681c11c8103d60838c8f128d03be30e865681d343cc6a691370ce1035e286856681470d4c4ca826d0cf256e4051934321b9034e10181ff037a078c82140cf9cd2078c729409d83c637fa028ce651cd2075472e404d9c0206dc6ff4013825a00b49f4400fa23a110c20b9693071605ac06a4001804e0304048800f013a0fd407480130006045c31780d300023b4c16782c70cb21ae404f80a919560132000c119004e003c04e8091018203a40098003022e034c000823b019e0acc02840cf87ea02d407a87cd2daa033c0a940d3804e003c04e8091018203a40098003022e046444a957b00a3044c08a8acf1669004e1fa892b016a04643af81ab0c5e225445e801301de035c35480a9216e034cb1d81370b3a044c01d80151ba2192497c401387ea1d7c44a88bd035624aca6a82cd002602a402884ad0f36086a028c05119e60972074c027013a0fd449580b50f0e) (ReplayFast.packedGroup 6 0x3e4433d8f5f1f420a2c2a588cd0fee2104053425f825a02840a2808484bb012c10780ae84b7063c0a2804b04b61c849cb425b83b6012c12a8f4b04b6012c12a812d1f09096e081804b04aa3e8c0a2804b006604b412d82a5009609540ef84f3272e005c02e8f29278e3d7a12dc4f327d10956019805f09c202ba124c5ab0d52063c124425381762572128ca6101ee24da127d06703aa4192104c14b04124452126c18f005600e424b424b886659ea122c02b00722fba103c39d07c1080e14e82ab040d009e101802680330064013400d801a009a022c045004d07fe0ff802684875afc0134225844a009a077c0ef004d01ae0358026833b067401341998332009a070c0e1004d08fe67e802680c7018c013423da8fe009a0d9c1b3004d08ee42d8026846b203c01342318f6e009a117c4df004d089e26e80268447195c01342219146009a10ccce9004d085e63f8026842b0fdc0134211a1c2009a100cf5b004d07be10c802683b75b5401341c9a972009a0e0ccff004d06b69858026834f33b40134191a8ee009a0c7c62f004d062e321802682cf190401341638b9a009a0afc5d9004d05362eb8026828b174c013413d8c36009a099c631004d04c63268026825f1924013412b8c8e009a094c645004d0486090903503da38da090c1b503c638ca08fc65909590466013852f032504260948346820b140c0a640db85a6523488b40c588da433c9bf40ab836a4112036c447183601b201dc2c5059a00eca67406f804e01bc08c9445018a26ec09e864b01560004297851902090316297807c8157002c1f5929a811f1e1c013406da28e4d9443080db026e482c00a81a5001500b6036895c802f005c062808f0f2211b417d4017818a064c01681a70c5e174c3248533002e011c0d68bd52906273c01780ab0c02026c0a28519020e086a00bc533018a19242e98193034e07ec09883e707d61b6400b8109023e174c0fa862f139e05343008b430135047e06285d3034e07d40fd83e707d614cc00b81092c9619243179477032600b425f87590f165394888809b168658f4684833d020904262e981a7018a07ec1f5862f005a14ec63f85170a1a1e2c0ed8202818b012c06241078db20fb40028064818b031406ed459004d03160d380c50a6a174c09e947f025e04cc0fd812102561d64b2584be818b069c0628534819f06d40f990868187033c732408f87d61e42032c03904021b42023c3ed025900e636c8005225900b6083802d245600e4023402d81ba00b43c54047820e174c0c981a70e8e3454a258569011d00b60af81070186174c06e81a70ee61dd4023810900ca047c01694ff25ba273a032c03300c900b62a1815f020e174c08f941d005a05f45ea83ed0025042608385d3034e07d40988d150db215a4b2594ff097e0532023c10701ba174c317861f0ee6069c29d804729061cd439d87590852514c92e866503f6142445483b3021204520afc533020d047e08385d30326069c68a808f2895041e0258534820b3dd46fd81f31ee10376013945901ba0f9c083874681bb03742e9929a81bb174c0d382168157052ca3f81a70ba60f9c0d685ab0eae1f3c05594110f1502ae06e8104811f069c2e9862f07ce06b42d386050c0216ac10b81670f9e4ecc1c3928901560f9c0d690ed022a057c1de83bb00ba023c8ff848d023d057eaad83c108321e2c3749504823f0cf406941119e7615f485041078c3e51fa01cc5cd0c5e069c1f596bf24b207ec35a8038818b174c10b408d8ebe0232022c05b008902f6169897d064d024e78681b71e1502360ad800280b34e2400b400d813e0032022c61b015a25dc2e6899280571b6400286d0804716047994005800a0076025895c800b1a043678005004600ac08c85351eda4974049801c8057008c00282bb1ed9008e00286cf023214d434086590c96008c15d92dd1ec23d7c0db8f5c8047192c0118f611bf207cc7ae40238c964974022401d820e383a002c6cf00560014011801c809b414c82581b72079008e33e8681023214d430e804904be19fc026805900460442026c659072a046429a864b0d0201160228e030f6e07047d04045809a07cc0eb8f90803b1b3c01581190a6a192c00e86810cb201140468ead1bb207cc758408da5ba007a022c67f0cfa1b3c08c8535005601141c6800504be008a03bc39d0005001636781190a6a00ac325801d04be0014340867d0cfe010c03b80450cfa1a0408c86cf000a097c0218077000a1a0c34086cf0cb20b1496e838d003d01de30e8049044500ae12f86cf023214d430e80050d0219f4966811f0056012461e82228093031405e852480571964367811f072a4b3408c85350cfa19fc9b1801d000a1a0c3408667050e012483180771c9239cc7298e231cba00ac9f687ef0e16206a03bcf4500b24134820903106ca06dc0158243042a1fdcb0e88410f7a3c4a024c077009242340e0909e809301240af906b1fe241fc9f687ef0e16023493d908f072e06aa0afc049038242748388ffb0d3e4fb43f7870b0e06099a08fc6cf259a097c195830f1669041e0af87b6814f00ac25140938126075c0f9907e812739740db8e5280af409c81481b72055007e7678ecb036e3b3200ec25f0d9e001434186810cfa19fc00e801f04be0b1405a8ebd023214d49b1861d00b200a431880910c9a)))) (q (q (ReplayFast.packedGroup 6 0x1cfc098813b01f6053c36c82c1001e1e2a0a7c13b02d6057cb10933b027a456c2fc81ff026104ee0af816b2c4207f40fa83f30db2067a01bc14b03ba054402581c3173e00dc774802f258a234c00895bb1f0a43dc0db872e806f058c01b41038a76093408140c1809607f401993e880e701cc02b408d811a000c060813a829b1a5436191e100a501e60088009095a1974286807880eb32ec03a413b986a3c92091c13317ed04866a48f30823f01347024103841e058c02b40fd8a12142c33284b900290376b3983fc80f7012c0af814d00f605340af804b016608cc707407b80f6236403f89828173337c549407b810201f44874075823204ac0b3803d0ac21464286807b0142197403a813b028a151203cc5450141013e703804f00f23e940eb8fb080f308cc7e44075807a04ec87b968e809f013c0678e0703da3eea027c04f017201e492e8f9700ea407c06e829320b1037606e925d203e052c66790a30a1a02ac7e380fd27162e7c2be8f4081fb1a8c6678577031e182c2cd8f41074e014c40087d3104a4a8c1208f210ad242ba03acf97009e02e466796ad22ee002403a9688817336b46b98681263d01e60278e511cce1a045ee8ccf2d5a45dc00484ad00eb1434112404f999e1af40278e5117ba037473080791cda15a46f7814b0a1a02ac92e8fc71c5a01d42bb818f02e2182c0a7859b09d237d203ccbdd199e01e47e380ab82961434116407981ba39845ee86bd199e052c286925d1c5a01d42bb818f02e2182c0a7859b006a37d203acb9f271615f46fa404f9f2e03747cb81b501fa01f403a80790156497480c818f0aee06d46cf8081199e052c286860b253a166c7e38f3d009e07143898f1f0ad242a2055ccd120321a649c58bbb266a3cf428c8edb214e3a6c18880b9015503f60da86bd01ba03f46688d1d19a240649c5947117763cf47e385191db6014c0ca8e9a81fb06d406e8d9f199e063c0b88fff054e05bc92e90190a323a6c0c785771b3e333c0a5850d0c164a742cd8fc71e7a0e9c029880110061f4c3d992a30e623c7c76d803d023e0e5206ecccf01b9038625e80e1097503960a2815f035a12f4070c6590439037609581670a1a03740508587097a12ec00893ea815702ac0c18185113d02ae3d0879910061f0c135818701f90256055809481bf14ec12640dd827a059c2a980a0817b497405e40ab81ba075c05540dd9c6a075471c40d5998e0754661409d902e07741108b9e80af027402b81ed036a3e4a067c6ab0055030e06180cf214a07b484240a99f86383c0f68f9e81430464305409f9c0a3ebc0eb8fa2812b413c71b81d92085015e02b809c80b3025402c4093824240dc82781f31c7101ce96e821a80af3ebc0f98f94809b05640da81d91f4101267de8fb3036a382201bc18f027a264a00fc007095e05140a5820f002e14ec3a682430442064c03b4017800e12bc0c781450096005c0398049045e32a402a809f03be028413a816d259a03541c88043022601340008057003e024c01b8250809b044c55b81351262408c026830b1dc501561fa8054813f012400b8145000e12bc025824500e6257400080d2812b025483981b720d1024e0268b950a9a024a04ac4af037a093a024c073002e001c2578145009602840918275048a00e4126802b0db2077c02d819b01c217c4353809f1116000c054809500921e2c3b980f9172d02a602b817701be3d62053c18f034246ba050c073000e12bc053409591ce0cac19e4073802e001c2578033095a01cc0d58c0c80e700cc03984ad002e06aa03bc18f111616741044073806621d4a028103000e12bc0a285ab03be0e445cb80731dee05fc7df407383aa07445a54007831e01cc04f80950152001c59480670a2e05c428c84ad0cb24b740ce81571611019e06e853b0a1a08d202cc07720dd00a60588b08800f028403980e5031e0514025800700ce09240548095227a027c0a581310052229402c4029a5ba052c5cb80f902ee59a4109877300523422033c0a9013e063c0a283f503ee222c2cd81930411001e0548095227a027c0a2804b03d6077c12d8543002a001c100925d058e019c089820b05623b8476e81e31db1016610982b120b640ec0f19050800f027c0c7825b0c06180412485f1028a012c02c809b0a86077c0f580a924ba0b1c103838904a6001a12dc1df0152063c0a28880849302a40a2818f0a76456c0ef887e80cf0b649d4912100ce530a103d0bf1ece05f2072c0a100e602a4053c14504350286039800501521b443558f9100e602a400286d10d5600e411086a7028a09140ef82bb05860b0400b8287014e028206fc39d16b1029e0018ef31ebe3e141ce854b16b10286821901720da3fcc78e9093212a2334386869a812f052c11e407380e6096c0a2805b00be025c00b8249043501de83281e320d901ce12d812d028a070c12e80a1005e01cc03b8f171e2a3c6496081e31e3501de2bb80771f06037c7c340778db23e22039c145025a097401781f70142005c018825b0aee070c053914d0b464b0412f826100ee01cc5f988cd0fea217c7d7854b01c901ce1b180df054a46ec3fa80731ec2081c001407784c23e547c9885100ee3d72130cef71dea078c778425f84be3bfc78181e31e01097e7a48f4f01be3d32053c0311e9600bc779814504b6028400b825f04ea) (ReplayFast.packedGroup 6 0x549148063080202640a34015850e01ec0ed8233001e01d428b81a7002a595405a80dd0035005628b81a7001e083c03a8287007e01ec0ed804b003200440a08014804740a4011902e807f003c14380138096083c059400f841e004c143803f1026003ca02403f8022004c0258017050e1b640828031008e00f49f4401380260066143821e8027005c00880190026146408240138032012c00b8287007a083c0094019841e004401f803d008e005c14380c100b2080c00c403f802e041428b820f009600041438095060200b2008c20f24ba033c143801118e6017c018806c8023033c07f4009850e4a5c025851700120044143804124ba546c28c807903b600fc12c8a8d01a223dc03d80bf25c208442fc8bbb271626c411b820a80f3004428c850d050e010492e80f502962ef4180807912ce0cac0c791850c1612b42cd883d2c7901e6709828702362572008d25d050e010432c868f097e0e5470981d300d20cac0c6820104150026004865b1b01002689e800900224cd40c7925d050e010407a84ad01fa02948c2406d809602ba031c78b053d01060258254804f56ec9624019808200f400b8063004e011c00b8041007a018c0e180192055018e27980171eea010400f933b02a1011e0f280068083010400f8b9e808313fc2bb83a102ba3dca01ec1df000d0066813902d01ce3c2200bc23301da05145cf8229002e03b4b6d401781da005c0258039019e041c0a2803c802f005c0768233003202a407680e4803308cc00b80ed0032383a00bc1e7002d00667e181d91f59001e1078019095e001c99d4019801a064c00b8129025e007c5cf804101d601c40ff80d5003207dc023875e8083007c5cf8017007201c200cc50d0c16035ca5640178466003610781190096005c00c814b001a018c0af81f102ce01048eb876100da4e5c02e842100f1010600c8039008101b633195db0e3a0822031c019173e4cec02dcfb91f5a15ec79840558222425a006c01926760032020d33b02c1005e0258016807b02345cf4019828a001c11e84af0a35005e00082131f0100365cf81210005000600680b504660002006c00102560fc40af800d03de069c0e4940d29fe1a1420d86650e32005a006c04b000208cc0af80ed001a0fc41fa83eb00aa07a410080190db2044c14787470196243a00cc6d924de09fc13e8659001208aa006c46f0392003200bc1670a1e0282006c001046658d4000823328b611bc45894850096003400b81f10169005e000815f01da005c00a81ad22b2196412b8082802b1d1c11980151f7e3ea40ec8e0e802b2adc078807f1c1d0036237800101da00ac36c92cd0d5a444ca5f40018096257400b8015009601045cf892b0032083c0c9933b007a016c23795a5091a1044ab2800d00da018c000808b04da0214057408b802e0054025804112562e7c00c820f03264cec01e805b2b4a11bc24684112aca003403680630002031496490d880db00ac96686ad2985018e0a580d3196e14349cb860b058e09b43af8795027e2032006c05b002a11bc020848d0822559400b820f2676012c0068091272e1b64069405b807a005c00a820f2676012c5cf811500b611c410a80910562417c82885792091016e08a82b10302044c03b403d802a0104222912126fe045400082b11ef5006600a8041025202d200ac015002e05ea00ac3eb016a04a400c83eb03fa52f4a27803d03f604dc0be8559034600549bf84150411006600c8105002e456402d83eb255e4664062405b8032041400b805b041e259a02dc0170ebe012c08a811700b6000409a8e712156422410781f280b71d7c08a82b120bd00ee32e95a6803300ec00c83eb018a1ab4107802a8033006410f801707ea012c01d820f00564b34356804305623dec000815b213639c40eb90aa8077005c3af86a9002e0fac9bf81fd03f611141df803b021e1b4a01dd44f0075006627280ce802f006410786d900b6006410786d907ea0514122824d00561ab42a180df0096005c03682c52aa607f202dd3a900b5006600f801880830fd4096401980820fac0a2820f0096024c0208019028a07d40d2814b031e012c10783eb0a32143404580a10b36027c04a4019808205140c7804b07d60fd41f8811900c6078404d853b24b205a400c81ab242e085c06b8519016e46fa04dc041029608f42458145031e012c10783eb07e2046404d80938126027e000895c8137052c01e85190a1a308c04d4041813e010207dc2b11d6d01060a281fb034a07f409b8119031e1fec10780fb02d2010207dc17d007a015a04fc3f12b4a016a03bc20b1da9016e02582b1013e04540e0820b1d6d003e107800e804f3dd47768f7702023dc2007c0770276064c00784ab02be012c0b5813d004e03ec0fb80c100b62ca4094850d0a32182c2b2853f071e005499c814f0f1505467b981d51eed053e9d4809faa5a044a03bc00f0a2e56ca013c16b02be07d409d8193004e003c2558129013e010603b8040813f4e2c026c04d013d04ee013815f02d604f411e813b01f606bc04b413b827a057c11e802721e24cec04bcfb91f8607547d64027801e057c0b5813b21e20304013809726760b041c88b9f2686000c6918fb882770fcc36c4027801e05ac0af90f103ee0304160805b07222ca42ab81290a1a009a007c16b02be04f48ad85710bf2)) (q (ReplayFast.packedGroup 6 0xa2001c01d00022dec53480f700de451c06487be800300044dd8017032205ec0d088b9014e007c107824505620122000c003009600045bd80070016004c2278767001e4b8c06c80112a0211d40918009001a4e92009c43108662cf4584400f80022dec003800b08be50f424082b1105a08ec23b87db143655a45cb820f0e7e56cc00c8008801700045bd8007169610bc00789bb02e6002c11d82b12879003e0008b7b085e06445b2817b079e50f445c82b08017286c5a58001038605cc0a4800b07f63bbc0bc817b041e058c00d40078002001c5bd4001841e01640009501173e11c4012400180b208fc10080210002081400a800f00250056001801d0096083c022807d002a383c5cf823303ba380a009c00102f21d1c5a580e302723be2007c1190006012c0e0847104020184007814b00022b1c9d4925705ba492c043820f0025003e0258001050e003c330803b05060832009c00104020814a80823f00b2005423881c1004203bc0158023004e004a015c01d00fa00e4067802b013a380a015c04b00561ab436c800112be0b0c0214027809600040118199004e5b0c4af803300624ea403981ff0e8e196432f80bd01f21bec2288afe8047000c0a58119009a015c2cd93fe801300945cf4007803a00140038479174e26ec85f80bb005229a401180f3005a2d940048a6e805b007485f802914d2001c4dd800b88ea54040164005800a002c5b28475032254044dd802d973e083c012c1dd039605747d682331f41002e0a58a1b08f200145d38025001626ea012c01d08b20f5c3498d45105a20bc5cb87d7044e083c08e8b9e801320c43e380090249008e10c811505620222005c78b001500165d3801d143629a4a2080050051006e00e804b00fa3e1c6fe8c83006d0056001804b008a058c033810280231d9c6ab400d87ca028a005c0170445001e00081b28007063c5cf804b12ba000c02c8167001a002c0038f2b041e0772005c00d0016000c1f480010026000c0948167018e0162006c04b0016059c0018001031e04cc0dd8189076a0fa40068011065644a48e88d17041e0132008c133022a0e3407d400b825202d40014007800600040c781330021000e003804b000604cc10582b128e5001686a882b0fca20ec0fc8b4a8007012c4ae8b7b0006063c0bd84730bfe02c458482d308a653243b480048007012c0c78b9f2a3e11ac001800b01ee4874058947328ea1f9486a86ff0e021d443ed90db10562e9c481834501d22d944f594c913b9000e0018007031e00945cf4003800e063c5cf8003193623043f58c1d1375000e025801b0006063c099874f002a01ac1e381551a320d641e184730045005600a804b000e03dc4ae401580360054757801b031e2e7c2bc8eb0802b006c00a402384260ac403b401b8096000c0c78b9f0266044c8ed963d0312006c01a831f22b20c8c18c8c2d005e073c9df94d901b604240168022806b012c00d8003031e04cc0c483c7005f03cc003818f022e51d200dc74f01e651d4003401583163af2004c20f00f9001e0998a688007083c001818f0bc6001cb56933b01c2015a003c129031e000c2f18133173e00540d4803902ea01c463b96888007083c001818f000e4cec0044003803604a410780028037059c025801b0266063c0dd83b50312083c025818f173e04cc966832b137607741058eb08037063c0b3801b094a4e2c004401b831e04cc2f785f90ada006c08240198ece14ec01f8216801b012cae181b8801304a400c400780961f02002c00f158d000e0018009008e26ea001c0050096000c0048f31038602cc003800d056e070c059828702c235ec02f8c8b1f863db47c08f571f9a06fc74540078386001402580030012001c01788d302c1001e01a8f30800b012c0048f31000a001c0e180b3058600d2003c009000e26ea002c009007a26ec004804b007a02cc1618005016a3e3c03292e2806b3e3c0e38efc8007012c001400d808e0af405940038012003400484070006052c098818f00b62e7a001c0090066005c056805d01660a1c92a81931e62000c66f850d0256059c00b8a9302860282001c19302ce005c66f8a930bc615dc7b68003006a3f42004c009002e010403a80cd137501060208fc3019e0592020c0090b62383c0f682308013064c7988041018601540048da91cca42940ec909700a242b428685170a3249740278e9d203a0a6c02987fd100645fc3d9920d0e62400476f81db044a2eea028ce6503b2425c6d4806880130104004806300a206d40eb909880c7018c0618069832602aa031cbeb036a36e2004c04101863cc4031857d173e063c2d585a924b215040ed85170a32013c004925d00d239a47188669029901a60da90051d3e408433a82f10219018e73a81b52161015602080c303263cc402a81dd036207345cf805117d6063c0559259172d01560258e6500fa2572020c05500c609145cf8041007242b2031c0551e6215ec1228b9e80b300044dd4055819e091401c8055173d01062c085791e7d00fe09982050a25006e0349212802b005404b4019802a2e7c4dd81dd1f71005600b85e3032600540b382330171005610d823302c100463af8126801f083c9ee800f137600fc00a8011041e0204107811e802b004401f8019002a083c0a9401580320a1c03d803f001e052c28b823303b6) (q (ReplayFast.packedGroup 2 0x286c5348007174e0074aef8c630fca2cd43ed95cd226e2c22003c04b003a000453480f7000a2dec0478449032e3af2002c01d000600040028a1b14d25104219802919de43543f584530df2444459a882b11821c94169824b296e0d1437e82ff158e213411c824716ca042c5a54003803a000c0008a69217e) (ReplayFast.packedGroup 0 0x14001800116f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34479 : (runProg 6 (evenMask 217) (s34479,get4 s34479 0) p34479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h63 h64 h80 h88 h102 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u39 := (R (R (R (R (R Z5832 u56 56) u60 60) u103 103) u120 120) u124 124)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have good : Claims4 f s34479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R Z7551 u64 64),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5131,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1465 u124 124),(R Z6054 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2322 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z161,Z3797,Z7748,Z161⟩,⟨(R Z985 u81 81),Z5327,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6228,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z329,Z4787,Z329,Z329⟩,⟨(R Z1144 u88 88),Z5492,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1864,Z6388,Z1864,Z1864⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7208,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z512,(R (R Z4948 u56 56) u120 120),Z512,Z512⟩,⟨Z1348,Z5768,Z1348,Z1348⟩,⟨Z2209,(R Z6566 u64 64),Z2209,Z2209⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7622 u64 64),(R u1 Z40 1)⟩,⟨Z724,Z5194,Z724,Z724⟩,⟨(R u93 Z1494 93),Z6092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6803,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z182,Z3855,(R Z7796 u64 64),Z182⟩,⟨Z1002,(R (R Z5359 u56 56) u120 120),Z1002,Z1002⟩,⟨(R Z1736 u33 33),Z6272,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2589 49),(R (R Z7038 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z365,(R (R Z4810 u60 60) u124 124),Z365,Z365⟩,⟨Z1192,Z5540,Z1192,Z1192⟩,⟨(R u102 Z1967 102),Z6438,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2939 113),Z7278,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R (R Z4999 u60 60) u124 124),Z545,Z545⟩,⟨Z1374,(R (R Z5860 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2233,Z6638,Z2233,Z2233⟩,⟨Z3325,(R (R Z7454 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3639,(R (R Z7651 u64 64) u88 88),Z87⟩,⟨(R Z906 u17 17),Z5220,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1510 29),Z6134,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u104 Z2466 104),(R (R Z6828 u64 64) u88 88),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1031,(R (R Z5404 u56 56) u120 120),Z1031,Z1031⟩,⟨(R Z1815 u97 97),(R (R Z6312 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7083 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4845 u56 56) u120 120),Z455,Z455⟩,⟨Z1213,(R (R Z5613 u56 56) u120 120),Z1213,Z1213⟩,⟨(R u109 Z2121 109),(R Z6476 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z7383,Z2992,Z2992⟩⟩,⟨⟨Z564,Z5062,Z564,Z564⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨Z2257,Z6692,Z2257,Z2257⟩,⟨Z3382,(R (R Z7477 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R (R Z7684 u64 64) u88 88),(R u65 Z125 65)⟩,⟨Z941,(R (R Z5295 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z285,Z4754,Z285,Z285⟩,⟨Z1096,Z5443,Z1096,Z1096⟩,⟨Z1848,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z7159,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,(R (R Z4901 u60 60) u124 124),Z496,Z496⟩,⟨Z1310,Z5696,Z1310,Z1310⟩,⟨Z2177,Z6524,Z2177,Z2177⟩,⟨(R Z3049 u124 124),(R (R Z7416 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z594,Z5088,Z594,Z594⟩,⟨(R Z1437 u60 60),Z6016,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2291 u124 124),Z6742,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3458,(R Z7501 u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R Z7568 u88 88),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5141,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1475 29),Z6064,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z165,Z3813,Z7764,Z165⟩,⟨Z990,Z5333,Z990,Z990⟩,⟨Z1639,Z6242,Z1639,Z1639⟩,⟨(R u113 Z2555 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z4793,Z340,Z340⟩,⟨Z1152,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z1152,Z1152⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6408,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7227 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z519,Z4955,Z519,Z519⟩,⟨Z1353,(R (R Z5780 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2218,Z6578,Z2218,Z2218⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7438 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R Z7634 u88 88),(R u1 Z44 1)⟩,⟨(R Z750 u47 47),Z5201,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1498 93),Z6106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z6811,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩⟩,⟨⟨Z187,Z3868,Z7824,Z187⟩,⟨Z1006,Z5368,Z1006,Z1006⟩,⟨(R u102 Z1755 102),Z6282,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2603 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z4816,Z380,Z380⟩,⟨(R Z1196 u88 88),(R (R Z5568 u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1993 39),(R Z6446 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2953,(R (R Z7298 u16 16) u80 80),Z2953,Z2953⟩⟩,⟨⟨Z550,(R (R Z5009 u60 60) u124 124),Z550,Z550⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨Z2238,(R Z6650 u64 64),Z2238,Z2238⟩,⟨Z3337,(R (R Z7458 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7656 u88 88),(R u1 Z91 1)⟩,⟨Z921,(R (R Z5232 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1530 93),Z6146,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u104 Z2475 104),(R Z6838 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z247,Z4736,Z247,Z247⟩,⟨(R Z1038 u88 88),(R (R Z5413 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,(R (R Z6324 u16 16) u80 80),Z1821,Z1821⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z7106 u64 64),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z471,(R (R Z4855 u56 56) u120 120),Z471,Z471⟩,⟨(R Z1223 u56 56),(R (R Z5644 u60 60) u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2150,(R Z6486 u88 88),Z2150,Z2150⟩,⟨(R Z2996 u124 124),(R (R Z7401 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z569,Z5071,Z569,Z569⟩,⟨Z1411,Z5986,Z1411,Z1411⟩,⟨(R Z2266 u60 60),Z6704,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3399,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,Z7691,(R u65 Z129 65)⟩,⟨(R Z960 u17 17),(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6192,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),(R Z6873 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,(R (R Z4764 u56 56) u120 120),Z290,Z290⟩,⟨Z1106,Z5452,Z1106,Z1106⟩,⟨Z1852,(R Z6356 u88 88),Z1852,Z1852⟩,⟨Z2731,(R (R Z7173 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z500,Z4910,Z500,Z500⟩,⟨Z1327,Z5711,Z1327,Z1327⟩,⟨Z2182,Z6536,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7420 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z601,(R (R Z5098 u56 56) u120 120),Z601,Z601⟩,⟨Z1444,Z6024,Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z6750,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,(R (R Z7511 u64 64) u88 88),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7577 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R (R Z5154 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1486 93),Z6076,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6793,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z173,Z3842,Z7776,Z173⟩,⟨Z994,Z5345,Z994,Z994⟩,⟨(R Z1655 u80 80),Z6252,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,(R Z6959 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z349 u103 103),Z4797,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1167,(R (R Z5518 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6416,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2893,(R Z7235 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z531,Z4964,Z531,Z531⟩,⟨Z1357,(R (R Z5840 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2222,Z6588,Z2222,Z2222⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7444 u16 16) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R (R Z7642 u64 64) u88 88),(R u65 Z64 65)⟩,⟨(R Z772 u80 80),Z5208,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z6114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R Z6817 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z191,Z3876,(R Z7842 u64 64),Z191⟩,⟨Z1017,Z5376,Z1017,Z1017⟩,⟨(R u39 Z1770 39),(R (R Z6296 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4823 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1200,(R (R Z5577 u56 56) u120 120),Z1200,Z1200⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6454 u88 88),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2970 u60 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z556,Z5036,Z556,Z556⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,⟨Z2242,Z6660,Z2242,Z2242⟩,⟨Z3353,(R (R Z7469 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R Z7669 u88 88),(R u1 Z101 1)⟩,⟨Z926,(R (R Z5255 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1534 93),Z6156,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6843,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4740,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u29 Z1044 29),Z5424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R (R Z6334 u16 16) u80 80),Z1828,Z1828⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7112 u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z478,(R (R Z4865 u60 60) u124 124),Z478,Z478⟩,⟨(R u29 Z1255 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z6496,Z2159,Z2159⟩,⟨(R u63 Z3011 63),(R (R Z7406 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z579,Z5076,Z579,Z579⟩,⟨Z1415,Z5994,Z1415,Z1415⟩,⟨Z2272,(R (R Z6716 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3422,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z147,Z3763,(R Z7704 u64 64),Z147⟩,⟨Z969,Z5314,Z969,Z969⟩,⟨(R u93 Z1582 93),Z6200,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2527 49),Z6879,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z294,Z4769,Z294,Z294⟩,⟨Z1114,(R (R Z5460 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u104 Z1856 104),Z6366,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 Z2768 102),(R (R Z7192 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z504,Z4919,Z504,Z504⟩,⟨Z1336,(R (R Z5735 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z611,Z5104,Z611,Z611⟩,⟨Z1451,Z6034,Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6760,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,(R Z7530 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3581,Z7613,(R u1 Z36 1)⟩,⟨(R Z719 u80 80),(R (R Z5180 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z6084,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6799,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z177,Z3849,(R Z7786 u64 64),Z177⟩,⟨Z998,Z5353,Z998,Z998⟩,⟨Z1712,Z6260,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z7004,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,Z4803,Z353,Z353⟩,⟨Z1186,(R (R Z5529 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6428,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2927 113),Z7241,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4980,Z541,Z541⟩,⟨Z1363,(R (R Z5848 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2229,(R Z6600 u64 64),Z2229,Z2229⟩,⟨Z3319,(R (R Z7449 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7647 u88 88),(R u65 Z68 65)⟩,⟨Z883,Z5212,Z883,Z883⟩,⟨(R u29 Z1506 29),(R Z6124 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z6823 u88 88),(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,Z5380,Z1024,Z1024⟩,⟨Z1811,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4833,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1206,Z5592,Z1206,Z1206⟩,⟨(R u45 Z2084 45),(R Z6466 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z7338 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z560,(R (R Z5048 u60 60) u124 124),Z560,Z560⟩,⟨Z1396,(R (R Z5970 u16 16) u80 80),Z1396,Z1396⟩,⟨Z2249,(R Z6670 u64 64),Z2249,Z2249⟩,⟨Z3372,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7673 u88 88),(R u65 Z115 65)⟩,⟨(R Z932 u81 81),(R (R Z5265 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1554 29),Z6172,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6851,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z281,(R (R Z4748 u60 60) u124 124),Z281,Z281⟩,⟨(R u93 Z1082 93),Z5432,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R (R Z6341 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2679 u120 120) u124 124),Z7133,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z489,(R (R Z4891 u60 60) u124 124),Z489,Z489⟩,⟨(R u93 Z1292 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,Z6512,Z2171,Z2171⟩,⟨Z3045,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z588 u16 16),Z5082,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1424,Z6006,Z1424,Z1424⟩,⟨Z2281,(R (R Z6733 u16 16) u80 80),Z2281,Z2281⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z156,Z3774,(R Z7731 u64 64),Z156⟩,⟨Z980,Z5322,Z980,Z980⟩,⟨Z1606,Z6216,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4781 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1139,(R (R Z5470 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1860,Z6378,Z1860,Z1860⟩,⟨(R u102 Z2780 102),(R (R Z7199 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z508,Z4942,Z508,Z508⟩,⟨Z1344,(R (R Z5744 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2197,Z6558,Z2197,Z2197⟩,⟨Z3207,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z615,(R (R Z5112 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1461 u124 124),(R (R Z6042 u16 16) u80 80),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2318 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3496,Z7536,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z7552,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5132,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z6058,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z162,Z3799,Z7749,Z162⟩,⟨(R Z986 u81 81),Z5328,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6232 u64 64),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z331,Z4788,Z331,Z331⟩,⟨(R Z1145 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1868,(R Z6402 u88 88),Z1868,Z1868⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7209,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z513,(R (R Z4949 u60 60) u124 124),Z513,Z513⟩,⟨Z1349,(R (R Z5771 u60 60) u124 124),Z1349,Z1349⟩,⟨(R Z2210 u47 47),(R Z6568 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,Z7627,(R u1 Z41 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z5196,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1495 93),Z6094,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6805 u64 64),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z183,Z3857,Z7818,Z183⟩,⟨Z1003,(R (R Z5360 u60 60) u124 124),Z1003,Z1003⟩,⟨(R (R Z1737 u33 33) u38 38),Z6276,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2590 49),Z7064,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4811,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1193,(R (R Z5547 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u102 Z1969 102),Z6440,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2942,Z7280,Z2942,Z2942⟩⟩,⟨⟨Z546,Z5000,Z546,Z546⟩,⟨Z1376,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1376,Z1376⟩,⟨Z2235,Z6640,Z2235,Z2235⟩,⟨Z3326,(R (R Z7455 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7653 u88 88),Z88⟩,⟨(R Z907 u17 17),Z5223,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1527 93),Z6136,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2467,Z6829,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1035,(R (R Z5405 u60 60) u124 124),Z1035,Z1035⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6314 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R (R Z2650 u56 56) u60 60),Z7091,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z459,(R (R Z4846 u60 60) u124 124),Z459,Z459⟩,⟨Z1215,(R (R Z5614 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u109 Z2122 109),(R Z6478 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z565,Z5066,Z565,Z565⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨Z2260,Z6694,Z2260,Z2260⟩,⟨Z3384,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7686 u64 64) u88 88),(R u65 Z126 65)⟩,⟨(R Z957 u17 17),Z5296,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1565 29),Z6184,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6865,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4755,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1098,Z5447,Z1098,Z1098⟩,⟨(R u104 Z1849 104),Z6350,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2713 113),Z7167,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z4905,Z497,Z497⟩,⟨Z1321,(R (R Z5699 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2178,Z6528,Z2178,Z2178⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z595,Z5089,Z595,Z595⟩,⟨Z1440,Z6018,Z1440,Z1440⟩,⟨(R Z2292 u124 124),Z6743,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3460,(R Z7503 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R Z7571 u88 88),(R u65 Z20 65)⟩,⟨Z671,(R (R Z5144 u56 56) u120 120),Z671,Z671⟩,⟨(R (R u29 Z1483 29) u61 61),Z6066,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z166,Z3816,(R Z7765 u64 64),Z166⟩,⟨Z991,(R (R Z5336 u56 56) u120 120),Z991,Z991⟩,⟨Z1645,Z6244,Z1645,Z1645⟩,⟨(R u113 Z2556 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z343,Z4794,Z343,Z343⟩,⟨Z1154,(R (R Z5506 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6410,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7228 u88 88),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4959,Z522,Z522⟩,⟨Z1354,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1354,Z1354⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7441 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R Z7636 u88 88),(R u1 Z45 1)⟩,⟨Z767,Z5203,Z767,Z767⟩,⟨(R u93 Z1499 93),Z6108,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6812,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨Z188,Z3873,Z7828,Z188⟩,⟨Z1007,(R (R Z5369 u56 56) u120 120),Z1007,Z1007⟩,⟨(R u102 Z1756 102),Z6284,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2604 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4819,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1197 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1996 39),(R Z6448 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2956,(R (R Z7300 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨Z1384,Z5956,Z1384,Z1384⟩,⟨Z2239,(R Z6652 u64 64),Z2239,Z2239⟩,⟨Z3339,(R (R Z7459 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7657 u88 88),(R u1 Z92 1)⟩,⟨Z922,(R (R Z5243 u56 56) u120 120),Z922,Z922⟩,⟨(R u93 Z1531 93),Z6148,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u104 Z2478 104),Z6839,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z261,Z4737,Z261,Z261⟩,⟨Z1039,(R (R Z5415 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1822,(R (R Z6326 u16 16) u80 80),Z1822,Z1822⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z7108 u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z472,(R (R Z4856 u60 60) u124 124),Z472,Z472⟩,⟨(R Z1224 u56 56),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2151,(R Z6488 u88 88),Z2151,Z2151⟩,⟨Z2997,(R (R Z7402 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z573,Z5073,Z573,Z573⟩,⟨Z1412,Z5988,Z1412,Z1412⟩,⟨(R Z2268 u60 60),(R Z6708 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3413,(R (R Z7484 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z7696 u64 64),(R u65 Z130 65)⟩,⟨(R Z962 u17 17),(R (R Z5308 u56 56) u120 120),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6194,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),Z6874,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4765 u60 60) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1107,Z5454,Z1107,Z1107⟩,⟨Z1853,Z6358,Z1853,Z1853⟩,⟨Z2734,Z7183,Z2734,Z2734⟩⟩,⟨⟨Z501,Z4914,Z501,Z501⟩,⟨Z1329,(R (R Z5714 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7421 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z605,(R (R Z5099 u60 60) u124 124),Z605,Z605⟩,⟨Z1445,(R Z6026 u64 64),Z1445,Z1445⟩,⟨(R u45 Z2299 45),Z6751,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,Z7516,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,Z7582,(R u65 Z28 65)⟩,⟨Z714,(R (R Z5175 u60 60) u124 124),Z714,Z714⟩,⟨(R u93 Z1487 93),Z6078,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),(R Z6794 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z174,Z3843,Z7778,Z174⟩,⟨Z995,Z5346,Z995,Z995⟩,⟨(R (R Z1656 u80 80) u88 88),Z6254,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z6972 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4799,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1170,Z5522,Z1170,Z1170⟩,⟨(R u102 Z1956 102),Z6422,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2895 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,Z4966,Z536,Z536⟩,⟨Z1358,Z5841,Z1358,Z1358⟩,⟨Z2223,Z6592,Z2223,Z2223⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7446 u16 16) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R Z7643 u88 88),(R u65 Z65 65)⟩,⟨(R Z773 u80 80),Z5209,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z6118,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z6819 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z192,Z3878,(R Z7851 u64 64),Z192⟩,⟨Z1018,Z5377,Z1018,Z1018⟩,⟨(R Z1789 u33 33),(R (R Z6298 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z4826,Z406,Z406⟩,⟨Z1202,(R (R Z5578 u60 60) u124 124),Z1202,Z1202⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6456 u88 88),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R Z2972 u60 60),(R Z7332 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z557,(R (R Z5039 u60 60) u124 124),Z557,Z557⟩,⟨Z1393,Z5964,Z1393,Z1393⟩,⟨Z2243,Z6664,Z2243,Z2243⟩,⟨Z3357,(R (R Z7470 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,(R Z7670 u88 88),(R u1 Z102 1)⟩,⟨Z927,Z5258,Z927,Z927⟩,⟨(R u93 Z1535 93),Z6162,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),(R Z6847 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z275,Z4741,Z275,Z275⟩,⟨(R u93 Z1070 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1832,(R (R Z6336 u16 16) u80 80),Z1832,Z1832⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7113 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z483,(R (R Z4885 u56 56) u120 120),Z483,Z483⟩,⟨(R u93 Z1281 93),Z5661,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,Z6498,Z2164,Z2164⟩,⟨(R u63 Z3018 63),(R (R Z7408 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z580,Z5077,Z580,Z580⟩,⟨Z1416,Z5996,Z1416,Z1416⟩,⟨Z2275,(R Z6719 u88 88),Z2275,Z2275⟩,⟨Z3427,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z148,Z3764,Z7712,Z148⟩,⟨Z971,Z5316,Z971,Z971⟩,⟨(R u93 Z1590 93),Z6208,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),(R Z6880 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z4770,Z300,Z300⟩,⟨Z1127,(R (R Z5461 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u104 Z1857 104),Z6368,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 Z2770 102),(R (R Z7193 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z505,(R (R Z4934 u60 60) u124 124),Z505,Z505⟩,⟨Z1337,Z5736,Z1337,Z1337⟩,⟨Z2187,Z6552,Z2187,Z2187⟩,⟨Z3195,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z612 u80 80),Z5108,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z6036,Z1453,Z1453⟩,⟨(R u109 Z2315 109),(R Z6767 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,Z7532,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3582,Z7614,(R u1 Z37 1)⟩,⟨(R Z720 u80 80),(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1491 93),Z6086,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),Z6800,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z178,Z3850,Z7792,Z178⟩,⟨Z999,Z5356,Z999,Z999⟩,⟨(R (R Z1733 u33 33) u38 38),Z6266,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2586 49),Z7017,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z354,Z4806,Z354,Z354⟩,⟨Z1187,Z5535,Z1187,Z1187⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6432,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2928 113),Z7242,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,(R (R Z4988 u60 60) u124 124),Z542,Z542⟩,⟨Z1368,(R (R Z5850 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2230,Z6630,Z2230,Z2230⟩,⟨Z3320,(R (R Z7450 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R Z7648 u88 88),(R u65 Z69 65)⟩,⟨Z894,Z5216,Z894,Z894⟩,⟨(R u29 Z1507 29),Z6126,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z6824 u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z218,Z3882,Z218,Z218⟩,⟨Z1025,(R (R Z5399 u56 56) u120 120),Z1025,Z1025⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z6306 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2626,(R (R Z7080 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4835 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1207,(R (R Z5595 u60 60) u124 124),Z1207,Z1207⟩,⟨(R u109 Z2110 109),(R Z6468 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,(R Z7369 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z561,(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),Z561,Z561⟩,⟨Z1401,(R (R Z5972 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2251,(R Z6672 u64 64),Z2251,Z2251⟩,⟨Z3373,(R (R Z7474 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R Z7674 u88 88),(R u65 Z116 65)⟩,⟨(R Z933 u81 81),(R (R Z5274 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1555 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z6853,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4749,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1083 93),Z5437,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1845 104),(R (R Z6342 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7153,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4895 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1293 93),Z5691,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2173,Z6516,Z2173,Z2173⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7412 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z5083,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1425,Z6008,Z1425,Z1425⟩,⟨Z2283,Z6734,Z2283,Z2283⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z158,Z3793,Z7734,Z158⟩,⟨Z981,(R (R Z5323 u56 56) u120 120),Z981,Z981⟩,⟨Z1617,Z6218,Z1617,Z1617⟩,⟨(R u49 Z2532 49),(R Z6920 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4782,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1140,Z5488,Z1140,Z1140⟩,⟨(R u104 Z1861 104),Z6382,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2782 u120 120),(R (R Z7200 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z509,Z4945,Z509,Z509⟩,⟨Z1345,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1345,Z1345⟩,⟨Z2198,Z6560,Z2198,Z2198⟩,⟨Z3208,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z616 u80 80),Z5113,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1462 u124 124),(R (R Z6044 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2319 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3498,(R Z7538 u64 64),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z7556 u64 64),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5135 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1473 29),Z6060,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z163,Z3800,(R Z7753 u64 64),Z163⟩,⟨(R Z988 u81 81),Z5329,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6234 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z332,Z4789,Z332,Z332⟩,⟨(R Z1147 u88 88),(R (R Z5499 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,(R Z6404 u88 88),Z1871,Z1871⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7210,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z515,Z4950,Z515,Z515⟩,⟨Z1351,(R (R Z5775 u56 56) u120 120),Z1351,Z1351⟩,⟨(R Z2212 u47 47),Z6574,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7629 u64 64),(R u1 Z42 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z5197,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1496 93),Z6096,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),(R Z6806 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z184,Z3861,(R Z7822 u64 64),Z184⟩,⟨Z1004,Z5361,Z1004,Z1004⟩,⟨(R u102 Z1749 102),Z6278,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2591 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4814,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1194,(R (R Z5548 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u102 Z1975 102),Z6442,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2946,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z547,Z5005,Z547,Z547⟩,⟨Z1377,(R (R Z5866 u60 60) u124 124),Z1377,Z1377⟩,⟨Z2236,Z6644,Z2236,Z2236⟩,⟨Z3328,(R (R Z7456 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3642,(R Z7654 u88 88),(R u1 Z89 1)⟩,⟨(R Z908 u17 17),Z5225,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1528 93),Z6142,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u104 Z2469 104),Z6830,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u65 Z233 65),Z4733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1036 u88 88),(R (R Z5409 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1818,(R (R Z6316 u16 16) u80 80),Z1818,Z1818⟩,⟨(R Z2651 u56 56),(R Z7095 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z460,Z4847,Z460,Z460⟩,⟨Z1218,(R (R Z5635 u60 60) u124 124),Z1218,Z1218⟩,⟨(R Z2133 u97 97),(R Z6480 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2994 u124 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z567,(R (R Z5069 u56 56) u120 120),Z567,Z567⟩,⟨Z1409,(R Z5982 u88 88),Z1409,Z1409⟩,⟨(R Z2263 u60 60),Z6696,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3385,(R (R Z7480 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7688,(R u65 Z127 65)⟩,⟨(R Z958 u17 17),(R (R Z5300 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6186 u88 88),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6868 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4757,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1099,(R (R Z5450 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u104 Z1850 104),Z6352,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2714 113),Z7168,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z4908,Z498,Z498⟩,⟨Z1322,(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),Z1322,Z1322⟩,⟨Z2179,(R Z6532 u64 64),Z2179,Z2179⟩,⟨(R Z3051 u127 127),(R (R Z7418 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z599,Z5091,Z599,Z599⟩,⟨Z1441,Z6020,Z1441,Z1441⟩,⟨(R Z2293 u124 124),Z6745,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3462,(R Z7505 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7572 u88 88),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R Z5145 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1484 93),Z6068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,(R (R Z6791 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z167,Z3823,(R Z7767 u64 64),Z167⟩,⟨Z992,Z5341,Z992,Z992⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6246 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6947 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z347,(R (R Z4795 u56 56) u120 120),Z347,Z347⟩,⟨Z1155,Z5514,Z1155,Z1155⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6412,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7229 u88 88),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z524,(R (R Z4962 u56 56) u120 120),Z524,Z524⟩,⟨Z1355,(R (R Z5784 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2220,Z6584,Z2220,Z2220⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7637 u88 88),(R u65 Z62 65)⟩,⟨Z768,(R (R Z5204 u56 56) u120 120),Z768,Z768⟩,⟨Z1500,(R (R Z6110 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2365 109),Z6813,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z189,Z3874,(R Z7832 u64 64),Z189⟩,⟨Z1008,(R (R Z5370 u60 60) u124 124),Z1008,Z1008⟩,⟨(R Z1762 u97 97),Z6288,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4820,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1198 u88 88),(R (R Z5573 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R Z6450 u88 88),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,⟨Z2965,(R (R Z7301 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z554,Z5014,Z554,Z554⟩,⟨Z1385,Z5958,Z1385,Z1385⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,⟨Z3351,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3651,(R (R Z7659 u64 64) u88 88),(R u1 Z99 1)⟩,⟨Z923,(R (R Z5244 u60 60) u124 124),Z923,Z923⟩,⟨(R u93 Z1532 93),Z6152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),Z6841,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z268,Z4738,Z268,Z268⟩,⟨(R Z1040 u88 88),Z5418,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1826,(R (R Z6328 u16 16) u80 80),Z1826,Z1826⟩,⟨Z2664,(R Z7109 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z475,Z4862,Z475,Z475⟩,⟨(R Z1226 u56 56),Z5656,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2152,(R (R Z6490 u64 64) u88 88),Z2152,Z2152⟩,⟨(R Z2998 u124 124),(R (R Z7404 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z574,Z5074,Z574,Z574⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨Z2269,(R Z6709 u64 64),Z2269,Z2269⟩,⟨Z3417,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z7698,Z139⟩,⟨Z967,(R (R Z5310 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),Z6875,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4766,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1108,Z5457,Z1108,Z1108⟩,⟨Z1854,Z6362,Z1854,Z1854⟩,⟨(R Z2756 u56 56),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z502,(R (R Z4917 u56 56) u120 120),Z502,Z502⟩,⟨Z1330,Z5732,Z1330,Z1330⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,⟨Z3158,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z606,Z5100,Z606,Z606⟩,⟨Z1447,(R Z6028 u64 64),Z1447,Z1447⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6755,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3467,(R Z7521 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3572,(R Z7587 u64 64),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z715,Z5176,Z715,Z715⟩,⟨(R u93 Z1488 93),Z6080,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6795,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z175,Z3847,Z7780,Z175⟩,⟨Z996,Z5347,Z996,Z996⟩,⟨(R (R Z1657 u80 80) u88 88),Z6256,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z6973 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u103 103),Z4801,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1172,Z5525,Z1172,Z1172⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6424,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2901 49),Z7238,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z538,(R (R Z4975 u56 56) u120 120),Z538,Z538⟩,⟨Z1359,(R (R Z5844 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2224,Z6594,Z2224,Z2224⟩,⟨Z3317,(R (R Z7447 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R Z7645 u88 88),(R u65 Z66 65)⟩,⟨(R Z774 u80 80),Z5210,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1504 29),Z6120,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6820 u88 88),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z193,Z3879,Z193,Z193⟩,⟨Z1019,(R (R Z5378 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1799,(R (R Z6300 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2615 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1203,(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),Z1203,Z1203⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u120 120),(R Z6458 u88 88),(R (R u104 (R Z2081 u103 103) 104) u120 120),(R (R u104 (R Z2081 u103 103) 104) u120 120)⟩,⟨Z2978,(R Z7333 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z558,Z5040,Z558,Z558⟩,⟨Z1394,Z5966,Z1394,Z1394⟩,⟨Z2246,Z6666,Z2246,Z2246⟩,⟨Z3359,(R (R Z7471 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z7671 u88 88),(R u1 Z103 1)⟩,⟨(R Z930 u81 81),Z5261,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1536 93),Z6164,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2496 49),Z6849,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z276,Z4744,Z276,Z276⟩,⟨(R u93 Z1076 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1833,(R (R Z6338 u16 16) u80 80),Z1833,Z1833⟩,⟨(R Z2677 u120 120),(R Z7114 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z486,(R (R Z4886 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1286 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,⟨(R Z3023 u60 60),(R (R Z7409 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z581,Z5078,Z581,Z581⟩,⟨Z1418,Z6002,Z1418,Z1418⟩,⟨Z2277,Z6726,Z2277,Z2277⟩,⟨Z3430,(R Z7489 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z150,Z3765,(R Z7717 u64 64),Z150⟩,⟨Z972,Z5317,Z972,Z972⟩,⟨(R u93 Z1591 93),Z6210,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6883 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z308,Z4773,Z308,Z308⟩,⟨Z1128,Z5467,Z1128,Z1128⟩,⟨Z1858,Z6374,Z1858,Z1858⟩,⟨(R u102 Z2777 102),(R (R Z7195 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z506,Z4939,Z506,Z506⟩,⟨Z1342,(R (R Z5739 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2188,Z6554,Z2188,Z2188⟩,⟨Z3197,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z613 u80 80),Z5109,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1456,Z6038,Z1456,Z1456⟩,⟨(R u109 Z2316 109),Z6774,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3493,Z7533,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3585,(R Z7617 u64 64),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R (R Z5190 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1492 93),Z6088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6801,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z179,Z3852,(R Z7793 u64 64),Z179⟩,⟨Z1000,Z5357,Z1000,Z1000⟩,⟨(R (R Z1734 u33 33) u38 38),Z6268,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2587 49),(R Z7021 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z356,Z4808,Z356,Z356⟩,⟨Z1190,(R (R Z5538 u56 56) u120 120),Z1190,Z1190⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6434,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2933 113),Z7258,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4991,Z543,Z543⟩,⟨Z1369,(R (R Z5854 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2231,Z6632,Z2231,Z2231⟩,⟨Z3323,(R (R Z7451 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R Z7649 u88 88),(R u65 Z70 65)⟩,⟨(R Z904 u17 17),(R (R Z5218 u56 56) u120 120),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u29 Z1508 29),Z6130,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6826 u88 88),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,(R (R Z5400 u60 60) u124 124),Z1029,Z1029⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6308 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2628,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4838,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1209,(R (R Z5605 u60 60) u124 124),Z1209,Z1209⟩,⟨(R u109 Z2115 109),(R Z6470 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7378,Z2990,Z2990⟩⟩,⟨⟨Z562,(R (R Z5052 u56 56) u120 120),Z562,Z562⟩,⟨Z1404,Z5974,Z1404,Z1404⟩,⟨Z2253,Z6676,Z2253,Z2253⟩,⟨Z3375,(R (R Z7475 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R (R Z7677 u64 64) u88 88),(R u65 Z117 65)⟩,⟨(R Z934 u81 81),Z5275,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1556 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6855 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4752,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1091 u81 81),(R (R Z5440 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1846,(R (R Z6344 u16 16) u80 80),Z1846,Z1846⟩,⟨Z2681,Z7154,Z2681,Z2681⟩⟩,⟨⟨Z492,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z492,Z492⟩,⟨(R Z1304 u81 81),(R (R Z5694 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2175,Z6518,Z2175,Z2175⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7413 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5084 u56 56) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1427,Z6012,Z1427,Z1427⟩,⟨Z2286,Z6735,Z2286,Z2286⟩,⟨Z3455,Z7496,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z159,Z3794,Z7735,Z159⟩,⟨(R Z983 u81 81),(R (R Z5324 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1627 u16 16),Z6220,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z321,Z4784,Z321,Z321⟩,⟨(R Z1142 u88 88),(R (R Z5490 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1862 104),Z6384,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2787,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z510,Z4946,Z510,Z510⟩,⟨Z1346,(R (R Z5748 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2199,Z6562,Z2199,Z2199⟩,⟨Z3209,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5124 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1463 u124 124),Z6046,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2320 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3500,Z7546,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3540,(R Z7567 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),Z6062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z164,Z3811,(R Z7758 u64 64),Z164⟩,⟨Z989,Z5330,Z989,Z989⟩,⟨(R (R Z1632 u16 16) u64 64),Z6238,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z334,Z4792,Z334,Z334⟩,⟨Z1148,(R (R Z5500 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6406,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7224,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z518,Z4954,Z518,Z518⟩,⟨Z1352,(R (R Z5776 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2217,Z6576,Z2217,Z2217⟩,⟨Z3306,(R (R Z7437 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R Z7633 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z748 u16 16) u47 47),Z5198,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1497 93),Z6102,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2362 109),Z6807,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z186,Z3866,Z7823,Z186⟩,⟨Z1005,Z5367,Z1005,Z1005⟩,⟨Z1753,Z6280,Z1753,Z1753⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4815,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R Z1195 u88 88),Z5566,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1989 39),Z6444,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2952,(R (R Z7296 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z548,(R (R Z5008 u56 56) u120 120),Z548,Z548⟩,⟨Z1380,(R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124),Z1380,Z1380⟩,⟨Z2237,Z6648,Z2237,Z2237⟩,⟨Z3331,(R (R Z7457 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7655 u88 88),(R u1 Z90 1)⟩,⟨Z920,(R (R Z5231 u56 56) u120 120),Z920,Z920⟩,⟨(R u93 Z1529 93),Z6144,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u104 Z2472 104),Z6833,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z244,Z4735,Z244,Z244⟩,⟨(R Z1037 u88 88),(R (R (R (R Z5412 u56 56) u60 60) u120 120) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1820,(R (R Z6322 u16 16) u80 80),Z1820,Z1820⟩,⟨(R Z2652 u60 60),Z7101,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z465,Z4849,Z465,Z465⟩,⟨Z1222,(R (R Z5640 u60 60) u124 124),Z1222,Z1222⟩,⟨Z2136,(R Z6484 u88 88),Z2136,Z2136⟩,⟨(R Z2995 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z568,(R (R Z5070 u60 60) u124 124),Z568,Z568⟩,⟨Z1410,(R Z5984 u88 88),Z1410,Z1410⟩,⟨(R Z2265 u60 60),(R Z6700 u64 64),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3395,(R (R Z7481 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7690,(R u65 Z128 65)⟩,⟨(R Z959 u17 17),(R (R Z5304 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1567 29),(R Z6188 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,Z6869,Z2522,Z2522⟩⟩,⟨⟨(R u102 Z289 102),Z4761,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,(R (R Z5451 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u104 Z1851 104),(R Z6354 u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2720 113),(R Z7169 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4909,Z499,Z499⟩,⟨Z1323,(R (R Z5705 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2180,Z6534,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7419 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z600,Z5096,Z600,Z600⟩,⟨Z1442,Z6022,Z1442,Z1442⟩,⟨(R Z2294 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3463,(R Z7506 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7573 u88 88),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z5146,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1485 93),Z6074,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z172,Z3830,(R Z7768 u64 64),Z172⟩,⟨Z993,Z5342,Z993,Z993⟩,⟨(R Z1654 u88 88),(R Z6248 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),Z6950,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4796 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1158,(R (R Z5517 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6414,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7231 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z528,(R (R Z4963 u60 60) u124 124),Z528,Z528⟩,⟨Z1356,(R (R Z5786 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2221,Z6586,Z2221,Z2221⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R Z7641 u88 88),(R u65 Z63 65)⟩,⟨(R Z771 u80 80),(R (R Z5205 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6815,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z190,Z3875,Z7834,Z190⟩,⟨Z1009,Z5375,Z1009,Z1009⟩,⟨Z1765,(R (R Z6294 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4822 u56 56) u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1199 u88 88),(R (R Z5574 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6452 u88 88),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2969 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z555,(R (R Z5018 u60 60) u124 124),Z555,Z555⟩,⟨Z1388,Z5960,Z1388,Z1388⟩,⟨Z2241,Z6658,Z2241,Z2241⟩,⟨Z3352,(R (R Z7468 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R Z7667 u88 88),(R u1 Z100 1)⟩,⟨Z924,(R (R Z5254 u56 56) u120 120),Z924,Z924⟩,⟨(R u93 Z1533 93),Z6154,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6842,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4739,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1041 u88 88),Z5420,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1827,(R (R Z6330 u16 16) u80 80),Z1827,Z1827⟩,⟨Z2670,(R Z7111 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z476,(R (R Z4864 u56 56) u120 120),Z476,Z476⟩,⟨Z1254,(R (R Z5659 u56 56) u120 120),Z1254,Z1254⟩,⟨Z2156,(R (R Z6492 u64 64) u88 88),Z2156,Z2156⟩,⟨Z2999,(R (R Z7405 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z575,Z5075,Z575,Z575⟩,⟨Z1414,Z5992,Z1414,Z1414⟩,⟨Z2270,(R Z6712 u64 64),Z2270,Z2270⟩,⟨Z3418,(R (R Z7486 u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z7699,Z141⟩,⟨Z968,Z5313,Z968,Z968⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2526 49),Z6878,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4768,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1111,Z5458,Z1111,Z1111⟩,⟨(R u104 Z1855 104),Z6364,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2757 u38 38) u56 56),(R (R Z7191 u16 16) u80 80),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z503,(R (R Z4918 u60 60) u124 124),Z503,Z503⟩,⟨Z1335,(R (R Z5734 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z607,Z5103,Z607,Z607⟩,⟨Z1450,Z6030,Z1450,Z1450⟩,⟨(R u109 Z2313 109),Z6759,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,Z7525,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3575,Z7598,Z35⟩,⟨(R Z718 u80 80),(R (R Z5179 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z6082,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6797,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z176,Z3848,(R Z7781 u64 64),Z176⟩,⟨Z997,(R (R Z5349 u60 60) u124 124),Z997,Z997⟩,⟨(R (R Z1658 u80 80) u88 88),Z6258,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R Z6980 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4802,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1174,Z5526,Z1174,Z1174⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6426,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2921 113),Z7239,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,(R (R Z4976 u60 60) u124 124),Z539,Z539⟩,⟨Z1360,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1360,Z1360⟩,⟨Z2225,Z6596,Z2225,Z2225⟩,⟨Z3318,(R (R Z7448 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7646 u88 88),(R u65 Z67 65)⟩,⟨Z776,Z5211,Z776,Z776⟩,⟨(R u29 Z1505 29),(R Z6122 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z6822 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1023,(R (R Z5379 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1800,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4831,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1204,(R (R Z5584 u60 60) u124 124),Z1204,Z1204⟩,⟨Z2083,(R Z6460 u88 88),Z2083,Z2083⟩,⟨Z2979,(R Z7336 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z559,(R (R Z5044 u60 60) u124 124),Z559,Z559⟩,⟨Z1395,Z5968,Z1395,Z1395⟩,⟨Z2247,Z6668,Z2247,Z2247⟩,⟨Z3366,(R (R Z7472 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R Z7672 u64 64) u88 88),(R u1 Z104 1)⟩,⟨(R Z931 u81 81),(R (R Z5264 u56 56) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1553,Z6170,Z1553,Z1553⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6850,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4747 u56 56) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1077 93),Z5431,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,(R (R Z6340 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z2678 u124 124),(R (R Z7117 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z488,Z4887,Z488,Z488⟩,⟨(R u93 Z1287 93),Z5687,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6508,Z2170,Z2170⟩,⟨Z3041,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z585,Z5081,Z585,Z585⟩,⟨Z1419,Z6004,Z1419,Z1419⟩,⟨Z2279,Z6731,Z2279,Z2279⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z154,Z3769,(R Z7722 u64 64),Z154⟩,⟨Z979,Z5320,Z979,Z979⟩,⟨(R u93 Z1593 93),Z6212,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4774,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1138,(R (R Z5469 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1859,Z6376,Z1859,Z1859⟩,⟨Z2778,(R (R Z7196 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z507,Z4941,Z507,Z507⟩,⟨Z1343,(R (R Z5740 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨Z3205,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5111 u56 56) u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1460,Z6040,Z1460,Z1460⟩,⟨(R u109 Z2317 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3495,Z7534,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,Z7618,(R u1 Z39 1)⟩,⟨Z722,Z5193,Z722,Z722⟩,⟨(R u93 Z1493 93),Z6090,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2358 109),Z6802,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z181,Z3854,(R Z7795 u64 64),Z181⟩,⟨Z1001,Z5358,Z1001,Z1001⟩,⟨(R (R Z1735 u33 33) u38 38),Z6270,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2588 49),(R Z7026 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z359,(R (R Z4809 u56 56) u120 120),Z359,Z359⟩,⟨Z1191,(R (R Z5539 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6436,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2934 113),Z7273,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4995,Z544,Z544⟩,⟨Z1370,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1370,Z1370⟩,⟨Z2232,Z6636,Z2232,Z2232⟩,⟨Z3324,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R Z7650 u88 88),(R u65 Z71 65)⟩,⟨(R Z905 u17 17),(R (R Z5219 u60 60) u124 124),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u29 Z1509 29),Z6132,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6827 u88 88),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1030,Z5401,Z1030,Z1030⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6310 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2644,Z7082,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z447 65),Z4842,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,Z5611,Z1212,Z1212⟩,⟨(R u109 Z2116 109),(R Z6472 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,(R Z7382 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z563,(R (R Z5054 u60 60) u124 124),Z563,Z563⟩,⟨Z1406,Z5976,Z1406,Z1406⟩,⟨Z2255,Z6680,Z2255,Z2255⟩,⟨Z3378,(R (R Z7476 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R Z7683 u88 88),(R u65 Z118 65)⟩,⟨Z936,(R (R Z5294 u56 56) u120 120),Z936,Z936⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6178,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z284,Z4753,Z284,Z284⟩,⟨Z1095,Z5441,Z1095,Z1095⟩,⟨Z1847,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z7157 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z495,(R (R Z4899 u56 56) u120 120),Z495,Z495⟩,⟨Z1307,(R (R Z5695 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2176,Z6520,Z2176,Z2176⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7414 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R Z5085 u60 60) u124 124),Z593,Z593⟩,⟨Z1430,Z6014,Z1430,Z1430⟩,⟨(R Z2289 u124 124),(R Z6736 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3456,(R Z7500 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3795,(R Z7740 u64 64),Z160⟩,⟨(R Z984 u81 81),Z5325,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1628 u64 64),Z6224,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2550 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z328,Z4785,Z328,Z328⟩,⟨(R Z1143 u88 88),(R (R Z5491 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1863 104),Z6386,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7205,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z511,Z4947,Z511,Z511⟩,⟨Z1347,(R (R Z5750 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2205,Z6564,Z2205,Z2205⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5127,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1464 u124 124),Z6050,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3501,Z7547,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34479 ok34479)
