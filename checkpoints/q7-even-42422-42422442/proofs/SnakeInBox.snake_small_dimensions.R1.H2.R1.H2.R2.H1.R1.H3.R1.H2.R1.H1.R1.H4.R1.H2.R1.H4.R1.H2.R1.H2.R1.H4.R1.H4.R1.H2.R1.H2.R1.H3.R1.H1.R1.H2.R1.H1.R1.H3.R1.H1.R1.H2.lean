import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 936830095480487944) (lf 57349)) (node (lf 11745452171) (lf 1597536) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 786472) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 7379562419573154644020) (lf 15638241445) (lf 15638241445))) (node (node (lf 13355901063) (lf 3473693) (lf 8707610878401625505806) (lf 13355901063)) (node (lf 31339638579221) (lf 1080959579020197934) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504262754990112782) (lf 131954818023496) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 68726792478797) (lf 9371909865326282195008) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 149534722342920) (lf 3440975) (lf 91270471270436) (lf 149534722342920)) (node (lf 105565532897460) (lf 1144030862041055299) (lf 105565532897460) (lf 105565532897460)) (node (lf 118211661586583) (lf 8855392004271011168284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194345) (lf 1130538755527983112) (lf 16175194345) (lf 16175194345))) (node (node (lf 1237135) (lf 3187075) (lf 13960265798) (lf 1237135)) (node (lf 1441187619047702584) (lf 1116988373152940048) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820701) (lf 139646433230888) (lf 6241820701) (lf 6241820701)) (node (lf 113039213253971786519461942) (lf 1130531062167699512) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 1597575) (lf 14093884496544902398014) (lf 107761266884616) (lf 1597575)) (node (lf 12684992677) (lf 774708756574732316) (lf 12684992677) (lf 12684992677)) (node (lf 128107668971721) (lf 138550008840236) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798663) (lf 8855392017465150701620) (lf 7986798663) (lf 7986798663))) (node (node (lf 13422895236) (lf 3375405) (lf 9076689875064563744782) (lf 13422895236)) (node (lf 134702591025317) (lf 1135014320561684532) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 139652204838996) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823949) (lf 9371900862525073948744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801187861) (lf 3391835) (lf 936849888703348774) (lf 46732801187861)) (node (lf 1548467) (lf 1117024662070427760) (lf 1548467) (lf 1548467)) (node (lf 66526426882121) (lf 1135001672419213352) (lf 66526426882121) (lf 66526426882121)) (node (lf 9224480056519836713138) (lf 1130504671069667342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29140078370853) (lf 131954482479139) (lf 127557845188696) (lf 29140078370853)) (node (lf 1630403) (lf 918839882200645648) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 8855337969871575646252) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323383) (lf 13153894427) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 8707601870102859120652) (lf 4630683653)) (node (lf 11745452199) (lf 107213926793256) (lf 11745452199) (lf 11745452199)) (node (lf 1053954476615417994) (lf 109963242962996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642341) (lf 9298023804341949300790) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217707533) (lf 3211577) (lf 936849887495389204) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 954870336271843392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007239381) (lf 774704900767809564) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211047) (lf 9150548947436481200212) (lf 7584211047) (lf 7584211047))) (node (node (lf 954862087519248530) (lf 3211625) (lf 135251071254566) (lf 954862087519248530)) (node (lf 4094074909) (lf 14362001424) (lf 4094074909) (lf 4094074909)) (node (lf 136354006204616) (lf 963870381587218472) (lf 136354006204616) (lf 136354006204616)) (node (lf 136905641320661) (lf 1130533258775068692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 30239724216359) (lf 138551552344080) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 1144030862041055248) (lf 125908377247941) (lf 125908377247941)) (node (lf 942147) (lf 9372080991117006307372) (lf 942147) (lf 942147)) (node (lf 66528306077785) (lf 138004682899566) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2617319431) (lf 3408145) (lf 118756651761676) (lf 2617319431)) (node (lf 16107552940) (lf 810742501865848876) (lf 16107552940) (lf 16107552940)) (node (lf 114912724033677) (lf 136351656640566) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 9298276005921082507318) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918828892453707914) (lf 3195205) (lf 7969741119849947774998) (lf 918828892453707914)) (node (lf 31339772813353) (lf 963882476215304259) (lf 31339772813353) (lf 31339772813353)) (node (lf 48934106488855) (lf 9371756723147742019612) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788374758) (lf 138005084799003) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 963870385950048390) (lf 3539313) (lf 135252279214136) (lf 963870385950048390)) (node (lf 4362592303) (lf 112155286634512) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 1144024264971190312) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618513076) (lf 16845668388) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 31338833174565) (lf 12214362166) (lf 31338833174565) (lf 31338833174565)) (node (lf 963880284776317062) (lf 116558702215196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1597603) (lf 9371846805035894243374) (lf 1597603) (lf 1597603)) (node (lf 136904835801273) (lf 1130533264412213352) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 286727) (lf 14020088513050138345532) (lf 7969732104954111623176) (lf 286727)) (node (lf 59926403964965) (lf 16643981379) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311039013063) (lf 17046683688) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443547845) (lf 8855301945472603127860) (lf 16443547845) (lf 16443547845))) (node (node (lf 22541129293831) (lf 3195173) (lf 91268994875406) (lf 22541129293831)) (node (lf 64324987297813) (lf 864790088998453300) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 116561923440716) (lf 131955422757064) (lf 131955422757064)) (node (lf 68727060930605) (lf 1144019866924875840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 3162451) (lf 9002839860469435924516) (lf 82814444134824463330082835)) (node (lf 136352328261812) (lf 1080981565829988387) (lf 136352328261812) (lf 136352328261812)) (node (lf 9076798002144061571270) (lf 1080949679992864796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175177937) (lf 1130485979237498892) (lf 16175177937) (lf 16175177937))) (node (node (lf 1826959) (lf 3416479) (lf 129755660517446) (lf 1826959)) (node (lf 175926223028280) (lf 900818886352863248) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 783720899605282860) (lf 14832804045) (lf 14832804045)) (node (lf 136905775538391) (lf 1130538758749208632) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 1044949471886901256) (lf 1335443)) (node (lf 15906218125) (lf 878307490923020316) (lf 15906218125) (lf 15906218125)) (node (lf 8560262142083443769540) (lf 105564793733166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 8855401024664405458996) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3359023) (lf 118756785979406) (lf 11476770955)) (node (lf 6936804533563976614036) (lf 954870335600754742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 138552827412566) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057627309) (lf 1117002666804510792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645083369476) (lf 3408225) (lf 107763280150566) (lf 10182981059645083369476)) (node (lf 1564843) (lf 1144052854756982908) (lf 1564843) (lf 1564843)) (node (lf 66526963769417) (lf 864786790262095912) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415253) (lf 1130533258372415502) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88255274414891845003001860) (lf 13086556176) (lf 135254426697816) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 1135012667535654928) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 8855355984270085161004) (lf 2089183) (lf 2089183)) (node (lf 9372063017957968363702) (lf 1130522267014070342) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8781397853597086302220) (lf 11074084997)) (node (lf 11745419407) (lf 109962102112296) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710733) (lf 12080382004) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 9150485880549023481910) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098442) (lf 3473723) (lf 7969876226739257507860) (lf 81000834017453136398098442)) (node (lf 100617327796375) (lf 1080969474624847936) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 85768349745180) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584210991) (lf 9372026969911710318676) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3342697) (lf 108863999754296) (lf 1237015)) (node (lf 8389107741) (lf 16912449552) (lf 8389107741) (lf 8389107741)) (node (lf 1007709) (lf 900825483422728232) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 1130494776001740822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 13087506460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1144046255204073488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 7084369475098456277038) (lf 1990885) (lf 1990885)) (node (lf 13872496543863466164312) (lf 1704059) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4764852231) (lf 3358995) (lf 7305586271203111387150) (lf 4764852231)) (node (lf 1466419) (lf 918841537910636588) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117020816129425608) (lf 8855337980866691924032) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 25839664226315) (lf 3342661) (lf 9002758787979561713686) (lf 25839664226315)) (node (lf 66524279136297) (lf 1080976068271767619) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 7527136358968959959068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788341934) (lf 1130484879457419272) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1286173) (lf 3195253) (lf 108864805060676) (lf 1286173)) (node (lf 8523341871) (lf 139646432772112) (lf 8523341871) (lf 8523341871)) (node (lf 2056415) (lf 116554675683368) (lf 2056415) (lf 2056415)) (node (lf 9298276040562678857908) (lf 138002669289510) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 57728185999399) (lf 13422362691) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 136349911810076) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 9298113871936450363438) (lf 7852597349) (lf 7852597349)) (node (lf 9187586568371679461560) (lf 16846225512) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 7969741112153366380552) (lf 1106053)) (node (lf 11068532857727317475340) (lf 16912449603) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119310502125705) (lf 105564659515436) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 7527172400960118521908) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605864921497911300) (lf 3326245) (lf 7305793436785970806798) (lf 79791760605864921497911300)) (node (lf 101716973740197) (lf 954862087988478004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 110016824868412175078228012) (lf 9372081002112122585152) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 3539285) (lf 108862657576996) (lf 12013723795)) (node (lf 1007677) (lf 1117010363385823299) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061472918) (lf 9372062967922403770396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852679219) (lf 138002669076492) (lf 7852679219) (lf 7852679219))) (node (node (lf 303139) (lf 3539325) (lf 1098997070293794904) (lf 303139)) (node (lf 1581245) (lf 1144013269854748688) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 819749696624312364) (lf 14832738461) (lf 14832738461)) (node (lf 140204444672183) (lf 138002669535300) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 872488965) (lf 3162371) (lf 127552476479496) (lf 872488965)) (node (lf 1433647) (lf 107212853477404) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 117659421818926) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1144013269855109172) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3506479) (lf 6124994653782087483412) (lf 13624500363)) (node (lf 9002857884217955877012) (lf 1135007172595253302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 16912449632) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127393965) (lf 9372062992111659581512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525670547) (lf 3514795) (lf 1044949473900167206) (lf 117108525670547)) (node (lf 2056363) (lf 11543085072) (lf 2056363) (lf 2056363)) (node (lf 119311441764553) (lf 1080959575597105192) (lf 119311441764553) (lf 119311441764553)) (node (lf 66528305913909) (lf 1130485979774369812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 125905692565637) (lf 107214597963792) (lf 135255768875116) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 1117002666804314128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818524) (lf 1080958476085887020) (lf 193520556818524) (lf 193520556818524)) (node (lf 9372058511608756486326) (lf 13288128539) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 13221601413) (lf 3211529) (lf 101164465455116) (lf 13221601413)) (node (lf 131403384971407) (lf 116561319460904) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 139650057355316) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 108807751488355205487820840) (lf 9371864823832450269238) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112711552835723) (lf 3375425) (lf 118757188632596) (lf 112711552835723)) (node (lf 7010591510958326464662) (lf 1135012667535679552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 7895981168451274506268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 110621361578709332567834670) (lf 9150666042126304673878) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10256777044238822162438) (lf 3260781) (lf 1071971072872398904) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 864776894657298448) (lf 12685058221) (lf 12685058221)) (node (lf 1007711) (lf 1144019866924613672) (lf 1007711) (lf 1007711)) (node (lf 136905641205973) (lf 1130522263792844822) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 127005875364007) (lf 11544059948) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839069255) (lf 10469310492) (lf 5839069255) (lf 5839069255)) (node (lf 1990887) (lf 7379562416274619760686) (lf 1990887) (lf 1990887)) (node (lf 136905775554777) (lf 1130534362850115672) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 9597689991) (lf 3326229) (lf 7305649321597894688782) (lf 9597689991)) (node (lf 12148170899) (lf 1135014320024813612) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 131954281152576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 7822338327135587500096) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 107762206408726) (lf 9961448974183116652550)) (node (lf 66524816023593) (lf 1135019269370642508) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804250415315) (lf 8855337961075482624028) (lf 135804250415315) (lf 135804250415315)) (node (lf 1657386792662171752) (lf 1130511267736879112) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85837127663780156267462668) (lf 3252619) (lf 8560262135479863541828) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 1135001672419213328) (lf 17114341567) (lf 17114341567)) (node (lf 1126021967398977738) (lf 117654187327528) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 66528440377399) (lf 1130534359494672422) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 57727112224777) (lf 13691805772) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 11677319208) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 9372026949020989390894) (lf 7315693637) (lf 7315693637)) (node (lf 1024123) (lf 1130537662861443182) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 101164197019656) (lf 1597573)) (node (lf 11611234445) (lf 17046683715) (lf 11611234445) (lf 11611234445)) (node (lf 114912455598217) (lf 117659287601196) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 9150485879449511854132) (lf 7047274535) (lf 7047274535))) (node (node (lf 9195012228) (lf 3260711) (lf 8560181040999756775438) (lf 9195012228)) (node (lf 134702322573461) (lf 98966986031156) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430150867) (lf 14227865684) (lf 14430150867) (lf 14430150867)) (node (lf 139104127639757) (lf 7896161336625625464904) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 3490135) (lf 127554355527716) (lf 1220629)) (node (lf 1007679) (lf 139648916504672) (lf 1007679) (lf 1007679)) (node (lf 48934106603593) (lf 963864884028997672) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662515) (lf 1130537656284774412) (lf 16443662515) (lf 16443662515))) (node (node (lf 1368227) (lf 3473791) (lf 15839395948) (lf 1368227)) (node (lf 581699) (lf 1116992771199516688) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 864785692898099244) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421719) (lf 1130533261996294212) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 135249057988616) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 1134996726765027356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 876619) (lf 138550143057966) (lf 876619) (lf 876619)) (node (lf 15503777959) (lf 7379562420672666271798) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3359031) (lf 6789149498030877360148) (lf 42333143932939)) (node (lf 65424767508519) (lf 918839888039215168) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 139654083887216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368015970476) (lf 9298113888429124780108) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117110136348821) (lf 3228003) (lf 127554489745446) (lf 117110136348821)) (node (lf 4362575917) (lf 12885426192) (lf 4362575917) (lf 4362575917)) (node (lf 119311374647496) (lf 98962489376808) (lf 119311374647496) (lf 119311374647496)) (node (lf 112434676557187077582258228) (lf 1130512368053829652) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1026915284114751620) (lf 10939531280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1135019264605519888) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 9150666019036560490540) (lf 942181) (lf 942181)) (node (lf 66528440393785) (lf 118761215451224) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 7231862348606289805445) (lf 3178765) (lf 1062963870664851468) (lf 7231862348606289805445)) (node (lf 16174669997) (lf 136347495456808) (lf 16174669997) (lf 16174669997)) (node (lf 112713566560397) (lf 116560447045686) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 1080963973644025910) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552966797) (lf 3506497) (lf 6789149499130388987926) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 963880277192015939) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 783712103512260636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058031) (lf 9298276037806919712880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159239) (lf 3375473) (lf 127555697705016) (lf 12282159239)) (node (lf 16980091053) (lf 1144000075715018768) (lf 16980091053) (lf 16980091053)) (node (lf 614427) (lf 109957605818408) (lf 614427) (lf 614427)) (node (lf 139104664461493) (lf 1130537656955863062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1035927981531652258) (lf 12080021539) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127008023060679) (lf 100066027552796) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 9298023799943902789678) (lf 1925315) (lf 1925315)) (node (lf 136905775325369) (lf 1130538760896692312) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 10134610055) (lf 3293463) (lf 7305658328797149446158) (lf 10134610055)) (node (lf 16308920467) (lf 954870335063883822) (lf 16308920467) (lf 16308920467)) (node (lf 7449698319) (lf 112163608428616) (lf 7449698319) (lf 7449698319)) (node (lf 16040943787) (lf 8855392024062220468288) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3457357) (lf 118757322850326) (lf 9346855575561)) (node (lf 106115288719541) (lf 1080980471888609364) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 918820092333621276) (lf 135804250415303) (lf 135804250415303)) (node (lf 202317723697256) (lf 1130531058946473992) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 12684861581) (lf 3375481) (lf 130855037943876) (lf 12684861581)) (node (lf 1564847) (lf 864786790262095888) (lf 1564847) (lf 1564847)) (node (lf 8389402717) (lf 1144031961552699432) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260759) (lf 1130511270958104632) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 90068884478223274941366282) (lf 14362001475) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 13422362664) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 7822239241346715402292) (lf 6778560549) (lf 6778560549)) (node (lf 2072827) (lf 16846323828) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675347548) (lf 82472499068936) (lf 155653)) (node (lf 15772016811) (lf 16107044899) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 16107044904) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443613413) (lf 7527136372163099492404) (lf 16443613413) (lf 16443613413))) (node (node (lf 13356032135) (lf 3490077) (lf 8781397854696597929998) (lf 13356032135)) (node (lf 31339638464533) (lf 1135002774548742190) (lf 31339638464533) (lf 31339638464533)) (node (lf 1504262754990080014) (lf 136352864600136) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 68726792478765) (lf 1080969471202164800) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 149534722326536) (lf 3457359) (lf 7231952429390097743908) (lf 149534722326536)) (node (lf 1116998273120780468) (lf 1144030866671910996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 135804116164759) (lf 9298113862040845713436) (lf 135804116164759) (lf 135804116164759)) (node (lf 16175194321) (lf 16845438984) (lf 16175194321) (lf 16175194321))) (node (node (lf 1564823) (lf 3219847) (lf 8560262136579375169606) (lf 1564823)) (node (lf 1441187619047702584) (lf 1135002771930857488) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 1117024657037197352) (lf 8389369933) (lf 8389369933)) (node (lf 113038991888536552793096246) (lf 1130533261190987832) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 1204363) (lf 14093884496544365527102) (lf 936857583271591944) (lf 1204363)) (node (lf 11611185293) (lf 878296495806578716) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013001) (lf 139649520484396) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 9150539922645040398388) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3391789) (lf 972891878251495438) (lf 1138699)) (node (lf 134702591025301) (lf 900819991971561526) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 14362083414) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823917) (lf 8855401035659521736776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182836931262867980292) (lf 3440987) (lf 8560118003799113007142) (lf 10182836931262867980292)) (node (lf 1548459) (lf 1135039060579942512) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 1144008871808172072) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 1130512367651176462) (lf 2007157) (lf 2007157))) (node (node (lf 29140078338053) (lf 1335312) (lf 129756868477016) (lf 29140078338053)) (node (lf 1663171) (lf 954868679756480528) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 9371846803936382615596) (lf 1040479) (lf 1040479)) (node (lf 140204310192311) (lf 13154345028) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630814725) (lf 3416479) (lf 90169349013516) (lf 4630814725)) (node (lf 11745452175) (lf 107214061027368) (lf 11745452175) (lf 11745452175)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 9371810780636921724982) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42333143932933) (lf 3277113) (lf 8560117993903508357140) (lf 42333143932933)) (node (lf 101717107859607) (lf 963875879145463872) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 900805692213231644) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856897071) (lf 1080980466318442580) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954862087049461892) (lf 3228009) (lf 7969876246530466807864) (lf 954862087049461892)) (node (lf 8389107765) (lf 786448) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 100062001020968) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 1130534358286712852) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 56628540153895) (lf 139651063988240) (lf 56628540153895) (lf 56628540153895)) (node (lf 117111747289221) (lf 131948912312336) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 7084360467899201519662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528306077753) (lf 138005085552756) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4764803079) (lf 3457297) (lf 7305577264003856629774) (lf 4764803079)) (node (lf 131954281660588) (lf 864785697394393132) (lf 131954281660588) (lf 131954281660588)) (node (lf 130306155323533) (lf 138550679928886) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 9372062982216054931510) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046286980775231620) (lf 3227973) (lf 8560036930209727168534) (lf 7527046286980775231620)) (node (lf 66524279136309) (lf 112161125564492) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426915254295) (lf 7822239228152575868956) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372026984762366017710) (lf 2056219) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237595) (lf 3359091) (lf 936857587298123844) (lf 237595)) (node (lf 8523358271) (lf 6442778640) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 954875276826345512) (lf 2056413) (lf 2056413)) (node (lf 9298276040563618382004) (lf 1130504672680280102) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 22542605918217) (lf 12886237248) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 117658213859356) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8929278100447367282850) (lf 7822338317239982850094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1121531563521933528) (lf 1130534363923857512) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 548871) (lf 114852565098911132447113276) (lf 90169080578056) (lf 548871)) (node (lf 59926403915789) (lf 16644595832) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 95669054717996) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 9150449850652492824628) (lf 16443547813) (lf 16443547813))) (node (node (lf 40133315338247) (lf 3227941) (lf 7305739393590442262542) (lf 40133315338247)) (node (lf 93091568025198314593337380) (lf 900818892459933748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16107839692) (lf 117661435084876) (lf 16107839692) (lf 16107839692)) (node (lf 62129722466349) (lf 9298239982621621616704) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 3342675) (lf 101166076067876) (lf 10134659219)) (node (lf 516157) (lf 1080981565829988419) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 1116978477548699676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175145169) (lf 1130494775330652172) (lf 16175145169) (lf 16175145169))) (node (node (lf 122058542596238) (lf 3441021) (lf 134153707094086) (lf 122058542596238)) (node (lf 175926223011896) (lf 954862082686615568) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980353237) (lf 9371729710346070769708) (lf 16980353237) (lf 16980353237)) (node (lf 136905775538359) (lf 16845832248) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1597587) (lf 1148555360443547838) (lf 13959757832) (lf 1597587)) (node (lf 130304812884133) (lf 918823944650850332) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 109962840309806) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 9298122882434240004148) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3408175) (lf 127552879132686) (lf 13624254603)) (node (lf 9002857885867424759972) (lf 963870381587324982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158293) (lf 139652339056726) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104127590605) (lf 9150666034429723279432) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 3440993) (lf 936857585284857894) (lf 83418980840616371454885892)) (node (lf 2056383) (lf 1144052856904466556) (lf 2056383) (lf 2056383)) (node (lf 12691900403601495457864) (lf 900815587817930792) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727329415221) (lf 1130537656418992142) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274414894044026257412) (lf 107213926793232) (lf 134155988795496) (lf 88255274414894044026257412)) (node (lf 46734143692805) (lf 1144019866924613648) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348696) (lf 8855392013067104190508) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957968232630) (lf 1130531063107223622) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 91268860657676) (lf 13221568645)) (node (lf 16040452263) (lf 109955995164712) (lf 16040452263) (lf 16040452263)) (node (lf 59928551661581) (lf 131953475846196) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 9298059833138968330294) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 1044949472692207636) (lf 81000834017453136196747268)) (node (lf 135801968418967) (lf 1080969471201927232) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 1080949679992406044) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523735147) (lf 9372062998708729348180) (lf 8523735147) (lf 8523735147))) (node (node (lf 1252030384766599174) (lf 3178861) (lf 972891881070067768) (lf 1252030384766599174)) (node (lf 12953559221) (lf 17046683664) (lf 12953559221) (lf 12953559221)) (node (lf 761883) (lf 105559559241768) (lf 761883) (lf 761883)) (node (lf 139104933028069) (lf 1130504671606538262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88859811120682653817520134) (lf 1335336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1135043453861691408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 7896026214343152943150) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466033208) (lf 2056400) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 2617434119) (lf 3178773) (lf 936831195394785294) (lf 2617434119)) (node (lf 3691421747) (lf 954857684640227372) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 116561118134336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465800) (lf 9150485886046581620800) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 25839664226311) (lf 3162439) (lf 9076545764274534137878) (lf 25839664226311)) (node (lf 35737953542185) (lf 1080976073842098252) (lf 35737953542185) (lf 35737953542185)) (node (lf 103366625961301253300994070) (lf 7822284264148849655836) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144045712696983726) (lf 1130485978969063432) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10478164980977407000588) (lf 3277173) (lf 972891881875374148) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 783720896249823248) (lf 12953575607) (lf 12953575607)) (node (lf 1728715) (lf 1080980466318344232) (lf 1728715) (lf 1728715)) (node (lf 2023543) (lf 1130522264866586662) (lf 2023543) (lf 2023543))) (node (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 138548935098396) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 1080959575597514798) (lf 7047258181) (lf 7047258181)) (node (lf 1121531562716496056) (lf 1130534364192292972) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 8560036922513145774088) (lf 1138821)) (node (lf 11068532865973856059404) (lf 16913031292) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 109962706092076) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 7822320306140008218676) (lf 7449944167) (lf 7449944167))) (node (node (lf 9740205152082650513412) (lf 3162407) (lf 107761669537806) (lf 9740205152082650513412)) (node (lf 101716973740181) (lf 954862082686738484) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 138552156323916) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091627) (lf 7822338331533634011208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3359063) (lf 13959987236) (lf 14161207443)) (node (lf 516147) (lf 1135024762163740739) (lf 516147) (lf 516147)) (node (lf 9076798001593970114710) (lf 9372080982320913285148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395719213236274) (lf 972854493581082636) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 319523) (lf 3359103) (lf 1108004269548552280) (lf 319523)) (node (lf 1581241) (lf 864791188308672528) (lf 1581241) (lf 1581241)) (node (lf 16980353181) (lf 9297978762848117375020) (lf 16980353181) (lf 16980353181)) (node (lf 136905775440087) (lf 972885277557686299) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 129751499767816) (lf 1409359877)) (node (lf 61026049810471) (lf 1080953531236483100) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443753096) (lf 11677728814) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 9298239976024551850036) (lf 16040911015) (lf 16040911015))) (node (node (lf 909820592747806859) (lf 3522863) (lf 6789140490831622602772) (lf 909820592747806859)) (node (lf 9002857885867424645268) (lf 1144014371850010678) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 17046683744) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167116) (lf 9372081006510169096264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283283) (lf 3539297) (lf 13960003622) (lf 117110136283283)) (node (lf 1126004373065187498) (lf 11677319184) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136903762043093) (lf 1116988373152940072) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727329169461) (lf 1130494775867523092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229436549) (lf 105564055535632) (lf 134156391448686) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1135017065582231568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556818520) (lf 1116987273641721900) (lf 193520556818520) (lf 193520556818520)) (node (lf 2039929) (lf 13288562758) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 7969876222341210996748) (lf 11074183301)) (node (lf 131403384938639) (lf 117660831105064) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 105565330604086) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 8855392018564662329398) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049477) (lf 3408193) (lf 135249863294996) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 1144019869408149568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 774704904257503260) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203907735787) (lf 9372026971011221946454) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1252047979033059334) (lf 3342701) (lf 13960151096) (lf 1252047979033059334)) (node (lf 12685058205) (lf 1080949679992307728) (lf 12685058205) (lf 12685058205)) (node (lf 778267) (lf 918844280247222312) (lf 778267) (lf 778267)) (node (lf 136905641205941) (lf 1130531059885998102) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005338427527) (lf 13087637548) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839052807) (lf 94568469331996) (lf 5839052807) (lf 5839052807)) (node (lf 1892547) (lf 7822284274044454305838) (lf 1892547) (lf 1892547)) (node (lf 136905775554745) (lf 1098997064119549979) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10134560903) (lf 3162391) (lf 90169483231246) (lf 10134560903)) (node (lf 16308936883) (lf 1144008874291871788) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 136352327729216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 8855355995265201438784) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3342663) (lf 108861718052886) (lf 11745222795)) (node (lf 11511308765289750364200) (lf 1144026468625399884) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 119311441748119) (lf 9150485866255372320796) (lf 119311441748119) (lf 119311441748119)) (node (lf 1657386792662171752) (lf 1130512367248523272) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312397) (lf 3277175) (lf 118760409858116) (lf 10537312397)) (node (lf 12819292335) (lf 1144008871808172048) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 1080981565829988392) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 1130537658029604902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57728185999369) (lf 14228414548) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 12080021544) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 9298276001523035996206) (lf 7315693605) (lf 7315693605)) (node (lf 1040507) (lf 1130538762373087342) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 2089087) (lf 7305793433487435923464) (lf 1138823)) (node (lf 15906218155) (lf 17047249022) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906181) (lf 11543511084) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986864231) (lf 9298059832039456702516) (lf 7986864231) (lf 7986864231))) (node (node (lf 109960357789828) (lf 3309863) (lf 8707754993589701623822) (lf 109960357789828)) (node (lf 103916265447589) (lf 98962489499700) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309199059) (lf 131955623329876) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639725) (lf 8855392028460266979400) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004465171) (lf 3211609) (lf 129753378816036) (lf 29139004465171)) (node (lf 417835) (lf 139646433230915) (lf 417835) (lf 417835)) (node (lf 66526426882133) (lf 94564442800168) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880275) (lf 1130538755796418572) (lf 16577880275) (lf 16577880275))) (node (node (lf 1400995) (lf 3506559) (lf 15973613678) (lf 1400995)) (node (lf 614467) (lf 1135007169977434128) (lf 614467) (lf 614467)) (node (lf 794719) (lf 8855301941074556616748) (lf 794719) (lf 794719)) (node (lf 140204310421687) (lf 1130534361507938372) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 6789068428839538032652) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 1135014318951071772) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 7822284278442500816950) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559941) (lf 3424567) (lf 7969741118750436147220) (lf 15944059559941)) (node (lf 65424767508503) (lf 918839882200670272) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 138555109113976) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007367613317292) (lf 9371900864724097204300) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283269) (lf 3309923) (lf 129753513033766) (lf 117110136283269)) (node (lf 4362575901) (lf 13422362640) (lf 4362575901) (lf 4362575901)) (node (lf 136354006221012) (lf 1080962874132037672) (lf 136354006221012) (lf 136354006221012)) (node (lf 112434528969722038816768052) (lf 138002669142036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026919682161262724) (lf 13087014928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713432342661) (lf 1080980466318344208) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 9372026947921477763116) (lf 942183) (lf 942183)) (node (lf 66528440295513) (lf 138003206504536) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1105927) (lf 3244301) (lf 13959790604) (lf 1105927)) (node (lf 16174817455) (lf 138549404860456) (lf 16174817455) (lf 16174817455)) (node (lf 130305886871693) (lf 117659958689846) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 1135007169977778230) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 774704907278172292) (lf 3522881) (lf 7231871356900223533078) (lf 774704907278172292)) (node (lf 9076653868811560468630) (lf 1080973874818842696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 8855220867485170778140) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735727) (lf 137998775836694) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 3408241) (lf 129754720993336) (lf 14429642887)) (node (lf 16980091037) (lf 95660598951952) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608356753915930) (lf 1080973869248479272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 1130538756467507222) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1035923583015338118) (lf 12080930868) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118210990497927) (lf 105563585773596) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 9371810776238875213870) (lf 1925283) (lf 1925283)) (node (lf 136905641238745) (lf 14496235547) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208351879) (lf 3375389) (lf 936839991487938574) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 963865983540813870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 116561655005256) (lf 7449665551) (lf 7449665551)) (node (lf 9224444023324234301610) (lf 9150539929242110165056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224988445433233416) (lf 3490125) (lf 135249997512726) (lf 1224988445433233416)) (node (lf 136901614297269) (lf 1117009268907638868) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 9298077833243826683932) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507192107241) (lf 1130533257969762312) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832345229) (lf 3424633) (lf 134153572876356) (lf 14832345229)) (node (lf 17114325167) (lf 900815587817930768) (lf 17114325167) (lf 17114325167)) (node (lf 6510321693) (lf 131948912312360) (lf 6510321693) (lf 6510321693)) (node (lf 69826975260727) (lf 1130512370469748792) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745468587) (lf 14362894422) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 13690830888) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 819754094670823476) (lf 15906709733) (lf 15906709733)) (node (lf 2089211) (lf 16846340214) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286725) (lf 14020088513050675347516) (lf 6125057697579801018376) (lf 286725)) (node (lf 8633859947400709554314) (lf 16107462768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 16643981352) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 7822284277342989189172) (lf 15906676933) (lf 15906676933))) (node (node (lf 7305658333200028598407) (lf 3522845) (lf 9002758783581515202574) (lf 7305658333200028598407)) (node (lf 64325255864357) (lf 1135014320159031342) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 138551887888456) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930661) (lf 1116998268757999680) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1543675923) (lf 3490127) (lf 7305739405685070168100) (lf 1543675923)) (node (lf 136351858475188) (lf 117654187327555) (lf 136351858475188) (lf 136351858475188)) (node (lf 122609976533143) (lf 9371900838335818137628) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 1130481581190922252) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1826967) (lf 3375485) (lf 118760544075846) (lf 1826967)) (node (lf 1441187619047702584) (lf 819754091852234768) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241755165) (lf 1144046255204073512) (lf 6241755165) (lf 6241755165)) (node (lf 113039213253971785714155574) (lf 1130534360702631992) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 108860778528776) (lf 1335435)) (node (lf 15906218149) (lf 783715955829489692) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 98967723868206) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 9298113875234985246772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3457325) (lf 1071971070053826574) (lf 1006739467)) (node (lf 103915996881045) (lf 918834384642531382) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 131955757547606) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 9150548940839411433544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182981046450943836164) (lf 3318163) (lf 101166210285606) (lf 10182981046450943836164)) (node (lf 2056381) (lf 1144046259834699888) (lf 2056381) (lf 2056381)) (node (lf 66526963769429) (lf 810743593928343592) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867123) (lf 1130522263255973902) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 55528894341157) (lf 1597456) (lf 130856380121176) (lf 55528894341157)) (node (lf 1728707) (lf 1080969471201902608) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 7896125292435443646508) (lf 17114587351) (lf 17114587351)) (node (lf 135805189939383) (lf 16845930564) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6789149493632830849036) (lf 9463472261)) (node (lf 16040452267) (lf 105564055535656) (lf 16040452267) (lf 16040452267)) (node (lf 59928551710789) (lf 116560312827956) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500738633) (lf 7896107283534492270646) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42334217805837) (lf 3359035) (lf 8781478922788425629716) (lf 42334217805837)) (node (lf 135802102669479) (lf 105564055797824) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 954848888546983964) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523751535) (lf 9150666041026793046100) (lf 8523751535) (lf 8523751535))) (node (node (lf 7822230220957683957892) (lf 3260777) (lf 107764488110136) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 16107044880) (lf 4094009373) (lf 4094009373)) (node (lf 761939) (lf 1116992771199516712) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 1130537656821645332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 30239724199943) (lf 10940022812) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172896167502018) (lf 138546787385360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 810743596881182766) (lf 1892581) (lf 1892581)) (node (lf 66528305946681) (lf 138005219770486) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1543626759) (lf 3490065) (lf 6124994650483552600078) (lf 1543626759)) (node (lf 16107700398) (lf 878307491996762156) (lf 16107700398) (lf 16107700398)) (node (lf 130306960629957) (lf 139650191573046) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621465828) (lf 7527172407557188288576) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918828892453707908) (lf 3260741) (lf 8707610882799672016918) (lf 918828892453707908)) (node (lf 35737953558569) (lf 112156629106755) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426781003847) (lf 819740900531290140) (lf 65426781003847) (lf 65426781003847)) (node (lf 1080995317913796782) (lf 1130480481410842632) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 221203) (lf 3506547) (lf 7969885260326791331908) (lf 221203)) (node (lf 4228309039) (lf 131948911853584) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 1080976068271767592) (lf 1827027) (lf 1827027)) (node (lf 9150688575524852891828) (lf 1130511269750145062) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 57727112241189) (lf 12885450816) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 10469769244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 918829987938271278) (lf 1876069) (lf 1876069)) (node (lf 1121531563521933496) (lf 1130537662458789992) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548883) (lf 139104664527069) (lf 6789149491433807593480) (lf 548883)) (node (lf 11068316684945203691532) (lf 16912449571) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 98967589650476) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 9298023803242437673012) (lf 15369543845) (lf 15369543845))) (node (node (lf 40134926016521) (lf 3260709) (lf 936849887092736014) (lf 40134926016521)) (node (lf 93091568025198314593337364) (lf 918833290969448500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16107839688) (lf 13690994764) (lf 16107839688) (lf 16107839688)) (node (lf 68726792233005) (lf 9298276011418640646208) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 3391829) (lf 7969876235535350530084) (lf 12013707411)) (node (lf 499755) (lf 1080981571400237142) (lf 499755) (lf 499755)) (node (lf 9076798002144061571222) (lf 1134992876326617116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085498367919587536) (lf 1130504670935449612) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1581213) (lf 3473789) (lf 1044953874765250648) (lf 1581213)) (node (lf 12953575609) (lf 1116991671687872528) (lf 12953575609) (lf 12953575609)) (node (lf 14832803997) (lf 7379508371979579588652) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672231) (lf 891820483057057819) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 7158066364012550996100) (lf 1148555359906676926) (lf 8560262102494514708488) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 918841536836894748) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 112161863598126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1080962874132398132) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3440943) (lf 130851414065166) (lf 11476787339)) (node (lf 9002857885867424759956) (lf 100066497658934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 16107044960) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590573) (lf 9372026963314640552008) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645553156100) (lf 3473761) (lf 108862791794726) (lf 10182981059645553156100)) (node (lf 1466539) (lf 10469212176) (lf 1466539) (lf 1466539)) (node (lf 12691900407449987498056) (lf 963865983540641832) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867093) (lf 1130538755930636302) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 99517413499013) (lf 107214061027344) (lf 135255500439656) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 954873077803057168) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585320401457348696) (lf 9371900847131911159852) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9150697582724241866934) (lf 1130537660177088582) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 936849886958518284) (lf 10000375941)) (node (lf 16040452239) (lf 109964249595944) (lf 16040452239) (lf 16040452239)) (node (lf 12249124504285601153092) (lf 136351522422836) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66527500509225) (lf 9371846809433940754486) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049483) (lf 3522875) (lf 13959856148) (lf 95118293049483)) (node (lf 105015642742935) (lf 1116998268757762112) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206549) (lf 1134992876326158364) (lf 134705007206549) (lf 134705007206549)) (node (lf 7449960495) (lf 9372081013107238862932) (lf 7449960495) (lf 7449960495))) (node (node (lf 1252047976952643590) (lf 3195245) (lf 1044949475108126776) (lf 1252047976952643590)) (node (lf 12953559213) (lf 774704900767711248) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 1080969471201902632) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 1130511268676403222) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 88859811120685952352403462) (lf 548904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 1144050653250650128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 819750796135940142) (lf 1876131) (lf 1876131)) (node (lf 13872496542763149099064) (lf 1130531064315183192) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 4764917767) (lf 3195157) (lf 82472901722126) (lf 4764917767)) (node (lf 7717937171) (lf 954870334929666092) (lf 7717937171) (lf 7717937171)) (node (lf 8117504253868195217548) (lf 117660629778496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621449416) (lf 9298059838636526469184) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1140973575) (lf 3211591) (lf 91269531746326) (lf 1140973575)) (node (lf 66524816023605) (lf 1117004865827602499) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 8855301932278463594524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 1130494775062216712) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606868) (lf 3309941) (lf 1044949475913433156) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 918828887084204048) (lf 12953575599) (lf 12953575599)) (node (lf 2056403) (lf 1117009263874179112) (lf 2056403) (lf 2056403)) (node (lf 69827109511283) (lf 1130531060959739942) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 31338833158153) (lf 13691543628) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259987013) (lf 139648446742556) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1135002771931267118) (lf 7047258149) (lf 7047258149)) (node (lf 1121530463204868280) (lf 1130537662727225452) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 91268592222216) (lf 1204357)) (node (lf 11068532865973856010252) (lf 17046683683) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 119311039013061) (lf 112161729380396) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 7896107282434980642868) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152083120300038) (lf 3211559) (lf 936857583674245134) (lf 9740205152083120300038)) (node (lf 99517816152213) (lf 954870335466537012) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839151123) (lf 139651667968076) (lf 5839151123) (lf 5839151123)) (node (lf 132507057873101) (lf 8855355999663247949896) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161436819) (lf 3408215) (lf 8560262117887677497380) (lf 14161436819)) (node (lf 516139) (lf 131954482479200) (lf 516139) (lf 516139)) (node (lf 1777753) (lf 900814488306286632) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 1130522263121756172) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 3383707) (lf 14497218648) (lf 352291)) (node (lf 1597507) (lf 954863182198259728) (lf 1597507) (lf 1597507)) (node (lf 1135028616360984732) (lf 7379562415175108132908) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 136905775440055) (lf 1130522266879852612) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 130851011411976) (lf 2483101701)) (node (lf 61026049777679) (lf 1080971123422527516) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9372062981116543303732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 3391797) (lf 8707601874500905631764) (lf 1155085)) (node (lf 1499191) (lf 900825483422728227) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 136355548954736) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368016167084) (lf 954875277631717452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339626117) (lf 3162467) (lf 8560262118987189125158) (lf 99516339626117)) (node (lf 1548349) (lf 12080021520) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 1144009971319816232) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434676557187077582389332) (lf 1130504671472320532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 810742502000967812) (lf 116561319460880) (lf 135256305746036) (lf 810742502000967812)) (node (lf 97926681115943859833552900) (lf 1144024264971190288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556802136) (lf 1135001672419639340) (lf 193520556802136) (lf 193520556802136)) (node (lf 66528440393833) (lf 16845946950) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 13221666949) (lf 3293449) (lf 107761535320076) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 10939531304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323595) (lf 109963377180726) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807751456828358694338600) (lf 9150539923744552026166) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479093893) (lf 3440961) (lf 6125057705276382412822) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 963880277192015907) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 9150359765465805717532) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192090799) (lf 9298276023513268551766) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 3162479) (lf 118759604551736) (lf 12282159251)) (node (lf 16980091061) (lf 1116978477548142608) (lf 16980091061) (lf 16980091061)) (node (lf 680011) (lf 954873077803057192) (lf 680011) (lf 680011)) (node (lf 136905641074869) (lf 1130533258909286422) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 127005875298439) (lf 11678277678) (lf 127005875298439) (lf 127005875298439)) (node (lf 6912794631) (lf 95667980976156) (lf 6912794631) (lf 6912794631)) (node (lf 1892515) (lf 864786792409727022) (lf 1892515) (lf 1892515)) (node (lf 136905775456473) (lf 1098997064589541464) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11208302727) (lf 3211543) (lf 6789149494732342476814) (lf 11208302727)) (node (lf 12282388627) (lf 819750800632234030) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 138551351017536) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726091) (lf 9150503900445091135552) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3457353) (lf 972891878788366358) (lf 11745222791)) (node (lf 11511308769138242404392) (lf 116554675683395) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 122610110881991) (lf 7822338307344378200092) (lf 122610110881991) (lf 122610110881991)) (node (lf 202317723713644) (lf 138002669043720) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 12684861589) (lf 3309943) (lf 127556503011396) (lf 12684861589)) (node (lf 1564855) (lf 810743593928343568) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 1117010363385823272) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 1130538757541249062) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1400875) (lf 14227767363) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 12214255656) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 7084369478396991160372) (lf 7852564549) (lf 7852564549)) (node (lf 1007731) (lf 16846274670) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204359) (lf 14093884496544902529118) (lf 936856483759947784) (lf 1204359)) (node (lf 95119232770189) (lf 89620666974236) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 131952938975276) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927751) (lf 9371846808334429126708) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 3326247) (lf 8781541969884674048014) (lf 109960357789828)) (node (lf 103916265447573) (lf 107214464090164) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916691) (lf 136353669906516) (lf 14295916691) (lf 14295916691)) (node (lf 130307900154029) (lf 9150539933640156676168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 3277145) (lf 130852890460196) (lf 46731190509587)) (node (lf 94905178124558540946620442) (lf 139651063988320) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348809) (lf 1080958476085461032) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 16845471756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 3539327) (lf 16376266868) (lf 1466531)) (node (lf 680003) (lf 1144014369366392848) (lf 680003) (lf 680003)) (node (lf 8523620447) (lf 7527172396562072010796) (lf 8523620447) (lf 8523620447)) (node (lf 135805995245751) (lf 1130537660042870852) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7969660049559096819724) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1144021518205829148) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 100067638165556) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 864791190456238134) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3473719) (lf 91269397528596) (lf 24740957921293)) (node (lf 65424633159703) (lf 918841539252813888) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530389) (lf 139654620758136) (lf 119311307530389) (lf 119311307530389)) (node (lf 1957999) (lf 9150548943038434689100) (lf 1957999) (lf 1957999))) (node (node (lf 810733704834072708) (lf 3342691) (lf 130853024677926) (lf 810733704834072708)) (node (lf 8389140541) (lf 13690830864) (lf 8389140541) (lf 8389140541)) (node (lf 1117012018962530504) (lf 1144013269854748712) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187076642734132) (lf 1130522263658627092) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8412526040113556504708) (lf 131954482479120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 1117009263874179088) (lf 125908377215173) (lf 125908377215173)) (node (lf 843843) (lf 9298276000423524368428) (lf 843843) (lf 843843)) (node (lf 66528440295481) (lf 138004280246376) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1006706695) (lf 3162383) (lf 8707836057283482812428) (lf 1006706695)) (node (lf 16174817453) (lf 139648916504616) (lf 16174817453) (lf 16174817453)) (node (lf 121510062301381) (lf 12214599734) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 9150666024534118629430) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918820095354028164) (lf 3547567) (lf 7305658333195195957270) (lf 918820095354028164)) (node (lf 1515577) (lf 954875276826345539) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 9371729701549977747484) (lf 1761367) (lf 1761367)) (node (lf 140203773485231) (lf 137999849668635) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429905047) (lf 3457393) (lf 130854232637496) (lf 14429905047)) (node (lf 1564735) (lf 100059182333968) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1117002666804314152) (lf 1827037) (lf 1827037)) (node (lf 134705544077493) (lf 16845553686) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1035927981061849222) (lf 12080144436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023044231) (lf 109961632350236) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 8855337970971087274030) (lf 1990851) (lf 1990851)) (node (lf 136905641238713) (lf 14496522328) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13355835527) (lf 3391773) (lf 7969741115451901263886) (lf 13355835527)) (node (lf 1482805) (lf 95668451147822) (lf 1482805) (lf 1482805)) (node (lf 1504262754990112838) (lf 117661166649416) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 1941613) (lf 9298113881832055013440) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 3539277) (lf 6789149506826970382372) (lf 1224988445433233416)) (node (lf 136902151184567) (lf 1135023662652096579) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415255) (lf 9371864809538799108124) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194349) (lf 1130534357481406472) (lf 16175194349) (lf 16175194349))) (node (node (lf 103914386137229) (lf 3449251) (lf 972891882009591878) (lf 103914386137229)) (node (lf 2089151) (lf 954858784151683088) (lf 2089151) (lf 2089151)) (node (lf 6241820749) (lf 136347495694376) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 138002669436984) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11611234443) (lf 1335392) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 14227767336) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443580645) (lf 9150404814656219037748) (lf 16443580645) (lf 16443580645)) (node (lf 2056435) (lf 936825697433911304) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 155655) (lf 14020088513050675216444) (lf 6789140484234552836104) (lf 155655)) (node (lf 1417261) (lf 16107724912) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 16912449576) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 864790090944610356) (lf 15906676901) (lf 15906676901))) (node (node (lf 1122313) (lf 3178789) (lf 9076545759876487626766) (lf 1122313)) (node (lf 64325255864341) (lf 1144009973803499566) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027423944) (lf 139651399532616) (lf 14027423944) (lf 14027423944)) (node (lf 68727060930637) (lf 1135012667535917120) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5570207763) (lf 3539279) (lf 7969822192339821985828) (lf 5570207763)) (node (lf 136352328261814) (lf 117660831187030) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804116066455) (lf 9150548916650155622428) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175177961) (lf 1130484879725854732) (lf 16175177961) (lf 16175177961))) (node (node (lf 1564815) (lf 3391869) (lf 127556637229126) (lf 1564815)) (node (lf 175926223028284) (lf 864790088797028368) (lf 175926223028284) (lf 175926223028284)) (node (lf 8389369885) (lf 1144050653250650152) (lf 8389369885) (lf 8389369885)) (node (lf 140204444672243) (lf 1130537659237564472) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1597579) (lf 1148555360443678942) (lf 972891877848842248) (lf 1597579)) (node (lf 12684992653) (lf 878297595318222876) (lf 12684992653) (lf 12684992653)) (node (lf 128107668906121) (lf 100067235512366) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 9371900851529957670964) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3522861) (lf 13959806990) (lf 9597722763)) (node (lf 134702322458773) (lf 954863182198366262) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 136353804124246) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091565) (lf 9371909869724328706120) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645553156114) (lf 3375457) (lf 936856485773213734) (lf 10182981059645553156114)) (node (lf 1564851) (lf 1135043458626453624) (lf 1564851) (lf 1564851)) (node (lf 66526426865737) (lf 819750793317302312) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528306159701) (lf 1130531059349127182) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88255274378863047984037892) (lf 89620666875920) (lf 134154915053656) (lf 88255274378863047984037892)) (node (lf 1613893) (lf 1116998268757737488) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 918828888426643500) (lf 1827031) (lf 1827031)) (node (lf 9372063017957968363734) (lf 138002669551686) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 936839991353720844) (lf 10000343173)) (node (lf 12819226791) (lf 109955994943523) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 117659824472116) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139051561) (lf 8855337975369133785142) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 80999653353768227677749252) (lf 3391803) (lf 101165002326036) (lf 80999653353768227677749252)) (node (lf 135802102669463) (lf 105559559266368) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 963856087935942684) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574767) (lf 9298239993616737894484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087519248516) (lf 3309929) (lf 9002902921859335503928) (lf 954862087519248516)) (node (lf 8389107757) (lf 16643981328) (lf 8389107757) (lf 8389107757)) (node (lf 761931) (lf 1135007169977434152) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 16845537300) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 56628540203047) (lf 10469531676) (lf 56628540203047) (lf 56628540203047)) (node (lf 7822338331541218279556) (lf 1117024657037197328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 9150395804158429397038) (lf 1925349) (lf 1925349)) (node (lf 66527500640313) (lf 1703963) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2617368583) (lf 3522833) (lf 7231799294908138962958) (lf 2617368583)) (node (lf 16107700396) (lf 918828892922937388) (lf 16107700396) (lf 16107700396)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 7822320312737077985344) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171471) (lf 3293509) (lf 8781397859094644441110) (lf 1171471)) (node (lf 66524816023607) (lf 112163273048140) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 7379562406379015110684) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 1130481580922486792) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 221195) (lf 3178869) (lf 8560181070686570725444) (lf 221195)) (node (lf 8523341879) (lf 138546786926608) (lf 8523341879) (lf 8523341879)) (node (lf 1827019) (lf 963886874261880872) (lf 1827019) (lf 1827019)) (node (lf 9298262528114529304756) (lf 1130512369261789222) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 31338833174537) (lf 13087801408) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 131951865233436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315726437) (lf 954858784957300782) (lf 7315726437) (lf 7315726437)) (node (lf 1121531563521802424) (lf 1130538761970434152) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664527037) (lf 936839991085285384) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 16912769148) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906183) (lf 100067101294636) (lf 128107668906183) (lf 128107668906183)) (node (lf 9003074085041038983332) (lf 9371810779537410097204) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9740205138888510980100) (lf 3309861) (lf 101164599672846) (lf 9740205138888510980100)) (node (lf 93091568025196665124454420) (lf 918833285130903604) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131955422757064) (lf 131955086458956) (lf 131955422757064) (lf 131955422757064)) (node (lf 110016382146554406048989228) (lf 9372062987713613070400) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 3424597) (lf 107763145932836) (lf 14161191059)) (node (lf 499739) (lf 1117010363385823267) (lf 499739) (lf 499739)) (node (lf 9076770979996205891734) (lf 1144000075715575836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 1130512367516958732) (lf 7986913395) (lf 7986913395))) (node (node (lf 1573020) (lf 3506557) (lf 1062968273274765400) (lf 1573020)) (node (lf 1581247) (lf 1135006070465789968) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 810742497369554988) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672215) (lf 1130512371275055172) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 118756383326216) (lf 1089541)) (node (lf 8707709974640019669132) (lf 954870333855924252) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262138234951729288) (lf 116559910174766) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 1135006070466150452) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3457327) (lf 134149948997646) (lf 13624270987)) (node (lf 9002839869819446395028) (lf 1080963977066709046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 16643981408) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307497500845) (lf 9298276015816687157320) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516339626131) (lf 3490145) (lf 972891879862108198) (lf 99516339626131)) (node (lf 2056371) (lf 327696) (lf 2056371) (lf 2056371)) (node (lf 12691900407449987481672) (lf 95663954444328) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 68727597867061) (lf 16845488142) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 125906229502117) (lf 107214463729680) (lf 134156257230956) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1080973869248479248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 9371909854331165917228) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9372063017957162926262) (lf 1130538759688732742) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 11074117765) (lf 3178761) (lf 9076626823570268815372) (lf 11074117765)) (node (lf 96218744414351) (lf 112161125400616) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249052438445024641036) (lf 138550545711156) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 108807751488355205487820872) (lf 9150503894947532996662) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112710479093899) (lf 3350935) (lf 8707836061681529323540) (lf 112710479093899)) (node (lf 135801968320663) (lf 1135012670153392192) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470204565) (lf 6420241642551826022428) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523735087) (lf 1144031961552781398) (lf 8523735087) (lf 8523735087))) (node (node (lf 1252047979033059346) (lf 3244397) (lf 1062963873617641528) (lf 1252047979033059346)) (node (lf 16980123837) (lf 783712100156669968) (lf 16980123837) (lf 16980123837)) (node (lf 778315) (lf 1116998268757737512) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 138002669158422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100617059360903) (lf 1597480) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1144052852273938448) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 9371765740242601426990) (lf 1925351) (lf 1925351)) (node (lf 136905775554793) (lf 1130533263338471512) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4765048839) (lf 3277077) (lf 6125057700878335901710) (lf 4765048839)) (node (lf 12282405043) (lf 1080971124496269356) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 12885688384) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 9371846814931498893376) (lf 1925227) (lf 1925227))) (node (node (lf 3154255887) (lf 3260743) (lf 101165136543766) (lf 3154255887)) (node (lf 66524279119913) (lf 1117004870861127756) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441748167) (lf 9298023790048298139676) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946281) (lf 1130504670667014152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478164998020038606860) (lf 3342709) (lf 13960249412) (lf 10478164998020038606860)) (node (lf 1581247) (lf 1116987273641295888) (lf 1581247) (lf 1581247)) (node (lf 2056395) (lf 1135023662652096552) (lf 2056395) (lf 2056395)) (node (lf 66528440377431) (lf 1130533259983028262) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 57728185999397) (lf 13690830915) (lf 57728185999397) (lf 57728185999397)) (node (lf 40136939708425) (lf 11543085096) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1144009971320225838) (lf 7852630117) (lf 7852630117)) (node (lf 2056315) (lf 16846258284) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 936849886690082824) (lf 1335429)) (node (lf 11611234469) (lf 17046986878) (lf 11611234469) (lf 11611234469)) (node (lf 128107132035269) (lf 116559775957036) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 8855337974269622157364) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152083120300036) (lf 3227943) (lf 7969885230639977381902) (lf 9740205152083120300036)) (node (lf 134702322573477) (lf 963869282075697204) (lf 134702322573477) (lf 134702322573477)) (node (lf 102158438002440724053245970) (lf 117661971955796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057873069) (lf 9371864833728054919240) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 945853788350218387) (lf 3424599) (lf 118758262374436) (lf 945853788350218387)) (node (lf 516123) (lf 138546787385411) (lf 516123) (lf 516123)) (node (lf 53332287348821) (lf 954857684640038952) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 1130531059214909452) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351843) (lf 3408255) (lf 15570960488) (lf 1351843)) (node (lf 565315) (lf 1080963973643681808) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 7822284272944942678060) (lf 1826911) (lf 1826911)) (node (lf 136905775308983) (lf 1130531062973005892) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 134149546344456) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 1116999920441557020) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 136351119769646) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 9372080995515052818484) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559947) (lf 3424565) (lf 90169885884436) (lf 15944059559947)) (node (lf 31339772698647) (lf 900825483422752832) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 138554572243056) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8855504637150434525356) (lf 8855392030659290234956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 3195235) (lf 118758396592166) (lf 117108525670533)) (node (lf 4362575925) (lf 12214255632) (lf 4362575925) (lf 4362575925)) (node (lf 136903762026697) (lf 900818886352863272) (lf 136903762026697) (lf 136903762026697)) (node (lf 112434676557187077582389300) (lf 1130511268542185492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1026919682631049378) (lf 117653516083216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 954875276826345488) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 1144008871808598060) (lf 843877) (lf 843877)) (node (lf 66528440393817) (lf 118761215164443) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 13221798021) (lf 3326217) (lf 972891878117277708) (lf 13221798021)) (node (lf 12953444525) (lf 136350381572136) (lf 12953444525) (lf 12953444525)) (node (lf 130305886871749) (lf 112162400469046) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 9150548930943806783542) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 112711552835717) (lf 3473729) (lf 90170020102166) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 963880282359513160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 9371720694350722990108) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735783) (lf 1144052852273938528) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 3285391) (lf 8781695115361749106744) (lf 14429642899)) (node (lf 12684992669) (lf 1134992876326060048) (lf 12684992669) (lf 12684992669)) (node (lf 1007699) (lf 963880277192015912) (lf 1007699) (lf 1007699)) (node (lf 139104664461525) (lf 1130534358420930582) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 819750800901554310) (lf 13087653934) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 98966515908636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 9150449847353957941294) (lf 1990891) (lf 1990891)) (node (lf 136905775456441) (lf 1130537661385048152) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 7231871352502177021966) (lf 13355786375)) (node (lf 16308953267) (lf 864786796906020910) (lf 16308953267) (lf 16308953267)) (node (lf 5033746447) (lf 139650862661696) (lf 5033746447) (lf 5033746447)) (node (lf 16040943819) (lf 9371864829330008408128) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 3391821) (lf 13959872534) (lf 95667109314694)) (node (lf 11511308769138242388008) (lf 116561319559252) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 122610110881943) (lf 7896125283639350624284) (lf 122610110881943) (lf 122610110881943)) (node (lf 202317723713640) (lf 1130522262853320712) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 14832345237) (lf 3342711) (lf 129755526299716) (lf 14832345237)) (node (lf 17114325175) (lf 819750793317302288) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 1135024762163740712) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 16845684774) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3154485291) (lf 14228676692) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 12885426216) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 7379517383576880857140) (lf 7852564517) (lf 7852564517)) (node (lf 1007723) (lf 1130538762775740532) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 14093884496544902529086) (lf 8560172030501967134728) (lf 1335431)) (node (lf 130303739125925) (lf 107212853018652) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 136350985551916) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 8855355988668131672116) (lf 7449927719) (lf 7449927719))) (node (node (lf 13422895238) (lf 3162411) (lf 9002902898769591320590) (lf 13422895238)) (node (lf 101716973625493) (lf 1116991674574110772) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 138552693194836) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091621) (lf 9298113886230101524552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004465157) (lf 3359067) (lf 134151425392676) (lf 29139004465157)) (node (lf 1564861) (lf 1117024657037197347) (lf 1564861) (lf 1564861)) (node (lf 66526963769431) (lf 1116987273641295912) (lf 66526963769431) (lf 66526963769431)) (node (lf 16309182643) (lf 1130494775464869902) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351717) (lf 116561319460899) (lf 16510484598) (lf 1351717)) (node (lf 1614019) (lf 900825483422728208) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 7822320301741961707564) (lf 778327) (lf 778327)) (node (lf 140204310323415) (lf 1130538759554515012) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 6789140486433576091660) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 94568939094056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 105565196386356) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642343) (lf 9150449851752004452406) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143965709) (lf 3178809) (lf 7305739396888977145876) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 954868679756505152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 139654889193596) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826572574823) (lf 1117004865827766348) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954848892909928580) (lf 3178857) (lf 134151559610406) (lf 954848892909928580)) (node (lf 4094074925) (lf 14227767312) (lf 4094074925) (lf 4094074925)) (node (lf 136354006221000) (lf 900819985864507432) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104933028083) (lf 1130531059751780372) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368103) (lf 136352529055760) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1135023662652096528) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 9372062976718496792620) (lf 942187) (lf 942187)) (node (lf 66528440164409) (lf 138004548681836) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1543577607) (lf 3244303) (lf 9002983962463372509196) (lf 1543577607)) (node (lf 12886327468) (lf 139646432993320) (lf 12886327468) (lf 12886327468)) (node (lf 130306155323589) (lf 131953610063926) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 9298239977124063477814) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891447050372) (lf 3178821) (lf 936839992024809494) (lf 918828891447050372)) (node (lf 35737953558581) (lf 954875284275494988) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 810733701276532764) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773452463) (lf 138003205521435) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145159) (lf 3482023) (lf 134152767569976) (lf 118209782145159)) (node (lf 4362592311) (lf 105557411561488) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 1135017065582231592) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1130504672546062372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8486322024707295297670) (lf 13087703092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 112160655638556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 9298059828740921819182) (lf 1990819) (lf 1990819)) (node (lf 136905641107641) (lf 16846094424) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 11208417415) (lf 3440925) (lf 8560036925811680657422) (lf 11208417415)) (node (lf 31339638579237) (lf 107214061436974) (lf 31339638579237) (lf 31339638579237)) (node (lf 1504253957554880526) (lf 13422559304) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68727060930667) (lf 9371900858127027437632) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 149534722342924) (lf 3359055) (lf 7969741127546529169444) (lf 149534722342924)) (node (lf 136902151184565) (lf 1135023667417153620) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116164807) (lf 954848889352650780) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192074449) (lf 1130537656016338952) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 990895282651824268) (lf 3506553) (lf 1044949476047650886) (lf 990895282651824268)) (node (lf 1581121) (lf 1080959575597105168) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 138546787385384) (lf 8389369941) (lf 8389369941)) (node (lf 113039213253971786519593014) (lf 1130522266074546232) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 15772000427) (lf 786499) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098123517960) (lf 14362001448) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638241477) (lf 9297978767246163886132) (lf 15638241477) (lf 15638241477)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p41223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc20b863721324284417877b1812426c36287091805266620a8bf880130174031824b213a09041cf81990112022c02d9097133215ac08980b3005a002484c841717f1266602d85a713310026044808b00c6017402b805520e20024831499983322662004c2830011266692c85088013002400086130f8e17b44cc450588020e8493183e10b8a173c282850121b215c4229844100260f2286cc45d090d41ee09280890116018402e927321b2060483d50d9830241dc2008bf8a1ab101493b50b188be1c242444935926a19524b6c00700024872436c98310d925564c08954907b20f44b649998caa06a449ad23d1281246e20092629067183402b83c88ef7186c00580090bce1bbc3388655127e20cc49a89550b861dec3684125856a017c030806300b6266493892690112022c02f806100b6490c86f812510df4354870412580c2016c921805f21be49e4871812521b20e4c43790e70e060992470c92511cd049602f806100ba419402d90df01ee02bc0118013031249e48718f490742022404587c7024a42c447090e70c621c0c1f386e509ba19cc872844b24c2488487584a509fe04fc0bb8570824b018402f805b21be49e487187c70742022404584af024a246c26e90e70c620f9a938c999056a0184031805d00b60604938925f20f149c615a899900b606049219274a4d3437492fc19903ad049625780070002049290ec129243a14aa91ec983111143a638a87ac93330ad492f83a70112022c02f806100c60174043805b24e241ac934927921aa43a44cc9064a1d3017c030824d0492439c871886f21c143562048bf890df0224045805f00c221bc85888e121b243a444890d5053e0c02874c7b30f820c0c15190e891c30224045805f00c21f1c48d923d112212b422590d521d243940cb80530c0e089415381bc90df184c2f580890116017c030800b000e0004257891b0766436447088e5106e20e44a0886f0caa04a43d9827d060549c615a806100c6017402d818124fa4254938907aa4fb02240458bf924be0ad402d818124fa0174031806120f24a040c78f232506422c18383010a6a0d4c0b0811124d54a0e031805d00b60ad40c0927d24be018483c9281084242640c78241048e3c8c044928302c20444199835317ee0b7c5f9528380c6017404484fd0a6a42843de8c04a5030184031805d20f20e9c044808b010e016c4ccc99917f149fe27d840907c149f60c0927324e949ee221844b21021c242455273856a49ca93cc40b24ef18ac931527580c20174844527380b649c60cc9232a4df0434199526d80a60a9c0a148918c2617ac0048001247a19540608949034e2106420889090e32104438526b848e0904199491b801600042f586130f8e195490b83b2824b14ac910891b130602fc4368124a4d341a412490dca4cf255c48e526587420f82835d06b0492437a931c3a107c526660cc8998a4b70e8492d499983ba18b431c842e90071fc440149039332240a836c24920d9497e044925f249949863dd86152431497e04480bd031a2f42833c24920cd49763fd81df0c6618dc417525b8c720f8a92cc63703b9495e0cc81dea4ab05a40c748ff91fe26544935253826e04c401652518bae1d82927c58909a5493612b8beea4970e841f35249a45616c2923c3a10c720f9a922c18d17a9490e0cc863903bd490635e867d0de948fe24c84d890b725c442d523d8c26486291dc99511fd48e64ab886e929f25c44a7521da43a21b291bc7f9102d48d64c188e0a46718e40ee5231924e244e4ca8912a45f21f44944847908e240a451c989114548b649385b0909b213447f8482a4574724494491992622462914c845122d489e63b818d17d948964738925111d488e33e86f8a443002c00083af243f14ac470921d9306246a90dc8b712fa21fa414c7fb1051486600580010bd60ec432a921791c2260c4a04dd186c60da46e852158e5e0d0c40352138ce61ad2906c7752419264e4c986f4a42322dc4be898aa41f18bc370466d8b8a1ea2335c66b0b8a19b2906c6492405482e2e885d70dc148262e285c70dc1481e8de898ea40b18bc3d452038d8a47f437b8993932626544ac520182760f0c26d495d908e25728f0c34523c147fe8e38984a3fb1fcc2d186c5103947c61a091f0a3f7066c0ce8332a3f317f433651c58fe61b148e251f79126260446f51f58ff20d643588818a3e7192437b51d78fe2475a8f8c7f10b0e1cbc40342c186be0b028f7c8d310fb262443e489fa3b20e0a432c8d901fe2126424886483f320cc44f81f8a3db234c45ac989116947ae1d183a50ae147a61a385872375479e24984eca3cb035c0d6822ea3c7046439184d4a3c3161c3448808a3bf09bc8eec1fb06a20cca8edc1630b0e05b28ecd1c911a50b0613582c0a3af161c40351d58c120f2a8e9c8870dd3260444946e78dce173c374499d933a236e1c1884b9096236a459c84b1165474641989350b85473e8e688229333257c4cc51cd933222be4af88ae9153265445451cb893213524adc6f51012256c8e4c989130d471e4ca8992a38b0d8c2d1882323870e1c8e0c993132a23428dfc33b02c60e1c05e88d902de46f64248882a377058c05e816f237303fc430c87d131221821c5c59b0b610e261c5830b071146de0b1857b067605b22dac43b08d516ce2da85430b65) (ReplayFast.packedGroup 6 0x13cc2b852df8caa4b76873893ea5b7175c3af52d9872e17d425683b28a232f1c3628bcc8a1f143c2b28510a4b7020c92d52d78932143296ac7150c12178a969c4af076547561cf91d4912f0af444b52d187320f5c0a692c311dd4b3e31084e707ad21569578063128e024c16cc92510a90b5e16b832705b14b362fe87dd0cd1436e0c890da92e31d7c13986ba912f064c963485f81e2225c4b8885ea59713ec1f252c9a4f6024a2efc5df0ba2092403d81daa58f186403581ca87bf0e841ef52c591324b0e4ab8876a583109c04f42b380fa0f8a157c2b306420aba919c08324654afe2b1855d06ee20aa95ec0450132006c06f52bb8f220b223b4c2eb0ed14ae60cb804f03694ade17082eb18a51da662682f1187d1d8e085813c8d771da42e487628d731aec2e386b8a56b1fc42c180c121061a3410992b3931a22964af88a4a5631cbc3988e7c914f237445352af8c2e1952956c1f7047906f630681bc897f12fc2b852ab814e036a954c7150ec14a9e38a92a58c121d8282cc68b01824162951c39f0c1a06f40978139005a033c1e652a186e60b428a7d14d22a21bbc8a750a581de1b2485251cf847a1fcc8e7529f818233e24a4c8cf129144ae30b86192255069e0c8803b0416069a94ec0a701bd1ebe38a87648f571eac2e887aea53706640efc63703bd4a6607b81fd014e08ba466c31d11ba233245dc97d11754a5e3bb92958ee63192949c7a90f4e0b3c2855291814e0372947c49b0e414a364768969930625a2945c19b03fa00b2944c2b903954a1e00f85e2a50b0e6403783d6a50722344b5c95712d54a061378332a4ff015409f527d833218cc2f1527b8dd2213a93ad275171e1cb45c552758e5e1cc45df48899112260c42852738dd224fa938c8eb1302213a934c4b524c3262c487c97d121d256e3f8895aa4430e7c20e804b07951c6e2f187fd0e3615c290ec6270cc948660c892250355261e1b083829087261c42191f9925216ba4bdc98b0f962116422897aa1e715e440143b1872e0ec2875c88721cf260447550e5857234fa871c191034d20163f88804a1c301cc04d47178ffa1c5a42dc85b1115437e37281fb0665437610d83328e2f1c5c2b850db850617b401f81a8a1b317ac1fb8654a1630bcc45fc893130222fa850c75b1029427e085813ea13b10dc2bb844e81cb16a41be882c81c3038400980e4a13341f42d750978b120edc23650918ff616943d1882aa1170dc43fd87871055419e1b09066a10f1d5c3a285e2a10b1fcc3b9881ca1070d1c3468808a1030cf42bc859920ff16c483ec38720f324bc49888d8a0ef1fe42c5874d103141d62c1868712b541c63fd83711059205e2c78816828f1fe440a88170e2a180c2f14141828200540a340a1832e012430582a10375027e0508011013d41be039809e906f01541e3483590a2003c41b8834a0db19dc22043e781020f9a791c7fb0f0e20ac2b28720933316c441188c3a38e249a1f3c3a10a0e18d41f348918bfe0f12166c5ed034d04960cc82c303b90026004805f024a018c87942c986ee20a2092c061024a002402f90ec83af1c0c37341258c72066402d81db0012017c02e906c81171c2c205866a811313e41f2400980c601740929071024a0024030806322590026092806300ba016c0cc818100124274125863303b5002604487b3024a018c02e818100120b0c167908b21421efc3de87b9212e426484f870b084247e2044c6bd0332022402d808b03b6075c31b82cd17e21b3c4148c088117018c092805d03023c8c00482c3059e0b24935839101161c2c831461b86ae063a045c089180a018c02e83912142186c04590990fd626640c7909106ae48640608bee801300240448bf48a0b066431681da824b018446191331186018402e805b030204943d9850520f241fc448907d081214fa448c7b30f761f1c3e0908720ea421431a8715058e1eb2282c7b309f6141c83e90870f761edc83f90850e16102c8fc412591860174030818100b642c483c907f1e3e0e84044808b0a0a0f9c83b85c50b9e184431892192106110c22588912102049483750b18302018402e88c30a0e421c27d907d1e3e0224045805b24f2141483f907724f6498284dc277066542562c48470a0f71d543f450798742102c31583e4a0d709bc169506980aa050a833c33d070d230691e88c0923b260449f48399072247429550658332076a831c18f06ae099a461c6390742016c46183e69237042c0b048c38c7205740cc805b03b921be19c91c4905f1fec417477b92ae230a1f0c3a124fd049638482250d6d002615a805f00c2018c02e805b024a00241f0906921ba092492f43e1856a017c030805d00b60f8486f906b24850f861d082b500be018402e805b1236436c8328f4908020f8486c92630b8a18c431a90e721d642c4872877b01ee062400980af20c51dee030805f00b649e48718089011608c43bd87bb10dd246e02f805d00b618e4921891b20cd0026031805d20f60024838c1812129002683d800900c2018c02e818120f1418e1e58247893215c2004c2b500b606640eb907b024a02d4031805d0302424402e80630496091c044805b001206147918199056a07745ff8637214220bc3be8c088013022c044823100ba018c125909d1332091c7918199056a016c2d3800921160e4c1838bf903ba)) (q (ReplayFast.packedGroup 6 0x18bc9b950dd80da4b4242ac3f510a942c60cb92a2a0eb1fc483a50a1868a46ea842c61926dd132e31784caa1070184858499580de4cba4c4c3472569260e0cc925c93030e7c9c8497d80e202624b9c3f126b9259615c90dc92c701844c1495f873e4b524abc399259d24f603793388ed30dfc3b442cd83220b3249dc7f1210524e63fc90a092631684842492f8b1248020b6c16302d9202e3f8880a835706440d541a9832206a20b7c16302dd05c60b1817082d7058c0b543ad872e0eb21d7c397075d0ed61cb83b485830b7c16041cd832607321ebc39907ad07260c981c8903f1fcc40f48258fe62092410c7f3104120763f9881c924b1fc48f049238fe24852403c7f1100d20263f8880890471fcc41148dd87ee4b4a442c8dd1109219e46e8866920b24c449748fb92622412467c93111f520fe467883e90af233c42b483b924a20ea478c92511e121e6492887891f3257c47c48f592be23d2431c95f10c522de4be88b6918f26244634831931220c247bc98911ed247e4ca891e919326544644109932a042245cc995117124864ab897290d32604434400f9302003a389c9650e25247e4b187128b8724f42e1490b9276170a484c9390b85156e491855a9193247c2ad48c79242156a24bc90b092d21a64848496863b232418e4831918e0c72084c8690211003e418800e907720ec007483f907e003a9cac5d70d694e4e0399328a5f701bc97d531387e64c4a159c3a1056506f60cb81bca51f1ff494741a78be6069a836c3a320d9205e3fc8816a1b707bc86d4837873e20da1f0c08107c122461cf8890824b01fc09247218ffa1c82102c19b0409209e3fd882690571fec415482d8ff620b20ecc19903b111061d184408377065c0dd41b7832e06da0dcc19703710f1e1cf83c6879b0e7c1e6467b8ffe19ea40ac7f91029204e3fc881290231fe440843e587420f9213dc19d04f5128e1d284a2836b065c0da48198ff220628ebc34923ad0f261cf83c8878b0e7c1e2525980fe49629a5c63526954be603f92f8a63b01ec98e509186ee4242072c7fb01c9490e041924290670e7c41951f58b1e47d29c8c46107914dc60bb84cd213d49ce1fb9370839718640c992730395076e03a81990492076a9c7c40724c54e36377864ea58f01ac0c9931f258a4b1a9c5c63524c54e2603b809aa70f01dc93152d380824b4a9c2c63124c54e0e33986b2a70301d404c491d809610a2449c61711262474957531b8c0a4c6a9bfc26523ba099a8efc0730131232e1b991de9107220c18e893111954c9613e8142a60701d4985489d919e2272475c1e92649224e0c98399112623ac0e5930307ad4df602390e0a6f701c404c9379802603da9bbc07302c2005404c53758c5e19cc2f15373873e1c5496a86dd0f614dc602090d9242e4b4a48bc075013913b62ad891709d94dbe0f487bd012a49ce9398654a4b306641679258a1d31f44874530b83324c2a9b6c4b526d724a4486c98912194b4e1cb85eb25a54da601b8092a6cf47bc1c0535987324d629b2c7170ae2044c25152e1821e15c2265d2e10f4d12fe26584bea6c70d4c0c743b3872e0eca9a1c7df26854d860c981caa64b064c30c9324a6bf0d5419941df80fe066416781dea6bb17a43e092aea4670664919535b8066024a9acc4e107ad4d5e263853ca6ab13a42ad8917922e25f44915233858648ca985c63726154d4e33a8570a48f020c92353518b4e144a4a4c8571292194a9a7c94910ad4d3644e85c3119e24f2965c081259512f625e8570a6970e84040850707c94d262c484d4a1bb079c03086230f7243724ccc59d13314d1e2918c9c93070a1c3dc90b0929b260c4a653458bea12cc39d50b183ce0ae4858809490bb260442e5343898a14f297bc5ff098e4bda462c995118a0c7243bc87712ae214a9a0c39304cd4cfe1228332a67b1c543d3532f89c24cba99dc5d70dc94cbe1cc81e70c4a4cbc99cc2b725f54cde023809a87c70e84315841307c54cd60cc9232a1bb0254387878321ba2272999c79705ad136e264854089af135c2af84daa6631e5c28743cb873e0f2a997d2e707ad4cb62b585670a114cae0238098a653011404c5327808a026a987c41f261d054602084af020a0ecc0a888df10e726044395325856e072a98dc39f00a24c6a991c2c7060d0a7614e8293066502560c98094a64319c4347531f820a0542965c62b0742103c965531d84921412473c5fb0c5a239a973d2e711e14c6e23483c8a633017c049446788ce11642b85317846203da044c3a10c52103c04453158f0e178a989c06325e943764678976926f260c49b85c2901f1acc35b880f21b9239e383866483bb06640ee483d907a239a988c62b080a4c3e2ff8668a61b029c07b5289809a05cc054821901b5038e01180e2812f064c03080958c464a22000c0950002025a985c2c503b94c261cb803707654c1e33986e4a60b1bec31386e4a6071374980c2b502c14bde1cf92f6a5b74b6c35952ff84060cca3c2c17d02891e063c285bb0f014bf601b92d8a5ef015497b52fb832618940e552f98c5a049297bc41b07954bd61cc862109be0f5a979c10502954bc600880210c1213141e552ef844e086419952ed82e6063a975d23511d94ba61c98306a5cf249444d52e58ace11aa971c2450e194b862eb86e289ef179c32a44f389ee) (q (ReplayFast.packedGroup 6 0x19641ec8428aa3318248ea83cb2a2f03540bf42158ad6159c2864211842a0c34108517f868a02f40b7516d891a11ba814d16d20520fbc8bf55158b1a1d34a89c35b102954468368570a9a3164ca68550f8672534aa86c37b2a171e3ca84c5a51055541e24988c8aa071b6ca815505805a176c2204e499c9238641738df69c930bb416f8e48aa070dec4165501870653fe8e08820a9fb18dc0ec54fb8af2248aa7cc1f7131153de2508116a9eb0d3c91b54f380f6497aa78c1f70d16031410954ef8ade0ccaa76c8b7051553ae2d29070a9d3181c0dc54e78f621faa459c23d11661202a53c119294d53962c18808a9c71c74a3154e18c0e06daa6fc791105553760e08236a9b711442a785aaa9b30c6c14552b38d120d1c49280bd2565535e454823ca9ab15d429285aaa9031674a4054d383ee084aa68c35b246d24ee2c1893aa5674acc10a54cf8db64aeaa66c43708a1532e3a78814a5430d8c4c9c6c50b46264a0e7c1cf2541532641d890aa98f1a8c34b85e2a95b1684a5654af86c62082856c6cf2159455e2d194aea247192415a81c105d2448ca5a9156a98b0d0c399880692ff24144bf54c385d60e0aa60c6c7104552fe13782aca97b18141e554bb913e201aa5cd1d9101152dea38844ca4230d0c9088806a96b18cc0ec54b3926e23b2a58d1c7104524464428910a95f1b1441154ad8ee6208237cc6490df152ae4ae86f6a953126428554a78e460ab2a52c1c1057d528e21b8480a9431b1c4c9549f915e22f2a4ec6a7246d264e4c98822a41718bc905431d84d6070418e88af0471526e28f85b2a93318d41ef5497920611f2a4ac5a3086e523aa49c6cf10454846908828ca923265c8e48922a91f208c4818480a91b1264268548b8afe1cb440354838b46520aa44c72d23ad47fe8ff8806a90f243c25a44bb897615c2a42c77d1041520e1b394818eea2082a3fc26b118951f6a3a844ea8f70cfc2be80c5024205c2a3cd2090c4e199aa3bc62d03b122ce4598906a8eb23e444049199232266aa39c635270d51c6467898ea8df182c0db546d888215c24c6c98d11f21142a35c4c90d7506d602981b4a4cb0204932527180c20fcc312809324e20f5a297c4af0a5e499c02088e527f9487e2578041243e0eca90ac41324292306a148285118151a60219429244a4b62a33c10f0059519631281c8a6bf1d943af826f26bd518e086827aa52701ec94940018002024aa30c37d0b5220aaa2fc831115608f2a2ec07d2709516e3008664a74712cc9d144c380f6130aa2cc70309154cee2e8933aa8af013c0dc543f8c1a50faa18c05328614c962fc9324a8ab00440dd54538666514638c827a8f0b01343c2544fa0ca232c0ee544d80a6182c15381baa743100c9d0544b8c1a015c1e6506d815641b24a4c61707ea00d42f68948a89319e410254478bae171c3b254458dda122aa21c10b053e050a000c0090001510615081baa87f015c1e549499292024227ad217076113be27a84ef0ae150f6124930ca8770e4c0c75439846a4c5aa1bc401130150d62ff84171301475602a91d4930301444c054178bfe505aa19c173255550c6300942f853e06ea86ac08321a950a61429428a85b020493b542b8bf20ec2a0dc62b2835507e30f803101f2507aa14c5f70351509e38584170ccd509621d867aa84718ac333542184de0b52460c8c105e5507e11a809124f60722a0ec7e1084219aaa0dc40b0565506631587e1081e19a2a0bc4050791505631c9064a827085c199541189ba14faa07c06b056e4d82a06c60b0375502e137837305a950262ae850ca80f1714931540580920272a01c6010371500602185f927fa0a0c9ffc8e9108206a29fec4af07654fee02491dea7f30a0c86d93f791820bda9fac5f921c648941d953f383ba41940dd88cb03714fc630681baa7df108c04f53ed8e16199a9f5c60d03714fa611181b887c701dc1f153e7a6b2138441cc83911dd4f9603b9276a7c7012404c53e1840e099a9efc2dd05ae0adc6a053dd849a03da9edc24d26194c9602183b30352129499253178c3207ac0e4447580c207ac9ad446f88de158423a53018dd24c5c97d802326014c5e312806f0dd24c5c0e4529384a618cc92b44c384a64a4a25ec4c309794d660369358a1d318dc87453d98e7e178a874c2cf21d14f5e452831ca7ab16bc4638928a7a7042c83453d184de0aa29e7c63720c94f360c793cb82e60aba9e4c277251d4f1e10185e2899f133c1e653c58cf202a410253c3a42e193a9e0ccb50a3e32929dfc75509a14ef6904921ca777189c2fd86fb0cc94ee6380921ca76f17f431487cf0cc94ed6118820704c14ece1bb8332a76308c4103825ea417482c3d853af8c0a1aca475c06b11d54eb628b8bfea757147c5a053a98bd61f1c0e553a78266045a9d2c5e90f8619529d1c5f507654e8626383caa73f18a43eb8668a73b09c408b487590da21d299ec6290f9e4cf29cdc275022d4bae97583d6a73315ac236539780ea4a8a9c8c5eb21094dce49f864ea3ab133c8ea521580ee48529b7c5a903154d9621e80b2875f48d41d7535d8fb6136299cc51f18f94cbe2f58652a5ab4b9c97d52d38fda1c543f552d187921362967d1c912494ad615a87b0a547092c949c63320c9497631c83e4a42b18ac1f2480f8c06203a900d1eb26c9478631b9292a377) (ReplayFast.packedGroup 6 0x7fc2f1562986a21fec137879b066607f40ff928701ed589e0778a7eac4b0264216562381ca198c12c83510ff61c0c1be94612c321f64b0f936f07ce588621884290096477ab0fd2992c3601f4218561da3be4dbab0dc071253158661a882912825585e02883ccac23008c0b0560788c6122ab00c07126dd0a4e1498c6eabcb10cc214807724951ae603a925e85275804b03867d067a0b741c488d3239220242bf88050e460a4c35c95e5031d0a4e13283510cfa0cf416e838911a6472440485730ff60dec8ee8293045205fc0c75607ac22581c3fd8307031e09bc1bb83530b5251840728333264619e40c59615815a0812b03c37b0ff60c1c0c7826f06a616a4a3080e506664c8cb035611867a0b741c488d323925842b09d4612afe0392b08ccaf2c06522c64c95e98b1257a2b07c29106655806b008266ac1b1af4b05c5a9104d582609c817eac0f09440c555e5abca3262b00c33d05ba0e2446991c92c020992b01ccad29ca3232b00c7fb06f6580c6469601031d581636f85e2ac075394656560183f60d4406c91dd052208baaffc79b0bc557f635e86f6abf70304a6655f9818203faafbc1ff2849577e29b95deabeb0d7c44f55f3a3ae046439184d6abe30cf449d898913220c54af7c84b070d57b61ba8332a7d3013c9f455eb8ad611aaaf4c18f2bcf0d4409c80d902fd539634394e4abcb14dc09c95deabc7161c8bf55e18772183aaefc3b709ad24964928587240e45faaeec5e30f16074416955db865a08baaecc295045d575e3948936ab8708bc0fd82648f171e2c3ca85e28db305cc15446d58daa1b642f154a186d252824ccc7f313311e161f68784a7870ff49e152e78c4a4b9aabcc6192af154161d19504a8eb0d14a3a555980c25562aaec3f32ab9507e033941ea7530fdc9d450b180aa42c2ab7c7552add54663049518a9830da4a60559b8b1a570a8f3c59923cd4e36309938cab3317a4acd55558bee56628e7c5a3239d54b62c7952ca87317fcaaa447587fa11d2a13c5ff284d25260f88948a7fb0184a1c53f580864fd299cc04127f9247e29493388213059408448698fea247a389c39d10d1125e1ce849683f31fd43894195832a07e2aeac3452a9d52161b39484ab630d54ad855ad869256b2a1ec07b2879568603b95a0a857010ca15546580de5192a62c57f2989574e1fc92fca74701049d150e989fa43a29d0c0552741255e0368956ab470a64ad144cf8c12133a9f5c05727d5544e2c99512a4bb020c92e41bd80ae06f29bac37120e24dd441555d18aee16c2a6cd4d90419553e2c2954eab9f16141c291ef2a9d573609b817eaadf09bc09c956eab97212c83354a78692161c43e91c902da529c8eb54858b425212ae4c339070154661e285912a31571e2c0917eab531614ad455c58b3a16baae1c1390eaa1352ae0c56302fd56fe2cc857b0b5d56f636d80e4ab773c542b855b985ca0e22adbc5af2b6b230c41051e78a2e479aad9d0790b6156c63a78812ab5f0cf4a4555ad8b0e05baa5ec055097e52f2ad5c6b1102d56a605f816eab4f0dec36d8828a62b1e3498a55a586fa16a4072882b0dae4c529b7c37d26dd119622b84650ae11e1601b85eb0c2e024c42a8851109e48d487383b30a3655a2368c6710da105f601a85ed10a9038e026817d01c61e12ad1c10d28a14c5e0309316a78717ac97e87c1278556862069326a64b48d491e9324899f0154267538d8bce4e32acfc0430bf20eca9d4c1e92751246e039891aa5cf4d64973940eab3b19cc31886e0a5b7180c96d559b8c2a1ed432a5599851206a2acbc2b7039556563a68814ab2317e4ac853ff8bf2010c9ff5591808656429ffd3a305124ffaac9c0430bf2438a943c021250d56461d8922521c5563e59a8121165956362f583b0ab171004ac35589a4922022ac3c45f106556060279580ab0b015cabe558392d61cea9a2c22908c6038241ec83d268955ce383862d2ae55606303822d03714c3e314930ea8471c1c2fd9422aaff18bc372557d844a53a241cc7bf107151063059440aadb1824ab651d3a3a6438aabdc04d01b55076385941caaf3179c0f58652aaef161c1a48808a82b020ca0a5575914a235aab9c5fb0ccd26561f98994aabf181402584192abd4c163399304aae31cfc390556d882a55b2928d2510d6955be17d82ac96d703145b5556d898a0f124a4c063129155ae02a8762800300c4000556980c60f5aab3c6731059559630a87bb0ca9558e0f98854aac3181420a955f88be0f22aaec0632ab707b4049555983ce024aaabc4df24e1555620d87e10cd1554e90c83b0aaa3112c1fd83b09273162c1aa89389073137c41c92f4aa9f03140b7554d8a4614945d8554b8d2a1a842f154758aee03140b794752a6d5526302860309a1551e2d3879702ba1432aa2c38511ab22ec46a55438ffe19dc2b8554182761d5426b553f82ae056c016551b890a1a942c784990a620edca8d84d10b6a421aa9ec59d0fe6058c2bd88c6aa77143c28984990a8154e624c853109a554de2bb94ccaa6b1a7c34985e2aa671d1c3ac85e2aa631674a40952f918616ba8e7c1f701de473a740c5990b3a3a028e7c3690d9e473aa96c6a508e554ae2bd917ea9030d9ca4055298af645fca93d22f0b5d54962cd95238af645fca90d22f0b61547e2d9951d81fe219e4338932aa37)))) (q (q (ReplayFast.packedGroup 6 0x32c2911d5ef132137be19e92231bde471465653cd895a4512911d3cd05ba09f414996c5067a37bc0c7838911a6235c8e49222a79b5b149e6899110960e24b019664a79b5b146f7818f2d8e4f34b01d6ab1402232cb4d87fb16314f360c78def04fa0a4cb62833d0712235c911c95d195a3004659960318fe1fec1bd93cd0c96488ab63c33d195e580cad785912bce3262b62cdef04c95b0e1bc91dc9bdf09646f78cb0ad631b3cb5856c18f2e5afe0ae82d49bdf37bc61996bd867a0d8cb5ac3872d672344b17d1c7024d58262c696089bdf3004b17826f04fa0a4cb5a82fb2d025acc53f8def06ee1e4495d964f05a61b4c93e56b386c20cf4b598386ad6b59941c48c3304fa0a4c60096b391ae218cb5a562f867a58bcb55838111a2471cb5e96b2a6e747449b956bd824e30cab5dc01124bd5ad663f808d2d695ae6a7e924324be01fc28756b3ac5e0cf4b55838111a222a4b5956b7a016079481856b581de0402b59cc3318ba300465981c101ca1af4b58c0ef047d5abe04f8c3318ba30046598c7f0382077c046900cad3709bcb4088cb0ffa5a6ab56c04705515aae62e82e518015aa600c813ea927524c72d56a7867a201ab52c7a3105d5996b328caead471d3ca8956a1a39e334ab4fc6a72b615a76119881ead3709bc46583730ffe5772b4cc62f0f61576e1a895db05515a5e07c9018aacf0abc1568607064e559c35b55a581ca1b4cad2567faa1e0ce4451967ead2b55d41065693acd256a2b48d1eb028d5a3e1bd85a923d6178cb2c86df04a95a366d895c71d85077e1be85a9296a077cb05568b8d4a205aa49cd7f038237b2096c6bd0ed6582a093c5a32925000e0968003024d5a26a1f96878abe15ac23951e99a3647a46645685833a46eab41c7ff03fe0ccab40c351035e1d4c155564181b25902b3fc8d3070d59f60d78753055d59ee6c495e319b12c5658a8d908db322e445481c105ca1b62119c31b04660afab3cc27123b959ae2c383492c9205b2b2cc0f52cb151c689990f7056e454a75fc93b28e23afab31c1352a2d598607791e8ac93481c8eb5629aa1e587e4528880abcb1214354870c962b578c67246d9a94a0c6c11b4293996631241498b152cc6579436c825ea7971c8c40348fb91f6236236cd3cb031e587c07286d706fa1fec1a883330db207fc0fe91fb0b525184b30895f0e2a58a42e586a30cbe06bc3ae82a90e0604bc0bb813508de00b42209648acc30d4410b82aaac5359842f1875f0b1a47aa36cc351043a1b62b0fd66b2c3e0392b13c223055d587e36b86d304e60cb41be87fb06a247eca3087ad2c3e59dc94385e3004e589c07b908eac3f1b5c369827306fa1fec1a891fb0b5205ec06980cd2a2247aca9f84f10bc6531c9b7865f035e1c0cb0f53cb86fa1fec1a891fb0b52593c072818f0da61b5c9e596610ea656940159628a7970df4b2787fb06a247ec19682712c521d4c0d793cb2ced58a6a30878f01ca1b5c369837d0b524a1cb148161031559de1a886a3035e08bab14c0e50dae1b4cad292872c5154460bd80d92a2159d603f9064abcb579407256738ebe0ab2af2c25f0b521b5c369837704de0cf43fd835123f6063ca30879b2cc21c8c4af95e51322212c8338c32abcb1e8c1bb87fb06a247ec2d486d70da659bc40388050ae619f48f595ff0cbe06bc1de853b0e065792b38c12f026a00b2b37c79128c159aeb358caeacdb23e4a66566b85ce3172b34d1ef070d599e1db846eaccb0bc46005663962a56f46594ebf8b061a34afd4eb59d7e56bc75a566186a20aac15681af02ee47ac2f149838272063a0efc1df130601ec9b74b15962a0992b2fc6af2bc159761968323278d596e196832305555966079802cacaf09cc3904b15996631241498b14907b20f49d1565585560ab4b29c0530371594600c8098962b2c54133564f84e61d0c791564788e610542384b15962a0392976d1d92b7146ee138802c962b46ec1bd87fb162a1abcb274b158dba1b7c35e837b0ff6594433e92ed2c8e0cf458a8a310b0e256a976c59125d959461bd87fb2c9f063c9e6c1fb06a2164406c91dd045e0a540bf52ed8dba1b7c1bd87fb0b5247acb2351bb8dba0dec12691bb0d66089430186050bf6063c157848b026a16a4a30818b07ce477c21651bb8d7a4bb40fd8351237659340d785fd279a08bab26c6dd0dbe0dec3fd9646a377093424591baac971d4c3f2564786a247748fd82730bc54bb619e9646a3770dec2d494610316063c1bd87fb23ba09c413983e706a247ec46586dd0dbe07ecb2585cb035e08bc976939301a60334157842d2a7e46eab25d2870bc605841cf84fd085159263fd882b0ae2128c1ed84f10851591e58a907515cd59162c483b72bd61342b21d4d710f559062c8817eac77560415855ff8f4257fa991c35304de58ea149ccb318920a4c99195bd04bd58fe21d843d040958f61008254ac770dec3fd87a10f364f1e8fd93c7066558e60279402ac6f013c955562f86c258ba985c07b261558d603d81dcac6747bc1c45323a64658c637e80e4ac5f0d7c6e6562da50e178cb14c02701ed588e1398332a647588c99143bd877a1d743074cff99fe56a475a561babb60ac2991c0e504b21c0436b870306a21fec2d4837d28c25864991818b2c3e4a64b0d807d060e10b48489629077a14eab15c33323f6) (q (ReplayFast.packedGroup 6 0xd246f680bd03ee578c43d8881114a08340cf82ab04d223141b28c5c9463169c0c548a18e021fb207dc0fb031d14be8ec91d681f7132c1a5852f0ff21d1c3ac80fb06e20394a3085a923f618bc4508a3119a64dd4a9988170da6038467c848b20b23422450c0fb0a5e0394a30862f0d7a0d2c1b887f923f616a43ac87470eb61d3c2658a7f1bce306c0fb88a1115203bcabf823d0cf20d949af8c5c9bcf0394a30862f0ff20d2c1b891fb0da62804a994a7f8eb21d1c3ad834b099629fc6c48de726ea54cc05e85812b8e205c36988811bca37ac47c868b299903ee07d8be4a3d309bcb5f40fb8a5e1d6c1a584cb186603bc60d80fb03ee32646598cad2b8e0da4363964281f702f41a281f72d162284b3d88a91102218c45280fb041a32cc600836903c608da76bc58908d537b62658c1a8a5f3b5c2d48ded20e21af45f284cb183632c405e834503ee132caf1887b110222a4452820d01de14bc11d81e323d13b5e6f68ed71a1e132cb5056d98b4e05740c54ed79bda5b64391948f239e3b5ab7ac6350f515b662658db51b6e0da439196a9a3ae58bc4c248a1914221ec1a280bd2cf6084c33e8816acf70d14ae38cfeac9318dc3d44835906a024aa47d6492bc5404eb0f820c9bdb1c8c2658dec901722144054ded9bda3364b24967a9a1b36d405e8d0ca01b343c05e8db6a00b403480281ef2025220e0b18882a09315b42b184d289eb112c27a5047910202f40fb88a504193a262d491ea9bab03bc07f4d4b83c6411a4a1c5a3291d13364a789428997132c266818f1a96375412c90489d0b074c12a41d5aa6600b40ea81592dd1375626683510996063c2c9949d04c9352e26684cb06f209941ba835d06fa5a7c6a596ab071223448e38c33024e32ca6a5cd4b1c7a37547448e8503821dd441256918ff2518407285a90c5e5a42b32d66518dd132e1c982570995448e2e985d90dc1132e2658c00a0930d44ad587f92df9132e26684cb2df224e41a883710ff20634a3091fb209209bcb4197052bfe0064015813ea0930dc412e904918665be487680e50d7a31746569123195d41263fc835106e247ec0c685a92df224e43a795b12dea593c112827126ea5aa415744cb98020dbc12e84cd06a256ac0c6904904de5bd4619826f06a25a0c26596d92df60604b7f44cb84de0b4cb74818102ba132cb7f5049899a0d44ad5904918665c04a5a94f32dff122cb7f570586a20ccc10b82a8ae074cac023801d027d5c06b70914118b95b86b708c5ca0931334b7c83512b5624e43fc91fb0e9e56c4b7a869b044a08a41398271055e04fc00980190022178c92f8c332e021f943178cb318ba32b46468be50d8e070405f9048ae03196c313848f01ee5bfe8528cacadfb164ca8994d10d3608a4407829902fd5bee31986e2adf30d443ac86ad10255bde3168664adeb0d443a795b1044a0aaab79c01b24bd5bc605f816aaddf0d24ad44def8692476a266cdef099a31bab76c49f0f121d0cb2b44cd871e1332b67d2592c151336b67825709995bae1f69022add309bc16856e78abe05fab00c0732c01202e4c8880aad6f06345f25619ad6e4052266c4cd07265b3aae0c3512c32088c14f95c0abcf1634af356e59f163fa40f78f60adbf3e2c7f496d783e63c0a855c3330ade02ca266c4cd2dbe42ac26696cf031a5b64b6b8c32adb309bc1a882d50c6e419400e801100f6062c2b485a70666085cb2d82a90e2a04fc3aa87a6adaf42ac13784cd2dae5b640ac81810a0a3ffe0778ffeadc718dc03d9064adaf34bc0df96d71b025b7ea3080e52db74964261936eadaf0da4b6f50ab899a076431694f30d7206fc0ef96d71ffe03bc6194fff9ffe42ac0f9908eadaf34bc6a18d8106ca5b7ab56d69720a145060e09124a1db199490e86291051412e31487a8915b07046194861894615c2297d5ad10c203ea266d6cf04ba32c4297826f05a60b440ae96ad031a06040c288ad180213348258c32899b0d44137968305a61fec3d0879b23f60ccc10b82a9055613348768cac899b1d7c2f184cd23d543b62fe8caf0c9242268ac8b1d963a4732825c4cb20964494847823522b9412e1a889590666085c15591cd267a2c760f481e72061256678181e71eed22c61b494ac915b09bc169876b06a25a0cb69968113fa1e2c53f8b1d160e28c41b485a12dad14be619852f18b9212614a83328a5f5b3c2978c0103825b8c12e8cad031a2f940e083651962412c42496df196521261a489fd140207041b2835128c203949b7876b0d7a039c11f88ab115a22c4454887d117621244ac91db023259f498a968304d20afc08081f30ded412e0e08181211240548e680f90446412a85ec1610022427a297cc0118ba027c1f481c12dc61ecc87696ad00e6477c138932b02c206b40258535217a440489491370bf214ba876c1c12dc603bc89290ed21120aec038914101324cac0d696daadc74494b70c2e9195d5ac60d682aead5b0d4403996ad01314736892901503da4402412c6cf0b465ac48e68824adbf5ac48e68126adbb159c0c556dba24a440415781ef0f9e44e2b6cc35127025ab60d696acadaf2084a538996adab0d440d6813505515b4e137879105a55b460398160ad9f37bc63756cd80fe4a8ab65c07300e2062ab64c01502c15b1e03a81dcad8b21f40b5560380ea4a6a6f7c37f1bde) (ReplayFast.packedGroup 6 0x7d4b3283631836572419c957483ab03ec4c487f91a16544c3ac893906f21d1c3a7948326be08041aa826f25fe132c8fd8593241a05fc09a812f14020752a41cd0b13120d543fc80fb02aa0de48fd95130e9e42f4b3296f929054d161af87750b4653fc1c450bd82aa31ba685c18f02ab0e4c07d836d13120d540aa8d0b04de4cfa685c0fb06da26240aa963d0996063449c83550ff247ec2d496c1267e03940708da7091609c4126904d03165b843a795b12a1642f4ab34527802204fa0aacd0b1312132c07d963d031a0552251c35514fe20620aac36d06aa1fe4137833304024bfc8fd926b048624e49a296e905a65b64b92818502aa5a5cace85d10b8a1e543148635094614ec293842f27d6015415445278a4e5bec2c78da70916415ab7dc7f929ea15c435b84552146415c07c9026ad2f427cb84559d86aa0064a99957b855a014c1555345aaf60a4a906c1730525342eb1e898906aa132c68588152a26163c6d380e1201b122c82d4d0b831a342a6d9c01b0022037a685c9890e9e58f42659345201a342c6d980bd19ca34249068cc8a68b58f44c4874f2e465b8449c84cb2e4e03849a296ff08d25a5c9dd959d085a5beab4bc9892c7a03ec1b683552d2e09cc3a79723101a5b84138832d12721fe48fd84cb01c24d14b7f971708d2116c34c95332df65ca412a81890ae2128c1ec842d0c7a31746568caf240632cab94d33511ce10b2b7dc5410a4e452ab4bc98906aa132cb4b8a7f10255a5e0c680fb06da26241aa874f2dc21fe419982431272132cb7d97252e4e5a5c8475727adc24142b92d7031bd95c8eb70898906aa132c40b80e11b4e4142b8bc0270032036ab88c3550eb6162c40c56fb85264a24199563d84b603ea901c775240536ce6d88db71b22346c9068db2a9ef0f0c09d924e9d6b1624239856b09b137b6b8480490551149e6578c990a4e31fa4c4ccb101f653dc1b9826f099637b44c4818f04ce0d4c75a87fb0b521b6c199960b04860b1c0c553638aca062a75ac9fd099637b4b8894f71312306c16e80fb18de0e24af8818f11a2471c65983632df526266f693631311343e2e9862f2c7a00b24c4cded29ee5c4426580fb04de063cb858373039e27f4b328f8b24d60cccb7481f5040206140aa8c1b131231bc6878389005a234cb3191c91d695c466f6936329ee37b44fe8a0101f609bc17d81cf06e6132c97f818f2bba5954b8882ad025e05ccb8b571f83d2405299fc7fb267e0392a7bccb101f65c7c26582672b7a063c60d8c5d18de32cc1a391cb11a257c48e39485191a598c50089fd194653dc0c0953f2e4308040679364900b037c0bf420984122012b8fccb11bdb063407d825b1bd95c16b828c1aae2718042fe82aeadf7280464696fb02ba53daa41c38911a2471c62e8caf290632caa7bc3790b4e062c07a80f32cc65c4c016812f29ed5c762eb85cf0f595c6e29884992e330edc9275717805a596410090aa839f05640e757158c061ad2b89c271065e067422196631a1e5962b88c135036706cc157570f933a208ab86c5a5105d5b86b708c00ae170d4cb04813905255c2615496a103715c1e30386b4abbb09bc3a987432bb94bfe3ff92fe9bdb37b4b82cbe5124a32b2b80c4990a6216241db84d0ad5705640aa802cac471ff4b1154cb809a013c15754499a365aac6bf4d0b9b6602f4685529f86aa532a123c589048d369e94f8cd3017e369a056c0ad28915bfe99480450036036ab7ed1fb2df15bee65794ad19455be62c994d12d2219cc07256c18b1e205c34c9690a53f02f494f40fb899603ec0c6825ead7f1c948e856b3ac02026ab31c59106a6598ab57c87d22fd03eea1d80faad57523c664466d8e2a19b43af4919923213a2b4ec4a10ae1413e19c838695cf0dd4b604ae395c62b9c0164d0fa3d616445734cd98eaa163466c4293ad42515c15440fb81f60d4c82787fb0526164ca68837d01ca47ec33996908527343c265829304c5537e1bb94de8527343cb4e904f1036132c07d827d2d6632c414996ab2d5d5ace07286d70da60d4c3fd837d23f651842d4826f21221e6c19993c5040a582401180270162128c2f1857102ee5a86154860b0559413e65984cb1a1e098c07d8353209e5a2cb4e83631a1e544ca68867d09965a846198c1b191a07dc19c95c9018255d6aba8212ad431d3cb325201830a4802b4ecd0f18dd413e6598c330996343c8e7904eacf702040b0504f86d236648278db4abdb0da407786cf0b4610dc459504fad66419a6c4c26f2bd9343e0c680fa99f30aac199819f03ea083a66cc1391bcd29fe15586072ca92096060868d042103ee0c784cb04c203ec53f8355102a1574409967b14fe03ec1aa88130d3e132c6c48cd3102a163c67c80c101c233646878707199259541378ce5038220943f28d0b0eea0ba4827482586d21dac412566d8b1e1a9440c4d898996098453f835501f624e4409968b0cfa3624b368decacf71bf4838566d868a02f40fb967b1bcb587c1094d8981f629fc1aa88150ae6204c33e968b1272132c6c48de5017a59ecb21d66d110129fe53f8be4a6eb0574b7451cb86c60e1a53fca7f031d07160e381c5299129fe6588c33069603ec1a48ded017a07dcaf18881114a08340cf82ab04de29fa82cc365238e22e4b4e88c49bd707dc1064de78a66472a53fc1630fe2))) (q (ReplayFast.packedGroup 6 0x8fe61986c722ba4eec90e85fd1025054e0c6823e82070d34aa782572b56300407d81411b6e040c0a9839318ba30cc36381c1218a52d485c4153869a56ac12b954f02060dac17e903a820736dc6008be5186632341a081530d8e0da405f887b110221fc454886312ba22dc08181ed03ce07cc11c828f0de540eeaa78db701f60504ad587f917ca323464c80bf207608a4977881304d21c8c90d4db79b6e2f92a37c5a725ad0c6e18d8ec386fe099a6d8cd7b034236c26dad46f29c24ae40de81b51d690c6e58a87390636099c60d8c0101f6068411f834f1a120e4c703910a86370c6c39cc18d04cd0c6e133831b2d1a5cd476187391b693b0e7618c00ad1b0c6c11f834f2a9e5a32684d46f29c2204a11fcc01072608fa18dcc011a123a0c6d881a106364d0411f5735869e553c60d968d980206845f28c99017a571c44088a5042219f4345881719193b0e17e823e863736c405e80fb1c5a0d041a7954f1d865a34090888110fe229445b8211041a0a3e33e831b051d5cce135921aae630d3caa7572f86063e2ab96c15d26655cae0c08254ae5308a413157278f12127c28457258f121e4ca63471b8c6a1c6ab91c58312455c3e36794a2ae0b04641465383a4124e0ab7fc3592b552356135835f1a72235415f56fb86b21cfc40a569186b20cca6e6c2df1b9937ee2c484732d2211c23a8c7511bf5486e1a0921b1a851b0e361863f8c7e1bdab70c0af088120c61be87fb23f620c491b56d9a8a25b26011801d01ed5aa603e9298a9db1e3ca765691876e1232455c34d06e21fec8fd94f510631a6cb484553a54e135211ec23d116622ac2a98830ad4b16242b8845909b151fe1b2947ead271c643b04d1b8692346ab33c04d0279599638f84a104f50a2e135828aacc30d8cb87563d8ffa09e41994d2f8e3234ba67fc33729a50a3e4098723051d054e1a08d4319fd053e0a98007029d476e19d969299a7476c8eb811919a558be6a1920729895816266868eab93220c46d55958a0a1faaaa7c58b2b29486e090921aaa8b03dc0c5552d8c324d82a76c53325ad53661b4962ea0b341644c254d386c6524e1768384a8a723448e394ac90cb21941c45449a7b24c529f8c39f07465c5ca9653d98b1e4f6208dc7150f51042608d8108a7b31aac9ebc74b10214bb61bb96a4a4a3163c40b88150d321aac9ec51ed8c56178a8a0c74d1021411e00880f6a08b039c7ffc3752db10a06141828127ae083213fc33f04fd36de0908c989b23534cb0f954e9a5f162c3b24cd38e46379a441c349110520fe1af95c884a30ccc056c251015909fe43d8881118a229418d827f04191ce66c88db706ce334c697887b238e1ce208fc11b023e20fa71ec60324a1202e600823f996208fc12d970504ae08fa143c601037508fe71e8cb117ca202c07d82872cde5184703879b189232b411f8cae850f30cc1438c33195a3ffc6594287850e2c5211fc72f0c92457c7189158847708fc18a823a9fff1b1c373915c850f0d0c65983691ffe476c14396a89fff0da4b17887a9c7b32c412e8be5069238f2743c4852ccd396eb8c856b212d38f658a8d2f1866411460d4e2fa38e32cc093c369024d381e62482ef195d202e405818e9bf70f043074dcdaa8a0b026e2c7510e822622405c391101536668ed910b0512475a6c7c7510fd935fe38080e49a870d042c0812102d934e61af83849a5f578c60d4d1badde481ca724d0d8e5e523a672c5c50ec1202e600880b031d337e1b39156901732c4405825704b65c12664c05727e1202e658880b18b9220e43e91c923b60a1c8eb480b901658f44418b150e5e30cc0e0912529fa076431687e5195d2c5607d8c489107202cb1e915e90171c8c7ff944911063ffc39180fb199237ec6c88e5b162a33941a181a1017a220443f880b114a22dc34494d91cb2096c71e4cc981f63ffca3788830e46343471e8cc91c5e36d4743826b03420cfc1af838123da0a2a664c0fb1c7a1c8c6648d1b068609ac66f8d9925da475a664c0fb1c0e56f46644d0d8e46096c66482e11a5e34346da4d2f8e46096c664834305c209ac68d8cdf1835346e6698d0d8342442a66fc1a129da578a664c0fb1c5e337c7168d8f017a1a2440548839ffe220c686818e910703ec69c8d1b1a5e35fc6a18cc904d607dc1a395e306ca1fc44414d0d9ffe0e3cb1e80fb1b8a514c6868343228236446e68b1519ca41160d090469a1b36d468694930342411495c90fca2834504619545383b2497ca2985cf003608126e2c0fb1c5e337cb028dc4a9db53b443f563d81f6559ab02d6611b1d559e62e82e118913ffe7ff818e9c6317f43b04e079c62381c1b18e0719be14be19e852f070138f6ab38dfb05d638f2ab3c2e105ca381a7ffc2571ffe300290dd21b05193ffe07d8c3318ba559c35c81d929e618b47ff5453a9e6497c03f818b003a15a4a2955678382559c624559d802a007404c55758ea2178aab3c2e12249202e2c38349101656b2a41c04f281942f6012801701b936ce1d2839f09a11cf6027804d05511ce68ab8db08b731cf42dc87389a170d8c8ab49898dba5812265cdb32d92037a0eac6330dc105562f681a881f726243fc8d0b01f60de41aa91fb2df232cc26589891272342ca68867d2a261d3c1aa859303aa0a8c0bf80b5217a1fe43ac80fb02aa0de43a3948326be) (q (ReplayFast.packedGroup 6 0x5f5e2919172afab4a0c2dc416baa4e05aab62d6c512515f4e3e785fb2f9e301abe8c5892919444688883eb221d5f3e1a78812aa93161c2d5922b23ad4d4eaa486b30ffe4d4abe6c59d067a0d8c2d88927125224cc8e391c9109652bc40383850ed61c8c16e87e8af970cf4ae295b7125224cc8e4884b2d4e1ee41c2497b92f65a9abe4c33d0d1252e4827577f8e9e5dfabe3c6f52f8b25744965449a282518434c9448af870d3cb45482986f620a2be0c57b16595efe1bf818eaf7b16cc83c94d2af77049cbdcc8c30b655ede34c9424af6b0b9c3abd77329351aae35587571031524e19b9492af67166428f85aeaf630d040b6450580f61412bd7c3692b6d51560ec925f0b8a5152b7cc35b2df15b4e17d96d2ade31614b78478580c61e120bec1f102f9557601a955c962b0d6458a556f86a655baaaac03f2aa95eb601a9112912701bc449431d86ca0c72980c07926014f7e0a493de82a30e5c0a855898af25622bd5c3532ce25a1415857a998ce148c635579386ce37229b3c33b26cd52c62ce94b10b5d519e27d9792a77f1d546d99541277e519c26b57a786c60d841af8dceaf4b2ff4bd1c52317f14d1e2949346af430d1c403579f8af215ec51d579d868a05ba9b3d36702dd5e6e5178a3b0e5a28dabccc4c50559481e903893aaf2f3704b778cd6af2b24a42d8579381020f92bc8c01b0022036abc7c6390bc55e3626a84d30eba01441e4578b997a14a4643511588d24452badd75b16755d7ebaf8b3aaf1349642844d638aee15d46b157878ea65e1a1e3d61b078d5e1e0d7860eaf0b167483f5783867641fabc0c56b0ac21352bbfc35510315ce6b9c899aab6b56d42d854b1a962249abbec5af246213aabbdc59d295d5de6193831f05555dde2ce836320fd5dd62d99773a0f20e22bb8c023002a037abb7c59310315db6216839f0772178abb5c36313314f3e03d93ceaed3005413881332e1158261a99608ae7f5cfc59d53a7893a4e9ab0bc2732c2d5d9e3539710aecb15ec8505183a87e088c23751719b0e14a46b05165a2ca45c41f79182a2cb0fd41fd91649bc715dc2ba8de2aec715e42ba8afeaec30cf48e5575f8a462cfabaed4cb25395d6e28e8b40ae6b0d4cb3896852e6921de43b814ca79f53cc9e79420976f15dc2ba8bb6aeb317f430082aaaeaf15d4a9857558af215d473e575386c64262ba8cc6b0a2e31b2ba7c36324455d3664f851719515d2e915880699eb15ec2bb857519e9586e02b961aab9f0d14ae7574986aa54cc40c55b78b3a56da430c271065e09cc430574786a65a1415682ab032e59c2ba2c59108d55cfe2948b46a74f09c49d3562ba7d6136267dc5790af615dc67d56178e924a3a9d5c5790aee2ee2260d3ab168d12ee26084baac1f0d44b154d038af215ec2ba8d02a76745f48c683f5204d44d630283c4a22b1814b0b4d9d8896367287fc077280943f62928be0a1135cfc28f8525192d0a6e14d960ea05b1fec13793b2a02316642d7500780d6565a802d089163a401c0f281f12009401e80381eb21f94026816900903ca07c48085009a01207ac87f502da22a40b40f19134ae872fe42948c04ac370d4402880552c355d0618395daae7f329c28b8c9cae7b0cb419182b0add301e403d96e8ae770d4c8ddd1fb23760ccab9cc9050b6155368ec8388975b55345de852917595cde2e885c50ebd488e19e92232d4d52961b294a49d7315e42bb85751d715cd60bf802d0abe045ab87cc6b0a4a31cab82cc1f0a3e306248fc91f194e14746415673ad4259ca4bcc9050b6513a64bc891309d15bf619c833d16e121d60a68875024558462cc84e8aaeb006cb0847418e8255d2b6dd5d523de413ab60c5dd0b961d92b56c37d277545062c591409b2303143458d90a17342e40c5568d83ee08e2b20d3eb29c24ae423755cd8b16421c40a540d8e465c1299fc5fb0c061f9293dc5fb242543b698b927b08e9430e3058760a1730b2c1994e078b1a134a147c37d0ff60d6cb7e410382060df42d480e528c20a3c3fd8e0704ca099c0fd824d06ae0ccc0c580fb0595369e1be966f2a160582165c2cb1b4d411eb56908e9b9b0d7c6e64e07831a0a3a6dbd15305064332456d40d0376181c40948ab8026411a405c60121d90a3e147818e8f5f1694416428f872622b4147810311560884112818f01f60dc440594f5102615742c5860b0f5e20aa455c8ad0206518407296db031e040c60080fb051e202c455858b267e050470390b91b6e312285cd0b92186079485955678c121d9a456c8ad031d2c56356874b102522b61c981032cde3004147825703be0d3407d880b2a9e559c0a08b151b6e42e44568c5cab575964abf428f851e063a9ddc7fb23f65b0299fc371069e43b42fe85fb1025369e08892b2851f0a3c1a781030ff60dc48fd96c101c2369c07d8c0102064cfc1c9848b2ace413299fc3710b520394a308261049a4cfc165818aa5671c7413d4cad85c6457a147c0fb189232b46588c0117ca0a3c60d50c58b4603bcb87503b8b1613424cec6030ecd22de4ce948490ff0cf416f94c523b2261a140d49f047509fe0b1827f050205c2379c65b085d0c6e1ab9640851f0684959410399662c54656810318de08fe19b91c482a716341ab80d32b99040e18d8153195a06341a6810304ae0e4c07d8c011c0e08fc8ac8649195d) (ReplayFast.packedGroup 6 0x43e5e181710bfe17ec32e86010cc217943eb87cf0c521f5463e8ab5021e070c69b8e2905ca37da0e1c10f0faa18a43e787d70cc2180432e85fb0bfe05c45e18c7d156a0cf42f2876b044e0bac0e1914522be456c8858363072e1cac343867f0322530ca1588d111be471c8e886bf103d089e69f82df228a456c88586870d1256420e1c10f17861f5431487cf0fae1984300865d0bf617fc0b88c7d156a1794175914522be456c88583970e561a1c33f81912856237c8e88ab7224a070c11384dd1c112adeb1a933529fa423c8a4824b08f64572113c1e30c4a406490a9148821f2f0c3ea86290f9e1f5c33086010cba17ec2ff817118fa2ad42e685cb0ed61e5c3c88375156e2b546b082eb22aa457c8ad8f8b22163474343868905123a8474b8da3218e5f642c4847309a2013410c822704ca1594087965921712b563b587cf0fae179433086010bf617fc5e187d50c5219740b88c7d156a1e5c3c88ab7067a0d8c6d88d5715aa2b6417594c3228a457c8ad910b11a21cac343867f238e50ac40f88df0d7e47426d8c7d50c521f3c3eb86610c0219742fd85ff02e22f0c63e8ab50ed636c255bce1d1b62385255ace011c5a1e442e385e5156a39bc90486c5223a0a148d94ab59cde2adc55a914522be456c885872b0d0e19fca1588df23a21afc370915c9c5b35247008e3905c245548af915b2216347434386890512399c7328d95218e5f642c484d108e6043c06c966698fb319c13e85e50ed638a47168c550f2e1e441378c7d190e5a0415583630b42304c1a988210d122f744cb91c92aed38b61728bf89c5345148ad910b0d0e1a2402195529c3f59a48db4e179a3a4552704ce090f2e1e447534e099c8a1e3c7264db186c616846d5d4ff2ec135ee8c2934b266a43e415b91369a9b01d499b4bc38f9e1f5c300865d02e235345e18c712ef235ec62f826f05560c949bf4d7b85ca300a5e1ccf10f9e1f5c2ff87d50cc219740b891551cd22f0c74d8d1da79a457a678c7d70cc217fc3ea8d7a97871f542ff8d4d2a821f3c3eb8601055e04e42fd86610cba05c468e8bc322aa451419e82af023236c46788dab1a7247bc6f74dab9b56391c3cb8ea29b630fac1fc9149271240626d5cdab19721e4462f4dab8ed60d8c2d095009a9b19746a68c4a9b5316242394d4d8cc219746a68c809b4316746cdd739295d353632e817118e21f543eb86610bfe35341758d7ba2aa18a469d91449acb17fc3009117221e44441fc92152015353632e8c029a770fac1fc9019270e452268ed4d12b62450458a881327b234747418e731c12366c7348d4d1cf20ea40d085232219347668e8d5b19e2385c74d8da11d2a0bac09081a1018a42cc071903e9a3b36a46658d3b1ad634746b28d7b0a46048406283a92192038c8294da99b520bac7168e211c3e5f5a6d4ce2906be36a46d597df1b62148c7104daba212440c2568d011b56573c75b4da9a286441c70f81a11b560ea46d44e1f9c420ea470f4e299c5245526d8cdb11c5938a67148e530a463962714c797228e4414bef8e290a3a38b2befc1a11b62148c6d55147863e0c849a5925d05a12f0e32e8cb682e305c43e785fb17865f3c5a450bf87d6451c85f84ad2fbd441688183eb220944b689683eb2251403e0f0900eafc312348ca57df851238920b8c65d0f9e19842fd817117865f7c046809f091a40aabefd7cf19092f0e3ea87cf0fae198430085ff02e22f0c04f8cc38a4e4fdc2569037223e07b48af4bc3998605c42ff865d0c0219843eb87cf0faa44fc5e153f7a7ee40825e1c5271786326abeed7dd2016078480c57dda39a408492e83eb20492f0ebee8c81194a14745e157dd893213442c4848f19022d14046902aafb315ac2b084d0a91b5f648d74bc382062f0a89fc661013d34666478c1d018a2f9a661c1710bf6180433087d7198634626b9c04303c25f7489f888f095a23841da4cc38fae19746b987cf0bca198430085ff291a330abeec1ab03c20a1489f57dba22244b40f09148afa70d9cbe8c59d2b695e8e2c484d0a277010c2568285227552363448443091a48629fbd10f03da45126b9ccc302e217fc30086610fae35cc3438689182a523412b93f6a91b1a1c63c53f7813e1a1c59e808d2042402c80c83eb03c24094a0a9014a433444c8b7919d2236010c256913ba4320ed288dd113233a0a148a94d7382e217ec30086610fae3462696d15b2236078489d4d199a32027c8194d19a23607b48ad4cc7a4ba1e5c99a4cc382e2180433087d70faa027c293d155222e07b481743ab803a149a0b8c63d0faa1f3c3eb86610c0219742fd85ff2fa65f7c2f287b3075635cc9fb97a30f660dfcbee868927ee34642bc825722da02d406c97a50b12135c26881190aca1264663851d0b32330c2d88349245e05c2663ccc71a5a0d240b8888112ba1bdc35e86c720e235e268ccd151a2e14742c4948d1a314fde0818b629ae7110c8b991a72fa245cc3999155222e0dfc02193f703510eae3ea87cf0fae1984300865d0bf617fcbe997df06fe17943d98d5b1af635cc8b997e11ad60eac88b91a722aa1cccbed57e19ab635ec6b9917308861294be8d117234e45540219429244b48941da4d738a4614746b597d11ae55f7e6018bfb0d0e0dfc3d997dda35e456c88d9177050a010cbedd3f728515f668d184ad22ed))))) (q (q (q (ReplayFast.packedGroup 6 0x40ce2f58fa4a02b00c442a5003806200cc7834f2180f2224a75bc7f90f661ed46fb8f87098a5cda6f0c3f500c21fec49f86e921ce07241eb823109ba075c7c2847b26023c826eecde10d8a3772753c6190bd225cc3298f7f1efa1bbcab08f829d3700c42f395509d2b112c1d84e83898a1d7a737cf691eca3d9cac58f6e9cd31ffc3fc8e689cdb1ffc3fc86ed0dde3bec734c2252e0d399e1fd93689ccb13e43d84e5987ea0fec7c74e538bce1bbc3284e478d8a3fd2716cfcd07ea3bda715cfb51c533e941f78f029c3b387477b8fa907de3e5270ece1d1de20fcc7c74e1d87d60fe47794e1b89921d7a70bc4a50a7138567c587bd1ff5384e3dd87c71f11384629a85089c133dec0378f629bff3da40378fa69bef1ef43dd8f7e9b6318bc3754da38ffe1ff40cb839f0c1a178a6cacfab1f2e0fbc77c4d8d8bd617a47ce4d7b869e20526b9c0752809359634395889aa712b42fa873a8f07137c31087829a930a54a314d3b8c32195268ec58927321362678c29f2571339e1b185792f95331e29285752b89330e363899898fb0d1c344958881c719ac07186290ccd2f0e1738d3895b30dc44154ad5806e17c41d94ab7807e17dc0d54ab588464c9a45fc1050082048a448c2a1290522261a891dd2d061b9240fc81f117e4092295c8892851089e1f481710f9e18a43ea86670a5600640088017044e01540258ab5198e41940ee88e30f161c1437f8203284a19ecbc08890956b0ed4295822700aa012c3e787d700ae18a42dd9427055e446c5f948e3a05646541f991808b7747340f381e12015089e29580110c520fa43ea85bb24c6089c8c045bb82e218a41f493ec8a5705c431483e90cce1f542dc852b0e1616ea45fd16907f246122ddd02b232a0fe48b7452b87d21f5431485b90b7622fc0b883cb079216243148667076a1f5c3e787b3284e1c1c8c0919d0a564d2c86a852728e244ccbd6911303ce230245fc17107960f242c486290cce0ed43e787b3206e409486a934b202a400c03582b7284e508c380852b206a149c30f900b050a078417988bf26c116ee40f85bb07e6509c81545bb8b76207e40f902f07de45ca40fc3eb07e64082113d195079e089a2dfc03b050a06aa2ddd427232916e61f4809e8a5705c43148471293249dc21d8789250d0ed61da87d70c52509c8a9452784464faa1dac7d7076a454a205c2232c710ed60b886290e16199c3eb91450faa45543e7915f0a4e4064ae988e524ce0ed468e87b308164524295901900c61c2cae988e910ae237c37484e121de496489286250b72442c80c8037011e16fcb1c85ba8b7f088c2ddc181208d16e60f193f5276a0722293c7d702e218a48a9842527d914663129284876b1f5c8a287d522aa18a41f48d3a844f45bc1f5918082e344fc087c5ff0faa05c48b987d502e240bc3ea87d70cc2038c0b89155021e18043e7803707de1ecc88b91a711820ad46bd4171821e038c5e185ff0bf6180433085e50fae1f3c3d98171044e0ed481b900b2032010c25682852faa50a21dac7cf0fae179433086010bfe2f0c071810f0bf605c4810822787e60fe4887917b228a1ecc01a828503522304443888d056a1ba44b587370b7645a49a593352252503c87841c3a50606a20b8c17120660fe48bb41718f6605c41f983f9228a45a48bd910f269600d487888c1056a0adc99a912882e31a24343900b206e4084256959300864892087c0e30bfe180433087d70c521f540b8810f27ee149c1fc83eb2fba402c3cb81e1239a409404181dc821f1f543e785fb0bfe043c0e19173072e05c45e186010bca18a488b91a7234606440f08043050a1a1c33f8689226e06ac9cb96c7110e223c8d2879711c248541da91850e5218748e841c382e217fc30086290386443c0f09129263a4e5cb63909322f21e5c90a847b22d1070e0878bc303861a24343817101c617fc30086610bca1f5c3e786290faa0fac90c85190f2e5b1cbed8d7322024d2c03b95a128364e14113904320e6435c035911d007a0adc11a861f076a47dc0e6451987d6179490a8d652276462a0e1c0e30bfe17ec30087d70c5245dc69683eb00ea07748c48797242905c667880e2821f070c087817118e9070e3ea87cf0fae198430085ff01c6043c0e18cc3103e385c11382eb05ca078428c8047122e44b489b451981c617fc3eb87cf0faa5c4c6ff87971c5614648b991a7096643420e1c7d50f9e1f5c30085ff01c6070c2f287b30b7e1f543e787d70cc2038c08781c30f66207c2ff86010bca16e488888e3008e245cbed912d07d607848a248e38c0217fc888971309ae389417590bf2289207e33093e48d7f010c0d545b9a22e45cc8d3915500860a142dc45bfa7ee149c1fc900b203240dc02182eb0b7316e494181aa844f443c88f84ad222d070e0b8865d27c1043e0b8865d162a099a071cbc302e217ec30086610f9e043c0e18e6d1a925344ad89141162a204c9ec8ce71c02399c6ca8e6502420684062868b216a038c82041c3821e2f0c2ff85fb0cc21f3c3ea81c31abe450458a93d91aaa34541138d5283871ecc3ea87cf0fae179433086010cba17ec2ff8bc3021e070c175915522be45148ad910b1a3a010c0d083b311c623944a7896b0e6a16fc3488443091e446a0e1c1c31c36450458a93d91c26363470882278d1652320e1d5b11909) (ReplayFast.packedGroup 6 0x24dc8738193163e255c7b587e9024a3d42321c5eb0b721ffc3fe87fb032e178c2448e691f9d1226377867113422c9458687730ef24dca205c4890842254430083990ac61fe42b68e690e162bcc90e86652dee18443148b031c561344321867108162c243b68f9f1fee3f647ba84ad2ba6064c7628ec72d7e237a584c5f10bde3e723b6c6710ad20f3c2b686290a1218443fd8fdf0732137c9898ed11da62c24478876d1215190e2b6856309a215a41e785091fda3e647e786432361102e24484210ada158c3008e2b09a22544734870b243a19943148b030c225bdc20583990ce238b47ce8f951eca3e7c2f7819326261c3ca594e2d9fbe38b47fc409783ce025a716c7f90ff612b43628ebb0d0e3b32715c7fd0ff25134824875e960716e47cd8fd11fd63fcc01b85f1262623b491a92d926723fc4a268f4295e7102c3858e690912108430087ff0ffa158c0cb865b0bc64a1c0138019050e4efc5038af30d8a2c0c4f887f90d0e284a581c7ff0ff644b2579c7f90ff62bcc5958b030d0e3e647e784af095a3d04a268fec9c3b112cadd4dcf9f4a3f7c97e8ff889131c2c20584889b2b1b243678eac92a33c0c212809e8c8712b43db84df1d8116e61f485b912a220cc71486431f69102e6ca856f0ac639a4205847292a316e432183e912a250fc7154d958ade158c236958108d525462dc86431c56373c4a89431289a16e432183e91b464bdc3148d9508c21c143f3866a9b2b36547d34dcf92a20fa46e7866b08161c126cacef507e63eea382c56f0ac636549f5846d0e0a11ca6e7c9510b72190c2b1856d1b9633249ae8e1c9b970c942b1832f0ada1d5426a87e1055936562b785630d521c2c23849519b9616e432183e9064a0cbc6ca8ef91f564fac6648833287e0fccaf389511c59372e32185b91b9e0fa46e588329b9f396477983ed1de1372e32185b907d20c941978dcf1de60fc41f68ef71b963bc26e7c64307d20c9419783fb07ea0ff47c78fa91b974fac664943f2bce254626284c7031e0e4c15646458d9620ca321c3e90c8a43fc32146cb8ade158cac2852708e119168ad86cb07d20ff43228d450c8e192c0f981eb12a2496c7b2495187420f3c3ff856f0ad2158c0cb805727d618346648da3106650fc103911f0e3609f43188443094a39bc7b18f751ee251049908f7312a21c3cac14d458f6624246d18d450f7a1ed475b90731ff135162b483a1032e158c3ff856f0c1a1c6c7fd49098f661ff43fd8f951212435c7cf49098f661ef43da8f7920e63e72323c3a1079e1ffc2b785690ac6065c7d293eb0c1a33246d18833287e081c88f871b04fa18443188443094a191c4848fc11fa23fcc2628ff10e1e1cec4b386e9112e0f847ab49099b4618444848e532b0a3fba484c83308864fac1038941127e253437489090d1f19c4377868e9213242452fd5851f7d24262b483a1032e158c3ff856f0c1a1c6cac591b11f9e225c1f08f548c8f39bc7b886710dde581472946458d960e841e783e90ffe15bc2b48563032e179432385e70c8a447c38d8e6f1f4a0cac1978cc9287e42c41508755098a0b4c7bf8fd90c9b0ae46a246438d96451c1f48ef91de24fac6648833287e193432385e70bd2190c3228efb1dfe1aa43aa8d828c9b3bd448485c10d963bc46d186311dfa15a41d081970ac61ffc2b7860d0e363c0488f8eed07d250fc2528611199209f48a38ef90ff6372c4a58951129a39b4374896b1282297c32681e90e763bbc1508efe94bf002c9b086510eea297a484c1970d963bc4306911f1dda064c6d186311dfa15a41d085630ffe15bc38d8f010c22332413e83e900ae451c77c8ef52b16372c77d8951129e19c43bd89090e1e3bfca208eef0f7a07a415c82f29b97368c3188efd1066110c9f58207228e3be4ac58efb1cda4c82365c3a10ffe0cc42b787fd0ad20cac2b187fb065e065c1cb915b0bd60fec8c5911f0e36178c3088631239a016c040807d00ee0f7477582db04aa3b9c7768f011dfa0af411a81931b96373c0e686cb0ef24d328e6d15b07f60fa4a028f02a36739a477d518ba2b60fdc1fd83e9231243fc77a51898c16181c2e285eb072e0cac19782b3280e016c040808300ee3bac7768ef71df63bfc773861922863bf4338823523123c0488282d11cc946260c9870f057a170c8bbc89d0399456e7f49147832e180481b51438ffe1fec31887030dc144fe92d82da9ccb1ff43fd86351cc944ee02f8e66a25b1b847f5511f8ffe1ff41d0978ea23b15e4be6510f89fa443a002c681000a24da888d43f098e5e62887c7fd0ff618dc16787b0a21b16b407d51098ffa1fec31b87a6a20f014ca2151058ffa1fec3ec90d6a2071ff43fd96f4a1e30fb49d150738ffa1fe483950d78c6a13e43d350d58f82436285fcf9d0f823e5285ac5eb07f64c22859cfad0f6a3eba858c5e70bd23fb47e1958b1f59423e3fe87f905421f7c86150738542430a793c47b03023c9a820c47b1e4e018479f935b2602213a735c7fd0ff61e9c3d484dd056a40fa724c4dd09fa3f34938847b005e00dc01880331e4e3e5c78b8f3f00f2088c85892aa9c731dcc7fd4e019c9238e470082e31cd540fe96a8518a06f1ffc3fe83a123d93b762218167809e088c94e416582ca059c76e8193107539a63848e68a06b1ffc2b785690ac63e7c7c783a10e35)) (q (ReplayFast.packedGroup 6 0x1b4478087d10c6e1d7c88485e30a6227aa29ec1f303d23bfc182c6d11ee506d67ef908f1ff200147fd8fdf211e102c2dc87d90e6a14f418281b51e7d0c167cb85f512aa3db4037862503260e642b187f90ff615b408c84b32746136446f86e921ce0c1428c862f09ba3f8c3d582b5039a1b3c3668ecb2d7e3b3229ec7d912aa14f47bb49558ffa1fec31b82c50f5114f637681bf211e363430b87d90b72158c3fd856d036a1364586851909ba1eac15a8b0325f607ac4ab8b1f21e248d44a08955084614f258fd3ef1de1255e9f78ee88e6b3f7c3ec908f081616e43ff87fd0ac61fec2b681b509b21cd430b8b1f0f4e1ea426e84fd056a0b1470e806f12ae146437188f3046245da70ecf651e663d249d18e1780da4baa58fc6371eee18bc31b8fdf211e16e420587d9036a158c2b684d90e6a1fec4ab82b50f561374586851892af3f7c8478b0312ad2c3658688ec96072c3444a495780de3f7c8478d8d0c2e16e40e68b0312ae2504586d23515692c0e3648ff492af1fec4aa84231b2a3fd239ac7fb1f2e3cfc9d184b311be1ba487383050c2218dc3178f6d1fc601bc28c84dd0e6a1eaa182c7fd0ff61e9c3d484dd058a14647b641b58fb2102c2dc87fd0ff6280c14f81b50bca171430383050f4e0b1426e93ef12ae3e5c77c8fe11eda00dc28c88ed246a088c1d8844b1e2d255e7818f7703d639aa4aacb030ca51cd615a81cd0d9e1b2476444899abe35543998d36875b012414f959d0285001620583cf09121bb458f83ad000a3f34586842e800b0eb458f84890dda188420583990b72423c2118fa50e6a3be477f85eb0f6a193c4a0893f246a439c87889571dd23bac5019107094a001239ac489163e0eb47d28621081616e439a8a03053e17943038e1712aa250449f923521ce4c244ab84a5220e05047aa8e9b02e63c2270bca030c0e179414f80370b723f8470b8f5312ae23b491a930907621294225814102e63c5a70bc29f036a441c29b825d06111cd62448b1f1f4a102c7f48063211e18842dc85eb12aa250449f8947246a439c16c89571cce16e40f58e1727463d647b98125058601fc3198e690b8a497c7f887351fd9385e0f58f311e660494161807f0c6639a42e2925f1e863d0439ad3e9049211ec74d8f04875b2c7c2448fdf1f4a423c3768621081616e470b8af30c8617ac1d684a5220e387477f8955127e439c39a49558dda16e44aa864e8e6b188439a4e1d894a17ac37686210f6a12cc327893f21ce3ba439ad56909ba14e21d6c64308161bb470b8af3211e18841cc85b90ac615b40028a0309b231ea002c5eb0b7217143038125000a3bfc7f68f732612485cabc40058bd61c3c3da864f128248d44b490b507660eb439a80051df5385e7f485690b721dac2b683cf0a2618842f589550c9e250449f923521ce255c70e8e172169387604f8eea9ae73f3c9f48e1c963f1224376862108160f3c2dc8fa51c5a3f347bf8df70bd62c7c3278f6b127e439c4ab8f511cb239bc0f98d731ded39be7e68df70ed61fac6ae4e59a7f610ba716c6431f4a122472c85eb0dda18842dc8f8b0f7a2c7c0f9864f127e439c4ab8e2d1e0539662dc86210dda4cbc49f90e712ae396423d8f5d03023cba716caf31c5939663818ff49c5b1b447a44d8585a6079c8724b259eca3de458fc06f21092c360248f950bd618842dc85630ada02842688fd70f6a193c4a0893f246a439c87889571e7a510c7a84b09844611ca0eac7ff0ff60752579c04908464382244c48908163fa47ef8ff51f4a25547348fef0ff648242f585b915e64fa478e844b2b1a237c91a90e71282255c9578f5d16122c34b668f76961b07ac8ef8f0296131ffc3fe8019009249f4581cf0303d63dda579c02f007a06e456dc2231e3925563b58779211e3852244c64309121bbc4d04489881612242e286431fbe16e44aa8af3211e2b6c7558d8308465b7a579c621081616e43bc8d8d1d56360c327842312822bccb6f4955881612242e286430c421dac2dc87b312aa36343f2864f12822bce91a8a03156b3fe47d290f11e8d280e029942e92ab1ecc1e7840b091217143218fdf0ed61af431d86210b721ffc3fc944d211e3e947a385eb0082193c4a0893f246a439c1d8895708863d74359807f1fde112c78e8ab52dbe215478149179f0607cc77d46d18092108c48b464388163fa2244c40b0ffe1ff40cb86430da2178c94380190372280c7f4908f0c420e642dc87fb15b625542f3848895b71dac70a4955a11e51344aa91b31cd2088c7cc8f83200617acab1495580322552501c1970ffa1ffc2f1840b1fd21fec2dc83990c42102c3bc8d8d134212263778489164214d456d49a19cd23fba4aac42301391b4620586070da23fbc3778fe88da3102c30587790c0e179431085b90da23f84327893f21ce255c23d8f5503023ca2368c6710816190c30587790bca18841cc85b90da2255429a8c8092ab1fe47558b1f1db214c47628fe91ff21ca49b947799fd21db63da8ff88da3182c2f28643081616e47f486710c420e643fd864f127e439c4aa895708f6280c8e8870f1eb23cac03c876d0ef23ab43688d85084608c477f906512a307ac7b9476d9d4655a42118efe8c8718843b5840b079e0e642dc85690ada3f347ca85090bd6190c303860b1f9e3f5c37786710e1e1ed43278941127e) (q (ReplayFast.packedGroup 6 0x1b4270935925ce294c4778f650bc64b0c31b931f05763e7a0dac0a10c160014a2681970b72102c0208f3727f614541e7842f1de2018c9ad884f21ce255c9898f9e8143190c30b8041000a145420583cf0b721ff42b187f90ff615b40cb84d11b1a028485f8f9d0caa24fc4a290e70ef64d647a681b509623cdc9fd842f1de21224989956904fa0a7c7cf84dd1ef2255c17985c5256906d628a856d0ac613442dc8e591aa9028600285150ada158c26886430c2e010420583cf0b721e1405081db1aaa10bc02483ad036a25cc3e0893f24e6439c27ad35923be3cc20dac6171e8a237446f90e70369076e25684af1dfe0eb47a240a18c86010400287850c2e16e405084ad1f0e3bfc3e393fb21b23d6449f90e726b1028632180050a2a15b42b184d10082102c1e785b91aaa10bc9fd8515079e15a42b6850b1ace13847a587c70fda35b2020c40b1fd201040028515079e1ff42b487fb0ada02843d987c10f76075477f8ff703d647847b941d58c1638aa050c617008200142dc80a11de207ac7b2853d1cd23e6c7cc938d127e439c98993591f3e49647a640a18142185c20580050a2a0f3c020842f0ffa1fe40ed81d50c165134276c2a120921d9a0eace69000a14542b6856309a2185c20583cf008210bc2dc87fb03aa3fb477d84ad03d64f0c7508f6f0a7a1b147f541d5800a14542b6856309a2102c02083cf085e185c0ea84ed12a23bfa276c5b90ade158c3fc84ad1d3e13b434486871b3e2c2474944eda7863c0a0eac0050a7a3c0c2dc81d51fe24e344a092351d3611ec78c943d1e55075630b93c30dda1bbc0ea8ff483b73bbc73481eb122e3d8c0ed8f8727861bb437781d51f09076e28a85b90ade158c305944d27d2412479a847303b63c32050c6170816001428a83cf008210bc2dc856f0ac607cc0f487c71de23bb48d98e690142182ca2693e920923ba42398ee503b712bc2258e9281433bc416e8515079e10bc2b1856d09a23bfc25693e71d3a3bac92c87e88083001428a840b0b720124020860b289a38ac05081b90f66076c2db85eb09da3cd40f48f331cd24e5c1118f411e863c1c9c6803d09e916de2dc840b000a0124020944d0c16145471580a103b63de40f493811ec913b62dc840b000a0124020944d0c16145471581db0bd61ecc30b88dd246a250432786ed037215bc2b18e69044611cc24541db8f663e5c79f84af23be3d4c27093e70b6e487a0b2c4df12da20e2020c0050a2a102c2b1856d09a201047cb8fe502ca4fec7a94165895a14541e785690ada0524270850b192d010600285150ada158c26880490b72185c6c680411f3a05940dad35923be3d620b2c5b911da23c491a894726723d141d68f8703d21f1c7b98e69272e3fb49c68ff0808305940da804103b616e430b800526b223b491a85150ada158c26883ad1569076e00285b90c2e4d6447889470ada0f3c2b485150292142c3e087fd06561fec19782d10f6218bc0ed81e91f0a4e347348f8283b73d9425693e6808306d40b280050f82363428a856d0ac61344024804123be3d240f48f4a8083185c02480050b721ffc3fd84ed27f601041d68f3111ba48d44a0864f271a1bb49078f56836b05946c680050a2a15b42b184d10b7206d40ed84ad09623e7c7a68f37220e2c920edc165036a001428a856d0ac6134420581da89db477c7a641db8f824f8c2b483cf0a2a15b428480731eb6137c0ed41b58ad20f3c00285150ada14243e086170ac6134420585b909c24d644778921036a12b40edc7e31d8106d67cf8f650e1e0af43c1416580924e02020ce691ea900162dc8005036a010432181651f2a3dfc7ec84ed03e607a477b8f6b0c6e4e5c0ed8fd108f63c92276cf7f0f863b7c2f486170fde4e944a0893f128e48d437490e705b243c42768f3d1dee1b447b5807526551b4603788eb039614647a882b509ba246a0b2c643008206d400285b90da2108c39a8f031f1617a430b93a5128224fc4a3923521ce05947fd47358da2108c0da840b2dbd05967d2806305b20e643f7913b09da00dc76d910f02c91b4632181b508163e2c39a81e90da25b7a39ac643008206d47c587c31dc63e942f486170e4600142dc87ef0ff21fec19786551abe35846ac8941127e251c2bc97af2b6e48d487382d91a560d9c55a84ed1a7e014c78181cf01351b3691885ac8a7b1c0c0ea43058c6e079c7b640418c8640cc0da80050b721fbc39a8941127e251c91a86e921ce0b647ef80411f0e3b847ce853d09da3bfc5798f59127a0c12276c617006e4c2489d95690762124c2cf84370afa13b2020c0050b72065c305944d0d9a01047cf8f3712ae108c778806326b5255e37487ff0ffa1fec5268d610bc618dc3178f651f361b3ca324041a89a182c2dc87fd0ff22c343af84a5076642d40208956961b1f447fd4b038ade15a42b1856d1cd235ca39acfdf0c2e06d42dc87fd0ff23fe4305944d0d9a19543d9875f094a3e947c58f4700820ecc46f88e90dd2215c39a8f0315e63d7449e86d18da23dda39ac0631ccd1b36a26860b0c2e06d400285b90ffa1fe43668f891ef23cd43e880410ebe12941d988df21ce1cd487491091e96137403683d68e6b185c1e785b906561fec1978e091ec60f5c0f584dd1dde1eac57982d08d9b07cc0f486cd27de3bb2366c60b0b721ffc3fe87f9032e) (ReplayFast.packedGroup 6 0x3db48418fe683b73bcc7d5841703b51db63688305000a33240b382a1289a1b2c13e8da30b721ff419287f9065e1db4a1f9673082e1e0c7b686370fd51e0e79f8ef9006626540f390831ea649c47f384dd0c5e41047f1476d8da20c140028cc902ce51346d1861104fa16e4252875527ce1db420b8f3f1df23d4c0b28fe70c5e18dc7f18f6d03ce3924820476d8da200146d185b91aba3fa431689588e6b0014393c419013d1b460b3800519920a847c546719f1614f63e38fe8860b1b2c7ef41b599e63aa47588eaf0b3a55220b3c00527d61b2c0b3860d1406158c2b684d528960c6ca1d4167800a06d4a1f84171fd200149f581b5289650fc24284430802105c20c86cb040e368c306839f0b721ffc3fe85690ada059c77f8eef1dee3bcc8d987c3060a07a4776927d0c6e3bf43f485091e0239b426f8ed0860b3bfc2f48eef0f863bdc30885690ada4e9418289410c5e25343478efc82cf00140da944b08c250fc20086cb1f16059c0f9853d1fae3ea478a85e9202914f60028da30d9606d4a1f84170802512c2428f8b03e6059c2b4856d060a18bc3f687fb1b0e391c6c143058fd214246b68d750a2e35f20dac6cb000a368c3088cc904fa015c2dc84a5060a106420b8401036a3bbc7c08f7f1f0e3dec3e085e900c613d47c4862f0c6e3e147b181eb1d4e24fc8738de126b23d2a0dac005060a100420b8419064a332419782ad026612943658da30c2216e40da862f0c6e14f40b386711dfe3bdc7798efd1dda17a49f381e908f63bac7908ee682cf1f0c0b3467183e61fb4602453d800a368c31786cb0c2216e47f28fcd1f563f8c3e293e71e4e3d4a0b3c1671fad06d600283050802105c66486cb20f606d42b4856d0a123f947e68fab1fce1f1426f8ca6836b1b2c0028cc9060a105c83d83b708021064252853d036a07cc60241b58ad21b2c2b68509000a368c3088cc904fa1fe48d98eff1e023bdc77985e70e1e0e6426f873b1d7a2c3c76a81b512cd0c160028cc90d96368c2dc809f0ce20c147c5809f0b723c0c0f98bf88ce30014ac3809f094a1b2c6d186110b72451c31386290c5a1b447778f7b1f063dfc7c28f891ec60e643389313032623b47c385ef0e1e24da368c32f065618a431682d30e4e1b445fc47278ad215b42848eed1e023bcc77b82b909be3912368c62d0c52076c0f380631ed620e47ba43059fca3e047e68ef90f8a320c5fc830520f51b2e0028cc9064a0cbc3278fcb082a4442327c00519920cac9f595c12875191e04f8f028c87561400245b787b2142229ecdf71c263f6227ac70f25ea4a3439d44ed9b9619aa205c6cb289500de12e818e800b00dc00241db9ef60cac19786290c5a3ebc6c28f66806f456c01b8005800a3ed201bc0371f9607568a18ff482cf1f043e38f86806f3f2c0ea85b703b6184c4d086ef0bce16e43fc8f0309da48d427a81670a2a102429e81f31abe102c01b80412b1a1a3456d8d148817351432341679342179c00285b9032e190c0f98653127e251c37482d902ce3e74305911f206a025c7b241678bce16e401b80412b1a059c7eb860b1605059e2dc80372b1a110c0f988dd2ab2399c02e840b1e32059c795440b832e182ca26840a8c873de47bf8f8711ba513479a44f59f9626842db81d503b63c0c27685b909ea1c8c91a8dce89eb3f2c4d085b703aa184c0ed8f0309da48d433885e70b721fe428a840909ea14f40f986471abe291c52595d715a914f64d085e70b720c941978f79006e0104ac6853d1e1913d63e18f8a89db184c37785e70b72065c4a086530c9e55e40f98f63223e182c7c387c124b610247bf41d58b6e076c30989a10dde179c2dc84ed128224fc91a86e903aa13d43218ef11dfe01049d18ee50da23ba2321c1d5246a26842f385b90c864ff47b28f7300824e8c7858f330da3088c678464393421af491a873503aa184c33885e70b721c9c3b6819303d6018498b9361056a190c368476d9eca3c7c020807d261a3c2a39ac5e70b720cc4195823104aa4c5c7b28041006e3c2c76e958c8e4f179c7b9872704624c5a0eac7fd0ff2182ca2681d48e4f3e74795804100fa4c3478c46d1846248d430986710e461b448828dce8da31c8c91a85e70c7a1b4438789371496296420487e28da33e7c796804100fa4c3478d4643a46a26842f385b90f66190c83991031f3e3fdc1cb8ad50e4e24da276c9a10bce16e432787b320e60e844d085b90ffe15bc2b48563032e190c36887c11ff61c6c88289551ed655e427689088da33bfc7fb957912aa3dca321c7b320e61db22dbc1db0c26268437785e7000a16e47c78ef30b6e190c91a89412af2193c7b387b312aa41cc85946438b720104787822311224ae47d6829f27463ce22dbc0370c261bbc2f385b9064a0cbc7bd81f3265e250491a80412b1a3c3c29ec4430446038490692b883b700140ed8fb489eb15a42b68639266a020c91982c524c6492c204850c89db3bdc20491888817447c79943ada5b2485c86a41db881a43fa0ead08f09d906d634091d081431ffc31387fb0dc100160028fca808300f474a40058b72001428a80410c86185c050944d03aa1ecc0da878521b249cc49f8ee921ce012430b84f4836b028430587fd0ff2001428a944d20921d9c15086430c2e01041e785b90ffe15a42b681971e6e3de40da850b1e9a)))) (q (q (ReplayFast.packedGroup 6 0x641cf83a50a4e050a2f8c74f028917be8b283f307fa0fe48b345b98b4a15c22c3c3eb07e2407a276c74d09d9149e268858d027913b61cf83a5207512ae1cf83a1103d05964de89c10d1226aa05cc08f144502761fd96ea801f003c1f480210032027405c8165205511261f5902282cb02e40078a0102ca24a42d983f909d905961cf887d2392193c1cf816522dd02e605c8a00872b481caea40b9872a02e400783e9090d02e64fb85890172149c28a83d5925216ca1cac00f07d205a41ca848d07a7096c0c7439593ae161c0078a010a4616cc494887d1bde47248eb84ab124e1fc40b1859b119210dcabb867d2b5a02d41a4948b238e17842ec85d30b960e8c2ee839f024e27c4239855d2c5a00ac0108a0b14360df46d3818a832b2574378400f801e280208fc4a9119103b605f89a481730e7c1d2924f0a7a1122007c587071602e44f8800f13d60e541d1839f124e24a44968933115248ec43e91c90b72218c4ae8def2b5a475cabb8119016a010439185f50cfa237c4748eb508de11cc4cf84850ac62be44da89250cfe02dc2cd83d301da1cac3888a9514a2047c07786c9047604040f586f6823f29b41a481630fe229e40ca825711962334560835f155103b62fa883d23a2047c36080ed07aa120a1e9caf9133e0e5439291d10d8218fa05cc00f017224a40b2c87d239256b422595768173161c1c5400f801e27ac1a485870056008400c839f004e0f4c0b280b912520e2c57189bb086e56a405f947c82cb0f4c0b283490b0e2bdc56f859b0b6224a443e95a913690f4e0b289eb0b0e0e941e985ef23ae263c8de89051bde0464b8c838b15ed17be0b283d30e4627dc224c5891b650f4e4f58165001e14dc4fb41658e0a27ac2c385d300420e8c1cf962f02ca1214329859b0b6224a443e91c91bde56b48eb9577096202d433e84730ac60f4c211842113be281c4d2892513a6273ca27902122ea07ac89443d3873e45ca0b2c58702c61fc4500859b0b62249c494887d239237bcad691d72aee12ac464844913e102e629b85f0801f161c500800f2b5a21f43c1400f94021c9c05a800f073e161c2cd85b1125247243229576801f02fc4df8a010b0e0e2c50080b9018a030c39383490b0e058c3f88927125221f48e48def23ae55dca4589230bde1c94224868107420e7c8b18f910bb2174c2e583950bba166c4648107001e444c0b29127032601bc31294c8801f041c0c88ab7110e003c1e987128e4f28041a4858707460e7c7d2872723d6165c2d8892910fa472429395ad2aee02d433e84730e6a522c4da95a915bd1c9e1cf8a0113d605a43938515084610842d9902122ea24a443e91c92b5a475cabb873b0f8650ec8a2473b80420e7c01389bf0e6a03e4242909316424f7437791788e4f28042c388010b9617741cf91730e4e1cd42c4875f15f645ec258838b245e37ba39ac9bf02d200641cf802701ba2bbc05f90548e4f0e7c50085870e4e17c43c14727873e45cc29289f68e0b0e7c8b746d18b3616ba365c3630709194e4dd80fb1539193ead69577016a191633e846f13e1190e505851f13f518364fb8525141517c643e91c92be637ba2dcc87d239237bc25991d68a7b1c8c08c966a8a4f0e7c1d2887d239237bc8eb81190e46136227ac4ad095e59aa276c3a1073e0fcc8b144cd8c5e1bf4983440b83c251a2182c4250e1619aa17bc5c50b9e1ada0e1c5f70086070c6a9416780be059a0edc5ed0ca5059e01a955a82cb06642f1928700324fca047c3470d1215e440440418be2010202bc7c31181001e02183b2800b00140b28007094a102a003c1650c9e3df43658fbb000a368c2dc80071f7a451c314862d00ad001e0b2864f1efa1b2c7dd80051b4616e40038fc10c6218cc31780579f4e37fc41c8fc4800f05940ed944d1e76059c0028cc904fa4fac10380570b72149cac28f111f7e00e42f386ef271a25044a3894d10da0b649908003025202fc0038105011e3d3c8ef8ef483b705940b386cb1f7600146d18cc904fa16e47e185e903b63f0417b938d14bd0bde0b285b9000a368c664827d0d963eec0b38fc30bd20c94327832f055a18f47be8611128224fc4b490e70e761c3c7e286350c6e3e9c7b48dff27ce07a40e585191e9e0ad426e891b086219120edc6310c6618bc7d38dff09ea3f120b3c6cb02ca3eec0028da31992076c7be82a11f861f043db816683b71efc3e381679f8a18a47de4165800a332430687fd0ff2059ca2682a1060a05943d9875f03b620cc4c086710e0a13b20edc00502ce33241508f8b000a105c0b2853d0609059600287270c86100439a81db0da20c140028cc902ce0a84a2687230d96368c30893eb040e18341cf85b90ffe1ff419285690ff21fec197856d02ca512cb398443063613dc17b891703e607a42f38eed24fa3bf4736938d099a4c8217bc27d0f0a1fbc4488d711aee340c17b48918a2e200e07d8b628fdf35e428b8d8089ef1e4c28442f78b3a16c4ba7892905ee47243bd8803128a13da3c2cd691ade331468194a70f0724a41c5416584fa12943aa8c0503e607a47748ef31dda059431b8f008e4f1cd40ed86d102ce001466485b9287e1d54b6b8d5c83b7001439381da8edb13847ae41db8da200146648167054209f46d1860d073e16e43ff856f0ad2158c0cb876d03b6451c88f871b1df2) (q (ReplayFast.packedGroup 6 0x508235bd61903c607c489c4681ad5e24a2329c6630fd518fea4085e1918653522ecc9230a3e210a1f6c98f120a0e8e2bc85b0873f46048cd847b214d059681581e3226500ae1b486cf01de250a013c84310110086500802102c900660158019004e0d6c2c996a311ba553c0a1880480430e7c12d802082cb279c1f681650d7a0e8c4f845d3828605fa25dce1b05510fb601085e114350e962ce881c874715dcbb543a186ce26621cfc0210bc217642e986ea82cb00841d1839f02ca0e8437e974487431c0c01041658042265437840dda0420e9481240b9817203748d687b922b103763da87c322c102e68af91b50f7a46aa010c16500420e8489187fb01ba145435e85a9140202e449e87850c7e122c8cc40b98b6624a48e4891707da163c32989ab001e02e21f6c9170ae616cc494887d07da1a0425d95d513e11a06511833b0e2605ba25dca350d021cea1f6ca2914ca575455e4165a2460e840b28916874b0fb481841658bb2172c4ab86b68043448c50080ed0d7a03741d08021074a05941a783712776150424584ba8d0328d43458a2c82cb14542e585dd140203b44d0875f0d0216cc4c0892910fa47243f781650e4e003c39697a114451fbe2ec85cb0d6a46bc396873b16451c9e53895c7147518fe31f8b2314e21a2c57843a58fde448c3fd80dd074a00841d080dd0a2a17642e586b52e2e26ec3938a0093770e8c1cf8da88fdf16a489143a19376008601091230ff626f2010d123140203b42ec85d30b960e840108019073e1b9412591330cca02643f79197085a40ac0f58a4c93830d841c344bb8ba6172c1d0802100320e7c25d49bb8bb2174c372889184ae063a39dd7c70b651c9e393873a8fdf0e841cf916f23020fb48cb44bb8cca58921d2c3a3073e0e9425e84bb11211b0634386f48ca71b0451d40dd9376063c4dd8a010ca6037489180ed122e28dc50085cb0bba163c2c48a2f0ebe5e6c29291a681bb28042ec85d3001e03744e086e52a4a095c53840dd9402037489146538bb2174c37089c3137600ac00c89cf13be28bc32987ee93d70d146c849df939e037450049cf93761bc24e1c9bb094a448c4e18595122d270e8918a01137603744e449bf9656003c51e49bb8bb2174c37087fb137626f624585a9127926ee50085d30b960e841cf912301da19143328428936b1a2ca3a49578b1e1ad2255c58d1b6503762f081690032009c4d289170b1e03744f880bf201903b62f083a1004200641cf837d122e12ac1bf950b031a26d4b98858f091627ec4fb89f11392166428b80ed12ae589429c49b58956063437844ab936a063c2f084ab0b521fec49e848b0c9e27aa4dac02112ae245c4b4818f0b1a14e43fd85a9127a17841d08019073e122cb1249b1867a53924d7c33d213126b62459194888b11149ea49ab801e28d24d4ca27001e2a124d0c57b0aea28ba4b6c3f52039255e3ea94608bc3255c2f049598b5a254647c892c8bc317844b696f912da25442c8891692a3254448b896d0b1a166c4ac85b1125247245058a132b5e27da4cfd07907092656b7f93f0930328dc0078b2692db5efc4ac496986fa542a4b3c847125a16b24acc9170ae616a44d285cb004200644f3825d20e2096c0dc92a30e0202641c9818d200a290450f8a4301de42824abc02b0042009c2d495bd06fa369caa249518af215dc578494581de528a49ec59123d524862c484d8923713240bf49178ff63a22352c6a529a124461ac86a7102524261ac949c91b7350c48884b886270bb4397833d124648444c8831311b5094613d8250907b0d8c41e48dd8d4e5342466c39f074a381a460c35b02fd227e0dc82ae855b0d2c15648918b16136241ec33728a6534a41cc33d297520361a1889f29891fbe1cf83a50f83162c26947858ff2164c8f542ad84de0be4156473b945a28ec51185f512751cd613782f90e570dac1684727801e2bc43888a708e2727c406289d28e235754382d22f0b651bc64e486c1801e284a340caff001e28ba33fc3632b6d17c638180e4832b528c91d887a82d724a48e494c4828b0ddcb6940ed8b1627dc0ca80ed0032163c013859301ba162c2b9802b073e414c0b5905f096640f40a296c50ae617c20b5c16b073e00642c780270b2603748298f1302c6162c2b996c1101a417422288c9124e17c688685ad137505ae1cf80190b1e009c2c980dd20a615cc24984a9094e40f482f85f102d62c1a2f8c0190aba0e841d293710a15065600c858f004e164c06e858b13ce00ac1cf81950cfe414c25484a7207a17c482f467f8b1e02fc06289ab0cfe112c25391a3101a469a33fc39f22d6511412e89bc832b279c2c9858b0b1e00ac00c839f0cfe02fc06289ab032a45aca2289bd2d3e05144d781212191065605f80c5135626ec2c9858b0ae6112c2238681137a1b040ca89c32a7a47e20cac9bb0b26162c1a785730ac615742e9802b004200642ee837120e2537c35e81dd135226c40ca814504f642ec19981c103f626b20cac74f05fe1fb42d6863d032a24b2360c9bb02c6048425989af0b5a1d3c4938fd511911a0601580192d3e1a9c0a289af0242433a33fc0190b1e009c2c980dd20c1194e49c813c8c9f0e841cf842b00425942322c4ab13d518fe31f8aeb0d1a29ba31fc6870d1229a2255c01907d2008404d84aa8beb25e44c745278056) (ReplayFast.packedGroup 6 0x447a0afc00f02aa3fec04f8f031f1602247ef80051ec207b401a87ff0ffa17f40af85e3206e18b47da95571eed057e0aa8ffb013e3c0c7c580891fbe008402b80051ec206647bb82b921062a8c14183f91e8e47547d24155801e00847c580051ec21ffc3fe8325065e18a44de81710f9e089c2f18ff905560a145454089804202247fd87d51379022601080951f1600147b0809f1e0607b401a80890fb63fe4a1488870dd2025c7bb862d03b902260078f8b137e008402b809f000a1ffc3fe8325065e12ec1558e191bfa2a7c15c82bb1eee3d7431694670bc63ed42ff8e2880af3e2c3d98057137a3fec3dc87bf1ff212ec7ef40578f663e2c00287fd064a1fe43fd832f1fd219c43e18e151fbe3fe43d4866d0b8a26ea010c15502be3ed492e80891fd200843388e1509f23f7a010c09f1e0602247f481550332057c7da911f000a3d847c5803503da0ad402b8ff90c123e941fd925d09ba18e419587f90ff60cbc1678f5d05aa059c27c879710a63f7c7588eaf0ef6499c17a80210a590b3e9a594670fd6320a044c1550332057c7da911f0c7202547c580051ec2027c78181ed006a0cac19785fd0bfe3fe47d29429111e2384ae98fdf0112519c16a415f801e05540cc87ff0ffa057c7f4862d1386178a0afc3cf02aa3e2c0028f61013e3c0c0f680350ffa15a419587fb065e15b41fa85ed02be3d7416a816702fa21443d9923d23c226bc0d4415f800a3d8404f8f0302aa0b3c70a817c82ab0ad47c580051ec2027c78181ed006a0cac3fd832f1eee0b4c168934b1f6a4bec44a889b247a0b64a14955d1ff23f7c4d784fd03524cf42f68fe8812b3e2c0028f61013e3c0c0f6803506561fec1978095056a1c6c4e48f7705a2057c0408fb525f6225444d923d05b250a4aae8ff91fbe4cf44d781551fd127262b4832b00f601fc0c549c39f1600147b0809f1e0607b4192832f0bfa17fcbac8ff91c520a1469b471b86560cbc169807f05a902567c580051ec2027c78181ed0ad215b404a808300fe3ed47ae871b1ff6144c15d84e71a811c6e0418fb51e0600147b087ff0ffa1fec31b92870f52043c3d9817d1fd10256007805b003e3e2c3ff856f0ad2158c7bb80951ff6270c7da80811cca440c38d8f5d1fbe05c43f68609056e3fa49d48fa4938702547fd8f771f1600147b0809f1e0607b43ff87fb0c4a270c44d9465281e08c47ae80791e5e08d46d88ff493873ddc31280951ff63e2c0028f61013e3c0c0f680350ffa1fec16c88e12aba3f7c4e18ff92852221c3749465281e3d7403c84fd1e5e1ec411a862f1fe9270e3fc87fb0fa219b497889bd094a3e9485a8fe8812b3ddc02d8f8b000a3d8404f8f0303da00d404a8895113648f447894291ff2270c0408fb51392250a4e1cf8b000a3d8404f8f0303da00d47bb805b012a225491e94291ff2226c47882d91eba059c4e489c31f69272678193131c524bc47ef49c38ad20cac03e818a897700143fe83250ff20cbc25d49bf800a3d843fe87f904fa0a147fc87db1c6112ee2fe84bb1c6126f63fe87fb209526ee95484c9055126be0028f610ff209f414282831ff23d1c3e8946a9357003c0cc87ff0ffa0fc41f58fe91f4a18b42ff85e2935300147b083f107d63f2c7f48fa5286a557c78e81a71fdd268631787fd0ff648143d884dd07ae0fc41138fe892870cac197876b05a64392256c0051ec212b47c581ed03c2250a256c00f000a3d843ff87fd0ad2158c2b6809f1e0607c40f18fe91eee066497c862d1eba178c96685ff1ff23e947e5941d0e163f7c268864f095a0fe47fd850d09c63a624a1cf031a9a3dda466cfa51fde00147b083310ade0c942b18f1d045e11cc1058d9c88b305fc26984d500a2182422c83c88f0b0dc4b864713865a0c8c154464f8cd618a4087866684230684108464597ee30141768bf28c872ff49d68c008c1b5d4463745cba31e415c225916a8a4f07aca0f44ed85d60e22255c3372f7903b6178838880330cec5e1400f940226844e489430032003c28a84ed0956183432285270b96190cbb180ed2eee286a321c33d066e2a822e5c35b0b950066007851509da12ac30680ed1436250c1a986430b26006440c867d2542281a321c943001e18340768a1b06c6167450997630bbb0cf483f45cb8b26006440c817f2c0e193a276c00f0a2a13b42e5860d027223322e5c723128603b43a787551426286cbb1859d24925a9a276c7230b96177432187130f0a13b43b347138c861c8c00784ed13ee145c2d389fa8c87003c2e585dd0c861d842d3878489db250c007851501da13b450d8a13004315e4ba7400f801e279c389802114351c4e1b1871313a6413c4bcc97911b100661ad968b00311c4e40d89a1135216cc49391c71392237438949a9942626561b1859d132926962bd95c520f21c9a4d0c00f24a926562bc89ae9303139c7fd49578cfa53424a1c00f13cd1c9e19d86ca8e27003c4f38a071a16286a010c02101c9003e010893d14361c4c4ab818d001e5bfc12b8942801f1c9c3898a35001e5bfc5914957940216743938713140e27c4ae88927238e530412b89d692872804bcf89bf100a26a249ec5a920e11bc61b586f0922f0be483548c38b3a5302402c36919851fbe29295308f6b16742d8472784ba1c4e500818d13a62724a9289a48c8b145432246f185f2))) (q (ReplayFast.packedGroup 6 0x355a03cc021000a3d8403c81e503e23ddc9818f0280f3025c7fa80891f6a018c7ef83f100421fec03c89551eee39ac2e280910f560ad4163876d207d02460448fb5012e3fd40318fdf07e200147b086170ad215b426e850b0a3241bc04880351e0501e61f88617000a3d842f687b30fa619547fc8941127e48f4873955526b211ec7a38f5d1e5e042c1638079112605847bb84dd260655a4781409781123ed40318fdf07e2185c01080051ec21ff42b487fb0ada025c7bb863302be478416293030fa61ec47818ff909ba07c4ab492dd12e5057e00787fd0ffe02247da80631fbe025c7bb927d0c6606641f8863d0ad215b47fd850909be1eec75287e30e82182474c8fa5095e3d1c2568d56812f0fc40028f610bda079403780971ff6559496e92f4812f01bc0028f6103ca0fc430b85ed0c5e39ac3d98d3b039624fc15a90e71341018e323802100c61f644aa8f77012a02247da8617000a3d8401a83f51cd617143178ff501225044ab44091800a3d843ff87f911da23c491e8947059a076c10386ed0dde1ad47f74063812a02247da85690ada3fec04f8f0307ea018c7ae851309ce355a031c0891f6a027c78183f5000a3d8401a8ffb012a185c2f6863d073206443fc87fb012e3ddc03192af03b61ecc3bc81a70dda0ad40af92fb207e3fbc44a889d0ee61dbc91e85c31d661a0c166406387ea018c0028f61006a185c49f89470dd2439c16c93172ad2024426e80ef26023cba0d3c0891f6a0fd40028f61006a185c2f687fb034e07543bb81c32ad243ac87141d5a07e1dcc72641c3840e18f43bc87b307ea00147b080350c2e17b41cc81910ff21ddc3b8956911da23c491e8937128e06a434181db04fa3fbc3768e3c834f1fe43fd8eb30eea392a0afc0051ec21ffc3fe87f90c065c543af8207094a13149fa8fa4812f00147b085ed01123ed401087fb05860fd430b8d611a7e1df43ba92df2ad102560028f6103e2191a044c0051ec2025c04a8fe903ca022204ac097095a3d1c04a8ffb004200147b083250656158c3fc87fb065e15b431592cd1ff20ac4144815f1f4a13642598e271c4a2a4481b85fb1fde069c7ef92cb0fc2388c3ba913f1bf1069e38785f70f6e354c711896f0cba210471086890d7d057e0078f47000a3d847fc8289065e0c9415887ff0ffa158c2b685ff2872178c7ef84d509622a4204bc021012e3f7c0af81a71fd217fca0c41a79f96008404b8fdf02be00147b085ed034e3d1c0e1923d1282222c4a780951ff6450c7fa820b08c2075478e420b8c2a00147b085ed0c7a1ffc3fc956d0ef2194472986ed275e3fba0eac0051ec217b4221845f1fde082c34741a7800a3d842f6815f012e3f7c2b785632742131c30288371fde110c1598f1d08e2082c0d3888b129e1a3c0ea42b382be025c7ef84c7106e11847e541c3800a3d8401f87fd0ff206a4aaa827d1ff21f7c952415f812e3f7c04a8ffb00423e940af809f1e063f2ca0e8fe903860f847ae41c3a27618540028f610bf2010c3fc885105b248d491e8947000e06a4acc8655094a09f47fc87b30d75057e7d2815f1fd20fec323415f812e3f7c0a8c021024b50747e54097812a3fec2b4832b065e15b428a80971f4a04947ae850d09c649747bb82db057a39141fb83f91fd248547814125812e02547fd8125285a3fa2092c0051ec23e942fc804300421ff43fc86150f760fdc1d6927321b23fe47a389410546042c91a9325000e0134252899d1199025e04a80970c7218ac7f4812502be0ff40a8415f812a025c31c862b024a3ddc0e1815182aa3c0a092cffb1fd21eec7bb85150ad20cac197856d1eba143416d84e3057a395c963815f0fc5025e28a80951ff600147b085690ada025c7f485ed02a2559449f86e9024a3d74286889724ba3dda092c095012e054401081551e06070c0928f76838700147b08ffb1fd217b4ab28941247a00d40d4827d128e0b6449f86e90c2a1454010806108ea4d847a382b523aa01543b187e3031a0c0a0aac04b21c1054604a8ffb012e3fa43dd86150a2a00842b4856d07fa3c0c7e58077270a557c15983e51fea3fbc797850d1ca648cc49f8f770dd208d403381c8812f1ffc3fe85ff250e498a04ac09717f2025c9a58f5d00420b7404a8fe9076a25547bb806b0ff61ff431a87a709ba26f415a91051fbe12b498886691e8e3e942f28150812f008404a8fe9220a3f7c31a938b0ffe1ff403b92871e0617fc1fc8fa4812b18d404a93871e0502569a58f5d004244147ef80051ec200d40f8805f07fa024c42786e9012a1ecc4aa91031eee0ad4a964095804244147ef934b1eba00147b0803507fa07c402f809305b2251c2f68d3b0113496c7bb4021800a3d847c5809f1e0607b404a802100ae02247f485ed012e05547da8e6526963f7c7ae83fd00be059cacb82d91eee251c94d86550c26092c7fa4155800a05f47b04097800a3d840448fe90042015c04f8f03012e496c0be8fb4812f02247fd81550fca3fa47c580051ec2027c78181ed1eee025c4a1889507f648f47d290db02bf47547a3415581123fa40108057013e3c0c0028f6102fa3ed499a80571f1600147b08f0303da19347bb40898042015c7c580051ec2027c78181ed064a0cbc0448fdf02aa3fec0af8ff905561f9c142870f1c322a7c84181c307e63ddc7d28fb50bfe) (q (ReplayFast.packedGroup 6 0xb7c1c44941a39221f41a188831b311cae0cc819d0e5514be51080c114550a2600b802501b65bfc85e413d8e9a379a014c94113b6250c0148017128204f40cb89c512aa278c1af894f23f61fe479a8f5f141e0a24297494f929e0df450b496f8b4a53b24a7c94f06f227524a7c183138a250c0148017128204f44a78a0f138a250c0148017128204f4aa789f30242431a4aac94306de251a4a7c7f30682058c1358199032e431c892910b21de0a2415e905923ad251e7c591fa9287250c17089ca9287276c4a0c017005206740cb82ab05521d5409f493f8ff20d6c8fd4935947e02f450e48f9817a2742479c69311e620b42ae8567246e0c8c33d48f3863e0ca491b88f18ac219ea164c2d905911c6e3cf871a91df0b7cb9948df8db620ba433c0c1017e335a2f7c48b091a105c23945878202219c2d844498bde4ecc22485872035236e2c280bf26cd06560ca95a8919b167c44dc3d10905225e10197b6908f14742d940fd886e218c47c884701fa113c23f8087074e0f3c2174893a98a222e91594d490ef219c0804147828e20aa429c5990c8d213e25081570a192066011801d0c291e9e3cf879902bd1e2e05e8de52a551de619e94b9070d1dde1ad8593026e545a3b8c59d0aea210ca62476d8a2e124c2d6936b09711d7e43e91c919a51d0626a956b09a111364a8844c8e371694413458190fa47246f791e3100d08ae39782ed12f501862c0812111b500d601a81e300c2474c9b0421f843e08ac19946d5820626e2347c8150aba20ac8fd82ce876700f41d946838bd601840f58e67269e34ea338c2af27d63ad232ad63322fd19461ac96fb162a48dc34d815e828f18bc91b8673028d193623781bd2225191e2ba85ae857345548d482b9226d1866249859909d50c9619787f9064a001415487668c2f1eb481687a680a3014488a83cd0c122062055c67501561102007c00f2891185600797468c07003cbd545ff801e583a2f6c00f2e91178e00796848b87003cb9a452d801e56aa271c00f2375137e007973a8977003cae644b3801e59c2258c00f0e8112be00796aa895b003cb924475801e49421fbc00f2bb90fce007898887e3003c6e243eb801e59621f2c00f2c990f8600793c6876b003cb2e43ad801e569217ac00f2d350b6600795fe85a7003c99142cf801e4c52163c00f298d0b1600786d48567003c3c5420b801e54fa0edc00f2a690756007951a8397003caa541c3801e54ca0d4c00f24a5069e007928a8323003c8434147801e051a0afc00f0bc500b6007802c82ab186403081ed006a05549b080930bda214416c923d128e06a4171865482ab01840f680352591054693185cf0881022602f810510ee0222092c077271d043e2f6893521b5025e26393d2812b131c83440918af21674adb85af06165d2a013c5790b3a009a026c04d2865022601a931880f3212c037c2df1a71018e42d80ca80871ff43fc86091d0500866ca8ddc800f00147b0802101123ed40318fe9000e12b47a380431f4a17e40928fdf07d64ce446f90e700f23ddc037851925ea137404a80971ff501e601080891f6a018c7f48007024a3f7c2568f47000a3d840218fa50bf20fac99c88df21ce01e478184af0ada158c26992f901224c0c7ae89811d3101e616e80051ec2078c9898f771ff60ed44aa4043800e018c7f48021000a3d8402194390c5a3ddc0f186468087003c0448fb500c63fa400380210bfe4e7c7fd8621095a3d1c0028f610ffe1ff42b4856d1fbe142426f804300f22b5c47785e3258618b47bb81e300de3c0c02590e11eba0af498f40439fbe018c7f485ff000e12b40448fb50042158c2b683f31e063f2c02583cb09aa1f74182400780c63fa40448fb5004215a42b6800700861f5c3f080950a123f7c0c883f307d63c0c0aa8fa48087001c0318fe901123ed401085690ff615b4021810f024a3f7c1f98f03261e361c8b885090a423b3a092c06302a23fa2087cfa507d63f2ca0e8fde8087001c0318fe901123ed401085690ada010c31489bd012e0b1c0af850a8087018c7f48089004215a42b68043024a1422021c02101123ed40318fe9000e010c7fd810f03223f7c195832f1aea1dd46a082db0c5a057ea1c815e83233d747fd832b065e26ac7bb82db057a3502087c043000e018c7f480891f6a008497c8f771aea1dd497d8895247a043c7ef83f313523c0a087c00700c63fa40448fb5021e057e9608e28821f00840028f6126864d5c7fc95551e8d025e3fe87fb0c521e9a021c0891f6a0f44003c0631fd202247da80210ff6010c26e8095000e3ddc8848d611c72357204ac7d70fc23fec26f8fde800f003c0318fe9012a3fd4313804309ba02247da8021000a3d843ff87fd0ff21fec5248d5f1ac24b342f18ff90bca17fc7d28007112a4bec15a877d0f623fea04ac0631fd21fec6b086c51f961c2c6ad404380c63fa40448fb50042355c0218ff50c3a01e4479889d01223ddc03781c90ff61b3c6b040918ad215b497c85130a161f644aa40798a320f5c7bb806d25f23d72021c00f1aae018c7f480891f6a00840028f610ffe1ff42b487f90ada189c5248d5f259a178c7fc85e50bfe3e949ff8f47000e23b428c8f7725f23534289810f12a9001e0219235247a001c39981a880c702247da85690ada018c7ef83f100f23fec28484df012a) (ReplayFast.packedGroup 6 0x5c00746b7802e40da301c0170c0517b600b85ec8c37005cbb645c3802e170a296c0170a5912ee00b84ba8967005c25944b1802e12c2257c017095d12b600b84ac88eb005c23a45db802e289a1fbc01707ed0fce00b83f287e3005c1f843eb802e0faa1d6c01707590bd600b82f485b3005c16c45d5802e5a3a167c017059d0b1e00b82c6858b005c16242b3802e0aca105c0170415076e00b81da83ab005c0ea41cb802e072a0e1c017038506a600b81a88b9b005c4af4191802e06420afc01702bd00b600b802c8393252c4a986e9108207249d890e28b770cdcbbb43918af214a42cd8843124506763c7960a83371a240ccc57912b5065e06296292ba905e68b7919707f640aa02bc5bb224a442c0f190188053078489c4025a2b244940f2910a803f1adcb0c910103d6446200bc0170052285c00f976111b2241452689fc802f009400b825b13c500a601295bd002f005c00fc179141d005e02b80251346005c5648257031a23e45194017804a0de40bc85db0b9a005c1c88257031a47ec35a88f9129e3fba00bc02506f2015c0cc8017003e291483191fb145200a47bb40578daa015c4d79761142d015ebdf802506f20dfc3fd819b04cd00de6d3936e8053078c52c4025806e1b5401289a707220e3c1c9837f006e06742ea89f10c3615e44778029150e29740e08ab28053066400b801f032e1cac0c691fb013200a402b85bb14ad23be1c989468e5729d44028aae8dc70da42bc8cc28c3717540128179159e2a0c55889f10382296a0cec025033a186c4ce419d872206722eac9a7072226742ed85d5006e1b8c0128393071e0e4439589f1030247ec49a8ff5046a23ba4d3c03704c9066e1ab91fa806f066c012803706ae267201bc0370049066e012825d02f2066c5698a871652419c46c8905149a2c620cdc02504ba278c0bc8a0f004a09740c78025134e0364354819a934f27b4bb088d9120a160c3da89fc926b3cbc8fd402593a229540128a25031a29da012c9d114aa00944d9818d134d00960cc8017004a292c1c9838f072206344a391fb01b63ddc5148f1d03c224d2525c9d1003e009413180f7149603bc0728703214d296604c8f0294ab268c47cc017004a05a406d818f071e0e448fd88f91e39294ea6c88d094a324145264a4f935e419a526c5790715251e1c78391128d292e56985db0baa007c0128a770dd603dc07790ac9493145c84c4a4786a240b20cdc19b032e0d5c1174a43896228fa520c79719b20c0251fc58d0352379a3e1d3352f11192e1a7847487ff192c04683fe8bd306b42f1452b8bd21f0c803416782ce07b4295410f83de043a51ec1711b1d089e3f382270fd920462c5881094770d6cbb748118bfa17ec4084a39802a00440b04a37868e553440448d5866e23521fbc2fb07ed1b661b286d8864b1ff419246198a2e186210fc005043d28d60f9913a8b7f17dc2df4a2f800a5b9237dc6fb24f504f62c5813c945b011c8ef484f8b4e213a46fc37b11bd206600a8818922f0dac48b46ab8b1e1aaa35fc5f90d7d0ed619483b48157116c0554a2b8d3a57da514c0051ec109fe1a2827e838b064c0e24a278c6e343a46ac2df11a9288e1a9920c899755d426543f786e60fda510c3612cfd06fe0df93de878f44d41e34a1f844a460a50ec3371b99286e173934485eb0bec17a423386ca08ca14dc0050535284e16e8b1c90630d6441843b586620ed2502c5a51409282e2d28a07869e0dc40a3c14720e128163d3882a94070d6c8fa86b101b20c6ca2695c2920f15e460348b386e2542a2a1c3610a86151c24088b3120e0c34af7499f933e16ba0cec19b033a1fec1b8833293f71fe4b48417982f2268a49fc37b066523be54086c5150d236e39188ee8a5f15ec19d977685130b7cae741798ff205e41ac91fb071e0d740bc83590336065c1bc837511b624fc144822f0cfa14ba4eac59d294114be29789d5142e1674a508a0492e70cec70f428986f224fcb948288927f05e41ac819b032e1a9c1178289a9a20a2246dcaad0a5e2c6407d8a99158a0cdc16f838111a2471c46d465585ba0e22297c17906b226720bcc017004a14bc06d893f071e037c0bc86552d16098a46dc12714f9195600b80250a5e280c06d452f92e614bc1bc88da8a5f25cc29782630caa5a2a4fbc0ef2ec9236e49f818e8a5f25cc297465586b6063a297c9fd13f61fe4133825f140e0de4ade91fb06aa14bc5308a21147e299c5318a7305d60d8c46d452f8a5e27dc5278ab9151a28ac175857b0ca927de12f837904ce06640cd857713ee282c381825501ce03fc431892d0715282e0cc81971ffa352c88949f7948a27dc1b18a5c940f097c501c379127d28061a095a893f7005c00f809893ef29545228a3f149e297419c85772f0927461bf825e93130cdc4c4452f93a214ba4b9c7f912e527ce2bc877893e306641a6838f1eee47ea4f3c2e50709277e1ba937493b70574a3749d78b4652ba4e9c709045d274605e80bf14cd273eb05824d26dd272e15887df055127263ec87d1055d271616f833d2bea201a4e1d22b2f6526fe2cd9098937715e4b5349b98af216ba4d7c579135723644d4c905071526862bc9222933b1fec1be91fa93134704a69498189fa14fa460c593118125ee170910a92e70dbc1a791fa92ab049c8e08986929f28e43448a209287)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x150c487898b29160c3c2cd830c8f73063456642d585aa28223bfc37d0f4647a216ac9ff05aa1dfc16e82e713c21e8c1bb815d284227723bfc59b14c90b562bc82ed2a9a248a006c9c700161ee450c82d50efe003458288b3158d0036006818d158500363c785792c161af4006477f962622cc56842d585aa2c5c3bf8b1285ab0b544b489b6801b166c00642d5922a25d416a4a338d7a037a4bac579067a1fc41ce839b0b6624cc4258387062e166c9ea42d595ca2c1407d8a9b0f1e16942c887fb2c160b5457a849912de14cc28495430ae2259e0ad8631096210f44774915946625a45828b0b0b6624ccade884b20ce29ea3bfc78f0b66249c91d960b0d7a1dfa43cc4a102ae04bc9ce47b986b60e5c1ce95132a9e1c8c1478b1b160215d425a890d125216cc58d477f8b360e641cd847c8c330e641cd85c18b3611fa2dec5a115ea15f457245a18aea15dc56e42d58afe2962005c9ff138e002c2ba857913ea284416a84ebaa2a282216ac9ff001615e450887b309ba0a3c50c8a43031a2792005c9ff07320e74005876b05a9002e4ff8399073a002c16ad611245224ac808400b8016284416a828f14310b564ff859909ba1fcc2d08a0906b627fcaa78a5a801b0e641cd896708f9002e00589e113fe16641ce8399122a13ac15d818d14ca2792005c2d513fe166415a86190fe227fc2e0800d00160e742de839b0296063443c85af27aa27944ba8929061e29943bf91c90f72201a48ac6cd13fd186652e89fe85ab27fc1cb839d073216843be8a0913c2299c4fa8a5913ba0d4c17d82d50292186448a890d096e12d408c8723297d0b56137837505a9299e4ff85a114121664ab789dd06860634ba989e494c30e741cd85af14c2249c188830f119129962bc833d14c1270e2bc89c31245298e1cb839d07363e8c7d093d494c30e741cd899f062e0c649ea444f872e0e6c2bb844e94bf413c53548438b16210a52ec399073a1664bbe40558b52051a028c35b0b2601444608055099e0f343028a3a92b31f7c40a444f92b2113a52dc397073a0e641cd93d51f423f6c7d884030a7124661ce83992c2248c442945a18b420c5c48c45a18fe60e741cc839b0b421dcc9aa4543872e0e742a148038876057a00cc01913c1168e2d183990736200a52cc397073a5314399926894af171c2204a439486282252aca97253e2c42528d1f105da5532519c33d0b0628ca1dfc3bf2a7129160ae87a328dd290e1b1891913f10186398806092330e741cc85a10ee62464a564a3f84de2b9a519c39707361a1ca5b94e4942f1c8c404867d2c8923a639692689083168c1cc839b0d8a11f2401cd0b0d8a525a2adc6872aed0c362bf830c8a871cb42bf84b4861b0e5c1ce839b0fe21cb4a43855a843b169ca5440ff86964a0206fc0ef06c2166c2a1907f07160c34a6b8926814f166c46888d92476241424085470b59013e40189071a5226746a8404387d6062a01fc0ff01be03ec2bc80a706a609bc09c818d2ade129413e804f205a3624002800714523d1c15883e9007e1c8c10e8fdf008614c47d28e810bf2567c2d788e9125221048e497a1035508760c683530272013c8168d89000e15a407f80df01f615e4053837502d2145482483bf043a4e9c0c583eb244e0b0e4ce8c28843b0b0c257404f81be03ec05380ff2c120d4c0c681390b1a013c391821d0af2293449491c92f42304210ed60904de0cc41ba92ee8153582409c83532e160874154404f81520dd413782b1009e08749f584af142e13649d385c70aca00b410280f503150b4e0b4922681bf029c0c68b38814f03fc053880306a604e4b04833d06ea037c39189bb033f29444c740df816a09bca5f82b105ba067c14d821d071207d4b4a8bee814f03fcb04835302720b4c178838911a623648e4890506ea09bc5198b430af226ecbd98723168252fc15885a71ffe1264002829b009e029cb52821d01bd28ce52680fa85a703fc1a981392ade09bc65789af07125d8483382dd197a30dcb508a4305a6502a07fc35304de04e4b048a252ade32ec51f835304de04e4b048a251466291407f831b05e20e2446c8c93120a292e2bb838a947f0d4c13781392c12289460340ffac1204e4137835305260b745258a25148a28cc05a956f0712235c43180ff01ce3ffc51f4a4b86a609bc09c9609144a2d22522c0fb17890b0e52182c3030258241a9826f027206341ba80cd0152588c14d82b10eba097c12a82c52681290eb04826f06a65c2c39e80cd095d28fe6548757197528ce1a9826f027258245128a27831a31d2512d7110eb658ea50bc26f28ae0ac2507c31b0881282e8ac903103ce44e21fdc3fb22ea0fbc8c343fb87f60fd48b447698ed21912503c45325c241a2015c99d0a8e00aa502c95b13fb48bc50049f186ca53724f6c39b073a231a4f1c3492b1127463318485086526ce17382e3187d269e62682df18e5268e2bc949129011efe1b1833d19ce15e41c287bf0f8a47fcbbd499d86d2257e367899892b715dc3da495386725dda4a7c1f72bd9051e1b8834f0b1e051a4a5d137057a43e24a3c053050d0e8e46c89050b3a0e8a49ac1e1222d23e66208bdd024231ea00bc017148523be00b8a3e8c97005c3254147802e051a421c017140d1e9e00b8a0a8e57005c50242c9802e0b2236ac0170f4d194600b8650801f) (ReplayFast.packedGroup 6 0x249412b8c188e9b32a45a0874d123230c44bd87b9194e2d046528d1b19160d242bc859b071603bc36489e30736249c494867d192e48ec43e84812b5a27be21a80b51bf525ee0c68be32a4a25ea4f4c7230cfa279675a8dfb13730edc29f97808c2f588c30b4919923230c24bdc25d183124665a0966f18b6039435e8bff122b0704487ca4d01de249c454823a91175a0c85c96c904f51f16994932b2bb51d366548c310e9a32aa3dcc18d17c51d362bc899c8e370d0c6b246cd942e201a344c26f294d18660d0897a889b1b3ca4a41978cfa065a146c7230cfa0a34487950e87cf576c15486af12e10e8e1b191c329810e5e35683f2822304441cb439d86c60ce4b5a439b9116522a1ccc36120fd0e5e03f8160866b18bc3fc93072afe2224ad8826f2e390c7e367976a827b1b14bb5406f91a2249c4c2838513721f144dd401982625c62007c3a32ec1002e037813d0c3201bc28a874d001e29144ff813d072e002c2bd859b0b6224cc425801913c9003e4ff806f001e1ee218cc63507cd04f60078a0880df0e5c4f289e900dd003e007874c80df002c19d89ff0af6058c1ce839b27aa0c6484c400f92d2003c1cb89ff2cde51843b5813d00de2afc1cc8ac2827b27fc5538399155501be037800f13fe51843b5800b067604f469c82df063e0e6457e835f14be27fca30876b063e0e644f4800f066a5bfc56e43998a2e246219ac9ff089a1b3433e85172b622a4a18fc9e900de1ecc4ff8b13152e2954ad8858f0cfa1134570406f801e27fc2cd800b0fe227fc2bd8163073a0e6c34493d4801f25a418f89ff13f228442cc9141001e19f4226400f827a0e5caa7966f001e24e419a8aa5157601bc547431f92d2002c3f889ff0af6058c1ce839b13f2166448a413d801627fc2bd8163073a0e6c46889ef11a621f400589ff13ea46dc08c871b11b2241418f813d0a2a0e624fac39713c91c6e46c890512d21c6a4f7ca110fe227b62cd88c88e3727fc0058689073356fc4fc4397872e284400589ff0af6058c3f8859b13d90e5e00589ff0af6058c1ce839b0e361d341cc83971086165c9ea439993d21d3438d800b13fe15ec0b1839d07320e6c9ea8a631fba3ecc2018541116614e24f4c59b13fd1c6e4f48a190e3616a442149ed93da5e523a6c9e914310f161ac96ff078a44d430488128e3727a44ff871b0f710c7e3a6858b001627fc2bd954f22820c7c19a816d0232135c26a86050aca20ac4168673059d186630c89fe872f162c1cb8d7b1f4613147ee49e9801627fc2bd839d07361674a9e9794904f1d54b8046cd93fe166400589ff0af60e741cc86cd2c210f9e92583e700fa4dba13bc79129be159413b92bf25761b5c36981db27ae057a13bc2772ae11a4e3fc929f2b620d543a7855f0aba1a7c349868f059e0c9c39088270dae076a4f0c7930f12057a4eec2f7260d271e24f965693131b4c4794975ac1612642d4897526dd237e3d188de8f6f1edc403490f816a0464460400b801627fa2d0c5a70416062a005c9c7001616842ce87f313ea15d40c689e506c641fc2d8830f121d168650c85a1051e2842344c68913e9243e4f689288bfb033c06a802c8a8717f42fd8a3a8017002c2d09515142111361cb839b0aee1134ae8400b8b422844504800b0b42243c16a85430a2a27740c689e506c626242ce882129021dac4ed89e0922b2324916490f9412186628f89f88a8716345088a19141214a428f89e913f21e9c16a89e50a8628642c687a713ca1fe42d284990ae20e2446888d92476241430c83bf087a292c4f74619a6de039c30c43bf8b1a056c10581a9077d21069b7821d00fa02bc1f580f68f7327d42928a088e3728644fa88b30d13145c4fc45bd8d1228da2d0c18d13ca0cf42bc87f1073a0e6c2cd838b124e232418b907e89d719f44f9400d87b60872005c9c7001a27fc005818d132a279225ac58d0932243a005c00b13f2271c0c68a11001a27fc4e384b513ca168416a85b31266212c4ee8cff09d516862d98119125224344fa8397073a15d425b44b5801a27fc38d84b5159616cc493923b108112d64e388c10b261fe44ff800d0b42169c25a84990ae2168e05594d0896b0c6c1b188c10b261fe42ce87f3072e0e741cd85bd0b5e4f544948933121a212c2d18a3b0e4612d452f45a3872e0e64234845b1f2613bc7c645a1801a0d8c4ff871b0b3a1fcc1ce839b0b4200344ff89c705aa04f448a85770b462ba238dc9c7001a27fc38d89e50d4a1ee416a89150aee2bb42558a8e922b00344ff859d14c2150c50447b986c616743f9839d073616862d093d5061e42622dec5750b791c6e2ce95150d4a16840288a628b7b16f418d8a6b06720d8c4bc838685ab12642c689150eb65c4409c960926361362006c9ff001a28243dc857513ea1ee42bb82d513dd0c3636b871a85ab0c3424c89c70f7215cc006800b05aa28441ad87f90eee1aac50c85a50ae2273621e843b136f1b544c5c5a509320df4105960b031625d6a3785130a6251723dcc9c7031a1ee44f249158b2612643ad8139121f14c426a47b98f720bc44e647b98b3629822a1c2ed13b90c3600589f885ab27e450c89ff05aa1ee42bc830d089f067c491430d861a06343f885790b4a1fec1ce839b15122afc24c81392c1202d42cd838b27aa113c494830f157647249e596a4861b)) (q (ReplayFast.packedGroup 6 0xd5c03e80f7015e15c43fe8005000e4a6429883d9058e4d4a08bc1530b1a12642d3835703f603d407983eb035258f40bf8117065e09d42b88a9d0156171c2e78aaf0a66087428684d308b21dac20082591b4246646348c710d0e31d2557c58d09320cbc2b881a90f525a4c28984b502a12ab613c858d0932169c3fc8571015e110434d94d084f309e4555c5750aee3222554c0d304152a8e551833304f651442e485d12e4e1f9429a8666954715b470880068f6b055c1ab820b028603340bf8561016509e613c87b5071624cc42589292392096453c8c3f18d6531463a4a7986c65d841c38337027a38ca3daca790f692a462898aa90a1509e646e85930ff2169c1ab82791ffe2a8c0ab815b03062a1c00980d31182014c13295c303f61a6c5484aa384f223742d3818b15070de4132427984f22374245859d15562a0c49688632a2606040c380e700a2081c39f8aa30026004406980f7118207eca2689fb22260924a31810122660ad43cb919f22de188c2fc80349557544c0c081870e7e2a8c009801101a603dc46081fb13f60924a31933305ba56cc1c44aa391ba164c3fc94d10ca21a6c3c98a9d0dce5b24543807d00f6143c3ed863a953b169c0798aa307d52a4622089fb0ae2127ca314a8f81a6011c4604a87828600b406688c091274de40a14279953a09e44498fff01ce2a0c49688630586092418482590202122c8a9913303ce1912449d70f0606224c5478a908f6b00ac3da4279953a09e41614a79950e29e2390c49f0e412aa628a8aa78ed619fa3b2d513288e164c3fc85a70eca2a960118aa3894251b23b2d5130b26169ca6886ad0d361d9438b84410156004c0a188c0953b1da452bc9ab071109e60fd83790b4e1fe42c99513153a27eca288279004612843b28a570ae12a8612c8a02953f00ac6f441a5819a069254ec35703f60dcc4fc951329a22a6e3568764953332f42928ca094f73ae465f8c5114f632823daceb91bb2370c3da8dd2952f175c2e787a8952b00ac61b47ef9d72327c63187ef19752a4e7058e052eae37d2449c3031c161aec4494a919d1a3ae4a988e40951f09f440087710d76224c73d4a8daf4e3ae465f85dd8b36177243fcc3b1942319443f8cbe94f329e46274a8b805630ba544c933109600acbb08c38950f3ae42dd4a85933a30b2541c95b18d12a060158df294fb00ac6e34a7b82d616c253cc33d2eed1ed6a62922b0f6929de69e802b1a4929d617494a48f0b52d4a7e878494e715e42cd86c90b565f148f94a71977a2f045df8b8b13462e5231fcbcb0c7e2e6a537cb8d0c7e2e122f0c5e1024d29b62cd8a5911fe5352535c72f0e663272531ce030f72370a449c8931c86298c70748938b3a29ac71d8df511263902535c59d14c652042f08e0494c74ac465648318b3a2edc5ca8b9916ee2e5c292952f11850cd619a825d0ef10cd63bc825711e629b42ea83351062162c3c3853b2dfe26b219ac5d50ef20cd4b7f88f304ae298c5354335acde1de41b885d5069e1fe447e85a928c203948458a5f066a19e44454a6d97c615ec535ccab186220146524a69803a00440a14a6788aa122a17bc59305ed23ce0c687788f0f422465147798ef2328a36dc6db11e6540c2ae95a70f1a1e1c41481db27ad297e58a82ce8ef3063c2ea87790d4a297a414c2cf10511de6534877918da299c1b189331096413c60c4a69831e297c46e85d494cf256c6454779831e17541478caa834b034c01641a3834606943bc48fd962a039447e94608e97002400542f794d20dec1ad87f92d46299ca8994d10e7e1d2c17b83f307c24aecad1827b2ee22302533c35b2a264f6423a873f14cd29a658a86512df6299e1f9878d105129961b18a618af646fa52fcca514c231b452f8cab10de306252fca5f031d23f63c383f28033127400c48a7a6de5c842574451867215dc060868b14ce57442a7845111fa212c4538a6494cf0ce449489331146212c532c213062a413a109c0c10d16084a531c57b0aee33da530c18f194617545018a5f18da32946458cab0aee04f252fc28f0ba92976356869b02bd296e19b83a28f771dac3dd95fd2c1529662cd80ef14ab1b24a514079866e01e2523c6370f61290e34586f4946f0d040b74a198b924e52071c7e7044e038c3f6490b8cfa5a1a15fc45510c107160e282be8ef31de44854a178af216c4915893a8ab31564a2f4a118c920bbc3e645ef8bde11c2504c1f32e3d088610b8221066527fe4ff80c1017e33424ffcda5017a33da4fcc7fd213524de1bd87fb03f60c6c06c8357106a08bc2e4962300a606ea41ac35701b20c6c1998d49045d002e0058834838b002c0e2490b8016242a41dc00b126d1de6005883a8b070cf42c1868720ea1de435e835d105927d621a8470923346e4ad645d58baa328a3a6c3b70a6e27422eac74d16822464654857918da17546528a4f1862096460c89532b7a32aa2eac33d001e32ac4bd8c310b36293463e8d6512663064645884b0baa0e2462382eb17fd17561bc87fb2cf207ec1ab9623148e0ccc2d480d906361644af396631a9221841f5822f087a10ec9b786af09c601fc2ea4819acc60d4c13782fb297e073c40c84b307d65c824bdc6c901bd24660c7874d8e9a328a481c26b29491ee68628903024d1d363a68ca91682096c65289190f71066e1a3819a9233) (q (ReplayFast.packedGroup 6 0x2374a6889590a6a122c356869b13c2544c87b916f233e454c3ed82bb232e1e044bb889d10ae23ac51a9133205601d4547809a8c8b092499945a38976164c3fc85a706ae12642b895130992168c0bf46398b261fe41ab815d02ae056c0c184f30c722a1c00984410bae09ecb41463982a6069ca89945113f512ee2c9811706ae2424a68848b0d3618e432284bb1532465225dd46f043a18d425d46458b262424a68951302ae191231cd4d10d361ab4a89859312120d5c3d9954f0ca22784028884f0c8a143c1ee86390c562a1c547902b226645bc8cb81790d05191634d87f902ba060ca28880e8c1f1e2452e44898b261fe41ab89fb045e09ec34d849f28d90fee8a2901907de452206ec3fb01b9045e08b831b06ae5bfc55b8a690c1e12243798187112607ec1fc854107d21c5c00a810d0666001412483090132015c3228f8a8e2f0c6c2218207028641a4023805304920c2402b8645228a564488543f983f6061c18d80d90b22169c1ab83f909420434b1e884f1562142c1998635000a057c357822e87f30c6c2218207028641a4023805304920c2402b8645228a40648aa910b07f25642379c6bb01b2169c0c5832706520d741bc8abb2fa21dac39087170a2a1504a5886bd14561bcc250851308120f642018abf08dd1bce18d80d906ae050c029822f0cfa1aa4379899318e11c5e7ff884f06061aec18d80d906ae050c0238053208e08bc38b867d0d521bca244c60f022e0c6c55b8a692dfe03642c885a706ae2a4c29a8007266e2af45588ac1030e224c0fd825906661234086814320d2014c23782490d5e2784289926324ee17440bc801f0ece12248ce4ac18a6a14542d38fff03160d741bc8abb2b6e1dac5518512957b15ac25090692d0e11b4354848c954729a493192770ba217143b383010fc92a4e307811706362adcb7f80d90b4e0d5c5498187112607ec54f814300a609341178a2b0d5e29dc4f0933113f2057c3b3862b0fc52a7e18d80d90b4e0d5c250810d2a8e0ccc53b8005045d224e53496c911252a4e18d80d90b3a169c7ff818b06ba0de455d8a7712361dacada4a778d5e1a744f0850d093e239e3b38ab88c1f2adc08b96ff063603642d3815d02ae060c0c0814320d2011c307851509f613f453b86bb0606150482388e7084216cc05c8929134e47246fe8e55298a3982473c31b008e0364181904700a611bc21688e71503015c3224a778b4e045cb7f8ab702ba060c0c0831b02ae050c83480530c1e13f427d804714d214d4540848d04b22aec385925f003e29dc2dd82c295030c6c83480d906ae11bc354821b103f0c04551460f8636014c02380d90c1e1aec18190470ed21c5eb878a93234e0a1488b46f395760d8c53c89f311b22a0454f8905198d183e18d8a6901b216441ab86f30ed6141c28187890f26207c558815f0d5e05c4117842f0c1e07ec3e992571ba22aec02b97a52b6d1bce06c85910e2e142499697272d0e11b435486af0d3a1234379815e8e2f0c6c53485910a022ac455c871724c617444e8c5c50ecd1c5e18d95a301b216444e883d9157a11cc38b8abf8d5e057a55ec0d906ae15bc199821b2b852aee2bc8575153d2ae618087e6956f045cb7f831b01b216442d3849902a604c453e8ab50a2a14cc29884c9098e001c2b8843d03522adc3b58ab906ba0d8c1b4818b07d6375c6ec8dc301231cbc0484ab98b3a5ee44104ab78b4e164455880d90a260f7403b807d1ffe062c1818327208e1c840af86af08de45b438587690c8a02e495b8e0a956b169c2c88499156203640a9831b026229f4b7f835728de087431a8aaf156a4aa408d86af0c163ffc1f596a8956b18d424c85a72e025e8c003926328e612fc229807d156740ac85380f920b52ac6aa18a2a955f126425889e1155b0f04bd14a7d82b606041058a63834e4d9248dc5a7109e1434834968684f30f640af4125a3ea1fe418d85910b4e12640a984c90ae210f421d820b035206441ee821c822f045c2bb85791926298c08b85770af2324c13c84990b4e0d5c55885a7155a062c7ff82790b1a12643fc8571022e15dc1ab9513024a046c2e7863508820874066891a824b0de41ae946f0a2a16cc499884b18d22a54a498c42822f09e40a9858d0932169c1ab811702ba055c0ad81830302082c0d380cd016605fc21a856f21720ccc13d94510ba20494299850909a2505c3f1412589320c0c5578a8509f613440929417208e02e453e89a70b7638fa557c3030b3a16c4493923b150a0f3c23e86bd266a0952542c4990a1214c487084c7090e411c815916f23020fbc7004a6382ae057413c815302b6069c0c183570302082c06680b30ade0ccca2895128e8b1dacadb41178b4e045c0c5837906ba09e424c859d0e8a14cc286876b150a20823a2c74504f2169c08b818b06f20d742ce8aaf14c616c449491c9133a375c4918dd8955f1264557850d0ed65dec542c99b120a256c542474584f212642d383570e8a2ac629990770a1a1ab434d89e08e8b09e42d3811703160de41ae8fff0b3a544c3a28ab10b62249c8e388210ed62674a378dd71b921454a984ab189322a4455796f50a192abe2ce85150b5e24cc425899d186e524c6124117830e09e424c859d0b4e2ab408b8a9d043a144c54885150ed6298c2d797af125237648e489230a66375a54ec58d0932) (ReplayFast.packedGroup 6 0x1f4038807b0ae24604815913309e20fbc8cf82db057a3152080d05b22de00f487b80e704fa0d5c10385c306660a746c491132b46454c35f919d0202223404381ed02ce1dec1798179263a51c2256c3c90a2a01d430281172d46169c7ff8879026a010c0b4887f1d720b0c54485b28793169c302807510f204d402181172d463ae4b7683c9030e1f8c03e807100f6143c28593310ed61e4c2b684ad065a17fc0d78171003e013c6d08a8c895b01d430283c9030e1f8c03e850f0b4e21e409a804306ae170c11784ad04c91f8e03a8879026a0f240c385a70c0a010c1ab81a70b864a641328707095a1f8c15187ea8b87001442443c980ea04d430285a703160ca443c80430d66264c2e18117079a0d74b518eb92dda05a451a86f30b3a0e2cbe889270ed6471c287882307ba0f6c03b86bd250e0f24163867a8de71bcc9134a358b4e062c1ae856b146a142c1ed8077079128d675c85a70ad60854285876b095a0f6c24397d10de639dcbd485ca932702cc10a843f13c11ace194967704c9181608b807510f20d5c0ae815b0306060425d86051326150431c86b302fe15843b081ad146a29040d6835703f609643c0822e948323ac5468ddb01de429a51ac423082a0162359c87902b6060c25d8639030205741ab8169026a12cc0d387610ade10fc1998295045e25dc12c86b30b8a4824a2782549327181425d818112db14d424390a720b603e404f902a813b40a404e896d22c51e0696d8307055d18161ab84bb0c0a05fc03a887902b6060c0c086390f02057408b880f132620865468a991042376a4c9ceb90b3a0e2c3f789272e1e215c8e3906121524654411847b01f2121c8c2840d205d181603a887902b6060c0c084bb0c721e040ae811706ae05a409a84b3034e1d842b7843f06660a54117897704b2122c35980990bf6181421983c892ef21fc475ceb905861fbe00787ee913b0d8c42b478186ae01d425d887902b6060c0c086390e4205fc2b0876102ba045c2d38169101e1e0443fca8d244d208607790a8901f21e425d85610ec206b42af815d0b4e0d5c0fd8259045e1f0c9c182548f033ae41c58927238e16743c0885710421dac40784872f52465242bc3692f25203e1ab817f0abe1d9428447819d720e2c49391c70b3a0d5c0bf855f06c62a2ca5788230ed614249218765090e50b48539133232a447411a85231bbd1d960d683572dda0f643b2875302be07fc117869704c91d963f1866304c91d860ad820b034e02ca390d6ed10f2056c25d815d06ae04d425981a7016615bc21f829d0666568c39089e102e21fb2390d32d0fd2046c93b4639918204d4a8981a7053227ea25dc0cd1551045e03a88790b4e12642c68153007e260c66c9609019a082c0168043001a14c400381170ae109e62bc85771925045e83684870882466c87b85d70b9e1ea4a9d919f00fa496c8539133046a0af4613400d89320034bc640758e4209e40b481170c7201d4b7f9227063629a42d3835709760de40fd825903161d841f485350e2e04340dd83330d065cba3b0c515266e12342d9902b1266212c50f8389222607b4604427982d2045c31c80752dfe489c18d85a704f21d8425d837907f2062a3b0c639022e09e454c816902ba0c0c913868322a909e60b481170c7201d406c831b0e425bfc91385910b4e0d5c25d837903f6062c54f814300a609341178a2b0d5e29dcaa3933113f209e455e44bb91263ffc25d472180ea0c6c06c811702d205740ab818114fa489c02386830602411a341cc6505be314231cc075022e049455a85150a6616cc49489332392212c31c8769071118e67078e8f29f63a422e9d4c51941154e18087ec897721fc628444b8abe12842e943c9891e2aca168d069008e10ba08dc65b0cc2057a03ac11700ea046c25d41bb84920c24168411b8376046c03a85a7093216340a98531000e15c41e48173019a11042eb85c70ec24b421e4c4990b4e163408d8531000e15c4243815300ea06ec08b835702d2416c0bf8131098e45bc1e4815d1ffe010c54e80af230206a422080710cea40ac8cc83ef08963a5a1e4c5150b6624cc42585a706060f2402192272f4e32f4a498c508793169c0c084fb09fa2a120ddc11b00ea045c29984ba823701d408b84bb00ea06ec08b84990b1a1c84a37811b02e6154c269411b80ea045c0dd8721043a18e4a37863502a6163424c85a706ae05fc0988043153a3ffc18187a90236490c2e485d709a21baca0b83c9080e100482387650e1a1a0a3b2c22515011c860a9858d0932169c1ab815d02ae056c0c181810416168c18181a7019a1424059856f066609eca2885d109a2498ca0b84070172411c4d38e628de7169c0168043151a3ffc03e933080870de402141bb822e01d40dd84bb8b3629ea0ddc075022e169c24c858d02a6551c04d87930976168c10e86390de606ec0b984d309aa1824a0b94370962550c38641bb82a60d5c1178a41147a06ea379c1530b1a122c341817309a61354a0b84b12a86466c8cc91970dde32e2341c35702fe08bca71800515060cca31cc5a7065207ec54e818a8b470d5c0ab815b0306060410582cb034e033485544bb893212b49a9409b8932551c0a985a706ae4b5c427815b0306060410581a715720334059945129dd01d62d187650b46014425d86390b26045c1ab84dd0f66)))) (q (q (ReplayFast.packedGroup 6 0x170c11786a90d5e1a740af83d9000e087e2468154843301d443c80392cc6061c2d380d914fa010c1ab821f043208b60209298843f579c18d80d906ae06bc14a821f2d06278428785130a6a5a2210cc07510f200e4b3181872dda169c06c8a7d00860864287850b26621e4c2b5856d045a0ac608b83572d0617fc08d87532cbd08b603d807100b6579c18d80d90b22110c1038155022e12342ff86ed0d521c0c38585e5003e5e940e4d185222e418489b91a3234a00ec31281c92641086628a89790a6a001c03d807100ea21e401c9663030e5bb42d380d914fa010c1ab82190fa21f641558797022d086600385a70072036403a88792cc629f402195e7063616441ab85130ad6055424686a90e1611cc00f95190fca1954027415588da52f42384117865a20d4020c6a904c900e6020860500ea00e408b817304460d5c2d3818b064e3ffc0aa414d813e021208bc14d008201d443c8039019a034c01685a70c0a045c073818700fa01c403d850f0a1615b424f821900a2544c3ac82a9044602d411642a984de1e942ff422d8f52547c1838629200a10bcbd242198b4e18140a6807510f200e406680d3005a01f4285856d01ce010402180b5022e08b41ab82191b1108b64758a992a3d053602080750072169c302817306ae05347ff818b064e088c0aa417b88f24f520b3c08528ee10b20aac3070551053601c80e70a2a040605a951e808301d401c85a70c0a05cc05a83570082145408080e72a3d04060c583270446272a020c11706ae01d4302803902f605cc43c80cd01a600b40208eb90b4e010c0b4810100fa143c99881548203045c1ab80750c0a00e40bd817310f20334069802d00823ae42d3804302d23ffc0c58327020206bcac0814d07b6143c0aac76b07921bca0a6c5a700863ffcb5c818b06ba0ca475c96ed005a027c04283dd250e1bcc1e489990ed61af410a867a82030ac415487dd0fa6143cb5c83db00ee007c24397a523290106b76874f2efe1ab434d8a5d045a27841ee82af12b2143a01cc605022e01d443c85a70202010407b8038825721dc2d940f786ae05fc2b188c104b2010c46581ad0f02570a01cc11702020104460835702fe158c2af860500ea21e42d3816909ba03dc28a85410b66249c49588b9108a05340c388ab0072102421184210a261dac09582171b120ccc4758a8d04d23a3c7218ddb14ea013a095c76b091622ac1ab88c11d72274c1968713034e0ac416e807b0e46007c3e5804f1b42361a01cc8c106ae05fc2b190cd21ee041482d85150b66249c2a0827d06ae05a410380392226085c6c4829b11d653cc179403980723f247e383e91d720f1c8b785f90d7e2234447923911c204ac1d884a9088e27b20a6cfff12ed03de2d3850b0a1a0f3c3b5814d01ce01f425680f703fa36220a6cfff02cd010608b810102aa15042d3860500ea21e409a804302ee04641ab814d030e0b0c020848b0fde14542d98929121a3ae4196833103fe07f40d3844100f615c424884f105b623ac5468e7f1d1e3a44036c72d0971010628a85b3124e48ec073854107d2169c43c8135008609f410384dd21ee416c1d99113007601043bd918100da0f1c8b785f90d7e221c44790e711c20f5c1d8861d094f166ca5143c7879a0f1c2e285c70dd6466a020c6e70082466a1d9c29f279e277c47582f280833f247e38eb907d200ec1e3916f0bf21afc44788e107620ecc020844723324b6c8ce84a713d90f1e1f483cd0836100c20e85e5232e460481581ab0c2643acab442c3830e05dc3fc80512a2618e414c87470eb217fc161890909150b0e038807d085a1964132414d8b4e181403a8879026a010c080811706ae3ffc0c58329029a2904475848b151a274c73f8e8f1d22376c153872d01de42ba0aac5a70c0a01d443c81350086040408b83570586061c0aa83c70916121c267877b0a1615b424f87e30fdf170c4e947e3865a069c038842f0cb2197c2ff477b826a0d5c03e83d9034e588c2e182c7045d133e243848b1d720f34267944b082e100420c96772cb6143c985876b003e013c6d08c08878f3ae47e591952e1e2a641b187ef2fa236243b581a700fa143a0aac7f900a2544c31c829924da1d1c3ac82a300fa01c403d85ff0a1e18a421790052e86121c813918d0892452c8898155225d0b0e2d3860500ea21e409a80430202045c7ff814d02cf23ac410414d8b4e18140c5832900ea21e409a8043022e0d5ca89926d045e1a9c13241018c0a045c03a88790b4e1374b51810102ce14d44b6814f0586053c0738169090e43340a690f68587010c0d6809f00b1053628a85b31d7205341618c8680431b9c010919a829f0d5ca8c83c6829b0414243827d22de1dec8a988bf10d621cc0a7814d056a0aec03684ac8ef71f8404f817885872a24161416786ae04040bf855f00ea045c30296a310f2169c26e95470a1614343b5816701ce0f3c13e8169095a0964021848b005e4cd489990cd21ee01ac0828874895b3ae41e48a8d1cee0e2c21b88ff0b810f2644e97d085e72a34a388e4282cf169c1ab817f0abe14343b585611d7221e40b4818b064e0ca41ae80b302ce5f44379416786ae06b4b6a87d30561040608b80750c0a1ecc43c85a702ee04d41e485150a6a001c41b84ad030e121c2d9892d10c643dc8b78101065a07fc0fe81a70882) (q (ReplayFast.packedGroup 6 0x32600e80411ffe169c18d80d90b220d5cb31812f14fa010c0c583290d664d941d984b2803b01047ff80d9088600e40b48207021a0c0c1e382952e7e007483091552152461405280c90d0601a442c885d2f7603c200ec0071ffe169c18d80d906ae087c2a084db00360074008815b097a1684021832906ba0a9ca2a814c854f08bc33e86a914ce27cc88d8b8e852b0c6c06c8295054e0ac60a9813114fa0872153c295008200e47ff810d078e0c6c08c80d906ae020c5a58a710b3a0a9c0858a7d20d2011c21584852ed618fc53783130a210a9e2d38a9105e6143c24f84a120960b4214ac04100723ffc08683c70a2a14c40418b4b06c652c4ae2893310961b3c10c825914f108665ba8cff1701043602085a70636036401c83572bce598c0978a7d0086062c1ae832f01062d2c086973f0e8a54ea086c1af0636036402085a7025e598c53e818b06524d9425980432bce3ffc2c8810d0a2a142c24f83c8821b010418d81af054e03642d3812f2cc629f40c5832926ca12cc1ae80432bce3ffc2c895b70ed6271c1e440838af215d45df4041adfe0104041810d052a0c6c10c85330562224c12c848d143d08662d3831b030203642c882190f264b5c55e850c85630104041810d052a01f418d80390a2a4cdc93b925b003e01d214ac18107b214d410cc187063608b4449821903f6014c54f8142845b169c2c8849901362ac45574219830e169c18d80d906ae224c0fd822f0d5e1a7453b89f902bd0436041804100fa0c6c0c085a7021a001c10f821924c618d4a37410d8b4e01f418d8357021a08640a981312e0251bc02192a90e2a1abc8619298843308b418d410d87d2061c18d80d90b220d5c29884090806224c23681fb0e2e15bc93740838106001c18d818100820d5c0c3821900a60ac414a8143021a504a158c35701b2010418d81810432014c17985a70106001c2c880390562087a179c5a7043a112c28542b18b4e54ec3b5973f00e229a424c821d1562131c2d989271266471c42582f307de037430082b087df0c0c1fd83c72ef61a0a1e3cbab17522e9c5c989a3170d0bce5cf8b89176a33fc5d842b18f4a1e74943429f891a4604815916f07de008210cc0830636060402080d90b220d5c10c829511260a542d381fb045e2af4357869d13c2144a14ac533043908662d38083000e0c6c0c080410432087c10e822d87f2224a10fc541097a06ee21e81a88107060402081870106169c18d80d906ae14d410e850f2662142cb9394e30942112c08bd68302360b42041c18100820fa418d80d909ba169c0c383090106128408685132d920d5c10381fb03760ccc4de8249145e045a041c3e90636020c0a9871711550866020803900e201ec07a830900ae0722041c1430a620872020c5a7030e013cb7f8040809f0c6c097966306ae0a52020c31b030e0d5c166831b025e598c2d381810086061c06c859106ae01040278007010612cc94c843d0d52087a041c0390302010418d812f2cc6169c021807100f6020c0e4cb6916b62d7c483831e8107007c02b87e10fae143a03acb6916be26545b3404fadda169c18d812f2cc6010c29a850f0a164cc43c9856d0561010618d812f2cc6169c0c0804306ae08b418d812f2cc6169c0c08043030e579c1ab805b00e201ec0aa8041093e588c289879d0cda0c1cb2d403986ae13742d3807510f200e406c831b2bce598c53e8043043207240c5832926ca12cc22383c700ee0f7404183db0a820bcc15381af053e19a482384732f4a013c817913712ca469a239ca091415013ebd2804e888f1ac48fa926d045d0f1e01c831b00ea03640e485a710f2598c53e818b06524d942598fff0432010caf383c70a82027cb5c8084878f00e418d807506ae0364af388792cc629f42d38043043207240c5832926ca12cc19781af1ffe16441e383c88833143c213863a87930894132848508e211bc2b5850b0a264884b248084878f17442eb849f03b21bac2858085084e5794132432f8b4e062c19482f2839301d401c966310f2169c1ab818703920a5603e8295034e588a0e4c07510f200e4b3181870b4e036453e804306360d5c0e481a70b8608b20e4c0392dfe01d401c818706360d5c0e482cd842e170a154d6870a15013e483804f0cfe30220e4c21900ea21e401c96630b4e036453e83570392127c13985130f3a1c5418382aa8393169c01c80752bce598c06c887914fa086402d807100f605540c380430081045e5148f1d1eee3ed47f4803b0a3243ac166404181b20104287850b022e15b415486af07725a1a020c31b01b2164402084f11562045c3d296e9250e0a8c35783b92bc210842374117abce0d5c336830705560cbc08b40418a2615ac020964682ab0c6c06c85910886081c00385410a1615ac0aa848d0dda1aa4381870b08e6007c1e597a50bca072210cc5a70072036403a88792cc629f402195e706361644b76821903160ca4359936509660f1c1ed83dd07964a1c34e843b08e50f1e01c831b00ea036410c85a710f2598c53e818b06524d94259835700861acc7ff859107670bcc153829f076614d4287850b2d7227842b580850d3a11c420c84728767027c04294fd03b218b43f242f3808208ba10cc07500720b0cb7688790b4e061c14a821885871d3c8fa4295acc60c6c06c859106ae01f425981a7087a) (ReplayFast.packedGroup 6 0x3243cb8fff2a8e0574427855f266201f40d2844b02fe22ac02981fb09d608ba064c07500722ce41b18b4900e214d4064833d030e234c8e489bb0e462ae20c3c385165e0bac59a40c980722ce41b1859d030e2d2203ac03916922ce4038801d00ea0854064407580722d2459c807100ea08561b1859d030f1dac6d5410b97462ea4a628b86819314d406481830a6a032425d884f0b4e0d5c390817f0abe15842848761101e1d92064c84f0b4e0d5c0c5850f042a042c19483db034a05fc05984b280eb21e429a8357030e0604287810b00fa06940bf81350ef60fac1324071819201c401c801d1ffe5cfc9d58074819303242988071007200749d58fff001a0f1c1168b91179e2f345ce872f138908b65a38b351692268c59b400d8b1a21e44c19609097600340d240c980e200e400e80c8843349d48d3410b8abe5022064d3ab1ffe03c403acb4b0b3a16bc499884b168e54c45c987bf173501c6038807d003a01d424c858d0b4e02440038571015e0542048c5a700fa06040a9858d0a622a7496b80f3008606a443c9539254e12d203ac039003a01d40788541090e465203ac03901e201d404886bb16960b448d34091803a060403885a700fa21e40d28091026a03dc455409180e201f401c801d275603c443c81a500ea06040c38fdf0b4e0d5c1f581a7019236243b5810b0a1a1decb73407580e200e407884f9081e01d435d8b4b056e0c2405c407580e201f443c81a5030e01c4208840300ea06b409a805880eb00e400e93ab01e221e40388409081e13ec1ec85a700fa0d5c02181a72c4601d40bf85631b122d2c08582f3058e5e9c38686bd296101d643c80710b4e13ec021877b04c901c6038801d00720d5c0c0821d04320b6a038c51500ea001c01c801d2756150424c822d00e2024425d876b26a10246143867f17522e9c0488b86850f2eac5e78bcd04562e42038c1530b1a1264003801d06ae05fc09884c70b4e0fac2b88487015e5414220807103fe19d433b829f045e0a1c386422d8b1a12644c19609019a12ec2d3803f0a2615c454b8a0e80eb08b403a801d00720a5416dcbb701e21aec5a58117234e057493a850f154e2e9a116c075003a00e41ab8219843208b414ac181043908b6069801d00722edc07884bb0a1e21e41f5829481e303c459f4219ac122edc2d3818110f2142c287855f0ed605fc09a83eb01925c3c54c80f1063e2df203ac01d007214c411680d3097601d40b98515176e2d2c2ce85af1266212c2d382db0a2612841f582f306c6086436794b085e716745d18ba70bc22de216dcb4b0a2a1dac27880c90cfe0fac9cd83c680eb00e411680cd01a600742988bb70a2a061c0c0887907d600b4064807100f61dac0a683070a2a088c03a422d807200742988bb706ae08b40bf855f0aba06045a58a9116710b4693a82b797962e343b88bbc845b145401c801d0a622edc1168b4b0b3a16bc499884b056e096401c8b4b003a2edc53c82b0856f08b4298889285632eac5d28ba9170e2e842ce871a854f26cc4d3422d807200742988bb70a2a0d5c116817f0abe15740c088790a2603dc14ac76b019108b60978135007200742988bb70a2a0d5c0c085a7030e0fac064876b0a2615b424f822d034e0a741998d890532087c08581c90e121c1c99583cd085908b65db80c90ed601c403d814d1696042c11686590c761af4a58976b10ad08b61ab82c7060e087c2ff81af00eb015c03a421f865a57620e4c1af2cb659da0a6c26f05b5042e5db80c9169620c43ba83670a2252c2064cb4b0cfe5ebc5bc401dadfe007204bc6af0d3a057a020ca6300590076020831b01b2164401c83570b4e3ffc00e8097019212640a98131156229f4021818b064e0ca4195835d26ca15c40d483dd07b6042c299822c82171bac9218303078e5cfc08590f9215244dc8aa91a5046a0adc5bb410bae7e13e426d928f054e057c30080b9179626545e640c9812e00740208fff01b200e4064810b029a0c6c53492630ba217143c988e6829b00e408580d900823ffc00e809701920c6c27c8aa2821700e406c80411ffe007404b80c916960c6c2d38535029a042c53e85010a0e011c0298ab90f86020c59c81c900ae2cba0e4c7dd223a16ec5c7414d8a6a0f6418d8fff0b4e03642c8835703160ca453b891b045e13fc3c48ab102be046c305855281932d2c04186bb14e20c0c1e3836301e2045c0648540822f0c0c35d91a722aa49d44d38b9881e314945a340c98a2a13e42048403081e52c423780b90d52144204bc01d00823ffc2d3831b01b2164401c95e72cc604bc53e80430316490c194835d26ca12cc1ee83db012e5bb435983cb02be1a74b438ab0812f5d7c0418b4b0a8242a4adb94b1226e252c11a8b76803b0c6c06c809705620c6c06480411ffe169c00e80972e4e518c078800701b2164401c835714d2020cbaf8b4b022e042c53e818326fa41a4029833303f6053204bc041003a03240788fff0b4e0c6c06c859100720d5c28a853314d2020c99b8b4b022e042c53e8183012e13f4029814d03f6096440f414d81b20a7c354846f0e160c0492f90050391045e2d3818b06ba56dc3b58abd0a2503c618d80d90a6a0ac418d8fff0b4e14d4b93946301b20d5c078810b14fa060c08b410dad06046a078c5351ffe169c06c835705e6142c1dd8a772d0d))) (q (ReplayFast.packedGroup 6 0x72023c01d008e0df402781250ff616942c984990ae20b540a988dd06ae122c0288515148a016c1818075019a12ec0b995110156262c2d08841043a134c22c90c10ed65b2420394170462405c8a7914d18e2317c62590ed11a901d6522837d024a1fec2d28593093215c416a815306ae2304826813100ea21042d0908d0b4607f407c850913f6405cad196b3080e1342028c01d008e2374027812509160df40a98051024a1fec2d28593093215c416a815306ae230403a8fff00b60c0c826914b211a14c407c96b3202d01d61be85a5030202bc04d897508824bb4a719682809f00741be8047009e025446e85930b4a1fec04381fb14062a9403a4087808e2374132407580ea4dbc7ff87b50976004c4608053091101d607a808700e9025634d94471475021e0c0837d03f627ec2d2824d139e4bb4a71404f803a011c043887906fa164c2d28357009e1454b87809501be1af4b0587990f3e29742f68a3b03fe5a0c14b867b045e15ac21f80d309760694285807d0b41025661b8525185d021e43c85a5010e034c25d8042810f0d5c1be81fb2c461fecb6185931182025410f83972c15013e00e804f01a60df4028c0cd0b42039c080404f830e00740aa804711ba013c245887906fa164c1ab88c1026a0254b0586bd00a2056c0d389fb043e19f44bc83890e76317c1738cb480a30d5c2c9837d11820254b0586bd00a205549b782870e76021c119867d0b96315a143c15511ba317c119d36f06ae164c1be88c1012a05540ef8087225e464c15e90f4830f007402388dd009e061a043c051010e15020c3cc6b18d230a46388a6d18e5021e1ab859306fa230404a960b0b4a1fec073809b09de15c424f8087085a150c9828627043e17fa043c0870255026e33b96e0812b1e643cf8a5d0bda087cb41404f90f20df42c985a506ae036418d86b123ea598c53e84470eb24dbc0ff804f0daa026a02dc233030d011e023805b003a025428a80918b4a1fec24c858d0ae2054c11680af0302262c10e88410f3e01f49318019012102561ab801d0b4a011c1be805b0ff612642c6857102a601c404a822d015e262c22087a30b8e5a0c95494e3096a4b42116d36f0b4651820c1c35709322a74b6480af0302144c95996830881025600e810b06fa011c02d87fb0b4a12642c6857102a6036418d843d1d0e04c40d4820b13161684b598841012a01f43d185b31266212c0c182330711060e1818183030f0a9c629418387f6319a038c5a50ff600e407294612a86168c552852d26dd016e00e81532bce582405a80cd06fa168400680e70a2a547a023c05b00e25c3c3b480712e1e011c75c8a5680b701c4b8780471d72061c00e825902aa0e2c499884b03060e22023c0712e1e061c12c831b01b20074848805b28c21da4181889326de411c02385a2830f007403882872e1e42442d28039030e32ec19e8eb9045a166c14ac35f20fd0a1e038801d00723ae452b970e84670a9c14a4183850e32ec8338c3680e301c4119876903050a5663082ed187908b62d280392122061c1164039a8c21e7c3cc909106fa1fec01c81fb019108ce0c1801d02aa01c41198259050e30dc1b08cbb0af20cf44df428785ce318c62c833d046f166c1cd423385ba00740aa837d0b4a1fec07294610f321e7c444832d0192122c0c3919509fa4dbc9499471045b393c72e85831cc1061e1738c6318be160c62b4183aeea01c20aac37d0b4a4bb43d18fff02ba053e261814c80b70074a3080e50da61b540d782592122077c3cc86d7021621e41be85a50ff60364b31883514fa069c380870326de016cb00807d0c360552064c097106901c600e807101920a9c8488c528193007403880c90d764244096c30322bd03260648e0b1d1a1ccc73d40c9a56238343968e0480e3007403882dd0efe31cc62982e917ed01c603885b31256211449388b9247622a400e80c904b2053c63a8c6918d630a42cd80ef0e5a528c09687ca829f09642d28e751bae166c07794a30d7a4bb4b058e3f0ed608cc4f88d4e82170df434b86a30e55032600e848b21220c1c8a9407190f200741be85a50ff60d5c2c880d90636598c53e936f0086039c02780390d52087c199968303ea069cb00807b01361b540d780c90f4601c4183838b2eb2401448340c985ba5d645098bf68137144c287953b0ad6591a038c92b108a24a48e48927115231d46398c6b18522fdca45872d061604ac3e681eb046d00e61be87fb01ca518484887990f3e55fc04b81ff1069007601c8b4b00720074038809b11ba03242bb8b3c819304f45a2409b80722ce203ac1a5118101c601c8b4b013601d40038071003a00e41ab85a7021612642c681530a66551c2b880c908b21dac098946f0a12056c0c181a724c60ccc2e8827a821700e45a4810b00ea00e4baf8994821700e404d859d003a4eac2d889292392042c24c80710a660ac4aa38259030d026e01c8b4b00ea00740388cd9029e00e404d822d090e0a1a116c09b007208b2143d75f132a2efc5dc8bb3075245aa116c515132a2d2204dc07100ea007466c814f00722e8c5cf8ba10752026a10ac2fb147d026e243916e80eb00e45a5807100ea336424c853500720074aa380c90ed6026a0c3c85712be2de2064c59d2756366c2ce8b9306ce56d203ac039169600e45a48b3900e214d41ab836300ea) (q (ReplayFast.packedGroup 6 0x21f454a80ae83c742e4168850880a3003412b800d00a214d410a8b1504ba078c158862d0ccd0ac600682b100a2078ca0a8535042a5bfc16d825d091e027c2998cf5078a2c54459809d078e027c0a082bd11f2432c86081f32001078e0288535042a5bfc006834d05620b6c12e848f013e14cc67a88b3077a1f6c40982252226078c15e43bd85b6085458a83bd078f56c43a7869b13c21f921dec0510a6a0854b7f800d069a0ac416d825d013e14cc67a88b3057a40144568225042e0e3c00a881313f60ee6b969450842b014429a800d09ba08543f087db0faa097404f848d07724c743168fff03b10ee68a9902b2266467c4b2919c842b003412e82b100a214cc6818535001a22cc16d809f091a0ee4a0a8021013a0ef43cb87e515ce085438c9566877b53f492f92f10fc90ee604f82c7064d008e01180152d9216821d9c8130c1e1f9a1d4c55f0aba13da180c7eb06021fb21acc1e3222507b638c82970ecd078e0f6901703c644820f6c1ed201d0cbe8a581e7225d00a63c981710ccd0096012802903d207bc88042c7941611cc80c81eb2249086e889821b03de0784898421ba29a0794890410d852e0cca028c00d04ba22cc1a6836f05b60cbc02886e706b2196c0688789276e297440940d18cb619442af95470fce213c3a7873f28a20432028c32f05b600341b785a704ba0ac4459834d01a21b9c10d8499058e196c1ae848b07524dec209841f0316142402893b709ad0d76b808a2b09610b3616689468437003412e88b30dce0cbc10d937b06ba104c212839e872f452c0f0912e86bb086c006836f05b6169c9bd818b02b64f8c9c982b12e060974459832f01a21fac96987970f26580c1cb848b012e576c37383271a5a0d7464d8cb7189658bc5f34397a3be141c48e421b801a097445986e7065e0b6c1b785a7069a0e5c33083b31456046c4f087fd2e4e1f9c1ed840524f21c6419992ef043611ba1d9c00d069a09741b782db065e22cc3738397056203441d4c48b2056454c19381ed03ce444c8998223263a2aca1cbc5a70fd61fb49698793072e025c515815f0b9a182c21783db0a0e4a640c543978b4e122c21984310c120f3428388ab03150e1689b893522a90d761ae802903d21bbc89e4029805244621aed15d0dde45621accb150fd64b4c3c989e114ba19440ff88f0865f003404f82db06de169c12e88b3069a0cbc24c82c70c9e51bca168508858f1264aa385a70fd61fb43c98a3d09621d543ff81ff058e5b2485c432f891a027c815919500420234bd2432b91c60082193cbf1133a302215bc2b717e10c4e5f890a518050c0e617852318550c0630589e085e727843f542e983ce44ca16dc39300190af615e8bf085a315b4b328332858f27849599682857b300c15bc80518110ac60c6800c854f0d0c1a08cee82ab0f3c0aa429f8852012c21842878b4a540a119c35123c908b62af95ea843f1d4c32e87ec843b06bc32f83bc83932eb4bf041a98eba2ab2040c4990a12020496b41a58a9a53520c3c35f184d060e2928c8882cf1cb491141558b3610dc23f412581ce049410e411f8af6058c2cd95a9017e10dcb788311023e4272096d4890a4a17d2092c3cf0b81045eb80853d2e3503462b985a70a6a340c67d84992e022ac406885b70961042e2d288de820315ec2ba8cea81ef14cca3780d18a661e4c55740c79c6e3b346a18d12815f38d47658d431a2102ae1ac855f093e205454d923681371a9c8a04087810e2f02048cb511a862e1a043cb59172258bc5e7408597822eec4028b7c80eb2dec5da8805175d01c68ce91532266467c86689632055013e81780f920c10036006818e80830104068802c8073563c59f401d8ff607ec49f400d803a00e4006801d0072021c02794610f4616941be810b11ba1fec24c858d0ae2054c116809100e2036418d84c70be211ba038c2590305013e00e8039009e0036af39609018e0032027c4990b1a054c0384047810a059c0ec85c5079900e6027803900ea00742d287fb26de042c055815528c2011c2a084f1015e039406386d301361b542b88307035e59dc0bb8712815f16942c880d9090a2ac423783b90da901f60b981c8808f007401c804f00ea02aca30825902164dbc02380f10dda0d5c07286d30daa06bc94c91172c0201f481791851292465437f91a08157011c027801d0072237435d8b4724ea51843d1805b025900e600e8039015602bc063c5a50ff6518407284f12a2102be00e807526de013c01c80ab091616943fd909128c20394278809b0ae205dc05788790606016c8a940af86fa16941ab809501ee099204ac7990ff6025413d96830da902ae245804f008e03c48ca40a3813a2cea03ac047003a028c02780f102ba09640ef8075060e28b4a3084fd226e455481781e7165d01d6085815d0976055c46e80750ac206043b080af0156057408b40af835a5d02051c01d014602ae27e9460814702ac0ad815d0976055c00e837d008e013c07887fb06ae05a410380af026a12cc0d380a3053a0ccc2e1829920c2455488b91a70076031c066c85b0b7d02be181805b22a902ae023804f01e2007418d848b28c213f48ca40958b8a17242e3827b21bd021e4b785330f1e169424c850901021fec2c6857119b2054c03a81a9015e08b203ac357097605fa028ca2d0855011e023804f92d2) (ReplayFast.packedGroup 6 0x21c424b40b3933a31da057cc2917b6005459c89f7182102ae19c8986812b039c2534085983e52046074083851e063a03dc339166101d61b09067209e3082028c59b142d012e25988c0802b003412b8014809314c496b404782ba1e8c4ba4021968e54c459b401bad960f2a00ac01504ba003200ac00d069a0054a0a8021008e12642c59237102a1a6c0c8863700363ffc0c09350808f0084b7f848b002a50540068049008e3ffc0c096e30b4e1bc40554047a82a5ae4a7986b924be1504008807f008d012602580212dfe2edc2458015282a00344598b1506de0adc0c0937b11561414a799331079a14d404e807480430054a0a800d0092014403d9091004214c404181812dc651ba041c01500923ffc03d40218cd6027c010407b801a5054b5c86b90f0a0764298862d00431234010918120560fd48cb4051a82a14ccb5c93310f2e0bf403f959480930054025800d00922cbc03d836b072601440428ffe80f70034025804901e2020c00a94fd0f0a07640eb97370c5a0b6c05c8b81100a2f32024c015001a025400d836b0f2e02bc03d8505010a0122057cfff0037003400a94f324be006c008836f0b410256006801505fa0e34a7982b6810b05749e740518d762d1c93a915f05de2cd2024c5df20ca27443f24015802a012c006834d071e0e4c02496ff0166122c88982a9080a086c1ac841f0826109c1cb80f10b1620441f788150cca4ee451693b7083101260068393002a014415480490a6219ac04f82c680930054006838f00a20aa41c9834d010a027c9bd80950dce0124012830508260e7a04ad59d0b4a4244415882d057a025426693e30f89021600681a70109014600a804b001a0e4c1c7834d165e01442a08403015e4dec024d3e30092006c2d040af800a085c19982c701ae0344210860112e201c2028c04b01e200341c981c900a202bc1c2913722aa4f8c0f4807306524682068c2c705a2015a057d02f226e079c8aa405181e202bc89b9155035e24d2014c0392199005600688b300960d341c783930dce086401496ff002a122c1ac821b013e109c02880d10f9e0eca014c04b001a22cc10c86e707260e3c0148533010a027c028835d0916169c8a99133057a07849f19112810b012c10c800d069a015c16380d70c020214b8d848b021b40ac1749152810b1234333862b065500a6025800d116608641c9838f069a00a404f8535021a109420f8083031a02148ca81e322dd00a6025800d11660864373834d00ae0b1c06b8005042e180419981ed005214d43f389e11456122c5a28b3316961b1c8cd4029858e1234014807084330864b7f82cc821b1fb401283010c1607b4b414015844a085c08688132b6227ec00a83b885a318a4a2d42cd96ca2d6c5b08b690aee201215bcfff2de60f1a154c04b165d01461ec865b00a108665b28b5b16d2241c40241e3969213d459641d7972e2f24a988bc6815f2d1c35d821880a31e4c31d404b801a095c05782b707d2003402596ff00a20d342d3836f031a4dec7ff818b0d720e4c0ad9393145a477c9f1971b0776078c35d81d7004a100c18283fd2225078e9f183e70795069e8488785058e202c02b40d7858e0b3402b40af856e003402596ff00a2169c1b7818d0046035c45581e3072606040eb82a9263a505426194f30bbe01ecb7193cf145e53ac0d390650a1e171428a853126be02e405742a9858e015c04584170842089411182a883c740ac1c991530626075e5e88c07180a04b408b8bfc81af0dbc2d3825d2dfe0d347ff818b0726056c020925f01ae2acc0eb94eb078a0b1c02b808b0842001410b81ad03c5075e0eb8407012a07fc34e8232856f003412e848d071e0e4c8a9848d00a219ac8cb804b2dfe003404f902b03e60ef448391950b4e150424c85891562101ca758326846b249c8e391fc812b20ac04a882c81fb03f444041b185a2143a059c7f9069a089410b810d29ea204c19981b1035a34ba025c0b3001a0e3c1c98235013e4dec12e848b0b4e3ffc0c586b900e628b48ef93e30096444c1f49153226643348b7839f03c250042089194846b003412e848b01660e3c1c987af046a40ac8a982b7062707cc174931d232d08d6189863d016600341c787af0726097424580510b4e3ffc0c5815b24be429c815919b22a644cc11a81e71a62349c69a92031a650c4e059800d071e0e4c12e848b04ba169c7ff818b02b6497c1638312815702ac289410d8ff2089410b810d11590ca61ed8664856f2fec6018577056d02ce059800d26f6130c1b785a711565b24028834d04ba1b9c2458407212220ac2e381ff0ce65a0c04a93b907260634948822f052e204c8a9847307f50436086881281670ca4006825d00a20d34373848b0ff616941b8909110561e1420384cd0b8e19dc9dc90b9069a062c199839302b613f428380b304464e4c10d84312e864652059c0b30bd208ba194c00d04ba0ca40ff8406880b123c20244078dce55fca8444058cd6086a201c057258200921fed133232a46748a9840b22dd094e7ff815d04a60b5a1fdcbd117f6300c68d8c0687f31fec2dc43ef89321f021edc3d90c52143a1e7c55d25c90f2e99593e3055d0f262d292ec878f3ffcb5d85a0878b241c19343bd83e60ff43e38d5c85a3127c3d442bd80e601dca5442b197aa56b461c42158f3a057a057c5b31252))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0a057c07501fa22cc0578c9481fb0ee403a8c8f071e325400a8c1501fa060c1688c9281fb01d400a8c15167a0e3c64a85a519220ee46478bdf020e03f21c7c075015f167400a8b3d182a548c05742958d0216ca10ccc15167a548c5ef40959ffe057417e864480eb01d414a83c5077a166cae88927126648ec4258095071e114410c904e871f0e3c59b43bd852a01d424580150aee166cae8892911ee0f9c0c68c71077a2ce21f3c59b2ba224a443e95d501c22cb4060905a878b0a5403a8577078a254c5a5845119710f1614a8075002a166cae88929125a21f44ae83c5031a31dc1f38c70878b57545f683c507cf1b14521429580ea122c00a8577001a30741c589271266471c91d884b052a308c04a8c0f07ce0634608838905ce543460f43e7966203845e980bf20b50a563628cdf094e4114607415596723afc63a4075801a0a1c0aa857700ea0f9c19c859b12a60a5463243e780ea055400a8c0f1846256c499884b2b722fba03ac01507ce0ee459c8c770b36256c060952500ea24a45ed88f712ae54da1f3cc11031a0f9a0aac577001a3ffc08580e707ea05542cd95d1125a218c4a995f9169505560ae801506f215dc611895b0fe616746d08437124e1dac91d815509222324187977687eb3ffc073800d021600541dc8b3918ee30444ad80c12a390f9e2cd95d1125223dc43e892716622f4c6118a052dde047c6068c211272305a1e6cfff03021e8c4e741558b4e062c28980e702a9093e7ff815d01fe093c39a42f786725b6c18a82f68797285c60343c7983e57545f443c5983a57545f343bd8d1657ea1dcc25b00190ece1b99280872f4cac6f6438f86be413a1c6c1a1216d0e1634389e286d71b240cd435daf8a16aa195c36503825a32193c577120a233ca6d43138a5216aa182c59d2a5e207217bd5d5018a3792011cc2113ee2d22006c023001a30b20c1c5930f4d01460288cfa820f15ec2b98cfb0f4e33f207ed17f124a21f464989291086060c2d940b98bea023a006c0150046003459e8c1513ee02be0c68bde80a35cc467a40238046014405c80fd018230e42bb80ae81fb02e40288023001a03f45c140b980a200546054051801a0634006802300a202e408394f9196e27ac5f5410781720054610818d020d072660f8525182d041e5e98d1b183902e605c8b4901fb0e540c68b2c8173005459840518046014400a81c880a30bdc01180b9001a22cc08380510a2a00540c680e1060a416c243866301fa53e44fb8d1281fb15dcbcb859b01de03f217bc02301720034459802b00a300541898bcf00a22dca083c00d017222cc00a818d01c25eec182906120b614d424340b9801a063400a8023001a13742d3810701de02e45b78bcb072a2d5205ccb4901722cb2083c1070b36574483889270d7a0c9a083c2f7020d0c9e91d84a6863f1b1461a43038c6659d20d9c75d027606ca068c6870d16364a011c02301a200341939731063e0cac1898302863f00340c6802301a20054070831f060a121c82d43598726015a19acc2b0a5230da18fd7bb001a06340688015090e0c7a195cc870a46328218fc0e1063e416a180c133027600b2068c00d064e008c2bb818d002a0c04195859d0b6224a443e80d10aee14d41b497d10ed60e4c329432b96962fb4194d52518450c9e006818d002a008c006857701c20c0419383290b3a16c4494887d06260342194c305169630ec38494f50b162a64077951e864f416c1828313063f0c7c05f80c1199d0c7e5b58b4e862715dc4ce430590ce2d640628b72860303842bb86e70916466c82d83010b3a16c418f86c516fe02fc66d430186020c4c182431fa9b2249a180c3011be10c4e36480c11b750c165ac8b7313d62f22180ccdd136a362a09fd3471906149463d4023801a22cc2d28843027e15042439195268e008a09fc3e9004700343d385930b4a41c435e8843116615dc011859b0b62249c494923b10fa129c00a813f01e1008e006909103be16943d3859320e2210ca2c8022827f03bc06840238b4a0dc441584dd2266465427e84f900464dbc87b91811156189409f90dd020a433217bc36908990bbe1aa8a2485531664154421d8d460872152c2a50b850ba636d82f685b7145c42942d18b3631f2166c37f0ed102a619680a881ff0dac07f41e983d214aa153c337054d0af600a8334856f0d243af42a98aea1db2112c3450f1507be0f793f884330d7c62f4217a38252020f6c57903d9078e4c481e283db0cf44cf41e386aa07640e1855f10261a7c0ed86d52cad078649d8c1083b30d540e1881483af15dc18f40c38d0e27ca057ca1712761a342a7898c80eb31a463a8a17182100360068c2d001a030c057836104f21774649400d801a030c03a81c99816014461c4075801a02bc06185770b3616c4499884b00e9069e5ea8c390ab630d2083cb4b17da27dc61140c3810602bc00680c3185a32541ce802b16d9030e0618577001a020c0578c3b12a6302a061c00d010602bc2bb859b063e16c449688630185035e1b0904e81872d2c0618c2281a3302caea8bd4818703046ea40958b4e4bb47ff86bd012902ce1aa8759102502be63480af18ea166c50b800d182102be0578c2918d215dc14780b281731fc40b184370b3615dc09685b1124e24a4464887d239256b46f7892323ae030c08381290e4a) (q (ReplayFast.packedGroup 6 0x327a226c339089911d619c859b089b15d483f43dd801a598c43c85a706fe12644c196092e36033c2fe80070416091cb52843b0e921d740af83dd2a761e7c65f42f78af60cec161c9ab138108960fb8224828b344c6e0952b179d030e36888ff1199020e17b80c3028a30945998083057a0b0c03a8599185a309cae8835f124e476c8e38bd5290a0a3c61d408386fe302c0418339030f471461d414581860bdc0a28187166a0b0c59e8577100a2d2c1d1c37d02a1061e4bd82f6828b030c17b837f010625ec5a58b310b3a0ce41d140c385ee0dfc0a28b33166a2d241b0857920ce5f2406188d916622cf448282bd05b657a459f414585ee1bb44bd8c39184a003c61d844d18160af40a28187210111361bf800f187615e4be48c7d0b7a0d7c2cc82dd184e1dfc3bc42f7889a0bdc6258c35196e0d845a2837f08e6323c006857723b61de45f38599051e41fc65c83391b4230743be807518bd0bde23a847f166a5a8cb4f84732b622cb45988b3d0cfa0bda23fc47f184a0d841bf8489001a310c3bc857723b6166483f8bd7067223746064489adfe1a946068a6117ad11fe1bf8479ad46063a23acb49187211d40158cbe88eb28cc07244738b1e4a7a226c44d2cde293c0078c3a88b3572c499444d889a116407286bd184e037c59b4459889a309c59b802b18c91136526835f067a41f2225c2bd04bd111e19e89af1a7110fe3d0879b03961062104c26b067e234c10488b5051508263f888d111a623148e482088867444ca70864c88570844b0f816e883311bc84a83c1100507f612596ce83b728e43b140b381660d5407281db0dae07f220bc2f904de5d6433296f70c52245a1a2c34529e1104e3ad970086430dec9ec841308ea0c8420b83f3112e057a20bc73f1e45104e2e786df10510c362ae818a83c710dc20341db861a078a059c98903b64afc3d080b286ef0d8c45b430386ee41aca108303105d10463be8c60881f0d241a38bd288170d0c1a48bd680db124c03644078b3e541a202cbd90efa2f8a201cc370ee630c21fecbe90ee62f8a195ccbb0ee632a2173cbd905ca2f42146c6d911a20d844f342898692160213fc0ef123109de60382e518c5065e173886481570cac055825d065602ac12d8197183630cc0fb80ab067e323460081a12d6e031480995d481570cac055825904ee31741fe8c6f191a306c0cb827f196224ec8ec894284ff0b7c1af8b43018220fcae788d317ca23dca6895150cfa32642be94cc84ef02ac1fe8c6f191a0cac12c8c1b032e300419c94cf19660d8c17581a12b9e0e045f288d311462d0c06088250422255c65840ab87fa31bc6468c33015632c419e827718ba09fc659819714a6250a13fcc5d032e25a4651859f01ca1af41b082df1686251447d838084ef59bc65987b91685065e62480fb168502ae1fe8c6f191a0cac13b8c5d08060d841448cb30fe6065c0fb833906c20b7c135827f01562f9446994d12a26228c45a828c85130a3c3498be50512312213bc27711ba063a13bc2771966306c4a78b4284ff1614062827f2b9d100e60d969f11ba026c4888c4917ca236c64c419798925a8cad8819717c90ff61fe8c6f195e0cac6468b4301f63124ade8cb3107a33fc65188d111ae471c431840318ba1dd44eb440384b23ffc60d80e72bf10ff66378caf191a2d0c07d8c4905da0cdc61983610702234c8e483fd2e4632c21fecc6f195e32345a180fb18920cdc619836105da0e04469887d14022f94468828f1c5d0fd62c2868b018a590caea43e785be2f62184c30907660c1a1e4cbdb18d6048461f43c5886618ac21543b98772030405f8bd2877b303c0e08bee87732cb40628b308657040c5a1401d86ae00720aac15518d107f6a3081fd0f590b26a4f832a83b726240ec85c5059102ce3cd82d903b602ca0e1c7fb06aa362449e82f928c219e43d082d9038602cc303965a85931b5c16441458f22582c0a2863304de0ddc3fd8888871f0a94100802c86eb0bec34443179226479a177c0e528c218bc2d4834f0ff20dbcb37815114be23f498381ff2d065f3cb6c90b883fb039436995bd28c20df43fd87150e3a244419982052c2a07f20bfc4b302fd0b061aa874f2b620bec1378a7e856712bc02142878c2e085e056820503fb55d49b741adaafe1b94319891681a714ec830404b80260044069804a826b04d4b58418384de04e4177960882a30d443fd874f2b622c5434d868e829f24444c4946101ca18bc0e140af8ff60d446c481fd06ee09bcb4181af035a0b64257960b029e4dba03ac26f06ea27ec0fe83512d060bec3a796812af60acc257942080931fcc21b86c523fa455c23e84e5062e231a006c075015e31a4006804902a2151c2bd857504f22f7c644950d050e0b546488c8f18860bb4bba83890a2a234446b923b117225740c18c570f760b040a4810683070f2492094d082a301d40578c69002a305419c8049001a166c83f835f079a315a024c075192a060c00a8c15167a02bc634833906c60e1c469887d2a562f7c2c988d1238e5dec3b587f9001a085c2ba8c8909325454648948118ae169c7ff815d0ae203cc07a804902a2144a10bc075015e31a400a8c1512a632520c1c075015e31a40078c9280df0cf41b1859d19ce1efc03788d3238e47243db977a824b0d8c1af8e50820f04949b740fd842e) (ReplayFast.packedGroup 6 0xb1c496863d2955028ead885d505fe028c6fd80b527d20d64603827f17a1028e68185990b62249c494892d247622e4489887d2392218c4ae80a30dea1bdc31e85e7058e301c5e88bf517fa3754077890f1bde475c1b291e7017602dc466811d0e5207a40e240a3996e317c48a8c0280a34decb0e4037916616a456c80e5099a56c42ea8599031a00dc02880a3043b122c10e425f984227dc5f5421d81c2416c2d88d19077224a45ef8c15259e324a057c59510c1028e0c6805101ca1af41be88b30b522b6418c82ff06960eb410f85f11afe1d4c28a801b015e14dc12f80a3013b16b404e89272476087212fc5371066131c4e4421d928a31e2057c539085a512c15589c904e249fa01bc5a915b20394266803704c101f65f39529183900de1be80e5116616a456c83190f1a422c17f818d06960eb410f86d30be235fc3a9801b0c3614e4bb484192f224f6c01b4035823e01bc03e818f06a600d40578015035f0df407294612afe18bc0ff8616815f098c01acb39031e112c12f80b309ba03bc0d782b5015e00fc29d8207025617c4b1894611afe428c8c7911306324634b7185f3225600d489741af816613740c781df2a3e04ac05a96090a7617c4183832f17ed02ce28f8c7280fb047c2d480b300de01f462940b385f61e44181407d80de047c03e814f17ee070459c8c7518e21b24487407da8c259bc0ef83ad0ea619740c7896901661754b18825f2f0e06bcb0d807d0fb20874160900917ed0b064be961c843b183428e821d18cd01f63a9807d2cf903b628f80ec823f047c03782c0889b03bc43b86d0880b06049d342c1a44e11d4226859d031a11fc0068bdf17c615dc1608be91162078ca9742c188fe2f7c2bb800d06d256c433e89d52fa22f9c202825d058111fe2ce858f2f864a7c5f38be913aa230c33e899b2e222414a6a8be088eb11345ed8c772d46167449c970f18d615d4a978126889b113463b802b16711136913818d17d62cb43718be704ba473c5e9443f8a2e2f82047cb5316ae023c5a643138b360c4a1a4d1c910fa0d24ad68def101202d408c867d0ce110dea428c52880f30440478c70823f01bc2bd8407086e10fc2bd802b071632544938929017e21f447b9537023e19f4b888ca0886f15ec21b843f933a2d2a21bc4070af600ac1c5892d12ba11cc65e8c772f8632e436491f31811101e2038b4b06d21b3c2bd8998880f27dc01584071846097463b44078af60e2c496895d1252472443e8927247622a401580ef13ee166c20387b3184632fc65c835106920dd4ad688090d0a1b2463280bb0b0e08ec24186f703822152203c02b13ee308c65f8cb9197a0af428f8a7318110f76382952a873732e44928b4a86d7145c650435d8baa1664ba6952916910d6e1e183c1136d0c4628f8c30861f10fca3042f7a90a309a089d3a70266044c9a442f1985e145c61841e38a3e2f8a0c1d5d51831059e2c7816682a3045c65f414f86aa0df43a78151029d059e3ad97110932119491f414f90260394b5689dc81671a4c05940d797a60dac5f3408386ba1bd203dc5790a2a145c28e8be10d9a2f72037c06f184a01ec0378b3280f701bc04180d700f60af461b851f002a0dfc0c1814f031e059cb7f853b2936122c6168de3124e3ee47db81e3185d060e61b807b057a5efca89875b2dfe378c61d87731b4101ee61b807b051e5efa03dc07b17aa302c61d8a1b12a6309c2ba8183185d01ee03d8c0a81af01bc0418c372f7e30e419e85790b3641fc1cd835f185e00fc613407b94ca30ea037c06f166a01bc03d82f701ae0a3c13242d58b4e0d6c3fc8777048e1aac4e642658056314206bc0df00561af40728ce080f701bc03d89331096419c627407b80de2934627406f81ae01bc041837f00f600543bc85992f7e5bfc59e8577086e292c1cc892706220c3c2038167167d01ee1bf83612f7e099416a87790b3201ec2ba8b3f2e22582433e80b514422cc216ac2d505e215d459f42f186c2166c03d426581e20b54260407b80f64262076c7732b6d035e06b806f01060dfc076826483db24e40cbc53b21124652076c2bd01665d9c17882db124e03b48e381271979059eb8882292c1103b61b089271266471c42594ad01da302206bc08300de5efc1b0837f02ce020c03797bf03da065c06b83dd0aea25ec64d43dd81ae01bc04197bf03da065c1b0897b183a326c19c8525137d035e03780832f7e07b40cb80b301ae15d4178c02b1941035e06b802b1845035e4d580d6832f0dfcb8882d5007e582433e81970ef107b60f682f101ae2364482838b0aea25ec0158ec501663b2a178c97b005636e40598dbe83db0d543ad97112c1259b433e80b5144225ec6dc4167801a1de42cc816703da2aac006837f0ef2147c2cc97b32132249c19c91c7295a308c059826283db5c4401f96090cfa065e05a8a212f6a303a0b3cc1f19220ce42bb907e80df020c0cb97bf00de00542ea859906c22d1c5a48015098207b2037d6fd168e2d241b0857900de0dfc1c389a102ce2d2c46c87230b522414bd98779001a11d459f41ed83da0bc4597419781065efc0cb82bd06c2420465d875705e2301a0cbc36107ba1754840859906c2065c610844d193d065e01f9609016a32ec63180ef032d0f7652783dc88eb12644c196092e36001cb5243dd80560d841ee8c2108ea))) (q (ReplayFast.packedGroup 6 0x106c21393b72dee144c2b5846d009a58dc88990cd21ee0594044902a83b3043c0c6839304fa00042c7834b102a039c3fc83790492090c1998297043609fa0b3c7f90602059a0d8c1330059043e2c780550ff20d2c13e800106f224e440a94f50eb21a640ec810f036204fe09f9194821f184413e800106f228c40ad834b031a0f640879621277a5bdc1c98255065a0e5c1369696821f09f400083791462056c0c684f309fa115c1c9810f277a0e7a087c3e9085a5c0c9f1911322a6467c8cb90cd0f7a043a0d8ca310b1e1fe42d384f30a8210f40b3813b0b41016613e800104ca1fe42c7834b031a169c221837900b206c424683e908262054a7a87590e8e1a6422a845f08c6057c2b882690c220f6424885a1005e0af40e48fdd22e642a47ed918500d211dc1eb859b27aa23b42ba83ae836309f4000837900b228c413287f90b1e0d2c2798455102d016613e8001091a104c1f480f504ca1fe4127858f00aa06342d38443057a01640e494f50d32117c231818103b245cc83090f9036218441ec803d2342461470b958c839303c40e4952504c106c61ed92790362142a02cc27d0002123407387f90b1e0d2c0c685a708421054211881529ea1154231969d07d609fc14382a305420162143c249058d09fe5e88b2f2eca2fba13dc3b704d2425c237843b14325c5435a8d1d0b8a17ec09d81330c3612bcb684271a15241848d4913705720294033862310be0732136c3bb078909a6100936484cb09f40008779001a098e11b818e84c343f45f4425f893253da11bc37910f2598c1f597210b4108ce2e485c50f61085eb0481392c4d0816bd995d1192100de65d8037168d07e62cc949b0b6215e465d41e9ac560aba0f1c57701d9077e6388c1118fa31d20e1d71b05325c020a7c6570e021c1c096d42502bd047616380252ca637b2071c5790af62faa05fc5790aea327a05dc57517c101d60f18d0680a315ec2ba8d0080630edc071400180023094018811d000204b4028814f001a2ccc61d8c35185a01d461c8d1b248901d6618859916665a8cad8973117aa19f417880bf064e02ec4cd807505ed053e096834b08e630e45998c3b186a15e42ce818d17aa24942d88c0b124e24a415e91c706ea0bda028c001023a00c4096818d00a22ccc61a8bd5185a346c0a78c3880a300c41b78001023a04b417f85a920e21af456c878d29be077c0c688b30ff6051c2ea8599186a2f5461c8c7d13c615ec2d88c0b0cfa24b4444895d17e20cb437b82330c7a0144163412d825a2ccc61d8c35186e16740c68bd50af6548c2d88c0b124e0af48e381a78d8a24c2096cc37025a00346168c31062215dc2cc85ab125247240c681a7091607b2096cc35186e2ccc2d48147031a30e45ea812d124a30bc6058015057a0c442cc949b13c65524494867d0e4621f415881c31bdd04760008031031a02de12e80b681772ccc5ea9529181502de5998bd500df54946054031800201bc61440138ba23392004c57b0b3216c4496895d0d86147c43189272476241407786c914aa375422691f30dee1bd4240889b016e02ec00480930e96179c2aa843910a2253441d86910e4a1dbc13681f880171c7c13d400180262cd40f4801300de06bc15e8c3f17ae0974625811d189a15ec2cc85b1125a2574361851f10c6249c91d89d901de1b2444d844d1baa296404e86f723e600c40048001016e310c2aa84390c82002c42896ff1076313c392876f04da21a208ec01300de04740f485a9187e09741a694df21162b642d4837d03ff1fecb0981ff111507a60098b3500de004c0d78c0d2a4a2f5a0e1c119016a27920d7c18d187d06b61e8917c823f14d4179411d8026099459a410d92520b6a06bc5e32e1100d62c4887d239237bcad691d72aee046405a87230cfa11c42b58034816356b4abb80b5121502be0578c2107ba2faa057c037014604b4056cc17124a326a051cbd301722f9a01bccb5183e24945f440358b1226e426c4013823e00d40098015006e0d2c12e81ae813b03bc2404013831a028c006859b006e0d2c2d4837d0ff60394a3086bd0c5e0c6430b832d015a19e410b936f05b20814abf81c305f25d64b508013016209e4b4b80510be212fc25e842d0892247c04e8b3a814716a40a3818d006e1fec0729461014602bcabf86772e3a091c06b8b4716922cb40968b3e81af097c13080d7025a27dc60b40a3a8c203942d48147031a00dc1a586d30146047408681ad168e2d2459f840f046d06b60c6834b006e518407280a30da604740f4810da8c2039436986d50d4218bc2d4837d0ff606b42f8810c84c3307c4fb8be883d300dc0c685a9028e097c05180e50d7a07a41de890e83d315e43c1857910fa4724a9597a117d21cb45f041c593de1202051c0e50da60d2c3fd826f05f203fc05693c5040a17c49b7830f014506b62c4824709321d741e0963f053a136208ec62f06fa0a1a086c7fb048e1e6436a843d08321d74a6580da815f06b433c80fe8147004cb4b40378b520df43fd88b3031a0bfca6f8ad903be1e3407284cd2b6217542cc803704ba2224abf86770146122c05787550036043459e8b4516920e14596410d821a0fea051c0e50b522b6401b825d2afe19dc2e3866f0f1a0df43fd8889065a09a40c684cd0d7a1daca6f81df05fe22cc119805101465f045978b450716) (q (ReplayFast.packedGroup 6 0xedc242825906a65da401f818526ee59ec0358701085900be13e8001006e096c0c783532b7a00f426e8379046214ec8448fdf01fe0ad413783b324d608041218245226e42a48d280670c3e073444a889910da4b0c01780cb21f21dac0a585b3092a249c489847b2c2100be7ee8fdb02d2166413e8159095e12cc01790d10246000c24a857502f503fe26e87ab019a14ec84491a8819b4a5c2088cbc819743e426e91a9029a139c9239184809f09bc1a981cf009d02be1e38c90811700fc0c7406b86f20d4cb31970b01525da41f5804302220952032c17314461c4c74285e2809f12ccb844037807a137413e80010462013c1268249006e122c8cd91330c3e060487b806b00ca12949d383eb005e04ec8668105025221ac37481cd056a4ba4a38403784fa000402780f5015e00dcb0484050bf900de0578037031e24e413e8001009e09340728243049203d4079803d09ba0de4118834b04ae070c7ef91a5226e04fc07f84e30726187c87c87ab027601ac15c90d1039a4b149794037831e09f40008379009e090c1a5962304ae02bc49c824d01ca092401e84dd03020e4c9d3873507d61eac0d9808b006e51c494a919e811713743d5853f08421024045863b0cfa04b2057c27d0002013c12180f501e600f426e83790a7642247ef80af2cc6137a057c04f007a13740c4853b21123f7c13e800104860de40c7834b04ae0ccc057858f102e0afc0f6404f807a013c0658939019a582405a81f9125223dc0b3827909ba26b428f93c1192232ec0dac6872999059e027848b007a137429f83e90196033401f81392c1206340b484a504fa4334001923911ca1294133830704460abc88984c52b3e45ba066c04f019a032a0abc2c72806015a066c03d127209e42cc827d0002063c12b821c8197013c01e84dd00cb14ec84489ac809f00f426e827d00020de402780e528c2091436f861706a60d2c0c7404f807a137413e8001009e06341a9816908860de4133820703f65bfcaf380d9063614ec84482a51fbe42a48309117045e4dfc18480a500761abc4b89155019603348d3404f807a09f40008379009e062c2b3856900ca063c095c26f069649ac39a406584fa00040c782570726019449c81c30256051605a804d8b660134494412b9bf619f4045c1c30b66249c49491c72392022c2bc88092aee0c2c1a38cd5295a335a045c1c30b6624b44ae892910fa249c8e38145290a32ec6a386f91cbd019626e87ab0a7642240da90f9215246a40df9155248e46540329137091a1004045917327224682027c167009e05641378939007a09f40008379031e0d2c12b8393082e070c1cb812b05264a2415280ff055613247ef412b84de24e413484af02764f44002926b058e04aa027c03d09ba4ddcaba8a390f56059c49c827d000208c40c7834b04ae0e4c06d976902c201fc0e18157009d070e28f8036809f42a4027827082af00f426e818f069609f4000825702ce0e4cbb4816100fe59ec51c957501b64ddc49c83790a2a14fc13d84210b660b1c4938929120e034c02e91c710fa0cb40b2825522fe1af40ab4167807a137413e80010a7642240b381591fbe232c13790a9031e4d041a5841701fe0e5cb4b926b23420914817873d226e469483081bf0a4d059e01e84dd211214ec13e80010f5603e6aba8a39215208c40c793770696095c1c9902f01b6059c830807f01f209c20dfc3e92fc106d626e853b211206c687c918509ce46a2051ccbb196a3594648404d809a06c4047c0a317d501368e4887d2f82013404741b1925221f449391c70af645fcad68d93290a37020d4c3b9167905e6b31818e82cf178cb4b416596ba52145b441579a3e24c4691413f8696138c07f8a3882570f5402ec0d3294e01745b340d3999a332c1688cc080bb21f402e403d84fa0004132825b007901a643e952b294e308202ed52b294e3482026d5ad2f3a2dc201ec2bd007a00344798b410baa03844ff89390f0e034a01ec265069609f4000804d1682175402a858f12722054a7a87870a761d643a3839322aa00f40738181049243e439a913702561eac0f381be807b175434c815f0c2224e429d8787168242a40f6844308be118c8b99061007a03e4817809f084a10341f491a1230a563403492ea809b0af4132827d00020634026815700ba03cc07a816702ca027c09f824d29d504fe13e800101e603d40b2866b0b12465c0c093a707d604ec12f83c3247e14540bc8723036a2fe43248c80821f12642c483f908760d6a02ec1570b4e110c132834b04fa00041bc8a31021e04fc003809f0cd6091c8159197214e10f402e85a1005e097c1e1898109f603748b7919f230217ac1d8862125d5043e132804d031a043a0b3c18d015d055e0268265031a0af413e800102ae03cc07a848d015e0596298971b04be06c20abc04d04ca0d2c0c6827d0002043c246813f89320de4518815702b6169c29881c32e02097c0d492ff0e92057c2ed85b6821f0af4057c1c90b6624a48e480af169200dc59f840f2915022621e85a080b335bc6b582d11a2d0136132834b0b4e0af413e80010b1e016408780f301ea059c40a94f50eb21d1c34c815f0302013409f83db07b210c414f897c809b099415e8059021e09f4000858f069620540c0875929ea1a643a3815f0b4e03cc07a8167031a15041f483d903b2) (ReplayFast.packedGroup 6 0x4613e800100220964001825b08e656f401782dd05f6006c04f959d0cc612141e982372cc623ccb6893810132015c01280410086444c03b801f2342079489b401f8aca121433187df0fb21074b2b83cf0dfa18ec0e5401b800600bc17d82dd04fa0004008825b08e656f400f800700360d4c11b88f30a720094020902f007646843859194807707ac0f89137222e0a44935401f800600bc16e827d0002004412c825b08e60de4331848500761754012818f06a61644b318057003e0924125924704825c84386842d2c46072c23481d302fd015e1bc829b29d24b8a01dc25b04c500be13e800100220964001825b2b7a0de40c782372cc600ec0389721005e027c04c8663090a01dc03187530e860b141cf402f84fa0004001801108e6096c12c818f2cc601c4b90803b046e0d4cade837900b2001c29c821f037200bc02b82412c46138c0a781d329cd00be29c890717f2089c391802e80b309f400080030022096c12c818f2cc601c4b90803b046e0d4cade83790cc6121403187530e860b14386805903960b1c517824103a6138a02cc27d00020de400180112b7a096412d818f046e598c01d80712e42198c03188f30c860162031c3530fca185411981b92caa596c13982c51d0a1ec202cc59908e6241c2d78927238e059424286630ea61d0c162870d00ca2aca020c60d2e9a0dac28b833d06ee3162012c599120e190c2d7893310960e245fb401b84fa00041e98011802209f400080e50dbe0de4001964f2cde1fec239801b031a099c12280c88037000c4b485d50b32518413e800106f2593c07283f302e21d4c3b585a91a06063c12b82ff0066006c126824b0b5e4dbc163892702920c5c02c401184fa00041bc80030022009401dc26f06f20d4c40c92ff07ed009617d826f05ea063c1a592ff07ee032c155800502550046221800304fa00041bc801105fe00940b4966304ce081c0fd80d9063604bc151829d07d628a47978f1d1ff2029401d85f700c606aa012c00300220bfc0c74011800609f4000837900220d4c11b818d2cc601cc0fd80d90636588c152812f2b860fac33e80970082074c049802504aa190c35e873b180501ce39c801080e30d4c07980f50966035a008c27d00022244008405d865a0c8cabd402f97ee3024ba78c068023000c239827d00020de40c7805d0022039c0c481810492090c13f807300360d64152802f0fce028429c842100e100be681876b005e5f441b38b3717b2549460740a18fce14d4246807080e7000c13e800106f21d4c3e787db00e6143c2ea8033036101ce1a586b707c60ccc14b8358802301740c7834b000611cc13e800106f201cc0c58a310aba175401985b3124e24a48e380a1019e03e419682550126077400883ab28060aba07cd7592ca9033e31386fb28f2482c37087e70842106c2da40a1a39200cc68187230f9e1f6c8d4915521f2017c15d97a118c501ce02e818f0696000c13e800106f201cc05080cb065a0954049807f03b9028602e800308e61af4a3c9209019e28e429a87e70ed60282067d09f113d0286681802f0b3a5ce41d2407380ba09f4000818f0696000c23987cf0fb601cc05085d5006603e2050c37902b6028412a809303b902863ed87cf0e861d4c1968203076a5a5c39e97150c564cb41d485ee80e7000c3a1875304fa00041bc834b08e6092c31386fb014251e41f0829700e64e4c212841f08dd01ce1ac80ce80bb09f4000805d01ce03d4124827f004a4f8c143405d84fa00041bc818f0696000c2398073031628c42ae85670b2e03fc3f2920b0466595402e8273148d03fe00184730baa340c13e800106f21c8c3a98743020a017412080ff02be1ec4a1287eb0cfa14542d789271252471c8e4805f21e60d745f540ff8baa173c31b971501fd017613e800104aa0cb408e805d0c860f52082c5d524265a6407fc7eb0a2a14e40a2964680e7063c1a5800304fa00041bc80730fda1f9427e925914725a5c19682732d320952039c27d00020de40c7834b06fe000c039925904821fac07f8a3902225a5a07fc7530f6603fc29a8299052e12348a99197219a07bc8894073800611cc681827d00020de4082970300e64f8c012871304aa1af460483a117e9041600187530e4606140c7847304fa00041638105213e0c94069811f0c86166caa4835d1a41047e163837902b61684134811f0a6a1fac283850308ce10ba082c2c706f2004451c8105023f5e94246902b232a047c27d839e823f465c3a9834b0f66091407f8297270a444c0be9180820b0eec29a842f0a0e1faa07fd2ff0666047c00340cfa49a301c1688c02819755ecb4b40ada38e521462c40938cb651e43168254811f249c49991c7109600f402f904f12a601a61af8c6480cf326c63592a11941017e6079485184500f621b8c76806f00dc59694a7169100de034808e8067137428b974d17c202b459f402f997e308c1cd8bec800709f400080372b7a00f426e825b04b2063c0b4802f094a582409c803f0f560c1c03384cb257a03348b090d3207243ec019800300be467c43684870e1621441f491ad03e6024a033c25904b6063c1a9803f060e5da426e95bd0f56585cb0483792cc60fac03280670a7e247c06691a880cf09641a997692cc60fac1bc8485076e019c1e7818a80cb033cb3182592afa072c37e806480cf)))) (q (q (ReplayFast.packedGroup 6 0x51ec60840b18b3602c2064cbeb0bb22fa2062c51f17d100fe61d8c37080600fa058c00d187230dc2ec8c3081530d84052c3411252572449940a18a3a06b2018c517006102762cd809c80db15fc0364099801a322a002c0050441025e55580aa812709e4055400b822a002a047c45d140d022ea9096ee811316c4494807f90fa472403f4083aa4a2f2a03fc0b1051101ce1428283055101c6345808280d701ac73c4065867e068403240678b3a019a035ce8b00d305ac16d406786c6267a032c2e1051500de73e80371b2d018ea3d961f068901861f880e480bb27f42d84057818a416a027c8830d9500fe28f803e809b54840b6404b9a8621f44948525034a0182020d4852382250a01fc6c5060900ee99d8250806f0b4473c40318aea0b6c249936c805f0784634402d99263084aea8bea804b322c654893b1831007e1b58caa803716641024011801a322c0c18be28007000c00d827d0002004400f82bd0b32096412b802505ba063c2c69609016a08a4bbf82790b6224a449988f710960e246348c71036a31d2012c0030022006c3aa8217003609f44488000803f09f4000801b04ae57a4008401b8022000c13e8001004a56f412d89390036003413c802d05f6175401785990082007a016c01b0022000c012827d0002096c3aa818f2c1200fcbae827d0002009400d800d0022000c12d875506f2063c2c696090272132c01d82ae80370044012827d0002096c0bc803704fa00040018011004a00b42c4825b0eaa0de400d818b031e260c2b296092b36136423484610fb21f841e0870d2c2e0b1200dc02504fa0004001801106f21d5412d802d05f605e4025801b0226058403f803127d60f040c781392b365cf424d82c504a900c64c184d68037000c008802504fa00041bc875504b600b417d8179009655d43ec961700624fac1e084c72e7a0b1412a807f003500c613e800100060044012802d0fc2096c17d81790096477c3a692650ef256f42cd893901ba2fe40188579190900b612d808b0eaa013412d817900960fac016404d8b1212740998113009a1362016c58904b61d541bc802d0316260c2b281e8805b0de43aa825b02f255d402793eb009a596c089802d00fe228412a404f86f216240c783532c1204e40549623030a1364032806b0ad61c0c235403ba7d600ea026d3eb098e0aba01dd36309b100c62d88927238e010402f4025804a00c400685d50b32013c018802504f200342ea85990b6224cc4258927238e000c0088755031a582401f81df09961954bae936f00c6254c02f40318e7200c201bc40507d500c60c78025000600443aa827d00020d2c17f976900760fac02585d50b3200c42d48ad921164dbc0fe961d01ca0c640ab83f3120e034c1e08a3d02e216c406e853712520d246af403184fa0004001801105fe00ec025875506965da401b802500ae09cc018804d0b8e0f04119964b267e046c8b6404d865a0fac1bc805d1bf61ad490985cf04aa1ec43f287e70a6e55ca018c5d50b1202d4bc88161009a010c28a85650062134202ec32d07d60de42b3843b0086057c088809304aa482c3f24057acaa03e4119964a80971d541bc85a70a66209c089800707d60224123403b8eaa0f0c497813b299614dc2468d1c806f0d2c1bc826f039e0ab4155957b071d0096008800306aa553a008c0110b36000c13e8001004a56f412d825900ae018c13c802f12a60552012c011004a00342cd800304fa0004245803705ea095c15e803b04f216c4493892d1266471c4ae884b031e012c02e82dd01ca0e2435e8c6918e21b0463a405d86f20d44b11805d0ff659e400e85a905ea04d41f580432aea044412a83e50dba59f4220817710c101763a9805c809700f41c48277067a003c0348386807709f4000800304ae0bd410380110b361ecc40083a30e9e00ec0258a3b2afa19f4114911300ce23042ba85170c8e124c08c8927125224cc15491c7121a212c2fb803d096e0e2435f888d12d61cdc387977b18120b94632403b99ea16c44938933238e212c01e838905ce0cecbc1977700d100de00880250b3600ec0c7807306a609e40ef85b1006e24a4499833d001e4724425838710120d7c031902d00e101ce008800d0b36009401d818f0ef2000c13e80010ff20d543a78d8914760ba433e80670aea145c04786468077122c2cd800300760634027c279043900eeb51803381c208641dc905a804b09f400081fb0022166c00180332b7a013c01d82fb004901c662b80d118bd00de6498cb716921144610403384fa000412181fb00220034001837904ce0bfc03882790baa16c4494818d04fa00040fd8323065a00cc01b40718e9e01c2031c063184501c6191832d14fe28ec25180cb0619018e64a8a17197d01761f980e480b32d1460e952517cd013e006827d0002096c3bc804f00ae09e4020802e80af09f4000825b08f1013e6b18bef1812254c5fb40418b3216c4499884b124e471c01e95b912a6319201dc011000609f4000825b2b7a1c8c3a7803b04b200ba01dc00d0ef2166413c85b112524724bd08cbf12a631d2017cc211822003c611402580ba0044006827d0002096c3bc85992b7a0de41968323066207ec100818f2a26013c13c85b1124e24a449991c71146212c02f803d06720e241c38cf904ee1a34092401f87962fea00dc603031d) (q (ReplayFast.packedGroup 6 0x14e1be87fb06ae0c6c06c81fb24de050c029822f0cfa1abc34e86f5059e5832047c01b0dda023c01bc0f9006d023e00d859901321644baa85af125a25744318927247609f43fd831b01b20464051834300d256246e9867d01de03243648481011e27d2051c01b2eaa16642d7892d12ba218c494890d124e48ec3fd8e7d1bb2124c25b83a701910266634871b18e902465d480691745020e43e810c80e30edc5cf406f97a6012c60b405997ce012c64d402580520a3c01240578e46284202acc112a522f6a019c09117450096012802900660d0c2bc827d0036005415e8599138601a46398c9d00aa028c12c85b108b202c202ac5a902a6006c639831b02620e6461b9461003a0b2c0214033804a32ec00d8c7505da1d5c15e4025804a09f400d803318e6034c5264033804a067ca7d4025803631d465d82ed00520e2446888d311b248ec8e489050066003404997b3004900ce2d487fb293616cc1c588f30a2a14a42a380bf020e3214123843d077d00a600d818e8047000c6068c4f05a2312a00dc01b04ae00a4011800300660154147848b01c2310c606805717ad00ce014802300b2000c6278c0d189624940c68bd68053008c2d48029028e0a3c421848b001a166c0cb82ef006500c613a82b2805b020c6de40298036095c00d806f1166166c011818d01c616c449491c910fa03942d4908b07e61754b37802904fa00b401880eb081e01a4403880918fa305c391867d17a60f04ad680b5021101be0378257003501be014818d01c600d4031806f2a4a307a037d1f11352263a031d525184100a62d4827d0046018c0a3828f1086122c0a0802880c7006c12b805980462cc45a4803b85a22d12016ccfb001a17542cc85b1125221f413e802d043200c42058d648063008c02c401b800200c403785a9108601541478cf5127a1af400d802311660bbc5ef8be717c62f845e985990a2e01c2018c06f0b52210c02a828f19ea24f435e801b004600345ef8be717d22f8c5f0853b21121664249873100623f6c7ee84450e75006e13e806f069e008c1b8801b2cde0bbc01d401b80de01542d4884302d2008c00d800d01320af4031401b84fa05a40a083410af61374844853b003643444948121007221f4ad48c8881931b246ea809d0dea02d421a867d2d0e15c2037c18d01d20054000827d0b520d34103802306e2044c03780c92cde2b6484585a903fd032607185d50b3200040648341016216c4494887d23925ec40b78d43023202d408e85d913c6201c05189e9193904762cc80e3019228340048cba80df000413e85a901d20d341b887fb16662d2459687f10816058c037966f15b2039459b8b2f0ed61af413581c105c204a4a52406f802a01bc2ea411381d200542ea800104fa16a41a6802306e21fec65b87f10816270c65a966f15b2039435e811c81d3063401180e9022630d45ea8c0b124a2cca089c00101d2044c001840b004604945e9962f182e2cc468d8c150b36293407786c90332249c48c867d24760712092c00101d20b44089c0030816008c60e8be7168a058c0fb87f10046523ca95872f10f632d4a3f966f18bd03a60008c2118722fac5a4816303ee0cfcbb295232a56039c2a8859910f64dbc654947f02ba318a061cbeb1976012c64f4023831a008a037cb4913862d1a011c0232b7a59bc07286bd28c21dac12e8001024e030c0378b328187049459b8b2f02462cc2011c0232f8600342d488430a7642242f89194804756f40008023006b038c5f5844f17d1008eade800101ca1af401185d5057a424401a812f186d00d62bd8001006a113c0744035809600345a48b3f022e0e4459d40238af613742cc80b1004604cc5a38cbb0116044c1c580ef018632444948c83090a00d2099c599068215ec02589c32f662d2464f892701de030c91d8195190a027464983b7086a1aa42428ed6804704bc4e18022825f2d1c4fb8c1e825b000c59a4077801a31a4ba880c10aee54dc4a886d08033198c242874d076e14dc00c842900ee17f484b81bb1cb504ae8bf8d431b5904763b5827d186a300c5f38c5f038204740b18129917a0c7445781f50476039c85c41099bf645b429b97d881d72fac610976507ea54a40738c930a2a5d349b780610782076c26b403b81ca51842d487fb2c2619e485c96c9007503a66318c3917d630841b2826b0682058ca9580bd03ee21ec440947f115222942ab87f50fee4ab411c820d01ce03a40758193038e4dbc0d181490211049e5e98bd917aa048c5e8412593ee303c5f783bd01de0a0408e41238592047208fc5d518ea0d0c3f885c91852314c077836504d6047c63486a1024a304441a81f50245049607781f70247156411e411f8b32251448088bb023a2fda053c3370b32318c61c835f05be03bc1c08a1d11a2047c05340c38a3a030a08fc4e1109904761708902822b09ac170921a8197137430681010b3231a461f9527019500fe26e803e822709f435d90890a7629ac8d34111997e270c65e4105801e313a07fcc6b01f301a463a40dd89da301a06bc0030036034e166977281a30cdc1cc40b1986230e44e18c36815330a405889432cde309a027c927238e013c0938c7717da02a465f404f9266212c49482a718522f5461d804f1871033e6188c29187620f461b406398622f8c6528c9700c63062065cc6b17b6) (ReplayFast.packedGroup 6 0x13a050c4dd001200040028091187630a40679515001e30e2048c009012230ba04ec0090002005c61a823f1851005e0048016812300040048c29066e001461d8363011f15d42ce8a488117302ca918bd4810f00240008bd500b630ba01dcc0b17aa2994614402b96660026004802b007600241b497c112bd020e5f58d43193d016602c8cb4810339c45028cea80ff33b45028e7280770024015803a80d70064642405d98d2078c639403b807615e44ce800880770634004803b00d6017435494d1169101c641e8b4680bb002446e805c80d72cc41ce8b3880bb2ea40eb8bb8807700242ce80011672296c5a24009800a00ec5f68b4b001200a615e83288013001401d8bed16961664004952318450026002806b18ee09742cc80050012017401d8bed169600a4000962f19420d0c2bc8cb92b1216c433e8929125a21f48e488f52b5a37bc40380b502321c8caef8eb5190e0e9c28e83ff181100a600280012c5e32842bc880104fa04440148cbd1956263c08b89050626321a035c0050002002401d8bed0af20d84052838a80c30014400800d0baa16642bc8ebb010e022c68240098076001402e8cbf17da15ec0048c7706c25bfc61191bf16950026002803b17da0024611952516950026103803b00ba001465f97c319720184b988cbd17da28545a5800905790186002803b00ba2fb465f8001194204840308c7706c225ca030c58f000a5bfca7a8c230cfa08945a5405d8076014c000405b8106350a029c053000a2fb464a8b4b0b360172029c0050af615dc67e403b800200ec1a180370af20b0a01dc005197e00ec5a5803712f61a9465c403b800a000400688f30b3232542bb80d105a500de0b48005244d00c60028bec8053001465f8c5129f632f2012c0050221008e002857b0aea341200ec001185a28145ea401b800a2d2a00bcc3b000b005c00295bd0001005e001802900360014011801706ae16a40fd837b0ff65184072824d2171006e014801b002e0094190801d00621de416a8005003631142ba8a57079a016a018c0050642313419082cd0ead0096014801705d2006c0068779003a0014621857701ad007600d8005187d005e0028000802b15dc6214005800a00a2005c929076e01fa002c01b004a002c4b48779006e0a3c1d695bd2cde039435e94610ed6023c03485790b321974002827d014600c43508db50ea1002e2d4802500361fec00b858d00161de43c7800d0932091c4b78533033a550c4b385088017005c0028037002a002c2bc8025066e166400e8c1d2be2323c01d8c3500c242042d8835f1252317c8e4879101ca4f2440483f30cfa0f0404e403b86c2420200ec017000a00dc0058579066e009438d8c7d20fe0e6460a835f1816014c6074017800a002c012801b002e1de40ce86bd0076066c00e8c9a8077305c00ec19f2989005e2cc8069182e31f464d40158016001401d8b30801701ac0028025051e16a401b801b0ff6308465b84511926005c00a806b000a00dc012828f196e005c6108451192616441be833704fa1fec2cc801d187201840298c6304d60d7c16f894320fe5dd446885490a96145428e88c5190a07d41db95df09a2002c0ba833280a701843c880e527921af41f983c1013a19f42fd86f50e76258428a884b0caa1fa200ec06b006e0a3c4bd8cb6802f00941478037003602fc00b87790f1e06744bd8c3914ae0b7416f825318c5005e1478c9f006e145c03840158ef21e3c1238533033a020421d843d265a18c400b4005804a0a3c1be803704fa0af42cc8015003a56f407283ad2cde518435e85c90cba1a8c3b5808f0af200c418d875128c60012018d5bd066e006c2d8893310962704054401d802a054c15e8599004a16a401b833700a615e4048831b01b216c449489332392212c403880913821c8c33e8dfb021210ec21e83c1076e131c22982cf2c16028400e8031126d02863728c2b0c620282048c2bd0af216642d88933109602442768c0281231c6c1c482eb17f5014e0358015057a1664012828f006e09f465b805312f630e4030809080a7024c2d889331096037200ac2bd006e005403480532b7a039435e80a3967e037c6174053857a166400a80690146009401b8579066e09f464d85b1073224b40298c2e8147322438d8c9a811f029c5a44015802a0a3c047803680a72574029408fae9a01c6bba82eb180d01ae1478b48806f00944b485a9003600dc035950318e101ae012828f00360df42d487fb00d603941d694df28c21af43b5811f167101ae00d8c71006f00dc00d87790b320094147827d013201ac0308091011e01c204ec061021205cc49095df0ad61234ba24071851e01c2048c37d0b521fec1ab831b03f600740a9813107d6229c85c800b126e582c33e84650d7a5e8c28a873a80d7006c14787790b3201ac038808f98fa3042035c01b004a0a3c3bc859901321bb401b80d900d601c42bc83430b62562449389290cfa48ec8e48dfb100e10d421d872302120f04167960b0d7a02746144071803631d2035c6ed0b322ea45bc857906861b241c59589124e24a433e923b239237ec40384350e4611f408483d100e100de00d8779004a0a3c1be85a90ff60244306803700d656f407283ad29be518435e876b023d00de012828f00365d542cc85af125a257404885a904fa1bb404c808f006e))) (q (ReplayFast.packedGroup 6 0x54a460b4041801202ec01f80330032010401d97c3057a1674004800117c22f8c03e8043012a2fa2021c59d0b5e24ac42280090e6228445e8404180122cb201fc03f00661674020805b167e31aca94801d182d0106004803b0176006426e801d069e5f0c00481410066163c3fc8001165a010432582fd29ea20543ca81d105ae480422d84551b6e10ca020c00917c216742d7892b108a24a44518927238e1374004807d17d20ff45e980ed12621cc43e587c9067e0c543778073041d00fe1bf803a805f001401740338e0a00ca01dc009031d00ce019803700470af40048023000a04ac5a54037801200c2019c009000a2fb4017c05b19410066004800d19ea00642ea85990b5e24a443e802f001a1754004808300d22f8459f8a05191100be0048005018e01a40304019801233d400a859d0b5e24cc4258019066e472a00cc00919ea00542ce85af125221f40088019000200ac12d80ca80570964000401180120af40084019801233d400a859d0b5e249c8e3948500322f6459b8a0518ad00660048cf5002a16742d7892910fa000400c834f00560bf412b8d0901c208641dc8a37208641440398be08057002467a80150b3a16bc49488a310fa016400e80af043201bc0768711067e0c541098b2c8033002467a859d0b5e24a443e89272476471c019807f0102016c0248ce8802b0024029400f916a5c6ca069700801300040018037002a003c0048c4f0af200ac61f825912a63032004c00f006e0004004802f003215e412c859d0b62254c4998079181d006601780370b3a002400a8c63128623448e394af0ed6010419b82df2cc21af446c89050baa003407e8cbb04d60d8c00787f3000216c42d9854b017e14544628499003207d41bc85a728de142492d972a805f01741a18579001e005401b859d000216c449491c929f6201ca628723005e1754006825b0b2231cc63597011bce169c0038131026e091c021843d041500be49391c7001200140c6803c8057003c12d8000801300dc01d8009005615e42dd402b806e0d8c00a859d1842413c46888d9238e2414a578015006e1dac2ce85b10b6602fc28a802b13b61752015c015006e256c649800f09ba211c035832a8013003c000825b002a00242ea805d068615e401b859d000216c449491c91ffe53ec40394c501ea03cc639872311de31aa004c00f0002096c01d805d138615e401b859d0b6224a48e4802f001e00540018009182200ac639801918ce2fdc6da809f03420234805402f801e000412d802e8077000412c800f802a00dc01d803f00ce003c16f8057088e32da007c00f18c500fe01b80150b3a00fc01d82bd006e1674000800500ba15e42d8892704ae471c01e405d802a289a01dc015006e00ec02e80678006041202ec03b002a00dc02b800f196d015e19b91c5006d00ee01b859d002a00ec01fc18d03bd00ee001800104ae30fc01d831b01b20af40008373002a00dc2ce802b18ea054c098834307d65624b90867d095e5b746fd403b802a00dc2ce8003012616c449491c9007e16ec01d403f802a024c01b859d0b6224a48e4803f031a101c63a403f8006000401f8257187d00fe0008015006e167412b809918e100ee6278c4b1362310a00ac0150d4a000400a803f1d8600ea00ac03700760034479801500ae000c000805d04b2545404b89530b76303202ec001192215dc4a98259183d00561b18003107a00540764057807600dc00180570aee310c11f8c8e80af000c2dd813d189500ee01d86a50076000412d803b0012000402b825929a25454608867d00ed015e004803718d2256c49488a3001a23cc0018c3f0076000402e83150616096460880c117ee0684106404f8726186201dc18d000200ec01f82668077000c0d7800d11e6164c01b8001009e00ec6478c7112b65cc4a7a89291936544c33e8c0311461c8c15481191182095c05a8211183900ee00688f3006e16740c68c690aee00ec4ad404f809e0634638404f801a23cc0c68c73009e25fca4d404f97ee31cc05980572a2500de001800518a2019c65f8037009e2932033c0670d4a019c000803f1d8600da027c9331096013a033c00505a6001464a85770b3616c4499884b00063144027c38905d6302201fc257154100ee4938929238e48ec024402b800603fc61f4009831a002200ec257000100260028b4b167200240078b48801300145a58b3900120af45a08b31001a1a94015400980122ce400e9515167d00ae4378b44803b00145a5812d06c60cdc0474009801200145a58b47025a2d242ce83ed29f50026096818d0011005e3b98b45046a526a004c0170036002415e8b4116722d1c598800d10de2d140ea973f0955005e00d8b39167e2d1c078833705da15d40334009803601c459c40018012005c000818d000a30ec2ce802b057a022a000c0010012001400b8c3b00560af401d40018012005c0008c35000a30ec61483631862003415e8c0b209e254c00788d90aea30e44828c2f2a2a075419a85b2800300040048c29066e00140c340178012005c02780b7009e005c2cc8009000200143738c3b17aa021c5998c35063e15ec1a0808b003a0e8401f85b1184e5bfc17e8929187221f48e48883100e5ec48a887230232577c246404f831a005e26e8009000200140508091013a005c5ea8b33019e15ec1c5803b0136) (q (ReplayFast.packedGroup 6 0x14742ce85150002007c00b852f04ae319a00bc5890af6005a00fc4dd000214bc12b860c8033001c008800f00160054006801b2c5e167400c85d50af62cfc2c482b72f2900662bd851509ba5d6c00c8b3e80372d242ce80012a4614bc610825718e9001e00680150b3a002c007801100420d0c00d82bd0baa007c01280070af2167428a800917ba148c5f085b10b12126449491c90b4e201c123872308761d0407b40258a2a198c0048001223a096c5ed401f80122f4c63e8be680370d0c004851d17ba006c5f38485033e01ea00dc5790b3a002463e85bb17a600745ed400d802a1674005800f00221454004800d0baa147400d801f140a00940158218804b28142ce80090002323c10c852f04ae026200fc00f002a004428a800b001a175428e801b003e167459e975b072a1c6c5988b450cc6097488e8b38803f324c5028b48803716740048beb17be2f7450b871b17a62f9c331911d04ba2f6a00ac00f0022001400a80370082006c014857b0a2a00142cc851d06d6321c00cc589002f0edc044400b801e004428a801f0af6005c00c802500160af42ea804d0b1212640168289004f24a4526400b8af6145426e9089123e32ec2c4800b03f1009600f80170032012c28f8529057a17540128027022e1cbcb9f948f1825009e0318b48804b00240618b3f182e29aca474019801a00642ea4017803e001454c978b002e00540a885d4803f002401a40198982147c5028c90801f00ec007834f00225cc400c8027057a3424012801f001a163c40b88150cfa1c8c004802f0b3a00c4a918c0f17de045460b403182822cc45978039071900be1a0857b000a308c5a58c09017a10aa00fc027057a001400f8b410b3a00fa013c5990a2e00bc59f8a0519125bfc011402580020d3cb988515000a0bf404a8257003e190c684859d0046010c32585d10b9e1e540e887eb06b2046c04f40238a2e305ca918b3e8033000401d800f2e620044004843f004e4f6400c82bd036e02545e88bd9009e2f4a00cc43f17c5003e01d800106da0044011800f0af6006401282bd009a167415e80490932010c2c7857b0ff2145400085a70ae210ec21e85b1125221f4bd8811907de13541e181910b420fac105884f0c6a52a2012c0050a3e0334be98c6080330d040028a992f16005c00a82bd0031003e00480c5057a009c5e9833f018a01d4018826117b22fa4135948105c614a44cb800f17b9008e01d834f0ff2004428a80230b3a009415e803d0086163c024804d0d5600ca026c009039101265a095232e09010e0068b41007f548c60c403d804a00ec1a787f90022145400482610b16009c3558075006712640ae85a70ae24b5c21d87a50429009e0068be2804b008c2ce803b0022002400084dd0a3e13045f4952304ae307a011c03b0022001401b8a992f1600741a08017002a00662cd857b00325c6c08c804c803300145a095231b5d005e002851f1979004600c8017004e008c2ce80330af616bc4938929238e21f48e48025007a0074491803f0baa00442c482b700a22d1a01fc005290a017ca958b36807b16742bd85af124e471c5a48c632a52521415e8c20804b16742bd85af125224cc4258927238e0024002803f004a220c4d28055007a0af2012cc7518c60b7c4d240238032005c01d80370af60104012801d0046175400684990a66162414489290da1009e00b8019001200ec019857b0682012417e80530b3a16bc494887d239228dcbd880b50232010c00e802723ae0ee433e872300b254a402b8c1480b347248eb872310fa15ec51b800907725ec408c80b5167a015e75a81bd1281010e2ce8001169254a402140538032005c01d80330092007401185d5093214ccaa340498af6000402480250b3a16bc49491c912462d1c12b8051aa52307a012c025057a00145a58cbd1a1a308a024c57b000201042ce85af125221f451b8b49017a010e12b8c208083001465f4033807600cc00e800900022f4c05c825b17cd00ce00b802180122faa00bc0190066167400b803b2e6201042bd85af124e471c0109529003a0212020d73100122f645f497b9290100fe59c8943166d005e019859d003200ec020857b0b5e24a443e8a37002e2814a94803f2f86097460a403f8b3a54a42bd85af124e48ec8e397310b161fe4004801d00fa010c01f8c188087069c60f40178012005cbe1825d0351005eb988b470b3a16bc493923b0b161fe45a28017007e2d02020c03b0002096c00c803b2e6200cc2ce858b0ff200245f48be70b66249c8e3923b034e2f8c01fc4990b4e3ffc2b880e7086a1b142404033806e00ec00e857b000a2d2c14a8c22804700142cc8b4b2a52308a00cc0090032340c00080230b3a16bc494893310fa212c01997b11a86020c01c88832bc61c9c60b8257079100ce004801900462f840048d030b3a16bc494887d0ee2020a011c019006e00bc0118885132200142e98cbe80330024019859d007e01040218019066e0f9c4bc86ca803300cc2ce8019007e01040218009009215d40808ce32f860d9c02885b3124e471c8ab4049803200cc01f80410b3a010c15e858f0b3a16bc49488b500122f645ed8bd3069e20545e8872300c90106020805b2b7e02b44934041801216cc49391c7290a2f6201fc0330b3a00fc0208043857a00242bd85af125221f4bd88d430072) (ReplayFast.packedGroup 5 0xbc0c7802b000200340c680310046005c001801b00120964b5e80268003002c00096412226003c01f802080030034003809f0022004c018800b031a008c0078021002e000c175801b06c600144068027004a09646da80010342402a009c48d000f00340218008800b0cf44aa4003805a010400580030056008440d8049002a0014023801d05c61fec2d48247087a043c00b872f001a008c01b85f108de00640038000800b00ac01280031036012400a801700420d0c0208029004656bc4c8884b130e009c08589430039000e006881b0092005400b87f1001600bc00f80290046000c2cf833d00421cbc01b80350026009429d86bb2b5e124c2bf851b000a00f47e98985119200cc1d384352e8900d6397859f28c2010c3b58039007608ac3e5854509d1004e40d8049002a005c006800300421cbc00f80350a7e00e401d919122fa004c1ef40358016162400b800d005e00dc1db85b508d608b4743800b087a518400b881b00920054017800d0006008400c831900690066011800b01b2294400c40359036012400a800d0046000c010872f0052002c0008007003a1e6c16c87a10cbe186cb008045006a036a01bc81b00920054011800300421cbc014800b0d521a54350946100020b6401b402f801a00bc004404980360124ade802c8093009c00680ef005a00bc00580492dfe005c0158021068651843b5966f003a008c146800e809300040158021005a59bc07295bd003a518435e80270ed6048c0074043890a002a020c00d005f0634007802f0082097401fc1a1000100be01f804104ba00641a1802f000202f46f5961f2bc50046008800e808300ac010403f80165f0c00b4005800a522a01ec8e92b5d0046046801080771484008403987a2004201bc007003900d606a85fd095e05cc9cd4031806200b2019c019004204840124031801600c435280188063002cbe19254805f009c12d802d80120032015c003001900a60118015001a0bb400180208003000460d4027800230ca012c0011931008e0008c6e80430004624401f8002328a00ec00118b9006e0008cb2803300045f24017800232c200ac001195d00460008c7e801f0004600400d80022d0a005c001015500260008102800f0d7c1a183831072152c10440058a364984036400381f600060018007000a1674000812d2a4614bc606801d187d001e000800917ad00160028c510003003c008800b002a0034003801b003200042ea80170b120adc013401780020af4b17801e800358bc2ce85150a3a0004015801f002e5494609401faa4a305a000c51d0b3a14540008023002e304c4928c808003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41223 : (runProg 6 (evenMask 217) (s41223,get4 s41223 0) p41223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h40 h64 h72 h76 h79 h80 h84 h88 h103 h112 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R Z6756 u40 40),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4104 u12 12) u76 76) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,(R (R (R (R Z4947 u12 12) u76 76) u84 84) u112 112),Z1845,Z1845⟩,⟨(R u113 Z2552 113),Z5598,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3455,Z7102,(R u65 Z129 65)⟩,⟨Z1310,Z4406,Z1310,Z1310⟩,⟨(R (R u39 Z2001 39) u40 40),(R (R Z5017 u12 12) u76 76),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2742,Z5742,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3683,(R (R Z7500 u64 64) u128 128),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4671,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2230,Z5174,Z2230,Z2230⟩,⟨(R u88 Z2873 88),Z6024,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z3866,(R (R (R Z7775 u40 40) u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z4823 u72 72),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2336 45),(R (R Z5411 u84 84) u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3022,Z6512,Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3234 u64 64),(R (R Z6847 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u88 Z1132 88),Z4130,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1861,(R (R Z4964 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2589 49),Z5634,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3527,Z7143,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1348,Z4464,Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R Z5041 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2772,Z5773,Z2772,Z2772⟩⟩,⟨⟨Z478,Z3735,(R Z7580 u40 40),Z478⟩,⟨(R u93 Z1485 93),Z4712,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2250,(R Z5325 u84 84),Z2250,Z2250⟩,⟨Z2942,Z6128,Z2942,Z2942⟩⟩,⟨⟨Z894,Z3958,(R (R Z7822 u64 64) u128 128),Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4850 u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2394 45),Z5469,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3043,(R (R Z6565 u64 64) u128 128),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,Z6954,(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),(R Z4256 u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1920 u103 103),(R (R Z4981 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2639,Z5661,Z2639,Z2639⟩⟩,⟨⟨Z263,Z3582,(R Z7240 u40 40),Z263⟩,⟨Z1383,Z4528,Z1383,Z1383⟩,⟨Z2174,(R Z5073 u84 84),Z2174,Z2174⟩,⟨(R u39 Z2793 39),Z5840,(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R Z508 u76 76),Z3794,(R (R Z7632 u64 64) u128 128),(R Z508 u76 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5357 u84 84),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z2975,Z6216,Z2975,Z2975⟩⟩,⟨⟨Z941,(R Z4044 u72 72),Z941,Z941⟩,⟨Z1755,(R Z4888 u72 72),Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z5508,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3066,(R Z6616 u40 40),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3393,(R (R Z7021 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4318,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1963,(R (R Z4999 u12 12) u76 76),Z1963,Z1963⟩,⟨Z2668,Z5705,Z2668,Z2668⟩⟩,⟨⟨(R Z297 u72 72),Z3633,Z7325,(R Z297 u72 72)⟩,⟨Z1415,Z4599,Z1415,Z1415⟩,⟨Z2198,Z5126,Z2198,Z2198⟩,⟨(R Z2834 u103 103),Z5942,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3832,(R (R Z7732 u64 64) u128 128),(R Z562 u76 76)⟩,⟨(R u29 Z1555 29),(R (R Z4790 u72 72) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R Z5381 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2994,(R (R Z6400 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z991,(R (R Z4075 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1813 u103 103),(R (R Z4914 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2520 113),Z5550,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3098,Z6656,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3182 u64 64),Z6799,(R u1 Z10 1)⟩,⟨Z1102,(R (R Z4111 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1849,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z5604,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z147,Z3489,(R (R Z7106 u64 64) u128 128),Z147⟩,⟨Z1327,Z4427,Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5022 u12 12) u76 76),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2749,(R Z5746 u112 112),Z2749,Z2749⟩⟩,⟨⟨Z429,Z3697,Z7519,Z429⟩,⟨(R (R Z1465 u76 76) u84 84),Z4677,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2236,(R Z5183 u112 112),Z2236,Z2236⟩,⟨(R u88 Z2882 88),Z6040,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z3875,(R (R Z7790 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4828 u72 72),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2360 109),(R Z5426 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3028,Z6528,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),(R Z6857 u40 40),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),Z4148,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1865,(R (R Z4968 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z5639,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R (R Z7157 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1354,Z4488,Z1354,Z1354⟩,⟨Z2145,(R (R Z5045 u12 12) u76 76),Z2145,Z2145⟩,⟨Z2776,(R Z5780 u112 112),Z2776,Z2776⟩⟩,⟨⟨(R Z483 u12 12),Z3759,(R (R Z7596 u64 64) u128 128),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),Z4730,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2259,(R Z5329 u84 84),Z2259,Z2259⟩,⟨Z2952,Z6152,Z2952,Z2952⟩⟩,⟨⟨Z907,(R (R Z3988 u72 72) u84 84),(R (R Z7832 u64 64) u128 128),Z907⟩,⟨Z1723,(R Z4857 u72 72),Z1723,Z1723⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5477,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3047,Z6576,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,Z6967,(R u65 Z64 65)⟩,⟨(R u88 Z1180 88),(R Z4274 u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1934,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1934,Z1934⟩,⟨Z2646,Z5669,Z2646,Z2646⟩⟩,⟨⟨Z271,Z3594,Z7250,Z271⟩,⟨Z1400,Z4538,Z1400,Z1400⟩,⟨Z2178,(R (R Z5083 u84 84) u112 112),Z2178,Z2178⟩,⟨(R u39 Z2797 39),Z5849,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z512,Z3800,(R (R Z7704 u64 64) u128 128),Z512⟩,⟨(R u29 Z1510 29),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2300 45),(R Z5363 u84 84),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,Z6244,Z2982,Z2982⟩⟩,⟨⟨Z959,(R (R Z4052 u12 12) u76 76),Z959,Z959⟩,⟨Z1761,(R Z4900 u72 72),Z1761,Z1761⟩,⟨(R u113 Z2508 113),Z5521,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3073 u64 64),(R (R (R Z6627 u40 40) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3401,Z7059,(R u1 Z101 1)⟩,⟨Z1254,Z4336,Z1254,Z1254⟩,⟨Z1969,(R (R Z5003 u12 12) u76 76),Z1969,Z1969⟩,⟨(R Z2678 u84 84),Z5713,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z303,Z3641,Z7329,Z303⟩,⟨Z1422,Z4607,Z1422,Z1422⟩,⟨Z2210,Z5139,Z2210,Z2210⟩,⟨(R Z2838 u103 103),Z5964,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z671,Z3843,(R (R Z7740 u64 64) u128 128),Z671⟩,⟨(R u29 Z1568 29),(R (R Z4798 u72 72) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2320 109),(R (R Z5398 u84 84) u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2998,(R Z6420 u40 40),Z2998,Z2998⟩⟩,⟨⟨Z998,(R (R Z4083 u12 12) u76 76),Z998,Z998⟩,⟨Z1818,(R (R Z4918 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2524 49),Z5570,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3102,(R (R Z6672 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u128 128),Z6811,(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R (R Z4115 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1853,(R (R Z4955 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2575,Z5608,Z2575,Z2575⟩⟩,⟨⟨Z164,Z3496,Z7128,Z164⟩,⟨Z1335,Z4442,Z1335,Z1335⟩,⟨Z2083,(R (R Z5026 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2759,Z5752,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z3715,(R (R Z7538 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u29 Z1472 29),Z4683,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2240,Z5191,Z2240,Z2240⟩,⟨(R u49 Z2902 49),(R Z6072 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3879,(R Z7800 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4837 u72 72),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u109 Z2364 109),(R Z5449 u112 112),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3032,(R Z6540 u40 40),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R (R Z6873 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1148,(R Z4172 u112 112),Z1148,Z1148⟩,⟨Z1869,(R (R Z4973 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R Z5646 u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3542,Z7175,(R u65 Z239 65)⟩,⟨Z1358,Z4506,Z1358,Z1358⟩,⟨Z2152,(R (R (R Z5049 u12 12) u76 76) u112 112),Z2152,Z2152⟩,⟨Z2780,Z5787,Z2780,Z2780⟩⟩,⟨⟨Z492,Z3763,(R Z7606 u40 40),Z492⟩,⟨(R u93 Z1497 93),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2270,(R Z5336 u84 84),Z2270,Z2270⟩,⟨Z2962,Z6172,Z2962,Z2962⟩⟩,⟨⟨Z928,(R Z4004 u72 72),(R (R Z7848 u64 64) u128 128),Z928⟩,⟨Z1735,(R Z4865 u72 72),Z1735,Z1735⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5499 u112 112),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3051,(R (R Z6597 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3352,(R (R Z6991 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1190,(R Z4288 u84 84),Z1190,Z1190⟩,⟨(R Z1948 u40 40),(R (R Z4990 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2650,Z5679,Z2650,Z2650⟩⟩,⟨⟨Z283,Z3614,(R (R Z7277 u64 64) u128 128),Z283⟩,⟨Z1407,Z4547,Z1407,Z1407⟩,⟨Z2183,Z5096,Z2183,Z2183⟩,⟨Z2809,Z5857,Z2809,Z2809⟩⟩,⟨⟨(R Z536 u12 12),Z3814,(R Z7708 u40 40),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),(R Z4757 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2304 45),(R Z5372 u84 84),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2986,Z6268,Z2986,Z2986⟩⟩,⟨⟨Z980,(R (R Z4062 u12 12) u76 76),Z980,Z980⟩,⟨(R u39 Z1770 39),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2512 113),Z5532,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3081,Z6640,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3420,Z7086,(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),Z4364,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z5008 u12 12) u76 76),Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z5718,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3649,(R (R Z7361 u64 64) u128 128),(R Z321 u15 15)⟩,⟨Z1431,Z4616,Z1431,Z1431⟩,⟨Z2218,Z5153,Z2218,Z2218⟩,⟨(R (R Z2861 u40 40) u64 64),Z5992,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z696,Z3854,Z7748,Z696⟩,⟨(R u93 Z1583 93),(R Z4811 u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5403 u84 84) u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3003,Z6436,Z3003,Z3003⟩⟩,⟨⟨Z1005,(R (R Z4088 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1826,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z5583,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6692,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3209,(R (R Z6838 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u88 Z1124 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1857,(R (R Z4960 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u49 Z2579 49),Z5614,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3503,Z7139,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1343,(R Z4450 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2110 109),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2768,Z5768,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3722,(R (R Z7556 u64 64) u128 128),Z459⟩,⟨(R u29 Z1476 29),(R Z4706 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2244,(R Z5321 u84 84),Z2244,Z2244⟩,⟨(R u113 Z2928 113),Z6092,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3884,(R (R (R Z7811 u40 40) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4846 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),(R Z5459 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3037,Z6552,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3324,(R (R Z6883 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),Z4182,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z4977 u12 12) u76 76),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2617 113),Z5653,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z256,Z3572,Z7216,Z256⟩,⟨Z1369,Z4518,Z1369,Z1369⟩,⟨Z2159,(R (R Z5053 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2784,Z5800,Z2784,Z2784⟩⟩,⟨⟨Z504,Z3769,(R (R Z7622 u64 64) u128 128),Z504⟩,⟨(R u29 Z1502 29),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z5347 u84 84) u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2969,Z6200,Z2969,Z2969⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4030 u72 72) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1750,(R Z4874 u72 72),Z1750,Z1750⟩,⟨(R u49 Z2492 49),Z5503,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3056,(R Z6603 u40 40),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z87,Z3372,(R Z7011 u40 40),Z87⟩,⟨(R u88 Z1231 88),(R Z4303 u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1957,(R (R Z4995 u12 12) u76 76),Z1957,Z1957⟩,⟨Z2660,(R Z5698 u112 112),Z2660,Z2660⟩⟩,⟨⟨Z293,Z3618,Z7321,Z293⟩,⟨Z1411,Z4567,Z1411,Z1411⟩,⟨Z2187,(R Z5110 u112 112),Z2187,Z2187⟩,⟨Z2820,Z5869,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R (R Z7722 u64 64) u128 128),(R u79 Z555 79)⟩,⟨(R u93 Z1535 93),(R Z4767 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2310 45),(R (R Z5377 u84 84) u112 112),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2990,Z6284,Z2990,Z2990⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4069 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1799,(R (R Z4909 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z5540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3088,Z6648,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3428,Z7098,(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z4396,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1993 39),(R (R Z5012 u12 12) u76 76),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2720 113),Z5734,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z354,Z3675,(R (R Z7382 u64 64) u128 128),Z354⟩,⟨Z1440,Z4660,Z1440,Z1440⟩,⟨Z2223,(R Z5160 u112 112),Z2223,Z2223⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),Z6008,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z3858,(R (R Z7765 u64 64) u128 128),(R u80 Z711 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z4815 u72 72),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2332 45),(R Z5407 u84 84),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3011,Z6496,Z3011,Z3011⟩⟩,⟨⟨Z1065,(R (R Z4099 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1833,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z5591,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3179 u64 64),(R (R Z6778 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R Z4105 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2553 113),Z5599,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3456,Z7103,(R u65 Z130 65)⟩,⟨Z1321,Z4414,Z1321,Z1321⟩,⟨(R (R u39 Z2002 39) u40 40),(R (R Z5018 u12 12) u76 76),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2743,(R Z5743 u112 112),Z2743,Z2743⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3684,Z7512,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1462 u76 76),Z4672,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2231,Z5176,Z2231,Z2231⟩,⟨(R u88 Z2876 88),(R (R Z6028 u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z3868,Z7776,(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z4824 u72 72),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2337 45),(R Z5412 u84 84),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3023,Z6516,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3235 u64 64),(R Z6848 u40 40),(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),Z4132,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1862,(R (R Z4965 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z5635,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3528,(R Z7145 u40 40),Z194⟩,⟨Z1349,Z4474,Z1349,Z1349⟩,⟨Z2133,(R (R (R Z5042 u12 12) u76 76) u112 112),Z2133,Z2133⟩,⟨Z2773,Z5775,Z2773,Z2773⟩⟩,⟨⟨(R Z480 u12 12),Z3737,Z7582,(R Z480 u12 12)⟩,⟨(R u93 Z1486 93),Z4716,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,(R Z5326 u84 84),Z2253,Z2253⟩,⟨Z2946,Z6136,Z2946,Z2946⟩⟩,⟨⟨Z900,(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z7826 u64 64) u128 128),Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4852 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5472,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3044,(R (R Z6567 u64 64) u128 128),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3331,(R (R Z6958 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 Z1177 88),(R Z4260 u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1924,(R (R Z4982 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2640,Z5662,Z2640,Z2640⟩⟩,⟨⟨Z265,Z3585,Z7242,Z265⟩,⟨Z1394,Z4531,Z1394,Z1394⟩,⟨Z2175,(R Z5078 u84 84),Z2175,Z2175⟩,⟨Z2794,(R Z5843 u112 112),Z2794,Z2794⟩⟩,⟨⟨(R Z509 u76 76),Z3795,Z7690,(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),(R (R (R (R Z4746 u12 12) u72 72) u76 76) u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R (R Z5358 u84 84) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z6220,Z2976,Z2976⟩⟩,⟨⟨Z945,(R Z4048 u72 72),Z945,Z945⟩,⟨Z1756,(R (R Z4894 u72 72) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z5510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3067,(R Z6620 u40 40),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3395,Z7044,(R u1 Z92 1)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4326,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1966,(R (R Z5000 u12 12) u76 76),Z1966,Z1966⟩,⟨Z2671,Z5706,Z2671,Z2671⟩⟩,⟨⟨Z298,Z3635,Z7326,Z298⟩,⟨Z1417,(R Z4602 u112 112),Z1417,Z1417⟩,⟨Z2199,Z5131,Z2199,Z2199⟩,⟨Z2835,(R (R Z5950 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3833,(R Z7733 u40 40),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R (R (R Z4794 u72 72) u84 84) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),(R Z5383 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2995,Z6408,Z2995,Z2995⟩⟩,⟨⟨Z992,(R (R Z4078 u12 12) u76 76),Z992,Z992⟩,⟨(R Z1814 u103 103),(R (R Z4915 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2521 113),Z5552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3099 u128 128),Z6660,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3183,(R (R Z6805 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1114,(R (R Z4112 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1850,(R (R Z4952 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z5605,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z148,Z3491,Z7119,Z148⟩,⟨Z1329,Z4430,Z1329,Z1329⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z5023 u12 12) u76 76),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2750,Z5748,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3706,(R (R Z7521 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z4679,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,(R Z5184 u112 112),Z2237,Z2237⟩,⟨(R u88 Z2885 88),Z6052,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z3876,(R (R Z7795 u64 64) u128 128),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4831 u72 72),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2361 109),Z5430,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3029,(R (R Z6532 u64 64) u128 128),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3260 u128 128),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1139,Z4154,Z1139,Z1139⟩,⟨Z1866,(R (R Z4969 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z5641,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3538,(R (R Z7162 u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1355,Z4491,Z1355,Z1355⟩,⟨Z2146,(R (R Z5046 u12 12) u76 76),Z2146,Z2146⟩,⟨Z2777,Z5783,Z2777,Z2777⟩⟩,⟨⟨Z484,Z3760,(R Z7597 u40 40),Z484⟩,⟨(R u93 Z1492 93),Z4732,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2266 u12 12),(R Z5330 u84 84),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2953,Z6160,Z2953,Z2953⟩⟩,⟨⟨Z908,(R Z3992 u72 72),(R (R Z7841 u64 64) u128 128),Z908⟩,⟨Z1727,(R Z4858 u72 72),Z1727,Z1727⟩,⟨(R (R Z2456 u40 40) u64 64),Z5490,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3048,Z6580,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3339,(R (R Z6970 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u88 Z1181 88),(R Z4275 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1943,(R (R Z4987 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2647,Z5670,Z2647,Z2647⟩⟩,⟨⟨Z272,Z3595,(R Z7266 u40 40),Z272⟩,⟨Z1402,Z4539,Z1402,Z1402⟩,⟨Z2180,(R Z5084 u84 84),Z2180,Z2180⟩,⟨(R u39 Z2801 39),Z5851,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3810,(R Z7705 u40 40),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1527 93),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2301 45),(R (R Z5368 u84 84) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2983,Z6252,Z2983,Z2983⟩⟩,⟨⟨Z960,(R (R (R Z4058 u12 12) u76 76) u84 84),Z960,Z960⟩,⟨Z1762,(R Z4901 u72 72),Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z5526,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3075 u64 64),(R (R (R Z6628 u40 40) u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3412,(R Z7060 u40 40),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z4343,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R (R Z5005 u12 12) u76 76),Z1971,Z1971⟩,⟨(R Z2679 u84 84),Z5714,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z306,Z3642,Z7330,Z306⟩,⟨Z1424,Z4608,Z1424,Z1424⟩,⟨Z2211,Z5141,Z2211,Z2211⟩,⟨(R Z2839 u103 103),Z5968,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),Z3847,(R Z7741 u40 40),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R Z4799 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2322 109),(R Z5399 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2999,Z6424,Z2999,Z2999⟩⟩,⟨⟨Z999,(R (R Z4084 u12 12) u76 76),Z999,Z999⟩,⟨Z1820,(R (R Z4919 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2525 49),(R Z5577 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3103 u128 128),Z6676,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),Z6812,(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R (R Z4116 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,(R (R Z4956 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2576 49),Z5610,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3498,(R (R Z7136 u64 64) u128 128),(R Z165 u12 12)⟩,⟨Z1336,Z4443,Z1336,Z1336⟩,⟨(R u45 Z2084 45),(R (R Z5027 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2762,Z5754,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z447 65),Z3716,(R (R (R Z7545 u40 40) u64 64) u128 128),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z4687,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2241,Z5192,Z2241,Z2241⟩,⟨Z2916,Z6075,Z2916,Z2916⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3880,(R Z7801 u40 40),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4838 u72 72),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u109 Z2365 109),Z5452,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3033,Z6541,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R (R Z6877 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1161,Z4174,Z1161,Z1161⟩,⟨Z1870,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1870,Z1870⟩,⟨(R u113 Z2614 113),Z5648,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3543,Z7204,(R Z244 u77 77)⟩,⟨Z1359,Z4510,Z1359,Z1359⟩,⟨Z2156,(R (R (R Z5050 u12 12) u76 76) u112 112),Z2156,Z2156⟩,⟨Z2781,Z5788,Z2781,Z2781⟩⟩,⟨⟨Z495,Z3764,(R (R (R Z7611 u40 40) u64 64) u128 128),Z495⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2271,(R Z5337 u84 84),Z2271,Z2271⟩,⟨Z2965,Z6184,Z2965,Z2965⟩⟩,⟨⟨Z929,(R Z4006 u72 72),(R (R Z7850 u64 64) u128 128),Z929⟩,⟨Z1736,(R Z4866 u72 72),Z1736,Z1736⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5500 u112 112),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3052,(R (R Z6599 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,Z6994,(R u65 Z69 65)⟩,⟨Z1193,(R Z4292 u84 84),Z1193,Z1193⟩,⟨Z1951,(R (R Z4991 u12 12) u76 76),Z1951,Z1951⟩,⟨Z2651,Z5689,Z2651,Z2651⟩⟩,⟨⟨Z290,Z3615,(R (R Z7292 u64 64) u128 128),Z290⟩,⟨Z1408,Z4550,Z1408,Z1408⟩,⟨Z2184,(R Z5097 u112 112),Z2184,Z2184⟩,⟨Z2815,Z5859,Z2815,Z2815⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z3817,(R (R (R Z7711 u40 40) u64 64) u128 128),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1532 93),(R Z4764 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2305 45),(R Z5373 u84 84),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2987,Z6272,Z2987,Z2987⟩⟩,⟨⟨Z981,(R (R Z4064 u12 12) u76 76),Z981,Z981⟩,⟨(R u39 Z1783 39),(R (R Z4906 u12 12) u76 76),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2513 113),Z5535,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3082,Z6641,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3422,(R (R Z7094 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),Z4366,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z5009 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u113 Z2708 113),Z5721,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3651,(R (R Z7369 u64 64) u128 128),(R u79 Z340 79)⟩,⟨(R Z1437 u12 12),Z4620,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2219,Z5154,Z2219,Z2219⟩,⟨(R (R Z2863 u24 24) u40 40),Z5996,(R (R Z2863 u24 24) u40 40),(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨(R u80 Z708 80),Z3855,(R (R Z7753 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1590 93),(R Z4812 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,(R Z5404 u84 84),Z2329,Z2329⟩,⟨Z3005,Z6440,Z3005,Z3005⟩⟩,⟨⟨Z1009,(R (R Z4094 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1827,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z5584,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6696,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3211,Z6839,(R u65 Z24 65)⟩,⟨(R u88 Z1125 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1858,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1858,Z1858⟩,⟨(R u49 Z2586 49),Z5615,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3505,Z7140,(R (R Z189 u72 72) u76 76)⟩,⟨Z1344,(R Z4451 u112 112),Z1344,Z1344⟩,⟨(R u109 Z2115 109),(R (R Z5038 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2769,Z5770,Z2769,Z2769⟩⟩,⟨⟨Z465,Z3726,(R (R Z7560 u64 64) u128 128),Z465⟩,⟨(R u29 Z1477 29),(R Z4707 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2245,(R (R Z5322 u84 84) u112 112),Z2245,Z2245⟩,⟨(R u113 Z2933 113),Z6096,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3885,(R (R (R Z7814 u40 40) u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4847 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5460,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3038,Z6556,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,Z6906,(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),Z4184,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z4978 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,Z5656,Z2626,Z2626⟩⟩,⟨⟨Z258,Z3575,Z7220,Z258⟩,⟨Z1370,Z4519,Z1370,Z1370⟩,⟨Z2165,(R (R Z5054 u12 12) u76 76),Z2165,Z2165⟩,⟨Z2786,Z5801,Z2786,Z2786⟩⟩,⟨⟨Z505,Z3773,(R (R Z7626 u64 64) u128 128),Z505⟩,⟨(R u29 Z1503 29),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5348 u84 84),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2970,(R Z6204 u40 40),Z2970,Z2970⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4032 u72 72) u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1751,(R Z4885 u72 72),Z1751,Z1751⟩,⟨(R u49 Z2496 49),Z5505,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3060,(R Z6604 u40 40),Z3060,Z3060⟩⟩⟩,⟨⟨⟨Z88,Z3375,(R (R (R Z7015 u40 40) u64 64) u128 128),Z88⟩,⟨(R u88 Z1236 88),(R Z4306 u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1960,(R (R Z4996 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2662,(R Z5700 u112 112),Z2662,Z2662⟩⟩,⟨⟨(R Z294 u72 72),Z3619,Z7322,(R Z294 u72 72)⟩,⟨Z1412,Z4576,Z1412,Z1412⟩,⟨Z2188,Z5111,Z2188,Z2188⟩,⟨Z2822,Z5890,Z2822,Z2822⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R (R Z7726 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u93 Z1536 93),(R (R Z4785 u72 72) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2312 45),(R Z5378 u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6288,Z2991,Z2991⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4070 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1800,(R (R Z4910 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z5541,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3092,(R (R Z6649 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3451,(R Z7099 u40 40),(R u65 Z126 65)⟩,⟨Z1304,Z4399,Z1304,Z1304⟩,⟨(R u39 Z1996 39),(R (R Z5014 u12 12) u76 76),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2731,Z5735,Z2731,Z2731⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3677,(R (R Z7397 u64 64) u128 128),(R (R Z374 u16 16) u24 24)⟩,⟨Z1443,Z4664,Z1443,Z1443⟩,⟨Z2224,Z5163,Z2224,Z2224⟩,⟨Z2867,Z6012,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z712 80),Z3860,(R (R Z7767 u64 64) u128 128),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),(R Z4816 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2333 45),(R (R Z5408 u84 84) u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3012,Z6500,Z3012,Z3012⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4100 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R Z5593 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3180 u64 64),Z6793,(R u1 Z6 1)⟩,⟨Z1091,(R (R Z4106 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1847,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2554 113),Z5601,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z139,Z3458,Z7104,Z139⟩,⟨Z1322,Z4416,Z1322,Z1322⟩,⟨Z2068,(R (R Z5019 u12 12) u76 76),Z2068,Z2068⟩,⟨Z2745,(R Z5744 u112 112),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z408 1),Z3686,Z7513,(R u1 Z408 1)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4675 u112 112),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2233,Z5177,Z2233,Z2233⟩,⟨Z2878,Z6032,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z3873,(R (R Z7781 u64 64) u128 128),(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z4826 u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),(R Z5414 u84 84),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3024,Z6520,Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,(R (R Z6855 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),Z4134,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1863,(R (R Z4966 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z5636,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R Z7148 u40 40),(R u1 Z195 1)⟩,⟨Z1350,Z4479,Z1350,Z1350⟩,⟨Z2136,(R (R Z5043 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2774,Z5776,Z2774,Z2774⟩⟩,⟨⟨(R Z481 u12 12),Z3756,(R (R Z7587 u64 64) u128 128),(R Z481 u12 12)⟩,⟨(R u93 Z1488 93),Z4720,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2254,(R Z5327 u84 84),Z2254,Z2254⟩,⟨Z2947,Z6144,Z2947,Z2947⟩⟩,⟨⟨Z901,(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R Z7829 u64 64) u128 128),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4855 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2420 109),Z5475,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3045,(R (R Z6568 u64 64) u128 128),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,Z6960,(R u65 Z62 65)⟩,⟨(R u88 Z1178 88),(R Z4270 u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1930,(R (R Z4984 u12 12) u76 76),Z1930,Z1930⟩,⟨Z2642,Z5666,Z2642,Z2642⟩⟩,⟨⟨Z267,Z3589,Z7244,Z267⟩,⟨Z1395,(R Z4534 u112 112),Z1395,Z1395⟩,⟨Z2176,(R Z5081 u84 84),Z2176,Z2176⟩,⟨(R u39 Z2795 39),Z5847,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z510,Z3797,(R (R Z7696 u64 64) u128 128),Z510⟩,⟨(R u29 Z1508 29),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2298 45),(R Z5360 u84 84),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,Z6224,Z2978,Z2978⟩⟩,⟨⟨Z953,(R (R Z4050 u12 12) u76 76),Z953,Z953⟩,⟨Z1759,(R (R Z4896 u72 72) u112 112),Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z5516 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3068,(R Z6624 u40 40),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3397,Z7055,(R u1 Z99 1)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z4328,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1967,(R (R Z5001 u12 12) u76 76),Z1967,Z1967⟩,⟨(R Z2676 u84 84),Z5708,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3637,Z7327,(R Z299 u72 72)⟩,⟨Z1418,(R Z4603 u112 112),Z1418,Z1418⟩,⟨Z2203,(R Z5133 u112 112),Z2203,Z2203⟩,⟨(R Z2836 u103 103),Z5956,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3840,Z7734,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z4795 u72 72) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),(R Z5386 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2996,Z6412,Z2996,Z2996⟩⟩,⟨⟨Z993,(R (R Z4079 u12 12) u76 76),Z993,Z993⟩,⟨Z1815,(R (R (R Z4916 u12 12) u76 76) u112 112),Z1815,Z1815⟩,⟨Z2522,(R Z5554 u112 112),Z2522,Z2522⟩,⟨(R Z3100 u128 128),Z6664,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3201,Z6807,(R u1 Z16 1)⟩,⟨(R Z1116 u24 24),(R (R Z4113 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,(R (R Z4953 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2558 113),Z5606,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z160,Z3493,(R Z7120 u40 40),Z160⟩,⟨Z1330,Z4434,Z1330,Z1330⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z5024 u12 12) u76 76) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2754,Z5750,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z3708,Z7524,(R u65 Z440 65)⟩,⟨(R u29 Z1470 29),Z4680,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2238,(R Z5185 u112 112),Z2238,Z2238⟩,⟨(R Z2887 u128 128),Z6060,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z3877,(R Z7797 u40 40),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u80 Z1638 80),(R Z4835 u72 72),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2362 109),Z5433,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3030,Z6533,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3261 u128 128),Z6863,(R u65 Z34 65)⟩,⟨Z1140,Z4156,Z1140,Z1140⟩,⟨Z1867,(R (R Z4970 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R Z5643 u112 112),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3539,(R (R Z7169 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1356,(R Z4494 u112 112),Z1356,Z1356⟩,⟨Z2150,(R (R (R Z5047 u12 12) u76 76) u112 112),Z2150,Z2150⟩,⟨Z2778,Z5785,Z2778,Z2778⟩⟩,⟨⟨(R Z485 u12 12),Z3761,(R (R Z7604 u64 64) u128 128),(R Z485 u12 12)⟩,⟨(R u93 Z1493 93),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2267 u12 12),(R Z5334 u84 84),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2958,Z6164,Z2958,Z2958⟩⟩,⟨⟨Z926,(R Z3996 u72 72),(R (R Z7842 u64 64) u128 128),Z926⟩,⟨Z1733,(R Z4861 u72 72),Z1733,Z1733⟩,⟨(R (R Z2457 u16 16) u40 40),Z5493,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3049,Z6592,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3341,(R Z6984 u40 40),(R u65 Z66 65)⟩,⟨(R u88 Z1184 88),(R Z4276 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1945 u40 40),(R (R Z4988 u12 12) u76 76),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2648,Z5671,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3596,(R (R (R Z7271 u40 40) u64 64) u128 128),Z281⟩,⟨Z1403,Z4543,Z1403,Z1403⟩,⟨Z2181,(R Z5086 u84 84),Z2181,Z2181⟩,⟨(R u39 Z2803 39),Z5852,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3811,(R Z7706 u40 40),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1528 93),(R Z4753 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),(R Z5369 u84 84),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,Z6256,Z2984,Z2984⟩⟩,⟨⟨Z962,(R (R (R Z4059 u12 12) u76 76) u84 84),Z962,Z962⟩,⟨Z1763,(R Z4902 u72 72),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R Z5527 u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3078 u64 64),Z6632,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3413,(R (R Z7067 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u29 Z1273 29),Z4344,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z1972,(R (R Z5006 u12 12) u76 76),Z1972,Z1972⟩,⟨(R Z2680 u84 84),Z5715,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u39 Z307 39),Z3644,(R (R Z7331 u64 64) u128 128),(R u39 Z307 39)⟩,⟨Z1426,Z4611,Z1426,Z1426⟩,⟨Z2212,Z5144,Z2212,Z2212⟩,⟨Z2840,Z5980,Z2840,Z2840⟩⟩,⟨⟨(R Z694 u16 16),Z3848,(R Z7742 u40 40),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R Z4804 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2323 109),(R Z5400 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3000,Z6428,Z3000,Z3000⟩⟩,⟨⟨Z1003,(R (R Z4086 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1821,(R (R Z4920 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2526 49),(R Z5579 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3104 u128 128),Z6680,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u128 128),(R (R Z6817 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R (R Z4117 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1855,(R (R Z4957 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u49 Z2577 49),Z5611,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3500,(R Z7137 u40 40),(R Z166 u12 12)⟩,⟨Z1341,Z4444,Z1341,Z1341⟩,⟨(R u45 Z2096 45),(R (R Z5028 u12 12) u76 76),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2763,Z5757,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z452 65),Z3718,Z7546,(R u65 Z452 65)⟩,⟨(R u29 Z1474 29),(R Z4696 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2242,(R Z5317 u84 84),Z2242,Z2242⟩,⟨(R u113 Z2921 113),Z6076,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3881,(R (R (R Z7802 u40 40) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R Z4842 u72 72),Z1659,Z1659⟩,⟨(R Z2381 u112 112),Z5454,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3034,Z6544,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R (R Z6880 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1167,Z4176,Z1167,Z1167⟩,⟨Z1871,(R (R Z4975 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z5651,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,Z3564,Z7210,Z247⟩,⟨Z1360,Z4513,Z1360,Z1360⟩,⟨Z2157,(R (R Z5051 u12 12) u76 76),Z2157,Z2157⟩,⟨Z2782,(R Z5797 u112 112),Z2782,Z2782⟩⟩,⟨⟨Z502,Z3765,Z7612,Z502⟩,⟨Z1500,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1500,Z1500⟩,⟨Z2276,(R Z5339 u84 84),Z2276,Z2276⟩,⟨Z2967,Z6192,Z2967,Z2967⟩⟩,⟨⟨(R Z930 u84 84),(R Z4024 u72 72),(R (R Z7852 u64 64) u128 128),(R Z930 u84 84)⟩,⟨Z1737,(R Z4867 u72 72),Z1737,Z1737⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5501 u112 112),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3054,(R (R Z6600 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3357,(R (R Z7000 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1200,(R (R Z4294 u84 84) u112 112),Z1200,Z1200⟩,⟨Z1953,(R (R Z4992 u12 12) u76 76),Z1953,Z1953⟩,⟨Z2652,Z5690,Z2652,Z2652⟩⟩,⟨⟨Z291,Z3616,Z7307,Z291⟩,⟨Z1409,Z4565,Z1409,Z1409⟩,⟨Z2185,Z5099,Z2185,Z2185⟩,⟨Z2817,Z5860,Z2817,Z2817⟩⟩,⟨⟨(R u79 Z550 79),Z3818,(R (R Z7717 u64 64) u128 128),(R u79 Z550 79)⟩,⟨(R u93 Z1533 93),(R Z4765 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2306 45),(R Z5375 u84 84),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2988,Z6276,Z2988,Z2988⟩⟩,⟨⟨Z982,(R (R Z4066 u12 12) u76 76),Z982,Z982⟩,⟨(R u39 Z1784 39),(R (R Z4907 u12 12) u76 76),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2514 113),(R Z5537 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3086,Z6643,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3424,Z7096,(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z4374,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R (R Z5010 u12 12) u76 76),Z1976,Z1976⟩,⟨(R u113 Z2713 113),Z5722,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3656,(R Z7370 u40 40),(R u79 Z343 79)⟩,⟨(R Z1438 u12 12),(R Z4655 u112 112),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2220,Z5158,Z2220,Z2220⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z6000 u40 40),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z709 80),Z3856,(R (R Z7758 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4813 u72 72),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2330 45),(R Z5405 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,Z6444,Z3006,Z3006⟩⟩,⟨⟨Z1042,(R (R Z4095 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1828,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z5587,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3232 u64 64),(R Z6840 u40 40),(R u65 Z25 65)⟩,⟨Z1127,(R Z4126 u84 84),Z1127,Z1127⟩,⟨Z1859,(R (R Z4962 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2587 49),Z5616,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3506,Z7141,(R (R Z191 u76 76) u84 84)⟩,⟨Z1345,(R Z4452 u112 112),Z1345,Z1345⟩,⟨(R u109 Z2116 109),(R (R Z5039 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2770,Z5771,Z2770,Z2770⟩⟩,⟨⟨Z466,Z3729,(R (R Z7563 u64 64) u128 128),Z466⟩,⟨(R u29 Z1483 29),(R Z4708 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2247,(R Z5323 u84 84),Z2247,Z2247⟩,⟨(R u113 Z2934 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3886,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2385 45),Z5464,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3041,Z6560,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,Z6910,(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z4188,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R (R Z4979 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R Z5658 u112 112),Z2628,Z2628⟩⟩,⟨⟨Z261,Z3577,(R (R Z7226 u64 64) u128 128),Z261⟩,⟨Z1380,Z4520,Z1380,Z1380⟩,⟨Z2166,(R (R Z5055 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2787,Z5804,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u76 76),Z3774,(R (R Z7629 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2292 u76 76),(R Z5351 u84 84),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2972,Z6208,Z2972,Z2972⟩⟩,⟨⟨Z934,(R Z4036 u72 72),Z934,Z934⟩,⟨Z1752,(R Z4886 u72 72),Z1752,Z1752⟩,⟨(R u49 Z2497 49),Z5506,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3061,(R Z6608 u40 40),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3382,Z7017,(R u1 Z89 1)⟩,⟨(R u88 Z1242 88),(R Z4310 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1961,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1961,Z1961⟩,⟨Z2665,Z5702,Z2665,Z2665⟩⟩,⟨⟨(R Z295 u72 72),Z3620,Z7323,(R Z295 u72 72)⟩,⟨Z1413,Z4595,Z1413,Z1413⟩,⟨Z2189,Z5114,Z2189,Z2189⟩,⟨Z2828,Z5902,Z2828,Z2828⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R (R Z7729 u64 64) u128 128),(R u79 Z557 79)⟩,⟨Z1553,(R (R Z4787 u72 72) u84 84),Z1553,Z1553⟩,⟨(R u109 Z2313 109),(R Z5379 u84 84),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2992,(R (R Z6292 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4071 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1811,(R (R Z4911 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z5547,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3093,(R (R Z6651 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3452,Z7100,(R u65 Z127 65)⟩,⟨Z1307,(R Z4402 u112 112),Z1307,Z1307⟩,⟨(R (R u39 Z1998 39) u40 40),(R (R Z5015 u12 12) u76 76),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2734,Z5736,Z2734,Z2734⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3679,Z7490,(R (R Z375 u16 16) u40 40)⟩,⟨Z1446,Z4667,Z1446,Z1446⟩,⟨Z2225,Z5164,Z2225,Z2225⟩,⟨(R u88 Z2870 88),Z6016,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z714,Z3861,(R Z7769 u40 40),Z714⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z4819 u72 72),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2334 45),(R (R Z5409 u84 84) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,(R Z6504 u40 40),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4102 u12 12) u76 76) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2550 113),Z5595,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6723 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3181 u64 64),Z6795,(R u1 Z9 1)⟩,⟨Z1095,(R (R Z4108 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1848,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2555 113),(R Z5603 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z141,Z3488,Z7105,Z141⟩,⟨Z1323,Z4418,Z1323,Z1323⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5020 u12 12) u76 76),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2748,(R Z5745 u112 112),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z415 1),Z3688,Z7515,(R u1 Z415 1)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4676 u112 112),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2235,Z5180,Z2235,Z2235⟩,⟨(R u88 Z2879 88),Z6036,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z3874,(R (R Z7786 u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4827 u72 72),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2339 45),(R Z5416 u84 84),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3026,Z6524,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3258 u128 128),(R Z6856 u40 40),(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),Z4136,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1864,(R (R Z4967 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z5637,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R (R (R Z7151 u40 40) u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1353,Z4487,Z1353,Z1353⟩,⟨Z2144,(R (R Z5044 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2775,Z5778,Z2775,Z2775⟩⟩,⟨⟨(R Z482 u12 12),Z3758,(R Z7589 u40 40),(R Z482 u12 12)⟩,⟨(R u93 Z1489 93),Z4724,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2256,(R Z5328 u84 84),Z2256,Z2256⟩,⟨Z2949,Z6148,Z2949,Z2949⟩⟩,⟨⟨Z906,(R Z3978 u72 72),(R (R Z7831 u64 64) u128 128),Z906⟩,⟨Z1712,(R Z4856 u72 72),Z1712,Z1712⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5476 u112 112),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3046,(R Z6572 u40 40),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R Z6963 u40 40),(R u65 Z63 65)⟩,⟨(R u88 Z1179 88),(R Z4273 u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1931,(R (R Z4985 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2644,Z5668,Z2644,Z2644⟩⟩,⟨⟨Z268,Z3591,(R (R Z7247 u64 64) u128 128),Z268⟩,⟨Z1396,(R Z4535 u112 112),Z1396,Z1396⟩,⟨Z2177,(R Z5082 u84 84),Z2177,Z2177⟩,⟨Z2796,Z5848,Z2796,Z2796⟩⟩,⟨⟨(R Z511 u76 76),Z3799,Z7702,(R Z511 u76 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2299 45),(R Z5361 u84 84),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R (R Z6232 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z954,(R (R Z4051 u12 12) u76 76),Z954,Z954⟩,⟨Z1760,(R Z4898 u72 72),Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z5518,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3072,(R (R (R Z6625 u40 40) u64 64) u128 128),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3399,Z7058,(R u1 Z100 1)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z4334,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1968,(R (R Z5002 u12 12) u76 76),Z1968,Z1968⟩,⟨(R Z2677 u84 84),Z5710,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z300,Z3639,Z7328,Z300⟩,⟨Z1420,(R Z4604 u112 112),Z1420,Z1420⟩,⟨Z2209,Z5138,Z2209,Z2209⟩,⟨(R Z2837 u103 103),Z5960,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3842,Z7735,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),(R (R Z4797 u72 72) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2319 109),(R Z5397 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2997,Z6416,Z2997,Z2997⟩⟩,⟨⟨Z997,(R (R Z4080 u12 12) u76 76),Z997,Z997⟩,⟨(R Z1817 u103 103),(R (R Z4917 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2523 49),(R Z5567 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3101 u128 128),Z6668,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3202,(R Z6810 u40 40),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R (R Z4114 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1852,(R (R Z4954 u12 12) u76 76),Z1852,Z1852⟩,⟨Z2574,Z5607,Z2574,Z2574⟩⟩,⟨⟨(R Z163 u12 12),Z3495,(R (R Z7127 u64 64) u128 128),(R Z163 u12 12)⟩,⟨Z1332,Z4435,Z1332,Z1332⟩,⟨(R (R Z2082 u72 72) u112 112),(R (R Z5025 u12 12) u76 76),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2757,Z5751,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z441 65),Z3710,(R (R Z7530 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z4681,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2239,(R Z5186 u112 112),Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6068,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),Z3878,(R Z7798 u40 40),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4836 u72 72),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u109 Z2363 109),(R Z5438 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3031,Z6536,Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z35,Z3263,(R (R Z6868 u64 64) u128 128),Z35⟩,⟨Z1146,Z4164,Z1146,Z1146⟩,⟨Z1868,(R (R Z4972 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2612 113),(R Z5645 u112 112),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R (R Z7171 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1357,Z4498,Z1357,Z1357⟩,⟨Z2151,(R (R (R Z5048 u12 12) u76 76) u112 112),Z2151,Z2151⟩,⟨Z2779,Z5786,Z2779,Z2779⟩⟩,⟨⟨Z491,Z3762,(R Z7605 u40 40),Z491⟩,⟨(R u93 Z1495 93),(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u12 12),(R (R Z5335 u84 84) u112 112),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2959,(R (R Z6168 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z927,(R Z4000 u72 72),(R (R Z7847 u64 64) u128 128),Z927⟩,⟨Z1734,(R Z4864 u72 72),Z1734,Z1734⟩,⟨(R (R Z2458 u16 16) u64 64),Z5498,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3050,Z6596,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3351,Z6990,(R u65 Z67 65)⟩,⟨Z1186,(R Z4278 u84 84),Z1186,Z1186⟩,⟨(R Z1946 u40 40),(R (R Z4989 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2649,Z5677,Z2649,Z2649⟩⟩,⟨⟨Z282,Z3613,Z7273,Z282⟩,⟨Z1406,Z4546,Z1406,Z1406⟩,⟨Z2182,Z5088,Z2182,Z2182⟩,⟨(R u39 Z2807 39),(R Z5856 u112 112),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),Z3813,(R Z7707 u40 40),(R (R Z535 u12 12) u15 15)⟩,⟨(R u93 Z1530 93),(R Z4754 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2303 45),(R Z5370 u84 84),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,(R Z6264 u40 40),Z2985,Z2985⟩⟩,⟨⟨Z979,(R (R (R Z4060 u12 12) u76 76) u84 84),Z979,Z979⟩,⟨Z1765,(R Z4903 u72 72),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z5531,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3080,Z6636,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3417,Z7082,(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),Z4356,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1973,Z1973⟩,⟨Z2681,Z5716,Z2681,Z2681⟩⟩,⟨⟨(R u39 Z310 39),Z3647,(R (R Z7352 u64 64) u128 128),(R u39 Z310 39)⟩,⟨Z1428,Z4612,Z1428,Z1428⟩,⟨Z2217,Z5146,Z2217,Z2217⟩,⟨Z2841,Z5988,Z2841,Z2841⟩⟩,⟨⟨(R Z695 u16 16),Z3849,(R (R (R Z7747 u40 40) u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z4810 u72 72),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2325 109),(R Z5401 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3002,Z6432,Z3002,Z3002⟩⟩,⟨⟨Z1004,(R (R Z4087 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1822,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2527 49),(R Z5580 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3105,(R (R Z6688 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u128 128),(R Z6831 u40 40),(R u65 Z22 65)⟩,⟨(R u88 Z1122 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1856,(R (R Z4959 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z5613,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3501,Z7138,(R Z167 u12 12)⟩,⟨Z1342,Z4447,Z1342,Z1342⟩,⟨Z2107,(R (R Z5036 u12 12) u76 76),Z2107,Z2107⟩,⟨Z2764,Z5760,Z2764,Z2764⟩⟩,⟨⟨(R Z455 u77 77),Z3719,(R (R Z7551 u64 64) u128 128),(R Z455 u77 77)⟩,⟨(R u29 Z1475 29),(R Z4703 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2243,(R Z5320 u84 84),Z2243,Z2243⟩,⟨(R u113 Z2927 113),Z6080,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3882,(R (R (R Z7807 u40 40) u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4845 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,Z5457,Z2382,Z2382⟩,⟨Z3035,Z6548,Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R (R Z6882 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),Z4180,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z4976 u12 12) u76 76),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),Z5652,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z249,Z3566,(R (R Z7214 u64 64) u128 128),Z249⟩,⟨Z1368,Z4515,Z1368,Z1368⟩,⟨Z2158,(R (R Z5052 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2783,Z5798,Z2783,Z2783⟩⟩,⟨⟨Z503,Z3767,(R (R Z7617 u64 64) u128 128),Z503⟩,⟨(R u29 Z1501 29),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2282,(R Z5342 u84 84),Z2282,Z2282⟩,⟨Z2968,Z6196,Z2968,Z2968⟩⟩,⟨⟨(R Z931 u84 84),(R Z4027 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,(R Z4869 u72 72),Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z5502 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3055,(R Z6601 u40 40),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3359,(R Z7009 u40 40),(R u65 Z71 65)⟩,⟨(R u88 Z1229 88),(R Z4302 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1956,(R (R Z4993 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2659,Z5695,Z2659,Z2659⟩⟩,⟨⟨Z292,Z3617,(R (R Z7319 u64 64) u128 128),Z292⟩,⟨Z1410,Z4566,Z1410,Z1410⟩,⟨Z2186,Z5101,Z2186,Z2186⟩,⟨Z2818,(R Z5868 u112 112),Z2818,Z2818⟩⟩,⟨⟨(R u79 Z551 79),Z3823,Z7719,(R u79 Z551 79)⟩,⟨(R u93 Z1534 93),(R Z4766 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2307 45),(R Z5376 u84 84),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2989,Z6280,Z2989,Z2989⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4068 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R (R Z4908 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z5539,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3087,Z6644,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,Z7097,(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z4378,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1990 39),(R (R Z5011 u12 12) u76 76),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2719 113),Z5724,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3672,(R (R (R Z7376 u40 40) u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1439 u12 12),(R Z4656 u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2222,Z5159,Z2222,Z2222⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6004,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u80 Z710 80),Z3857,(R (R Z7762 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u93 Z1592 93),(R Z4814 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),(R Z5406 u84 84),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,(R (R Z6448 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4096 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z5588,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6704,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3233 u64 64),Z6842,(R u65 Z26 65)⟩,⟨Z1128,(R Z4128 u84 84),Z1128,Z1128⟩,⟨Z1860,(R (R Z4963 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2588 49),Z5621,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3517,Z7142,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z4458,Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z5040 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2771,Z5772,Z2771,Z2771⟩⟩,⟨⟨Z476,Z3733,(R (R Z7565 u64 64) u128 128),Z476⟩,⟨(R u93 Z1484 93),Z4709,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2248,(R Z5324 u84 84),Z2248,Z2248⟩,⟨(R u113 Z2939 113),Z6120,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z883,Z3946,(R (R (R Z7817 u40 40) u64 64) u128 128),Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4849 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5466,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3042,Z6564,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z6948,(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),(R Z4254 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z4980 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2633,Z5660,Z2633,Z2633⟩⟩,⟨⟨Z262,Z3581,Z7239,Z262⟩,⟨Z1382,Z4527,Z1382,Z1382⟩,⟨Z2171,(R (R Z5056 u12 12) u76 76),Z2171,Z2171⟩,⟨Z2792,(R Z5808 u112 112),Z2792,Z2792⟩⟩,⟨⟨(R Z507 u76 76),Z3793,(R (R Z7631 u64 64) u128 128),(R Z507 u76 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5353 u84 84),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2973,Z6212,Z2973,Z2973⟩⟩,⟨⟨Z936,(R Z4040 u72 72),Z936,Z936⟩,⟨Z1753,(R Z4887 u72 72),Z1753,Z1753⟩,⟨(R u49 Z2499 49),Z5507,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3062,(R Z6612 u40 40),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3385,Z7019,(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4311 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1962,(R (R Z4998 u12 12) u76 76),Z1962,Z1962⟩,⟨Z2666,Z5703,Z2666,Z2666⟩⟩,⟨⟨(R Z296 u72 72),Z3632,(R Z7324 u40 40),(R Z296 u72 72)⟩,⟨Z1414,Z4596,Z1414,Z1414⟩,⟨Z2197,(R Z5122 u112 112),Z2197,Z2197⟩,⟨Z2831,Z5926,Z2831,Z2831⟩⟩,⟨⟨Z558,Z3830,(R (R Z7731 u64 64) u128 128),Z558⟩,⟨(R u29 Z1554 29),(R (R Z4788 u72 72) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),(R Z5380 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,Z6360,Z2993,Z2993⟩⟩,⟨⟨Z988,(R (R Z4072 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1812 u103 103),(R (R Z4912 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z5549,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3094,(R (R Z6652 u64 64) u128 128),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3454,Z7101,(R u65 Z128 65)⟩,⟨Z1309,(R Z4404 u112 112),Z1309,Z1309⟩,⟨(R (R u39 Z1999 39) u40 40),(R (R (R Z5016 u12 12) u76 76) u112 112),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2736,Z5737,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3680,Z7494,(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1452,Z4668,Z1452,Z1452⟩,⟨Z2229,(R Z5173 u112 112),Z2229,Z2229⟩,⟨Z2872,Z6020,Z2872,Z2872⟩⟩,⟨⟨(R Z722 u77 77),Z3863,(R Z7770 u40 40),(R Z722 u77 77)⟩,⟨Z1606,(R Z4822 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2335 45),(R (R Z5410 u84 84) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3021,Z6508,Z3021,Z3021⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4103 u12 12) u76 76) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1844 u40 40),(R (R (R Z4946 u12 12) u76 76) u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2551 113),Z5596,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41223 ok41223)
