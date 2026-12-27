import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s28351 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080950779504255006) (lf 90117) (lf 90117)) (node (lf 12953460909) (lf 109962840309806) (lf 12953460909) (lf 12953460909)) (node (lf 133055269994707) (lf 137998239596558) (lf 133055269994707) (lf 133055269994707)) (node (lf 7986913395) (lf 7969885233938512265236) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 1144001175226662928) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1008906378532208694) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 1130500274633703462) (lf 778323) (lf 778323)) (node (lf 69826975227967) (lf 8707836077074692112432) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12953313437) (lf 7895990175650529263644) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 9371954907919625748556) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1130537660177088582) (lf 942183) (lf 942183)) (lf 3326247)) (node (node (lf 59926672416781) (lf 8265105202209998159902) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286921) (lf 1130493675550572552) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930605) (lf 8781713103371979554824) (lf 68727060930605) (lf 68727060930605)) (lf 3228003))) (node (node (node (lf 1630345) (lf 954868679756505152) (lf 1630345) (lf 1630345)) (node (lf 64325255864341) (lf 123156980039726) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1130511268542185492) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 7969822184643240591382) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691241495) (lf 1080959575597105168) (lf 3691241495) (lf 3691241495)) (node (lf 94905178124558540946620442) (lf 139650191573046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 828759096714264624) (lf 1728667) (lf 1728667)) (node (lf 16175079617) (lf 9076770962947600744504) (lf 16175079617) (lf 16175079617))) (node (node (lf 10773348927598900822020) (lf 954848888547295260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 1144037459110920270) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 138005084799080) (lf 7852630117) (lf 7852630117)) (lf 3359035)) (node (node (lf 8707709976289488486540) (lf 7896017206044386557996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15705145547) (lf 1071941932593037320) (lf 15705145547) (lf 15705145547)) (node (lf 139104127590605) (lf 7305739392490930634764) (lf 139104127590605) (lf 139104127590605)) (lf 3309941))) (node (node (node (lf 42333143965709) (lf 116553870327875) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 105565196386356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748167) (lf 1130511268676403222) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975162423) (lf 8781442902787499622436) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3825377289) (lf 12885426192) (lf 3825377289) (lf 3825377289)) (node (lf 9224227824150015983770) (lf 131954281152576) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 1107982275759226928) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 9076861042636729712710) (lf 3547567) (lf 3547567))) (node (node (lf 1892519) (lf 9371954881531346681884) (lf 1892519) (lf 1892519)) (node (lf 125908377247941) (lf 9372026969911710318676) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 6789041405042750504968) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 131403519221931) (lf 112161729380396) (lf 131403519221931) (lf 131403519221931)) (node (lf 7449731143) (lf 882790748511567884) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 6493992582353198022670) (lf 69826438291535) (lf 69826438291535)) (lf 3359103))) (node (node (node (lf 9961448981879765196810) (lf 810733698323546128) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93694038668630720082395158) (lf 9298167918430513791028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288983) (lf 1130504672546062372) (lf 6510288983) (lf 6510288983)) (node (lf 1144050110474928310) (lf 7969822193439333613606) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10537312397) (lf 14227767312) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 131954818023496) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 1130522266879852612) (lf 8523603999) (lf 8523603999)) (lf 3490077)) (node (node (lf 101166211170440) (lf 9371729702649489375262) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933166964805) (lf 139654083887216) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800420) (lf 7305739390291907379208) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3539285)) (node (node (lf 35737416622097) (lf 9298167914032467279916) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096333) (lf 675618011243266062) (lf 7584096333) (lf 7584096333)) (node (lf 1144045712696983726) (lf 7969885230639977381902) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 116553870237712)))) (node (node (node (node (lf 872488965) (lf 864785690951942188) (lf 872488965) (lf 872488965)) (node (lf 1080969475564880044) (lf 963865983540903982) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327135043605) (lf 1130534357884059662) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 6125057705276382412822) (lf 16443662547) (lf 16443662547))) (node (node (lf 3557007381) (lf 954857684640038928) (lf 3557007381) (lf 3557007381)) (node (lf 4362543157) (lf 8265105215404137693238) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 891803996086911014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783983) (lf 1062946276331290672) (lf 17114783983) (lf 17114783983))) (node (node (lf 12886196380) (lf 98966515908636) (lf 12886196380) (lf 12886196380)) (node (lf 12819292319) (lf 963886874261880910) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 138003205652568) (lf 1892581) (lf 1892581)) (lf 3359023)) (node (node (lf 90673421238059478307651596) (lf 123155906297886) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 110514274869385) (lf 1130500272620437512) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 6493893502061884063756) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3211625))) (node (node (node (lf 1368215) (lf 1135012667535679552) (lf 1368215) (lf 1368215)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 137998642249748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 972859989864153110) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47832447049751) (lf 98961281417232) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548443) (lf 112163071557696) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 891809493645049904) (lf 6510321749) (lf 6510321749)) (node (lf 139654084690112) (lf 7969885260326791331908) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 125906229502117) (lf 10469621788) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581233) (lf 16912449614) (lf 1581233) (lf 1581233)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517)) (lf 3506491)) (node (node (lf 26941189316623) (lf 7896026213243641315372) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1130538755527983112) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 9076626823570268815372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277175))) (node (node (node (lf 112711552966797) (lf 639043) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 9371846808334429126708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 85222218334230) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086115580952630) (lf 9076626836764408348708) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1261038683465875464) (lf 963880277192015888) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389140541) (lf 112163608428616) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 1130522266074546232) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 8781713147352444665944) (lf 3293449) (lf 3293449))) (node (node (lf 12416508069) (lf 9372080982320913285148) (lf 12416508069) (lf 12416508069)) (node (lf 125358554316997) (lf 123159664394326) (lf 125358554316997) (lf 125358554316997)) (node (lf 7449927719) (lf 7969660047360073564168) (lf 7449927719) (lf 7449927719)) (lf 3211591)) (node (node (lf 131403384971431) (lf 11543363628) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1130522263121756172) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 7969732108252646506510) (lf 140203907735787) (lf 140203907735787)) (lf 3473791))) (node (node (node (lf 9346855575561) (lf 954848888546885648) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730988573316399126) (lf 9372026952319524274228) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510288969) (lf 1130512369127571492) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 1062940778773151782) (lf 1040507) (lf 1040507))) (node (node (lf 14832345229) (lf 15033171984) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351)) (lf 3440927)) (node (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 129752774959212) (lf 7047028807) (lf 7047028807)) (node (lf 1621357445551784008) (lf 7969876220142187741192) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3359067)) (node (node (lf 62126769446957) (lf 139649520484396) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510157841) (lf 1130493675953225742) (lf 6510157841) (lf 6510157841)) (node (lf 62129856946225) (lf 8781623034677966864398) (lf 62129856946225) (lf 62129856946225)) (lf 548880)))) (node (node (node (node (lf 2483134469) (lf 12080021539) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 1135002771931119662) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 1130485979774369812) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 7305649325995941199894) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371454885892) (lf 1144008871808172048) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 9371909859828724056118) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 137999850209318) (lf 2056413) (lf 2056413)) (node (lf 17114833121) (lf 7969876246530466807864) (lf 17114833121) (lf 17114833121))) (node (node (lf 15033958556) (lf 100066027552796) (lf 15033958556) (lf 15033958556)) (node (lf 17114325151) (lf 1135023662652096590) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 1130534362850115672) (lf 1990887) (lf 1990887)) (lf 3244337)) (node (node (lf 97318390243469) (lf 138549069316126) (lf 97318390243469) (lf 97318390243469)) (node (lf 972888033719779464) (lf 891797947497889800) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104127639757) (lf 6125057699778824273932) (lf 139104127639757) (lf 139104127639757)) (lf 3178861))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (node (lf 134702591025331) (lf 7896026217641687826484) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 1130537656821645332) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 6494001601647080685604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429905047) (lf 900819985864507408) (lf 14429905047) (lf 14429905047)) (node (lf 1564827) (lf 1135012667535769664) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 96767425970224) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 1062957271447568452) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912193109418018) (lf 116558702215196) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 680003) (lf 9298122900026426048596) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1108015258960576620) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 61026049810471) (lf 9371810775139363586092) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 698140415009931276) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 9076861010750892507148) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3219847))) (node (node (node (lf 112161730035853) (lf 14362001475) (lf 112161730035853) (lf 112161730035853)) (node (lf 31339772698647) (lf 963869282075787316) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1071941933532561430) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 8707755005684329529380) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 13690830864) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 13422411848) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 1071957876786708536) (lf 6510338127) (lf 6510338127)) (node (lf 3244303) (lf 1108015258624950376) (lf 3244303) (lf 3244303))) (node (node (lf 12416508041) (lf 8264916051025648255006) (lf 12416508041) (lf 12416508041)) (node (lf 12027736550504451858498) (lf 139652339056726) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577847527) (lf 8707538817509052563464) (lf 16577847527) (lf 16577847527)) (lf 3244363)) (node (node (lf 8781442908838841073806) (lf 116559775957036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5302231057) (lf 1071941932861472780) (lf 5302231057) (lf 5302231057)) (node (lf 140203907735727) (lf 9002749776382260445198) (lf 140203907735727) (lf 140203907735727)) (lf 86865915133968))) (node (node (node (lf 1140973577) (lf 1144000075715018768) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418967) (lf 105565330604086) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687700) (lf 1062939682415673380) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056427) (lf 8707691961886615994416) (lf 2056427) (lf 2056427))) (node (node (lf 10551960965571011592206) (lf 1144046255204073488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523358271) (lf 1080976068271784012) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 972886381565771846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195173)) (node (node (lf 15772000427) (lf 7896125284738862252062) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 891787499989942280) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 11216124835161333678096) (lf 7084369475098456277038) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716463577138528272) (lf 1130500273023090702) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584194665) (lf 6125057704176870785044) (lf 7584194665) (lf 7584194665)) (lf 954848888547205148)))) (node (node (node (node (lf 4630814725) (lf 1144014369366499382) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 8855401021365870575662) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 1130494775867523092) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415221) (lf 7305703369191469744150) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 116560313417877) (lf 95662746484752) (lf 116560313417877) (lf 116560313417877)) (node (lf 499755) (lf 9371954895824997842998) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1130534359494672422) (lf 2056415) (lf 2056415)) (node (lf 17114603713) (lf 9076689898154307928120) (lf 17114603713) (lf 17114603713))) (node (node (lf 417827) (lf 7896125283639350624284) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 1144031961552699470) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 138004547862632) (lf 7315726437) (lf 7315726437)) (lf 3424565)) (node (node (lf 130303739076749) (lf 8264925065921484406828) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746287240) (lf 85221278810120) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507057823917) (lf 6789194529629104635916) (lf 132507057823917) (lf 132507057823917)) (lf 3211631))) (node (node (node (lf 1006739467) (lf 963882476215304259) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 9297978767246163886132) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1130494776001740822) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 5972877333) (lf 1144014369366392848) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 8855446067257749012544) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 1071953478740197424) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 8781623065464292442182) (lf 3416479) (lf 3416479))) (node (node (lf 1433767) (lf 117658213859356) (lf 1433767) (lf 1433767)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 5239505895649074839560) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522881)) (node (node (lf 91277957880799342247591950) (lf 109962706092076) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 990904631520952460) (lf 1130494775330652172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574799) (lf 7305586271203111387150) (lf 69826572574799) (lf 69826572574799)) (lf 3441021))) (node (node (node (lf 43432789811215) (lf 1144046255204073539) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 8855401024664405458996) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 747687708499165220) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050111280365782) (lf 8781623046772594769956) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1286173) (lf 131948912164880) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 117661166649416) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 1130538758749208632) (lf 8523604055) (lf 8523604055)) (lf 3375389)) (node (node (lf 12416589961) (lf 7895990176750040891422) (lf 12416589961) (lf 12416589961)) (node (lf 15503909063) (lf 138553498501216) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 7305703361494888349704) (lf 16577781927) (lf 16577781927)) (lf 3244369)) (node (node (lf 1450033) (lf 117659287601196) (lf 1450033) (lf 1450033)) (node (lf 7584096335) (lf 1107970729880502284) (lf 7584096335) (lf 7584096335)) (node (lf 9372026984762366017710) (lf 8781442890692871716878) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 105557613084688))) (node (node (node (lf 3288473613) (lf 864777994168942608) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 7896125297933001785398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1098968479434702884) (lf 778333) (lf 778333)) (node (lf 14020088513050138345532) (lf 7969876242132420296752) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12819095703) (lf 7895918118056491204636) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 117661435084876) (lf 4228243487) (lf 4228243487)) (node (lf 1843417) (lf 1062958374113345606) (lf 1843417) (lf 1843417)) (lf 3211559)) (node (node (lf 59926403964965) (lf 1080950779504345118) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333745221) (lf 1130484879457419272) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 8781623031379431981064) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 132503030849709) (lf 8265006131814288850990) (lf 132503030849709) (lf 132503030849709)) (node (lf 102158438002440724053245970) (lf 891797947900542990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 8781442893991406600212) (lf 16175194349) (lf 16175194349)) (lf 1144000075715338268))))) (node (node (node (node (node (lf 548869) (lf 10603487262) (lf 548869) (lf 548869)) (node (lf 16174686381) (lf 9371846805035894243374) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1062934733740933134) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 972858890352525332) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 783720896249823248) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558581) (lf 1080963973643878454) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 1130504672680280102) (lf 1007711) (lf 1007711)) (node (lf 14093884496544902529118) (lf 8781623053369664536624) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15100797085) (lf 8264925057125391384604) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 131955086458956) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 1107994370387132486) (lf 843843) (lf 843843)) (lf 3375405)) (node (node (lf 59926403915789) (lf 8855401012569777553438) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 747682759421771784) (lf 7047028745) (lf 7047028745)) (node (lf 62129722466349) (lf 9003074032256896827400) (lf 62129722466349) (lf 62129722466349)) (lf 3260771))) (node (node (node (lf 1237135) (lf 963875879145463872) (lf 1237135) (lf 1237135)) (node (lf 64324987297813) (lf 9298167915131978907694) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1130512368053829652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 9076626829067826954262) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5838725143) (lf 11677319184) (lf 5838725143) (lf 5838725143)) (node (lf 1564861) (lf 900825483825446976) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1130504673351368752) (lf 2056395) (lf 2056395)) (node (lf 139654890127584) (lf 1107986671322595384) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 12148121765) (lf 963856087936253980) (lf 12148121765) (lf 12148121765)) (node (lf 12953526449) (lf 16107044942) (lf 12953526449) (lf 12953526449)) (node (lf 7315693637) (lf 135250333057128) (lf 7315693637) (lf 7315693637)) (lf 3391803)) (node (node (lf 8707709974640019669132) (lf 8264952087519248678956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 7969822179145682452492) (lf 139104127590573) (lf 139104127590573)) (lf 3342709))) (node (node (node (lf 42334217707533) (lf 117653516173379) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 900818886755680308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415315) (lf 891797948437413910) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975031351) (lf 9002803831672416895012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972860937) (lf 1135012667535654928) (lf 5972860937) (lf 5972860937)) (node (lf 4362575925) (lf 138551351017536) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1130538758212337712) (lf 14832804045) (lf 14832804045)) (node (lf 3178761) (lf 1062968266563846232) (lf 3178761) (lf 3178761))) (node (node (lf 12282355879) (lf 131951865233436) (lf 12282355879) (lf 12282355879)) (node (lf 116561924391109) (lf 138552693194836) (lf 116561924391109) (lf 116561924391109)) (node (lf 7047274535) (lf 7969633025762309292040) (lf 7047274535) (lf 7047274535)) (lf 3293509)) (node (node (lf 105015240155303) (lf 954857684640317484) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302181903) (lf 891797947766325260) (lf 5302181903) (lf 5302181903)) (node (lf 69826438291503) (lf 6789140487533087719438) (lf 69826438291503) (lf 69826438291503)) (lf 3383707))) (node (node (node (lf 9961593105863934074890) (lf 864776894657298448) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 93696104730989123407855638) (lf 9371954894725486215220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 882795697320525860) (lf 5973401673) (lf 5973401673)) (node (lf 9372058511608756486326) (lf 972868785957175334) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12684861589) (lf 1135023662652096528) (lf 12684861589) (lf 12684861589)) (node (lf 12684992669) (lf 9298239987019668127816) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 107762542248004) (lf 15101321431) (lf 15101321431)) (lf 3522845)) (node (node (lf 101166882275464) (lf 98966650126366) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729259987013) (lf 139654889193596) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 7969822176946659196936) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359063)) (node (node (lf 62126769446959) (lf 9371954890327439704108) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510190609) (lf 698140415144149006) (lf 6510190609) (lf 6510190609)) (node (lf 1974385) (lf 891790798524825614) (lf 1974385) (lf 1974385)) (lf 117653516083216)))) (node (node (node (node (lf 1409359877) (lf 11543085091) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1008901980485697582) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 1098963530759962638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 6493992586751244533782) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 1008900880973791248) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719541) (lf 8855401025763917086774) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 1071953475720249392) (lf 17114718399) (lf 17114718399))) (node (node (lf 15033680028) (lf 9371756723147742019612) (lf 15033680028) (lf 15033680028)) (node (lf 17114325175) (lf 1008922871206674510) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1062968269717995608) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 90673421238057828838834188) (lf 9298167906335885885470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125705) (lf 1130504670667014152) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 6789041407241773760524) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3228009))) (node (node (node (lf 1630359) (lf 1144019866924638272) (lf 1630359) (lf 1630359)) (node (lf 93091568007182266614972436) (lf 139649654702126) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9003002017000365523092) (lf 1062934734143586324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 1062931982680129558) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 954862082686615568) (lf 12282224791) (lf 12282224791)) (node (lf 2056381) (lf 954868679756595264) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 1130512369932877872) (lf 8389402717) (lf 8389402717)) (node (lf 138554573062336) (lf 891820485338775620) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 125356406571173) (lf 1134992876326469660) (lf 125356406571173) (lf 125356406571173)) (node (lf 565315) (lf 17046683726) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1099008061853302892) (lf 6778560549) (lf 6778560549)) (lf 3522875)) (node (node (lf 61026184060967) (lf 100067101294636) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 698136016963354636) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 7969876222341210996748) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342711))) (node (node (node (lf 11544002701) (lf 139646433083459) (lf 11544002701) (lf 11544002701)) (node (lf 9002857885867424645268) (lf 7896125296833490157620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 137998776467478) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 7305793448880598712356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1261056277933637652) (lf 1080973869248479248) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 4094074925) (lf 963880277192065096) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 138001058168888) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 9076861052532334362712) (lf 3326217) (lf 3326217))) (node (node (lf 11208532105) (lf 6420241643651337650206) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 6493929528659879837704) (lf 7986798663) (lf 7986798663)) (lf 3227975)) (node (node (lf 131403384938639) (lf 1135001672419491884) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 85221547245580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090799) (lf 738668411193950222) (lf 132507192090799) (lf 132507192090799)) (lf 3506559))) (node (node (node (lf 26939175854093) (lf 1080949679992307728) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802102669491) (lf 138550545711156) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 1130522264732368932) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 9076861025044543668262) (lf 2072827) (lf 2072827))) (node (node (lf 8117414155484147122316) (lf 1135030259721961488) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 9372081006510169096264) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (lf 3473695)) (node (node (lf 7181017131) (lf 900806792127774750) (lf 7181017131) (lf 7181017131)) (node (lf 4899528713) (lf 138004682096667) (lf 4899528713) (lf 4899528713)) (node (lf 7449976939) (lf 882780300735184904) (lf 7449976939) (lf 7449976939)) (lf 3391835)) (node (node (lf 62125695672337) (lf 9372080991117006307372) (lf 62125695672337) (lf 62125695672337)) (node (lf 7583899665) (lf 747682759824424974) (lf 7583899665) (lf 7583899665)) (node (lf 7584211049) (lf 9076770939857856561166) (lf 7584211049) (lf 7584211049)) (lf 139646432993296)))) (node (node (node (node (lf 4630618117) (lf 12080144436) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 1144009971320078382) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 738675560972320788) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 738672809240461334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 810743593928343568) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565532897460) (lf 8855446061760190873654) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810587) (lf 1062940781927301158) (lf 1810587) (lf 1810587)) (node (lf 17114833089) (lf 882806689014251576) (lf 17114833089) (lf 17114833089))) (node (node (lf 303139) (lf 7822284264148849655836) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1144030862041055310) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1130537661385048152) (lf 1990891) (lf 1990891)) (lf 3277107)) (node (node (lf 130304007577765) (lf 139648580960286) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514207752328) (lf 1130512367248523272) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104127639725) (lf 6493992581253686394892) (lf 139104127639725) (lf 139104127639725)) (lf 3195245))) (node (node (node (lf 4899086345) (lf 1135017065582231619) (lf 4899086345) (lf 4899086345)) (node (lf 99517816152213) (lf 8264961099116549947444) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 1130538756333289492) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 6789149506826970382372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117659959279767) (lf 100060793061392) (lf 117659959279767) (lf 117659959279767)) (node (lf 2056383) (lf 8265096213702441074752) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 138000521297968) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9076861041537218084932) (lf 3219847) (lf 3219847))) (node (node (lf 1324114368627269666) (lf 9298113862040845713436) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1613893) (lf 9371909876321398472788) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1130537662861443182) (lf 16443547845) (lf 16443547845)) (lf 3440961)) (node (node (lf 34637770711055) (lf 7527172396562072010796) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 738675560435449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007367613317292) (lf 6051198666989325418510) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3375485))) (node (node (node (lf 112161730035853) (lf 15033172035) (lf 112161730035853) (lf 112161730035853)) (node (lf 65424767508519) (lf 1008905279020580916) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 1130534358420930582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 8781541981979301953572) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 253979) (lf 116553870327824) (lf 253979) (lf 253979)) (node (lf 8389107757) (lf 1135017065582280776) (lf 8389107757) (lf 8389107757)) (node (lf 8523620447) (lf 1130534360702631992) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 9076870070726705397868) (lf 3457297) (lf 3457297))) (node (node (lf 12416589989) (lf 94568603549726) (lf 12416589989) (lf 12416589989)) (node (lf 12027736550504854511682) (lf 131956428636256) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 7969741112153366380552) (lf 16040911047) (lf 16040911047)) (lf 3457359)) (node (node (lf 8781505959783715651726) (lf 9298113870836938735660) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510207049) (lf 1130534357749841932) (lf 6510207049) (lf 6510207049)) (node (lf 140203773485231) (lf 9076536752677232869390) (lf 140203773485231) (lf 140203773485231)) (lf 94562496643088))) (node (node (node (lf 3288473615) (lf 774706000279355408) (lf 3288473615) (lf 3288473615)) (node (lf 135801968320663) (lf 9371810780636921724982) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311374647496) (lf 1130533259848810532) (lf 119311374647496) (lf 119311374647496)) (node (lf 2072701) (lf 8781478938181588418608) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 16912449552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 13690847308) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (lf 3309861)) (node (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 5973286981) (lf 639585915689353224) (lf 5973286981) (lf 5973286981)) (node (lf 16040943819) (lf 8707754990291166740488) (lf 16040943819) (lf 16040943819)) (lf 3408225)) (node (node (lf 11216124835161333661712) (lf 8264961095818015064110) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473472743178256) (lf 1130504671069667342) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 62129722695729) (lf 7305649324896429572116) (lf 62129722695729) (lf 62129722695729)) (lf 1080949679992627228)))) (node (node (node (node (lf 1171593) (lf 900825483422752832) (lf 1171593) (lf 1171593)) (node (lf 64324987412517) (lf 117659421818926) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 1130500273425743892) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 7969786155846221561878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14228553877) (lf 954858784151683088) (lf 14228553877) (lf 14228553877)) (node (lf 516147) (lf 131953610063926) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 16980517089) (lf 972878681561825336) (lf 16980517089) (lf 16980517089))) (node (node (lf 1351717) (lf 8265060165114212745244) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 1080987063388209230) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 130852286480488) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 137997836943368) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091597) (lf 7969786150348663422988) (lf 139104396091597) (lf 139104396091597)) (lf 3285391))) (node (node (node (lf 1155085) (lf 1080976068271767619) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 9371765743541136310324) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 792718756635082774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260759) (lf 7305703376888051138596) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3825393673) (lf 900825483422728208) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 123158187999296) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1130534360165761072) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 9076770970644182138950) (lf 3449251) (lf 3449251))) (node (node (lf 15503581351) (lf 9371909845535072895004) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 9371954912317672259668) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 91277957943850287122169870) (lf 9371846803936382615596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 792718755963994124) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574767) (lf 7969669057857863204878) (lf 69826572574767) (lf 69826572574767)) (lf 3473789))) (node (node (node (lf 43433863553039) (lf 16912449603) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633258007) (lf 117659824472116) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 1130494776941264932) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365750) (lf 1062939679261524004) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10478020865789331144716) (lf 638992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 9371909869724328706120) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 891820488761327684) (lf 6376054815) (lf 6376054815)) (lf 3391773)) (node (node (lf 828759099600830600) (lf 8264925058224903012382) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 126458200129735) (lf 139653010145376) (lf 126458200129735) (lf 126458200129735)) (node (lf 15503777959) (lf 7969786148149640167432) (lf 15503777959) (lf 15503777959)) (lf 3277139)) (node (node (lf 35737416622125) (lf 9371909854331165917228) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510206993) (lf 1130538755796418572) (lf 6510206993) (lf 6510206993)) (node (lf 1080995317913796782) (lf 7305739393590442262542) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 112155286855696))) (node (node (node (lf 3288473609) (lf 900806791724777488) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8265060179407863906358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130537657895387172) (lf 761939) (lf 761939)) (node (lf 16980549869) (lf 7969885249331675054128) (lf 16980549869) (lf 16980549869))) (node (node (lf 12819095695) (lf 8264916049926136627228) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 9371909871923351961676) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 1130533262130511942) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 26941055082509) (lf 10603839518) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 698140414741495816) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478797) (lf 9076770936559321677832) (lf 68726792478797) (lf 68726792478797)) (lf 3539297)) (node (node (lf 12953460911) (lf 105564793733166) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 1130512367651176462) (lf 14430150867) (lf 14430150867)) (node (lf 16175194289) (lf 9002803822876323872788) (lf 16175194289) (lf 16175194289)) (lf 864777994370547742))))) (node (node (node (node (node (lf 548883) (lf 10603749406) (lf 548883) (lf 548883)) (node (lf 132504104607917) (lf 7896125293534955274286) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327403610181) (lf 1130533258372415502) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 1062930883168501780) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220629) (lf 810742494416699408) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 12214452278) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 882796796832153638) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 9002983982254581809200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15101075615) (lf 95667980976156) (lf 15101075615) (lf 15101075615)) (node (lf 17114341567) (lf 138552156323916) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1130538759688732742) (lf 942147) (lf 942147)) (lf 3391789)) (node (node (lf 90671650296583557193433100) (lf 117658348077086) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 1130494775062216712) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429613) (lf 9076861008551869251592) (lf 68726792429613) (lf 68726792429613)) (lf 3342691))) (node (node (node (lf 1368207) (lf 1080969471201927232) (lf 1368207) (lf 1368207)) (node (lf 93089501971846011145191444) (lf 9371954891426951331886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 1130522263658627092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 7969885235038023893014) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838921751) (lf 1135002771930857488) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 109964048269376) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 882802294390292528) (lf 1663131) (lf 1663131)) (node (lf 139654890127552) (lf 9076861034940148318264) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 15369347237) (lf 1008892084881047580) (lf 15369347237) (lf 15369347237)) (node (lf 12953526449) (lf 1135039055815114830) (lf 12953526449) (lf 12953526449)) (node (lf 7315693605) (lf 138005219033192) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315497029) (lf 1130537656016338952) (lf 7315497029) (lf 7315497029)) (node (lf 130307497500845) (lf 828739304229896204) (lf 130307497500845) (lf 130307497500845)) (lf 3162487))) (node (node (node (lf 42334217805837) (lf 131948912164931) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 7896107282434980642868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1130512368188047382) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798732086116386258998) (lf 9076590807967389319204) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 5973155861) (lf 1144019866924613648) (lf 5973155861) (lf 5973155861)) (node (lf 4362575917) (lf 139650862661696) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 1130511270958104632) (lf 16980353237) (lf 16980353237)) (node (lf 3211529) (lf 1071975465952804952) (lf 3211529) (lf 3211529))) (node (node (lf 127005875364007) (lf 138548935098396) (lf 127005875364007) (lf 127005875364007)) (node (lf 125358017413317) (lf 139652204838996) (lf 125358017413317) (lf 125358017413317)) (node (lf 7986864231) (lf 8707502788712033533960) (lf 7986864231) (lf 7986864231)) (lf 3342661)) (node (node (lf 131403519221927) (lf 963864884029276204) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 1130512367516958732) (lf 7449731087) (lf 7449731087)) (node (lf 69826438094895) (lf 7231862345302922264590) (lf 69826438094895) (lf 69826438094895)) (lf 3408255))) (node (node (node (lf 11745353871) (lf 900805692213133328) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 131953475846196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288981) (lf 1130511269615927332) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 8707836071577133973542) (lf 2056315) (lf 2056315))) (node (node (lf 14832345237) (lf 1144030862041055248) (lf 14832345237) (lf 14832345237)) (node (lf 16980091053) (lf 9372026963314640552008) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 138001863475268) (lf 17114603743) (lf 17114603743)) (lf 3359007)) (node (node (lf 101166882259080) (lf 8264961087021922041886) (lf 101166882259080) (lf 101166882259080)) (node (lf 40136939708425) (lf 137997836312584) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621353597059760200) (lf 9076626821371245559816) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424599)) (node (node (lf 62125695688721) (lf 131952938975276) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583932433) (lf 1130485979371716622) (lf 7583932433) (lf 7583932433)) (node (lf 62129856946281) (lf 9076689875064563744782) (lf 62129856946281) (lf 62129856946281)) (lf 131948911812624)))) (node (node (node (node (lf 2483101701) (lf 11543273516) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 1080959575597367342) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1107970730014720014) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 6789140491931134230550) (lf 16577880275) (lf 16577880275))) (node (node (lf 5704687637) (lf 11543085072) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 117659958689846) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 1130522264866586662) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 8781713125362212110384) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123158188507292) (lf 7822239228152575868956) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 1080980466318344270) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130533263338471512) (lf 1990885) (lf 1990885)) (lf 3506479)) (node (node (lf 95119232770189) (lf 9371954882630858309662) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 882790748243132424) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873101) (lf 6051207673089068548108) (lf 132507057873101) (lf 132507057873101)) (lf 3309929))) (node (node (node (lf 1630375) (lf 109956397858883) (lf 1630375) (lf 1630375)) (node (lf 93091568025198314593222676) (lf 7084369478396991160372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 1130533258775068692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980628) (lf 1107967979624923158) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429708439) (lf 12080021520) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1008911876090347584) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 972874286937866288) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 972885278631592004) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1144052852273938510) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 61026184060943) (lf 8265006130714777223212) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 698139315498287116) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855504637150434525356) (lf 7969885229540465754124) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3449251))) (node (node (node (lf 13691486349) (lf 14227767363) (lf 13691486349) (lf 13691486349)) (node (lf 1499191) (lf 112162266251316) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1062934734277804054) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 7969885242734605287460) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261056277933621256) (lf 13422362640) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4094074909) (lf 1008916274136858696) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1062950677531951160) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 9076870059731589120088) (lf 3195149) (lf 3195149))) (node (node (lf 12416589991) (lf 7084324430306089467934) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 7969669054559328321544) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 7010555477762724118670) (lf 8265096202707324796972) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510207053) (lf 137998105378828) (lf 6510207053) (lf 6510207053)) (node (lf 140203907735783) (lf 8707601871202370748430) (lf 140203907735783) (lf 140203907735783)) (lf 3539327))) (node (node (node (lf 1140973581) (lf 10469212176) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 139650057355316) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441764553) (lf 90170356203556) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089211) (lf 7231952435987167510576) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 1144037459110920208) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 963882476215320652) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 1130537660042870852) (lf 17114587295) (lf 17114587295)) (lf 3490079)) (node (node (lf 7181033515) (lf 7896107270340352737310) (lf 7181033515) (lf 7181033515)) (node (lf 57730333745223) (lf 138005084799003) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235)) (lf 3440987)) (node (node (lf 62126769446929) (lf 8264952088618760306734) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096273) (lf 1130494775464869902) (lf 7584096273) (lf 7584096273)) (node (lf 62129856913457) (lf 9076861011850404134926) (lf 62129856913457) (lf 62129856913457)) (lf 864776894858919964)))) (node (node (node (node (lf 2483200005) (lf 1144013269854871604) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 116559910174766) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 1130493676355878932) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 8707601875600417259542) (lf 2007157) (lf 2007157))) (node (node (lf 12080873621) (lf 819750793317302288) (lf 12080873621) (lf 12080873621)) (node (lf 516157) (lf 123157516910646) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1130533259983028262) (lf 1827027) (lf 1827027)) (node (lf 17114734817) (lf 7969885253729721565240) (lf 17114734817) (lf 17114734817))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 1080981565829988430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 133056612319460) (lf 1130538760896692312) (lf 133056612319460) (lf 133056612319460)) (lf 3375413)) (node (node (lf 130304812916909) (lf 7379481350381815316524) (lf 130304812916909) (lf 130304812916909)) (node (lf 972888033719779464) (lf 972862740790706184) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130307900154029) (lf 6789140486433576091660) (lf 130307900154029) (lf 130307900154029)) (lf 3244397))) (node (node (node (lf 1188989885118226436) (lf 1144024264971190339) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702322573477) (lf 8855256909476329340980) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254295) (lf 1130493676490096662) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 7305658340891777351716) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675913) (lf 12214255632) (lf 1543675913) (lf 1543675913)) (node (lf 1466539) (lf 116561118134336) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 1062946279485440048) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 972886378143219782) (lf 3318163) (lf 3318163))) (node (node (lf 1324114369164140578) (lf 9371900838335818137628) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 97926681115943860034904130) (lf 8855446078252865290324) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130538762373087342) (lf 16443547813) (lf 16443547813)) (lf 3473729)) (node (node (lf 61026049777679) (lf 900814488709169196) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 6493920524759159963662) (lf 1957999) (lf 1957999)) (lf 3391869))) (node (node (node (lf 1171471) (lf 16107044899) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 12080234548) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 1130537656955863062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 972867686445547556) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286299) (lf 117653516173328) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 1144024264971239496) (lf 8389107741) (lf 8389107741)) (node (lf 6510338079) (lf 1098979471933243419) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 9076897092324469669996) (lf 3178773) (lf 3178773))) (node (node (lf 11879620745) (lf 7084333437505344225310) (lf 11879620745) (lf 11879620745)) (node (lf 127008023060679) (lf 9298240000213807661152) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 8707610875103090622472) (lf 16040911015) (lf 16040911015)) (lf 3490127)) (node (node (lf 8781505959783715618958) (lf 9371900847131911159852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583948873) (lf 1098963530625744908) (lf 7583948873) (lf 7583948873)) (node (lf 140203773452463) (lf 6789194530728616263694) (lf 140203773452463) (lf 140203773452463)) (lf 95662008287248))) (node (node (node (lf 26939175837705) (lf 783713199668314128) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 900819986267308086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 1071946881670430756) (lf 123159866687688) (lf 123159866687688)) (node (lf 14020088513050675347516) (lf 9002839867066505691184) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960982613777399822) (lf 17046683664) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 8265096220299510841420) (lf 4228309023) (lf 4228309023)) (node (lf 15101321433) (lf 108862053875782) (lf 15101321433) (lf 15101321433)) (lf 3326245)) (node (node (lf 128654538801323) (lf 963857187447881758) (lf 128654538801323) (lf 128654538801323)) (node (lf 7047028805) (lf 698136016694919176) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 972852293282758664) (lf 15772246187) (lf 15772246187)) (lf 3440993)) (node (node (lf 11879702701) (lf 100067235512366) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 882790748645785614) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 6789194534027151147028) (lf 7584194609) (lf 7584194609)) (lf 10469531676)))) (node (node (node (node (lf 1237129) (lf 918839882200670272) (lf 1237129) (lf 1237129)) (node (lf 31339638464533) (lf 9371909855430677545006) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1130504671472320532) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724904574675183108148) (lf 9076590800270807924758) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 116560313417877) (lf 963865983540641808) (lf 116560313417877) (lf 116560313417877)) (node (lf 516139) (lf 9372026953419035902006) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1130538757541249062) (lf 1728715) (lf 1728715)) (node (lf 16980517057) (lf 8707836081472738623544) (lf 16980517057) (lf 16980517057))) (node (node (lf 10773348927599370608674) (lf 112160655638556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1441187619047669808) (lf 15033172046) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 138004682096744) (lf 7047258181) (lf 7047258181)) (lf 3424567)) (node (node (lf 8707709976289488486564) (lf 9371729710346070769708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291179273090748661770) (lf 1062934733338279944) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091565) (lf 8707655913298387664908) (lf 139104396091565) (lf 139104396091565)) (lf 3482023))) (node (node (node (lf 24740957888523) (lf 13690830915) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 1130500273559961622) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826975260727) (lf 7969786163542802956324) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5972877321) (lf 954868679756480528) (lf 5972877321) (lf 5972877321)) (node (lf 2056363) (lf 9298167925027583557696) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 1098975076504469552) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 1071965570348154950) (lf 3482023) (lf 3482023))) (node (node (lf 1499303) (lf 8855446047466539712540) (lf 1499303) (lf 1499303)) (node (lf 125907840344261) (lf 131955623329876) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 6789032397843495747592) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 91277957943850287122137102) (lf 8265060173910305767468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472097464460) (lf 828747552983023628) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856700463) (lf 9076473702282449567758) (lf 62129856700463) (lf 62129856700463)) (lf 3506557))) (node (node (node (lf 43433863536651) (lf 17046683715) (lf 43433863536651) (lf 43433863536651)) (node (lf 65425170161703) (lf 9371909858729212428340) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348821) (lf 792723704772952100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280234678) (lf 9076861023945032040484) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10478164998020038606868) (lf 138546787237904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 8855446071655795523656) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 1130512371275055172) (lf 8523604047) (lf 8523604047)) (lf 3440925)) (node (node (lf 101166882275492) (lf 8855220868584682405918) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646665) (lf 9372081019704308629600) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 792708308187611144) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391829)) (node (node (lf 26941189365777) (lf 8855446056262632734764) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583948817) (lf 666610811988508686) (lf 7583948817) (lf 7583948817)) (node (lf 1144046262788374702) (lf 7969822180245194080270) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 5234778128))) (node (node (node (lf 10035244958226898321416) (lf 86866653331472) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9076653869361651826838) (lf 954863182198456374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007709) (lf 1130538757407031332) (lf 1007709) (lf 1007709)) (node (lf 9335178535360133824700) (lf 9076689893756261417008) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579343) (lf 94568469331996) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 8855446073854818779212) (lf 8523341855) (lf 8523341855)) (node (lf 876645) (lf 1071965573368102982) (lf 876645) (lf 876645)) (lf 3260711)) (node (node (lf 59926672416805) (lf 1144001175227056158) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 1130485978969063432) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 1062924286098735112) (lf 68726792478765) (lf 68726792478765)) (lf 3162467)) (node (node (lf 16174686383) (lf 9371810776238875213870) (lf 16174686383) (lf 16174686383)) (node (lf 16309199059) (lf 1130522263255973902) (lf 16309199059) (lf 16309199059)) (node (lf 16175177905) (lf 9002839851673342902292) (lf 16175177905) (lf 16175177905)) (lf 86866653634590))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 1134993975838007326) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 16174817457) (lf 954858784151945262) (lf 16174817457) (lf 16174817457)) (node (lf 48933972254741) (lf 1071941932995690510) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 9076861015148939018260) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329107) (lf 94563234840592) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 8265096208204882935862) (lf 4362543159) (lf 4362543159)) (node (lf 614427) (lf 1130511269750145062) (lf 614427) (lf 614427)) (node (lf 14093884496544365527102) (lf 9076770958549554233392) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15101075613) (lf 8264952078723155656732) (lf 15101075613) (lf 15101075613)) (node (lf 12819292335) (lf 139651667968076) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 118757658525784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457325)) (node (node (lf 90673421238059478307651620) (lf 9371909846634584522782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119310502125765) (lf 792718755695558664) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 6051171644292049518604) (lf 68726792233005) (lf 68726792233005)) (lf 3178857))) (node (node (node (lf 1630351) (lf 12885450816) (lf 1630351) (lf 1630351)) (node (lf 93091568025198314593337380) (lf 131953073193006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 85222084116500) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 891795196571336726) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327059) (lf 1144009971319816208) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 9371846814931498893376) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1130511270421233712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139654889996480) (lf 9076870042139403075640) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 15369412773) (lf 1080949679992717340) (lf 15369412773) (lf 15369412773)) (node (lf 1581241) (lf 1144046255204073550) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549)) (lf 3473723)) (node (node (lf 1433647) (lf 9371756731943835041836) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 1107970729612066824) (lf 5167947789) (lf 5167947789)) (node (lf 139104127393965) (lf 8781478918390379118604) (lf 139104127393965) (lf 139104127393965)) (lf 3252619))) (node (node (node (lf 81000833945388945089052676) (lf 639011) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 109963242962996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 972862741730230294) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 7305739405685070168100) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5973155849) (lf 109956397858832) (lf 5973155849) (lf 5973155849)) (node (lf 4362575901) (lf 8855355999663247949896) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1130512370469748792) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 1108004263508639832) (lf 3227913) (lf 3227913))) (node (node (lf 11879637157) (lf 139648446742556) (lf 11879637157) (lf 11879637157)) (node (lf 125358554284229) (lf 9372081013107238862932) (lf 125358554284229) (lf 125358554284229)) (node (lf 7449927751) (lf 6493920521460625080328) (lf 7449927751) (lf 7449927751)) (lf 3162439)) (node (node (lf 131403519221903) (lf 1008900880974069804) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 972862741059141644) (lf 52232104501263) (lf 52232104501263)) (node (lf 110620845065368920025317422) (lf 7305649321597894688782) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3441023))) (node (node (node (lf 11678236815) (lf 85767141687312) (lf 11678236815) (lf 11678236815)) (node (lf 93696104730989123407757334) (lf 9298239976024551850036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 891802896575283236) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 8781623047872106397734) (lf 1024123) (lf 1024123))) (node (node (lf 12684861581) (lf 14362001424) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 138551887888456) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 1062957274601717828) (lf 15101321375) (lf 15101321375)) (lf 3408159)) (node (node (lf 1400875) (lf 100066161770526) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 137998641618964) (lf 5973286983) (lf 5973286983)) (node (lf 1621357445551800392) (lf 7305793433487435923464) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3490135)) (node (node (lf 35737416605713) (lf 138550008840236) (lf 35737416605713) (lf 35737416605713)) (node (lf 7584096329) (lf 738675560569667598) (lf 7584096329) (lf 7584096329)) (node (lf 7584211053) (lf 972855591817641998) (lf 7584211053) (lf 7584211053)) (lf 131948912074768)))) (node (node (node (node (lf 4630585349) (lf 11677491246) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 11677581358) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 1130538755930636302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 7231862349700968775702) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 1135001672419213328) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 9298122883533751631926) (lf 12953526455) (lf 12953526455)) (node (lf 1810635) (lf 91269867831334) (lf 1810635) (lf 1810635)) (node (lf 17114833137) (lf 9076861030542101807152) (lf 17114833137) (lf 17114833137))) (node (node (lf 15033958558) (lf 7896026204447548293148) (lf 15033958558) (lf 15033958558)) (node (lf 17114325167) (lf 14227767374) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1071975468972752984) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 130303739125925) (lf 131951999451166) (lf 130303739125925) (lf 130303739125925)) (node (lf 118760746303684) (lf 1130511267736879112) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507057873069) (lf 6493929530858903093260) (lf 132507057873069) (lf 132507057873069)) (lf 3342697))) (node (node (node (lf 891803995751956616) (lf 1080973869248479299) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 101716973740197) (lf 7379517383576880857140) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130534358286712852) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 9076861016248450646038) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782210711) (lf 1144013269854748688) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 12885540928) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1130522265537675312) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8707836088069808390212) (lf 3187075) (lf 3187075))) (node (node (lf 1324087980348203042) (lf 8855392004271011168284) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1108015258624950299) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 25841409253391) (lf 105564659515436) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 1130484879725854732) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 1062926485121990668) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075))) (node (node (node (lf 13691617421) (lf 1144030862041055299) (lf 13691617421) (lf 13691617421)) (node (lf 31339772796967) (lf 9371864822732938641460) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1130533258909286422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 891802893152731172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 112155421147152) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1080973869248528456) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130533261190987832) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 1071986461069115496) (lf 3162383) (lf 3162383))) (node (node (lf 11879637129) (lf 7895981169550786134046) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106405347394) (lf 138552827412566) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 6912794663) (lf 675614717875765256) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 8781505959783715651750) (lf 8855392013067104190508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583948877) (lf 1062934733606715404) (lf 7583948877) (lf 7583948877)) (node (lf 132507192058031) (lf 8781388847497343172622) (lf 132507192058031) (lf 132507192058031)) (lf 85766403489808))) (node (node (node (lf 26939175854089) (lf 1134992876326060048) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 8265006136212335362102) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 137999715991588) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 7969822198936891752496) (lf 2056435) (lf 2056435))) (node (node (lf 10551816850382935736334) (lf 16107044880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 1008918473160114252) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1130538759554515012) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 11745468587) (lf 109961766567966) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 698134917183275016) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 7969885227341442498568) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 11216124826914795126800) (lf 98967723868206) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396644405983100600336) (lf 792718756098211854) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584210993) (lf 6493929535256949604372) (lf 7584210993) (lf 7584210993)) (lf 85767142006812)))) (node (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 133053122248883) (lf 8265105211006091182126) (lf 133053122248883) (lf 133053122248883)) (node (lf 134704738771141) (lf 747682760227078164) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329415253) (lf 6789194535126662774806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14228357269) (lf 900815587817930768) (lf 14228357269) (lf 14228357269)) (node (lf 499763) (lf 9298167919530025418806) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 1071947981182058534) (lf 1827019) (lf 1827019)) (node (lf 17114734785) (lf 8781541992974418231352) (lf 17114734785) (lf 17114734785))) (node (node (lf 352291) (lf 109961632350236) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 14362001486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 129752774836328) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 130304812884133) (lf 783720898397323308) (lf 130304812884133) (lf 130304812884133)) (node (lf 118760746303624) (lf 1130522262853320712) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057823949) (lf 7305649320498383061004) (lf 132507057823949) (lf 132507057823949)) (lf 3162479))) (node (node (node (lf 1646729) (lf 112155421147203) (lf 1646729) (lf 1646729)) (node (lf 134702322573461) (lf 100067638165556) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 747682760361295894) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041811574325428) (lf 7969741127546529169444) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 3825393685) (lf 1135007169977434128) (lf 3825393685) (lf 3825393685)) (node (lf 1466523) (lf 117660629778496) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 1130533260654116912) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 8707836089169320017990) (lf 3350935) (lf 3350935))) (node (node (lf 12282355879) (lf 8855401011470265925660) (lf 12282355879) (lf 12282355879)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 1130538762775740532) (lf 15369543845) (lf 15369543845)) (lf 3506497)) (node (node (lf 91276186993368266130636814) (lf 8855337969871575646252) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 747682759690207244) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929839) (lf 6051207674188580175886) (lf 62129856929839) (lf 62129856929839)) (lf 3416479))) (node (node (node (lf 25840603766799) (lf 16107044931) (lf 25840603766799) (lf 25840603766799)) (node (lf 30239992635415) (lf 8265096207105371308084) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 1130538756467507222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 8707836070477622345764) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 123151745400848) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 116561655005256) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1130537659237564472) (lf 6376054863) (lf 6376054863)) (lf 3424537)) (node (node (lf 12416491657) (lf 7379481342685233922078) (lf 12416491657) (lf 12416491657)) (node (lf 14430052551) (lf 9372026976508780085344) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 6789194527430081380360) (lf 16577781959) (lf 16577781959)) (lf 3178833)) (node (node (lf 8781505959233624260750) (lf 8855401020266358947884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5302198289) (lf 1130537656284774412) (lf 5302198289) (lf 5302198289)) (node (lf 1144046262788374758) (lf 7969786151448175050766) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 100060054863888))) (node (node (node (lf 1140957193) (lf 810734797835190288) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866671304) (lf 1130534359360454692) (lf 123159866671304) (lf 123159866671304)) (node (lf 14020088513050675216444) (lf 9076626843361478115376) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671546511) (lf 1144052852273938448) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 8855401037858544992332) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 138001997692998) (lf 1843423) (lf 1843423)) (lf 3162407)) (node (node (lf 1417261) (lf 1008893184392675358) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 1130481580922486792) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 8707836055084459556872) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 106114751783085) (lf 9371765740242601426990) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 7584161841) (lf 7969786154746709934100) (lf 7584161841) (lf 7584161841)) (lf 1134992876326379548)))) (node (node (node (node (lf 1368201) (lf 105558351306816) (lf 1368201) (lf 1368201)) (node (lf 64325255864357) (lf 8855446057362144362542) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 7305739397988488773654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 1008901980485435408) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 138550679928886) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 828759092217905179) (lf 2056403) (lf 2056403)) (node (lf 16980385985) (lf 8781623057767711047736) (lf 16980385985) (lf 16980385985))) (node (node (lf 10773348923200854310916) (lf 9371864809538799108124) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 1135030259721961550) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 134150821412968) (lf 7047258149) (lf 7047258149)) (lf 3506487)) (node (node (lf 8707655931444491223180) (lf 7527082324569524437036) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 132507057627309) (lf 7231952416195958210572) (lf 132507057627309) (lf 132507057627309)) (lf 3277173))) (node (node (node (lf 24740957921293) (lf 1144026463994478659) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 8855301945472603127860) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1130504671606538262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975162455) (lf 792723701350400036) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5973155863) (lf 1008911876090232848) (lf 5973155863) (lf 5973155863)) (node (lf 2056347) (lf 9371954901322555981888) (lf 2056347) (lf 2056347)) (node (lf 16980386013) (lf 1130537658700693552) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 1107994367903989830) (lf 3514795) (lf 3514795))) (node (node (lf 15503646887) (lf 123155772080156) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 9298239993616737894484) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 6493893499862860808200) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 97318524510375) (lf 8855355984270085161004) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097415308) (lf 1130504670935449612) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438324271) (lf 6125057700878335901710) (lf 69826438324271) (lf 69826438324271)) (lf 3539325))) (node (node (node (lf 43433863667727) (lf 783712100156669968) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633159703) (lf 123157382692916) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401685) (lf 1130500274499485732) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 6789194543922755797030) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020038606860) (lf 139646433083408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 123158724870216) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 972885282054144068) (lf 6375989279) (lf 6375989279)) (lf 3473693)) (node (node (lf 96768164659336) (lf 95668115193886) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899528773) (lf 138554572243056) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960349040712) (lf 8781442887394336833544) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424597)) (node (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 5167980561) (lf 1130484879860072462) (lf 5167980561) (lf 5167980561)) (node (lf 1144046262788341934) (lf 8781478919489890746382) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 5235040272))) (node (node (node (lf 1543675923) (lf 10603446288) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 963870381587415094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 792724804284579878) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 972874283515314224) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140077751713934) (lf 7822203199355556839452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 123158993305676) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130534361642156102) (lf 942181) (lf 942181)) (lf 3309863)) (node (node (lf 59927477755949) (lf 116558836432926) (lf 59927477755949) (lf 59927477755949)) (node (lf 7047159881) (lf 738675560167014408) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930637) (lf 1107960283043528712) (lf 68727060930637) (lf 68727060930637)) (lf 3195235)) (node (node (lf 132504104607919) (lf 900815588220796974) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309215443) (lf 85221681463310) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990128) (lf 7969876226739257507860) (lf 132507124990128) (lf 132507124990128)) (lf 954849988058832926))))))
set_option maxRecDepth 524288 in
private def p28351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2608a8fc8a057106423950298a863fa2813c51d0a7a17b42b14ff78c0e14cc7fb50258a363ec2811c56d0d12175a810c33b08e13e9e3658fa70ac5407e7d386caa03b17cc2b1501b8986109a80cc31302111e4e3d88792a02f149c204861c8d9f1ebc36746f78dee07ba387c1150e1d1e8e380861d0e5a1e8a390c7c30e420a827f4c1151fd140563038658a01b10cc80650138a8e0f241a750118a26176a806c32d0a9e4034807c2511fd51dfe323877f0e0110b620d8476885310a4246842ca01b3f5c1a8463780c618dc3a5500b8a16176a387c13303e21bde38786f6a013094409a500785220422802c41b0c65400e7f18fd71f3940062b5858a9fff10bc32e4ffd865a097c3648ffb9fd63f5e7eb874c9ff30ed41a243b387660eb4253477f8e5a1eaa3a1c7b10efe141a35ac6b50e851e963d787a49fef108411e86329feb0ca40874f9d822a15347ce4ff38656003c19c4ff18ada176a7e3cfc70b513e46303867b0c591cfe36d86e68c9305cc16046459f221cfa280c6490a0219127f7c00f1f893fb608a854d04be04d27f5c1150a9e04d27f4c1a902653f9e3a68fd702653f9607080969fc70cb42a5843106a11e3e3c787009fc314cc20b83469fbf03847eec419012d3f6e27c84749fb3106c11e809a9faf1dbc37f4fd5892e0eda7e9c5510d123e8428985d89fa314642b24fcf8aa2198c28985e09f9b15947e5cf790f0d3f260d581329f8f144c3164fc58656149c2028338892b03dc059445791b623bc2dc88f488ab115424a84569f870fec2294fc18c0e14cc28a4407880e0ce27dfc533082e3e0a7dec0e100993eee12f824a8f1f1cb43c785608d93152c21b835084fb1dbc364427b84f60ab413e4f7182263dc2125c11504953ee608a8253026a3ede7c685668da31bec31bc7a70da1092e2a18134848f092c15282468c6311141ad45b38c6e143431845af8b66142c2d74fb5897a0efa7d9c667096a010c7b2858703121eee3dd87078f3a1c1a7d8c5410ac93ebe29b812a882b10542534fad8c0e18ba7d5c30704e93ea61ee83ed07ca2bba779c1bb0cd23bca48dc04312353e9e396878e823f044c0088183023d3e9604982448cc319b433586a68cbb197428886608e570a8439d872a9f47098c3e3c7c70e3b1eb438e4fa18aa21a2432d4f9f8cb6196413984508c27035402643fd87fa184a7cec25302693e6e2a7834f865a0d3a7ccc32d06a11e7e3cd879e9f2f155428a4f959dce1b0a7c9c1a911311bc601a86f11f231ec436247118f4e1c427c7c56302663e3677387868e1f1ebc38747579ef21d5a3a3c32d069e00d43a387af0d853e2e1c1836917253e260b781cc9f0f0f6c5674f8599ae0874618475f8f5a1d7a7c1c38d068d3e0628a866f0c1a129a7bfc2a10e5e1f0c39047b585da0c5a35cc7b50d721dcc2784f7d858e0c627bdc2c90ce90cde19583369ef31ebc3a34f778226047a33ac6670ce93dd609c815c8c1319bc3044f73865614741ba83368c1318242534f71843a147c00a81209edf14741bc85649ec73d8c2784f6d89860cec1dc4f6b81a60bd405080f29ed3034c17c805f01e93d3e1768f4e9ecf189430f85149ecb0b4c2c386789ec70c6c7b0c7770ef21cda7afc4db01a6028c0788f5d88761aec37446b3874e011a358c0070d661ac27adc57307413d663e087708daf1eb436b4f578a7a159a20ec51f023d104e209841d094d3d5610a82c09ea7130c1de4f51842209da7a7c2c906353d36210809a9e970c7448e804311f91a36336868c8f430fec25347978f5e1e5a35ac6b50f41301e6048c07094d3d267a287889e8f14dc1a24f458f621bc27a1c0f700cd3cf6303865e8deb086414946b7847e026a0e1c6b70de906fe0e181bf05811b9679e86e49e8316d40e94f3f864e385a79ec7c30ee13cee26184249e730fec21547958f4e1e5279bc6070c593cd625e83b88ecf1ec439f47638f861d8a3a9c6db0ee51af635e87528e0b1edc38247658ef21d9a35dc6bb0ec91c7e3b387790e3d1bce3a1876f0de53cce39f87b10f113cc638c87ad0f713cbe2a885d69e5b05bc0e74f2b82de1694092819c9e53142432d4f278a22144c2eb4f25863e1ef2791c03b0af23c72790c5510cb53c2e1688f0a9e3f09fc15a81d69e3b05bc0d04edf8cd216e476f4f1b8cd60b942d3867c9df7199c77d4efd85d63bf278ccf0106313c5e39886db8f6e1b6a78ac12305ba066a789c2291e231cc438bc7b70e2d3c3e0428615084d3c362c081889e1712e42c086789e1308447824f0780b2137c7764f0582de0b741604f0381a212e406e4f019dde1cc277fc8c700be21ea77ec20d04c53bee25c86769df314cc1a34ef78dde3b9e3d786f68bbf270414a45dd8bba143c2ef473980b23b9a360c6c10e711df633484dd0d0d1abe357877d0a0d3bce77986869deb06ec779c7c90e171e7438547098f861c22778c3fb084d3bbe3db87b49dcf19a47734eed81a607b4177831b01ea3bae3978ee98f861b92773c4df01a616e417e868701ea3b963e586ed8ef21bb23e0c7c30f813b8e01d81a09dc30b740ce4edf85e213743438edd863627063e087c30e5d1afe17682c701a2076c18d803f0e6e037c18fc6bf0dc10c7618e89c10082223218ec03f008a234214ac31f052a0c7276dc39f076d3b6614382eb06393b5e2bb82bb094d) (ReplayFast.packedGroup 6 0x10cc1b38f989c2700440bd851f0a8610747a287890bee158a43dc8c9014621ea708c2af034138367068e0f80423b02706c14f1cd6056400e81551d4a38bc7688e5d0a3e0da4705c2510269382600c851f0ac61e243b38f45066e3ddc1d18177009d37ce72e851f0ac9290e00c83390242100c82443bf8a86290a1ddc3bb091e0efa6f8c6891c99374e2a781ab07821eda6e8c59f0bfd25b62a08369069e1d2c7bc87590f0e25b26e7cfe70025373610c80989b9717e47f84dc989e21c8c3b94dc78bee15a231bd013035a18da6e2c46111cd370e10a83fc9b8305cc28a4dbf9e6615a2279c4f3069d29d67bc8a749b6f06b42e34db388420d222afcf330abd365e277810e9b2b11845a54d8d8612043a3abc3a51ee50fbe7cd875707dd107e277841e9b0f0c2c1604acb89de042a46ac43311a92a8e193811094eb1e1c7c74a43a05217dc72848b1a05217dc7739052840f00dc10347ad8a820d3c28e8fcc89eb15b47e044f38eae0fc2103c01f040d11ce28d85648027004c71e426d8a4e0ce2103c207003a36dc6df87ad1b9622c46e085f70042371c2a1815d1486373c136807907a2361c2798dc908e611d2279c43301723e646d98f7901c202543c3823d09e911ce27984731b8a100c28e8f8f1e660cd2136c01d1b6e1eb40108dc71ffa09b46e9476fa0663f5c7cc44f58ede3742136cdb71192417c21980a304da372443d847509ea03fa521c5f70042371c2a188c71f3601e47bc8d870f0e3e3c2b18dc50a323c246e648bb814a3e62458c2071b9600743d68db71b7e00846e3854302b2370c804905904a21bfc7738dcf0e9a1e1c7cc84331b9202dc6d988b107ba3e3c2b18dc50a2e1ec620c8346840f00843d6801d040e22ec1e18e4f1c6a1ec471d85431f6e40a245dc8bb118e01cc71f8e3b1c621e0c7b290511ffa39041268f791c8a1e1c2a88f3d1c861dbc7ed8e3692db0fc42b183a320b522ee70883c31c15081e01087ad003a056445d82070786394c7278e351c8e150c80482511dce1e1c458806d07ba392c6cb48b1919222c4051827b10f61544184827501fe08542768658840f05643d6801d118e363456580a5014629d44b6830904ea03fc10884e714862b341f68acf040e2a8c81682891b2a3d94719496d92da02946c880e11b2a3d946f88e329b2b37cc7234d91821208040254d8d80da36446cb90591b2922ee0ac8e111c26382470683c320a215047b28f790f0e22ec0368d8d1f623f4428e8e151e12383a45dc287065222ea82fc8c9014a22c26f9c0b71be537c605b8df08f5b3f6c3d6505d83521f0a3d6c0210f59416e28b83449e4f3f2c2b44e0b9c1238447938e0aa0b309447b25057884a12741dc505583d23b7a829c7870ad315a427d85669ca70f141e18e52a087108477c501d89da03fa7fdcc6718d2129a78fc3071e3d364e1d383369b2301cc0368d93029e36427f3cf331f1d39467c68f8e89e711cc25d8be917ce104472884f3094d39461d68f5a9c97158c7c785191c963c247284fb99dd203ca7d9c541069d3e7e2a181329f1f14742b14f659ff63e6a795c607206138f61d38f729c6f372471e8e371e4f153c0d487b78f6e3e6a786c52f06893c2e2fb85f51cb53bf6828854f1daf06a43db4e4d9e4e40c26e7c3c30782373a3e1c0630da204ca3d6c7ad1c9a0da472a47b78e9e1c0409947b19c7617dc72747af849a02ca3d6c37f06ce393a3d4c5591f3d1e9e2a18fb88f3b150c7c7479b8a3240723c2c54320851e0e2a38fe68f030b4c7d947798ce23b5a3bbc2d31e191dbe1b690248d930cb4364441d822610723b6c6671ec9037606880dc81df034c07740f581a603d208ec11302390486089812081bf034406f40db81a2036a19ac32b06691dae1418efc81e7034c07940f181a603c2097c115025d04ce08a81328263045409846858cd21a12341c6690d051da60fa8f2a8e77199c78546778cce19da1a9c32d06a519e633386788d0f19a434346e38e761b8a3aac7790eed1cb63bc87548d971cb4365474d8ede1d32369c79d0da51c663d687188e471edc39146ad8f6e1ab2392c7c30e491c6e3e1871a87f31e6c1fc420f8f36083a3adc79b0f510e763d3839c8eb31e9c3ac46cd8f621b32003c7af000d141e3c285068ea31e0c28347278f02141a244c76d09111c963b484888e471dac24443f98eb60fe21cec75107390a8639282a08e271c9c15046ad8e460a82107c713041d001e3568006a0a3153c827c3c3069d41362a9835aa0970dbc7f143fd8cde0ff208fc525023d3da626f8f6881d7035407545778ce215da07fc0d701fd19f6335867c9df70b5477d4f1b89923c6a820c2b5055e09da203c38b207506961bc8406826b150c08a90410269067e0cf82a703493fe62f2855e9e1314bc7fc4729860e3c22370c6e105421de439450498432026a380c72d0e01411e193810ea06315448184f8f822a06ac2f68f8ea08b3e342b14407802e3dbc7998406a0873e74820cf8d0ac940fe7e58562a07b127422c503b888e3f6a318c5570c6140e63b9875d8f6e1d72203c32b0a3a101a81bcf1706290d461968350a06b182420084a6883f03841948110882b107c20a433986560ce2819c1150269402608a854320113f9e08a9013036a3f9a818c6890cb140be03480349f2314b47c8502d81c202521a8c43306a1)) (q (ReplayFast.packedGroup 6 0xb8c072867c883f003403a86f120c10fbe2a18f9f20660834179826d83761c2c38941b3881209b2037c42f049a1dba02ec5431edd011e1f7806f1c1a36146f680471d66003c0d980350d8a1b3402e80d901c236c401c86b287df01bc7068d85008e3acc00781b3006a1b147a2876700ba0fbc04b8a430806397419c823f0a4e3b521f7c09500b906ce0d98dec80df38346c28fcb008f01bc7358e0d1b0a37b46978d31008e3b441f78e5d001a06bc7ab81b39c1a01c46c241af8a3e00342a186c50d863d14773841d024240a47cf9033041a0b2c0d781b30e421c0c0c443ef80de39ac02e86b11d9610640238db11c1a36146f68537205e13cc1a383a31d820d7477e83c300e23a3c20f83ee8d633b447068d851bda0e1403886b1008e36c402e8e0d1b0a00d4063800d1d4a3f6c72e471f9daa08fc210812b0692012404c46b19c1a361413e878d1da20e14358404780ba01bc7358ded1c1a361476885430e3e410c76a851b008e3b2c1c28d90808f3b4402e871f20863b5428d8e0d1b0a37b40348039001210641a383430a6e0e8c72e80470d8a3d5a023ce0d1b0a00243668f45008e048406c8dcc8e3f38346c28ed11bda0d747a1827d0f1a1ac237ac51120211ac60378e6b0a8601742b2851f0a36397476a823f1e9901767068d851c0e393c7038e0d1b0a017472543c78dea048202ece0d1b0a37b40388e0d1b0a02d402e40838a6e0d1a02ecded1da238346c2800b00de39ac72380350d863b9c7cf81150502150c22d903303660174760802b1c5d017600580350d863de4362832d0e8e3e641e3805d0d6201fc041808104c61c7c21d4f57870600d2718c313052501be0378ed0948714ac52147b18c16085a037c06f1ead13ce1c387b080df38346c28e311d1e37b4037905d1d96419475985f709e541962a08e0d1b0a0dc47188e8f1bda01bc007906387861d1a82ece0d1b0a0dc42a08ded1c623a3c037905d0d863de41a880291c5d13ce7068d851fce39742a0837120c60e8c1e184f2a0c738346c2902f0832381c1e1800b0e8d41767068d85006a0034063905d1cb9418628f8e40a05f14dc1a45005806a09f43c685689fcf15041b8800d1da7147c7d34e319da237b47068d851c623b4c1b88f57805a3b02769ce0d1b0a051c72e800d00e200d2718ce31028e3972718c0010bf600040e28e0d1b0a155428f800d0d8a3d140908219029a3a947a48ed51ee2381c0008e0d1b0a176c289850b200a38c22b3c5130a1618ca000ce0d1b0a3b4c76880011b623f9c2b3905f1cb936466c88f43801240ba727c0c11d49159e2b38e2f1c1a36147698f571cd63f9c0008db11c9e37b483086c31dce3b447cf81a71e853d5e7688ed31eae17b40a38e8e9eaf418413e878d1fce3b4c7ab8ed0a0c33f9c7068d85000236c43cbc00900ee00d22b3cfe71c1a36140008db10012418472e8567006a02ec03a87968acf3f9c7698ed10a7a09f43c685eb0acd41867068d851fce00046d88ed31da2417e28f903f801214f403b85eb1f4f3e9c01a4fe79da2391e70683831b0900067688e0d1b0a0e0c00044fd87460cda000ced109fa397428f8ed30a7a00046c8c27d0f1a1592000c0011c1a36146c880349c6b01ec7474d919b223b047068d8500e23f9a6dbc0e11fca025420182191c6a0ce227ec0011c1a361481f8e0720be37b427e8035018201bc3cbcea502a63a3a27ed05f1bda3b4c768853d0d8609f472387970f1a3a3c2f6856309fa0f146db505f9b22009c760503f9b223b0481f8fe6a0bb0524752503f8002417c7068d851da63b4429e85ed035a01bc01a86c704fa1c443c681ef1f1e158c0bb8eb30a363ebc11f8ed49c8f3b4476986c31dce051c73586d1836a3e7a000cd911d823b447698e0d1b0a0004006800f001639747598e07207e41840138ded1c8e051c73581b500c61b447cf4e479da63b442f5853d1c1a361474785ff20ba232c73583870292391a830ce0d1b0a01ec82fce8f20b70384829c191009540fe6c88ec11da60f147f3c0271bd93f6e0708df3847202526c8ce0d1b0a3b4c768853d1b2237b43c19013079239ac3a6878d1fb61d1c0378e8f028e37ca7edced31bda0f247688e0d1b0a003472e85eb00e223640a385fe9b2338346c28ed31da214f46c8800d0016397470380e11f7a012c1d181911d1e17ac1e0807b09e536467068d851da63b4429e83c11c861d1c28f807b1cba3a3c0a98d911d49390e29e85eb0782390a7e6cf7907820d3a7e4c5491f913f2e1bb8eb29e93087c7a44fb78a560cda727c549001201a47274f498a5204826c9c52b1b253cf62a3800900ee0f043a34f33873e15da76bc21104f1394e070804a9b2338346c280bb018238bc70380f701c236423dbc1a70f6d39462a480711c9f06d4726c0351f2a04ca725c0c31d95391e7528e31818e3b2a707c0a1116538367078e0d0a823b42706ced11c1a3a3c718801f003639ac6f690291dce1e1c722c5f706d2158a721d03f069d157e2af83369c8300440bd8f769c7f09448194e319c62147428d8eb31f7e3b52244c75f091138f600c836302423d247d84e3b85ba3c7271bcf450f12158a71ac74503860482719c54f1f9138c600e8e0f1c5e006c6f68ecb086638cc7358ed1029615041b68e5d1f32147c7184e339c1a3a3c2a78ed71c2938c67e58fb09c2b) (ReplayFast.packedGroup 6 0xe34649903f006a107c072438d808a0094601409d808a006c601406186ea373a022c061173a01141e1802119f101160308b9d00da1294249803b077a0aec15480d509361284010801d19f2313404e8ce7008a068c7a3838d08a2235468540a786d2345a04ec3a7119d018603684a5092600ec1de82bb05520354030809d034200b48768cf8813b029c6668061001203543e181471e8631c468b86c50a3e1d9c7a281211b263d247b8821919ce34ac61584210139029e0a680618f863d0c7ca803900da324c0308d27014e31340048f430d86001c0d48cb51da6092c68b4ed3834e0024126825104be33340008d1702a631c476985e31fa5029e64987c3014e3d0a3e1c3831a2d029e3618f7920a200ac67c4061836a15241e287c2800f04543678ee7026604bc0308503014e001a769c3830a863b4a876c3c3008943ae27080f4a15f0dac85750e98a32158a687cc51017a343a873c4b905aa19e2872c3c11951438e7758318a1c332c41b88ca8a1bf2ffc1b48bf8a1bb0f141e18cfca0bf0e0c82f50cd897219e2022c867110e01144675007863a21b27f8c4a50936124c2508c0707822fe2623c4630146311a7eec0d51fb9383e06a80d702111b8e37187bf0cf12dfe1b58f3c96df02ec66646f783561bdc7e4470f8e1e2dd486a8b6f16fe069c7074b7f96ea00945c38b9902c62dd40128b83004e2e442a781330df61c448668b9d0df23d148308b7f0a62035406b8ff102ee401c0954ff196ea00945c180271722153c09986fb0e2217dc0f74e0f81ae019a387ce0f17222e1c0168b8303520ac402a82bb039a2dbc86a80d501ae2e642a190290df61c448668b9d0e1e178c2f68ba10aa63fc2866c1810be607ba387d0190e1d383e86a80d7219a00a45bd813d0786383c43e50cd80aa2e1c86a82bb05622e0c0e690cca1b30f0c44c50d5a1b2435486e807b16dd37ce06a800b176637cc5d650dd80f2435286dc133034e019a86cd0d5003601cc03c8baaa1af035406b90d6a1ab2eec86a806d17dd435600d8077170d3bfe00c852b21aa1aca66fceff112d0de666f90d906c60de46784cdf99b6338c1b68cdea1b333d41b08d06a1af0c9c08450d58de60cda869c36906ea336a868c4a50936124c2508bc302f63fea867cbff0352323a866c3c31f25432e2fc85daa1930f0c5f343f18bde0f041f850c780120c8a862c0351f2a3f22861c0d51be52f06004800f1781430606a80d702152ece0068009176542fe5c88363171942f61c18375171942ee7a287890ac142e67739028a16f336c7f38c628c6f00f4003406b807201ac1e48636a04717e42a89022a16b15b47cb50b38a7e1592086c4f9064e0432858c5e50ac10ea61d4837d066d42be1c1802719e9422e26a908aa15b42b40d681a9192d42b6252849b092612845f590ab8356301a854c2ef063138de71b841ca14f028c07850a5806e04f40b150a3808a037a850c58d0b2e145284fc52f0a5a108a84ec6710ae6129a84dc4ad1a613b6e2cd84c907f611b419d908f08463b6c7b3509988aa11641fd8476a12f0fec236842483ab08fc0ea50958c42189c28a4ef382d2016c77945118a2214243194ef383ba0bec2e28ef2a12712b48445091895a42243a984f0a11f0d541c7508d893a125c229508b81ea1b9637284f0a10f07f4843508985a200fc06f430386060c443545087826e0742842c3f708be1032840c2c503b64202841c02708b1075629a812a83a3075415781d0a10305a40c4507f826e09ea83ed041039d41ee2e281baa0f32704342507783a605340eb4fdb823606123dccfdb0f7141d62dd907385fa138434350719ce219ec73a4e07810a381a837c4b50cf141b630684008c1f183c10b4f4180aa3d02835c1bb20d31bb4386429f853e089a833c5350a6219f2832c16903be06223b6c4b50ed941762588676a02316d434344e589ca1a327edc75f08193eae0a18faa9fb319343298fcb8b32163c28a4f6f85e21a12720c4dd1c813cc6167861b0ced1c7e38f843a9dab137c17e8e409da3048c1204ecb8b761a1a760c49707793ace29783469d4b18e404f827a9d1f04f413a4e6b9e0219e272ec49d07791f1e3e386849a5f0b3c69786768e3b1c743744e4f8ba20c3c725c1cf004a074a723c7c10d0d1d8637187609c8316e43434e3585aa12e42bc86789c5f048c1214e0d87f61142703c615048937b617e86851b9b3b9407a4db18aae0d6a6c8c5c50d0d36163218b4a9a63022406e4d2f9e6208a23b7c6430d091d9605282628e3f1d943e54713813e18e413c46cd826e0732359c52b1c811ac600c8f490de63f12293c54f02650c8e03d8034808f390403a86f0800300047608027008d00067068d850646003c00580091d66381c6d880011da215047068d8506e20c8c0078eb30016381c0048db10d623e643c38ee70a4d00067068d851da20dc42a080008d6338346c28ed106e215043a6878d0003000472e85371da211cc38f43239c1a361476883710a82000472e83230d863b9c7bc8f990a4f011c01280231cd638bc0528fea864738346c280351c6a011c7068d8502a63a9405d80231c5d00060238e0d023600940b0800102bd039628f800d0d8a1b0c7a28ee7083a04847cf82cb02d20fba000c001008e071c0118e2f1c1a361405a80bd1c0e3b2c1918fd90bf613e410481110d56))) (q (q (ReplayFast.packedGroup 6 0x1d9c7a287b70f5e3dcc1d1805302ee066420e86371ff51ede03d8031008a129406a849b0926128429783b51e120d240298397082e05dc0cc841d1ff631e42a0851b006a407c72247af808a03543a3d0b70d9f066402546c78bee3f9a31bc03504fa1e34031441f87460ed47b98ca483e301140bb8199083a3172023c0d5008d064602280d5008e011406a804d00960e8c1da8177033232947b98c5d0e8a070c20e410da04e01fe3c6827d0069018e2a0851d1c89004e06a8bf500262f9a023c00f001a329462e8013876a06640294007800e004c012806311aa011c5db8c891e7a325a023c013004a018c00388d500fe008c0868bc10012002c5dd8bc31762011c5e88bad0f3a02ec28d8bbd1fee2f52086c54321aa00d43618ee71f3e04340d58ca921ca1d1a086c02318a2343c05d810d19a101fe86a8cb11796323c68d80092189018e36780450ada004c0118025000e42bc03f806319ea323c6248ffd0322348a031c007002642bc01190d500c61bfc13e874d006a2f04004800b17862ec45d68fdd0a820d445e34063800e004c36790af00fe01142b68023004a06440318c8918863eec68140638026008c01290d5008e018c00480350d863de42fb8c3b0d92330203fc023004a069c03f8cf5191207c47cf407fa1aa0cb403f8bcb191e00242a78e4c80ff435401880d503e23e7c63f8bb7186e107c2fb800918b21f94435803502c61b0c36390c30e22305c0f7807f0c6d07c686a80d501ae1bec37f871104fa00d40048bbb021217dc18981f08d9f17e40224063808e0024031836b191e31247fe8d2280c70dc4802404797962ec45db8bd906e23ff201ccee71ef222ec7f54013800e43540098cf519522fe45e1803907063d0c3618ee70d9e40a4644804700c606b43d78cfc808f2fe46548bc307063d0c3618ee72052322402387af808a155409c8dca808f43745fc40138026001c86a804706e215043d780290f6e002401a87470d8609f47bc878d07863fc40148be30d9230345f78541008a14c42b68f97119e39123dbc54106e22eac3db86c31ef2413a3dbcbb10f8602ec5de47af86e21ebc0048bbb17563bf45db47af806200bc2a0837121aa035c01a86c31dce3de47cc842f0f6e1ebc5f544f5981a154427a47b7a1aa1eda3d7c7af1fd51ede2a0837120c501ae28e8336808f43546588bcb17fe00241b580350d863b9c0238c490052323c2a78fe8808f01146588bff17960dac0358d1b21aa002401a86c31ef2001c018809f0d9200bc6918555008e1ace0d384f58ada1a242fc85d8808f0dac00480350d861b3c01c83c300c5004e00390d505760ac45d988d5006a1b147a28047002604e40e6404799ea32a4868841d18cd004e018815f028243545d9800711aa00d43618f79008e15043a384f50f6e3f9c009841f0bda2f4227ac0450ada176c2f18fe72191011e018815f028200a486a8bb3008a001c46a80350d863de43628f45196231b45e58bff18921acc023806b0d92338c2948d1b1a4613d468f48d586d60e0c67a47b797ce404c63a4013a1c232a45f78cb1197214f41e48746800f00c4016815f006200b40b182b1004e0aec0e6802b21aa004c00383831892430c05a8c26800f009c015802d0f6e2f2c6248bff191e433c00347b7805a00ac01380d70f6e42b443a889711320d5c44e88d501462f8a46ac7c3078a1b0c85c8c96919f146c3038c0a8f8700d47a18df280270ac401382bb005a0734015804518fe2fbc6588bbb1876150c00483831ca23d0c65c86c50d8609f42b685530ece3b9c3c680131f7632946608fc1197a146c2b185e30d1217623dbc0450ada154c86546b58cf60e3619286a4835f1ad480b41918aa2176a003c0091e8600e400386c281cb3bdc7bb40cf803202767db874503863dda022cd17019e0074626801f192601140c88c03035e33e41e1836920b205646664045808a2f3c04e82bb055203920d7c021019f01140c88c03013a31c45b480cf173a003403887b7005a324c1c68035035e345a3dbcb9d19f20dac0c88c03078601c404e8c71001a1d1c2a08d16821b035406b810c8de314ac00c81c78de23dda0c8c027004a324c0c88cb501ae1edc0e380668f6f33e42a7801b173a0dac06b8d2707821edc0334191813a01145e782bb05520764072c19d014f0354025409d808a2f3c06a809d189a1f0c053409d832233e40728c93008a2f3c15d82b1013a300c1e188cf196a07340398f92919f0354829409d808a2f3c06a809d014f414c65a409d80362e7404e80e51926064467c854f014e01145e780d700f6233c3618ee721b5233e01a800b017a30ac7ef8d0a8f87064467c80a701ca324c0118efd180502760228bcf0926129404e4191814e03946498045179e129406a8493004e300c3e18ce7076e014c0c88cb5077e345a3e1c02b004e00845ce8c0300e2313405380e51926345c05d8ccd02a632d40d490290bee1bec37f871104fa07bc01a817700163ebc11c8c2a814f029c1c6c7c31739029e01080a719f1039600f8029173a31340a48b6e813b0edc3094045808a300c04e838d004a324a04ec0e5013a2e74252849300760ef41ae83771e8e339a1c6cd17013a2e7403b8009006a1b0c7bc8ee7008a300c2a19033004e008c67c88bb1899039604e8b9d001201dc0228b69019e31c468b83830a3e) (ReplayFast.packedGroup 6 0x321678b829498ff079c3c04c27984e2aea63cc12302bd31b6070819e984f309c2fe8c6c98eb00940af4c7185d627ca636c5f9021e31c427a8029024631b2638c31109da1a34088812318e215646364c71824616642c782dd004e31c428a82130c0e192c124809308e131c62cf85990b1e0e3c7e083491f96024c263860d084d31b601b815e98cf084c1604c278406309a631c05701e90cfe19f862b0a71317628685090cbd2f0e5e18248984f309c2ff4c5998b2282c02c895a98b3015c02d897698a3438c7b54c27859231442da82dd050219b45108b1d03c20bb402d83150e5e3ba43848f69037626240b380d70622309a628c2dd061e17440fc816f1e5a05240ce4c4d9dd60c52624c01b09e9311e1cc8021071d310e024811098770cec1db4c3780b2137c07a4c2b83da079c4ee4c27833a08bc1604c1f89da0c443464c17812603aa609c5d50a2930360f08f4e9817193428a4bc18b0e2f02603c1711e65300e360831897ff17445fcc1fd0bfd2fd626d80f497df0b8c02481a097d702840774be78ba63cca3c0c2c90eda1e043df829d0d820c6a5f1c30905812f6616e812304060a941244bd5893a0eda5e8c2dd012601240754bcf8afe41ba5e5c4b921112f2619e85388e771cec25c8f2521112f1e093851497870ad40d146178c2e1d0a5e0c04303112ef60dd87090e5d2eee0708240976f048c0b24bb385ba07e40948bb182de06725d6c5cb0b9e1452133c36304cd1ad62fe86b49757150c8744ba786d2390a5d0c52b1c792e762a08e44877f0dd41df47ad86c61eb25c8c2fb1d951f0e0fc87c2840f14f410345298a3642ca04ec52901392e3626e8ef2970f136c8534b8389c237b25bdc2cd1a612dd616e8e2e96df00446c943f986620fe2107c119041d0e76197839c91ab0b4446a48bb89c222ea3b7c2f70edd1b1616a86c496d300647db4a7589623cc2521c37b1fdd06ce00b81b2883f14c420f47b1846e1ec24b5c5331b650a7e14f818491ab12dc85148cf9e8e3c240cd48c9827a006c0af48bb85fa1a12458c2d509721b6c77780dd1c0e3bea44ec4b101160b5406e476f89b21dba44bc2c503ce0c5243dc4b32111184e25b861290d7134c27848618f86145433782131e091f960b78e4e8f8704ec2e78f2c8f6f133c25684f08f5f2f245e384a68e8f3d74079470f89b6028c07946fb89e23d6434246f3860e1b32152c2b5054a048c0ce46c58972037a359c4311b75184e02080de89fb048c101816489eb0c4480e424f849e06da20fc19902550ec61d583b1094d099e2a0851d1f62003c3c487870ece3de419c845f1f310996133829b04c90de63b38f451485081e28c8ff883df111432e41918aa6175a067c52d1f8d0276111812080a7054c1224047a08a04ca003c09d000e033c5ba8047172a2e1c3878045173217dc1bf805317220e5c1e185411e120d3c53a8b8c80a7011c003809d172a2e641bf8b870bee033c5ba80730e1e011406a802d170606a41df9029171a1bec1da871100a605dc0f740cf800e02740138b91008e2e540118b7b004a2e0c2a78b87008a0d9c6e98e151ffa2e843a78ba70e0215443598526813b00dc023849b0942027486a8021003a11440678cb1195230ec656819108662322067c047013a4354158801f0576006c0e680cf0042126c250801d08a2035c867819110f630dc0d48be283230da41bf8cf0819f008424d84a1003a114406b8897113a311c43a409d808e011424d84a103223c24010801f00360074228820706f2035402581770c260e8c0228191013a107c29580ce808f13d4010804689eb011c003870f008a00b4362404789ea001c02384fd008a1c3c78490bf171a14745c88541170e39143c38f79000e1c3c022834f07862dd401286c58322057a27ac4fd008e011415d82a905620adc06b801f0036073436284f519122fe481481a90bee01cc37d8cdf0e22434c0f7852f1f7e3e0c784817721a210640958157048913d602384fd0d8a0ac400f82bb0036073424d84a5003a011424984a10de62fac5f183691ba63ff427a8c068de7011c27e86c50562007c15d801b039a035c1b486cf80e6337a362c2b1003e0aec00d81cd01ae32a45f78369078627fc4b58057118d13f667a8007173232c415d82b1003e006c27e90df039a433c31bc07321b1011e01b804689fb007c00d8c8f1dfa2ffa20fccdb190a3bf45fa409d98ba329400c809c808f001c022870f008e0e4a0f8c0190a563dda0c8c0d50d9d027602280d5009a012c1d1817703323174295809c802702340458860800f00c4022800700260d7478490bd0026001c022835d1e120ddc67140138026001c658804501aa06443678c6c83230644671852b001e035403d80350de21b140bb876709fa014a0c8c045008f0ed43094013808e06440038045005a18dc1d183b503e21bcc01a86c50d861d9c773841f1ee6321481480128de7064401680310236057a0f8c04501aa01ec02581f10de6107a31bc613000d011e0c880070062011406a800f001a002c023802d0c6e0ed4029819918b222c4009c027002518de6318c1f0a620664095823902c506460038031008a03540c88637001e0034005807b0bee1ebc1da87468f5f0354029819918c6304c2978f09069210641cb463780f618dc36280348c6f17dc03d8045094a035424d84930942)) (q (ReplayFast.packedGroup 6 0x1a9a79ec123051a04dc0ae4f3185d60a1c18c4ef7815a1152779c2c90ced3b4e32a868c9d9723ec760cb8d124939ce81b80da9ce324fc59b84b301b91e062ce87809cdb137434242338466061272fc1230406067a727c5d50ba62f2268fc2c703c20bb42598d1f01b939362cf819e97770f7458f4483a1020b143828bba84af3ba402b8257090603d2722cd1f0c2506c6510898903622d22721c30f0baa073c2ac8c1e9c7b19ec0d14b3593ba21ec59a4e2f8cf6091a70ac2af0345381e5ad8df38d1e2d626f6c59f0339373e16386129b2313746c84c0b981603aa6e5c2ef186d36ee60187cc9a470ab4681c2b51c9533d645d8cf19dca03ca389c8bb0e2603ca66fc6db03ce2eea654c11b048d32968398f4121d5322633c8f250d8931b62458ec098c719c40b882c084af034c774870904ae1c82605c4cb15fd2ffe2708c6297eb01246544bbb8e620c6a53dc4db1a0526664cc8bcb1205285e1ef8afe82b7006c0ad49f380763d4a3c0c20305491d9610587208b9b0be407a45c989720b540d780dc8aef195413c441181d22aea119c11b048106c602b82f917e906be7928efa831b1c1c36f40e9821e04443538a5f014e1aac5ff8c6d01d20c4406b866d05be06340d782c10362143c0ba41b18d4e0c443368a5f014e1aac5ff8c6d01d206340d784ed183e035c3c0850d0a26302c64441af983e338c31c8d2b035e0b246498c71062a1cbc38d86670416104432885770362110c16f823302aa03ac658804e8aef285c3b289f28823084c15a820b1a560b246498c71062a1cbc3338a21036217f42088515024e110e01b816088233ccc64441b19ce6327c72f81b10e410e4619d9096831b0b7c18880d70cda17240c68230835f132c644418d8b9a17241648c9318e234ac18a872f0cce0d7410582130bf61a242fc8c9f1cee1c8428a81af046606346fa41af9ce238e40bc89de831b14d429b8e751cda18040d740e9822234ac18880d70cda0b7463882c901d20b040b88129031a307c18c87311dde0e4420885090246090412180930c5910461648cf50a2a18547e085990cee12d41dd8afe8723181c5ba418d862219b406b82dd058204a40b384ed18e20b2433385b5199a17ec344831919be1cbc73b8c9f1cbe3664384872100da09640dd89f282530b740c68bba81d30b7415a80e90246068c2fe819a81d30b2463884ed1a56082c6788c1f0c720c64397871b04260ad406b866d01d20124070857704c6027c27a802700361044284850b0252197c1d08247094e3f0422183908aef2a041e88a7a8823035c33684ed183e008c013801b0aee143c32883a1094e10046528411072d15de32f8fcb0a2a15dc24e845108da18b45ec4cf184260ad416e85c90b9a17ec2fc8cf10339337e0ec8cde98db31b4691810e9b67117c59b4d23983e1934329830b042219b469181110f03035c16f82c105be324c4ef878115fe428465a84cb077a0edc070833d0676364e31682449a47307c326865301ae0c2c108866d05ba0b040b88d2319ea185460f830b01ae19b416e8211058205c41648a211e9e124c7ec873102520cfc7778d31a0ba2cda636c10f18da044464980d70b6a0c2c108866d05be0b040b38d3098db31b40884d3194422c741768f4f00b62ef2636c2dd042217e42fd812318da0902691c1d921492ffe5ff86ab0d4e029c52f8d23021d34ae1438a949a4f3bac0774d239a46079c0fe85d1152a2c741438e73078a01946ea4d2393be07e42e88c1f01ae0c3c3368f051e5a084c2ac8fcb05492ffe3558bff0d4d347e78b831a9877130c61d4d0b9dd60c6a5ffcbff021d340e681831a97ff2ffc6854d1b86760eea5ffc1e70f022bfc2e88c1f0ca619348508bfe9a17342c4ef4d178c2a343e16f8fa49a1707e43f24d039dd603d267ec5790ce933e616e82b50466066a67ac2dd048633c6094851499cf024c0884ce38052009427a4cdf824600dc0b24cdb83c207b450f4cd18a12402a666c025005203fa660c167058132f65a989df0e7624fa65ccee7026132b615a82a70485309e032813903ad2a2654480a312c906be0d781b297933c141098514978312d42588af4814f029c55d46e389860cec5ea84228b2f3da417c906a84af06dc12b80ee8b1b0b4c25c86e31795029e3538a5f0d56309c05385fd17922f042c685970bf204442bc8007021e19b42768311183e302c01b8cb09953132c0754c0b85be132c28a82130c1a0b0465a84a697832f2464982c905020a54398870517812f262fe844b8ba2112a249c6531815112e087822f827201940e840a785921a9c52f86ab184e0a045e481d903fa0a3463883150e621b6c2498c89051a05646548cad09960b7c053866d021e13b43468cb1045e0b0465a844b02e932d61cf8174845f0ad4799822e9963155c3288779872640841cb444b8a1e144c34687790cbe110c22583969953322416f80a70cda17242e68175195232b6188810e995308bc1604ca5a12e0e4c2ab865e8927277c5e5893e814f124c25280a70779325e6e082c0991f2a0402c896497931a9c52f86ab184e323c2ff866d0b92173434590d702220b7c644822f046305d4160422f846208bc1098bc90a292f0651089df15fe05a45e04c9383c2079c4cc4c7185da31c2647c6a717fe1aaa132c4f503a2027c09682649913277c0f3878115fd) (ReplayFast.packedGroup 6 0x61c47d8041137903be0778bc70d1e08d65a983dd163906ee69d80711b11061e01f891a81df2d6407781870376040410c80a71eb108ce0198ade8377411c0774187954603be0dd80ef030708445d940ef88fa06ec06a82df01de19ac5e38311060a03a43478209133213344ef81830cfa15e455d82c518e20c0c6958731193e3284382818704161ab40b48a20830703a423e80ef060a26645e3868f041206ec4ef83110cd60b7c06a861504660b1463883031a561cc4838818302ce05e416082351c7108ce1828aba8307328430a8705099a0b7c64f90710d5a082c11980eb1b3207540c18e38860b2f8c0ddc1bb021d0c0e162831a83770c1407480ef0d3a1a4c4a88169142e0c0c0dd8988860b03bc3498a2512b61a747608a1e84af18a468740ef882203bc35541b18dd21b5c06540ef81d210445108a1708fa0404077890313c103be23e8101203a0b4c51081690cce2f1c18280e90822285c23e82df16a6160407787030f66419433c803b0962305c59b40ef93120be40698c591dd2095c39080ef03622a54105809f0aed10465e38df3178e1a5c10c84111eb1324e30a808521092f8e080847c978f03a451089df16b62e3458e471389c20bf477487c10e252d561208535048908ce16f803b01c208ca59dc21117c52666649899913f12c060b485968377015c5ad81bb20d22ffa0c3c2430582046c0b381869527024c687824704262f1a481c98b16aa05a402b8597163d032637486d701911d9665a82c088fb044423e890301d223ec3b28693167521ee264887a933307840ee89ac88fb11f4088487b8b3619f223ec0d10eca0b8443d80e91952288450b8693203a0b4401f8169152626641058211200a1c84334847d16ae422436f870720ca15e42c1867d09922c02660ccc113313b0639c8a0a99531a743b2418d831a06225ddc12d04ed1d963b2893e96773b044a04b35862604423bbc2f106351d960888b5901d228843bb8a1705ae21ec80e803f02d21d9410889988eef1ddc5ac4a9385a21b6438180db166a06124ccc2d10486091408d808513311dde51082d701a221ec33382d5203a00fc0ee816917961b6436f8707030a046c121820b04221c8434b90048ecb05a401f82d101d2285c068866717961b6436f8707030a1ddc08d8a9304860bcc3b249999332036a59ac085195121ee43d8110931b3c0418d493d9e023bea492c2fb00b641ea43dc9250d2621ec49f4279842209e243dc9250c5203a45108fc713be07740b4869d127a21ec8448b35167611e42dd82fb1dea2e4249ec16903ba1b6438481bb96b62d4c17d85bb037524964c68bbb127a0f744924bbb931a3b2c5dd8b54a0a7130c1db4ecb9d96407607489de931b1a5c4c64ecb8c2a06ba4c6c98d203a25040748ecaa09f13ac05780fea03b263480e8615035e2d745c68b1ea06f155c32d501d81d227844f182fb01d2185477d87b30f8236444e3500585e60bec54c45978b7a165a666c5590cb5277618f87ca92a3278c4a88e4f13b9285e0f281dd13b906be0d78bca933306340c2424f8dce1bac356870b049d263630a80e91446240c0d7899886070be417d898c825301dc6a040e981d20b7482784cd025219f42ce8f1b1c0d04a609180e905ba04a433d903e825303a4827900505ba04a42d3804917ea043c72f823d0d520c0c2768ccd142d381e5a983e515fd2ece1848bb2825304a45a98aff079e2c7250bc1230f0331240b0412981d219cc81b812905020a346388a17052a1cbc3e08a21203a381a094c12301d2167416e8203033a397c3c08129209f401408850459e2e0c623a3c4db0e8d40fe0b781f50339407e259901ea06f401455d502189660b1c80fc08b01b940766c88b1ca02f006c00f81cca0170ad411a819ca00b08041488ff982463d027fbcb37011624fa2ecc5550bb133d631c809f19e93fc616a86129fdf16d48394fdf85aa3c0a678c2fd09c233c48394bc185fa2f027e9c21104e93e4e26e8e469893007462440e981d22aec1938f929f2b00ec7ca4c8985aa12e46444f939f263f4c7eec1231fb3007c0b24d899a7e01dc6c44d3b9a7e01b469d4fd39f26048c0ae4fc780b62c725e8c4c717a102a626d82fd0ede02a46784e4f85f2393a7dbc5c516353e962de8b209f270ca47c94f95863e1b127c9c0e915752f060b781cd1e5a01542da8bc121d53a067418e7f0bca3a027c1c4711cdd3d060b28e8f803e05726dbc0191b6d393e2dd8bff17833b948394bb381563a3a074c31301d1233e1878e4e8fcb13645c840e981d21aaa399c599176503a67a080e90e6607e43f28b5c81d31ccc0b781f905ba048c0ce857902223c540248f3d059234ac07482f106321cc47778679096a2bfa074c73303f23cf4695811102de3c5402482dd0246067410c80e9119e3e0c17582c91e322f027c1c1f90fca2a625e0c2dd033a15e45e08675098e024c30a842b08520fec23a4bc1833606740248579178219e213cc0af04f11cce5ac81110e660b247c187bf0d8230345104f83851a0b7409182110482024c5ba86150cee19d425a84b10af22bd47aec0491cbd1cce10c80e90e65285e0f08a208e6704446388d2b05920c6439986d705ba3d742638bd1142e2b7a7aecadf0066119c066808517ea285a233c467166d305e2638c169eb32b7c1eb8b1c9e8f13847b54f418cfe)))) (q (q (q (ReplayFast.packedGroup 6 0x33d6183813705fa13847d58cf504ed373623f867897771b9c37586ad0e16082c5dd81b69b3b0a246428b7a9b130b941604d5f824a067a6acc5330c6534fe092815c9a77066c2b685310b5134c62c985a3092534ae141831484c70a141314d238986129c1d6842a9a0715e40cf4187859a02240c38b7a846b0b5411a42178c22085a0dec1f706020b640de40a785fa029a660c1f5026e0c1c5e04227841a089a65ec1f5026e0c1c796426185e20982658c1ed1dbd0ebe77487c1075d32a630d84b1011a34ba652c2030d5132860f08c9f858e3912496c08d1259325e1418a96991f119c7928a7498e30a248228b7a96af18643a14a1f943e2d5c5124a1f98e2287c2dc8a0a98e316ec7db48fb814a23ea633c2eb05e22a6262cc6070cb530ae1858ed296af3e945ab4c278612413a609c6070a22196a150c7190541302e09b8f1e97670c1c09b81fb051e2ecc37687cb117641cc31c85b520f92ece14781fb05fa138423e80f300aa027c56ec6f3056a3eaa55cc283153103be16a80ee93bb07ec09b904120fe03dc37948fb85ee190c7d1876e8cbf3ba43e08713056a0eba0dec16f03ae1f1437383ae837306f414e81b88c1b1eec24e8f6c8bab36648168df48b070d0429c457789722dea233c2cd0966023c06e423787f608da225c2eb0631075e16a84b90db63bbc0eb43af85fa329211bc63908a508d67f88f25179d075e3628f230cf1070617b8e40830f1b7438c822481df1b6c7778f0304423bea028ca9516b6190c5a4404380a2043c02180e984220a345d9404381de010c0c382e100a2043c0748065182e119c35484f5015a00ac238801d0aed06fe1788e4081d303a402182e1030e13340df867d08ce03bc02880e10d52014c109823501de010c0c38051021e06fc17080e901c2014c15a830d00ca41dc0eb8147048d014e029824881d303a40288467157203bc08781c100ca1aa462481ba8383010c1708187099a06fc33e80e900a2119c077810f0d5207041098d23046b174c2d08e068383035433584cd09da0384170867d009e092412285a1076a0ebc5f18157094e070434485d307fa11c4623844a8383307c306865f1962112a0dfc467030e035402182e10cd603bc028810f099a03a43548235038203ac11e823703aa06fc3c041c181aa0b8433586210c4e13342e986290b0607022e9c5d31825160e15a830d184d0706276830d0582325c0e08c1f0ca2155c2389035009e0eb41c7844a846b061c06a80430cd6014408786a90cf6189c31082e101de0c342c18c970baa08d22c1c62711f6381a2bbc3970895119e0c3804305c203bc028810f099a07f4233867d0bf208ba233c04301de189c3108bad0cf62fe20e4c5550bad061e0888051864e010c34980ef0602119c028821103f63eac09b8277039202c46f8405180a204042338b5313122d6c39c8b1c80a30ca402190c108ce03bc18080e9021615dc4ee82b50426014470385a10b2201940e68f9703a50146170867d099201440c38b5313be07ac6ce858315fd27762bb80ef0602010c170866b01d22d4c4ef893f03d600fc660457796a603a44ef893f05a2010c3148b5b0aee3fdc58e8e7113ba3902566c4e105fa03ca262c2e10c52131433e447d85fa43aa233c69d0085112e2258b1b07d62b32225c3dd08950f262338ade84cb3c5c44b42339a562aea053c3191dd63d1a021c0ef014e010c0fe86aa82f305e433a40a78652010e021828d00860a0407780e915ba043c05389e1152e2af417588970e5e1c6c35386ab0ba211f460f863904c9029e1e4804315ba086405382328793302c56e810f0d4e03bc35585d11892357c58e806509ea34fc01583c91ab1302e0748add1576079c4ef4ab9985626b40f58ab897c702b418684eb0e052b7619380429547006c0e84981814a02844c04a178b6a01540e8497788da0fec3ddc33b1e75112e1eb8adc8087112c02186aa88fb0194077444b808603bc225847c8e3b00a40e8470380ca03fa23ec0430d4d09866dd8686846b01944a840438086084407781371f5600740b141c982863eac01181d080872d64021823482b71c74130404381de1c0c021815b0392084c23e41c982020b7c34b80ef060203a44ef815b0f762bfc2fc80d51a1e091412180e1024e0eec23e83470822072401b81628f770b4c3b683d10f662a04551897682b72f8c07740438e06040434b80e913be0b4c07783010c2a010c2da87bb02b618ac3118bac8f772a644b28c8f031741cc17e84e11b99056e4c48aa318b1010e07783011a0603a4077804303aa04e40ad81d080871c0c16f80e913be010c120811b16aa03bc18080d50c9218541698a171236059c33a87bb0315010e01d8043181531663d98d3097c704e40e88bc78036058a551cee90f42096c5904a1785be035420881cf027614524dec5310b55254609d81d08e071c0c08849038b6a1a0a324c6710c911c0e4818b590e0603a465e470396b21a5c80e89510b6a1c0a4a8d01d12a224fa4adc3fb08da130c19d842284b71f047f7866905ea034c77487c121d6096c02a872102ce074a4a8c58d123715e42ff490384222ecc08548fb856a084c7218be70a291e8617a8c3684b70bdc27088bb04b603ca381c93f17962d6c2bb8b1d1f261b622bbcb5b05ee2a5223ecbad024e3dd2208c66f18cd0c1626187a0830f) (ReplayFast.packedGroup 6 0xae41598275093219b424f8a8f88a2197230cc35d00421864041841906d2331c5478c448c330ae415982750c320d8c6208c87198a09446538c87057a19bc159866d1e42073c67581ab13e9186687982b9056609d46638cab1916311466e90090a3a3b9c3c385610cde17b47d08cfe84ab007439e812f06ba055c0a580212202374c24c849f08b20aac15c853701060d147df8403083209140958bf504aa336462b80b71865095615582b9048a0acc13a8255190630fc6638c1d04be10dc5188089121d095687986191872322c60c8c9b04aa10dc1108a308c33094c30c8c551822311428d82210c021e8c7f54619a0121bf43ad8619086e2a3e05b8c228c33094c33580b7151e28c432386191861440624c849f08b20ae4159827506d233cc6638c8b188a3414128843515193fa629b84f29c7f0a1c5604dd386d20dd466e473d803a052c64881571996312c12882b3057a055415c8275003607346598c01035227d2293c6710cda4402097cdd30a4e04bc67b45279ba61cf477381571996052c6488155196638fc6258f790cda153c2938feb21b23f247f481a7049a441c2178fcf1a3904be6e9873d1dce055c665814b192205546598e3f189619bc336910d180206a47f4812f1f3a14ec126910b1a4944360a5815502ae374c659873d1dce332c6488e3f21ef008c6254e3f8ce219b471f82511f9214ec09790f71a39374e39e8ee702ae05540a586710cda374c00e910d0a8640a4887801b17c9443e71f8fbb02663f246698cd9034e43ea886c14b05720acc0ab801d04ea1cf47bc866f0cda30e401090f319161b247cc834f193a10bc331855107823262885c44d0cc5441e0ab91072213008c5f951078e7a3b9c7ce91058046303a880c5530bc1374e6408ee71946402400e8c3c8e7b055c0aa814b0cd61cf43c38dd319663204651854308e632fc29a9101198644146578fbf194e3cdc28e84030672106c00b8c1aa20b150c2398cbf0ce2017465385691f821544881c5eb197544062a18473197e15a42b2851d194e43e47df8caf200643fe2f58cab0aa632ea6e9c78702ae052c15982b91b8e332c648802119ee374c31c8ffd04a63e7413b8c4b1eca1bfc3a690d9085e02cc07b90fd878630026e9c14b0f0e371c648802119ee153c69290fd02661bfc3a690d9085e374c2a890fe9ba732446e98d1ca1ff19bc3368658a1fb34940a58c910ce219b40d381ab1a3a43ee2a885e0a1f319c433785370a2943de0d385e0a1eb34a48138ce88f371e6c2398d2ca1e715042a18c8aa1e315a42f185dca1df33dc6728365173543b628e851b19d943ae0d48046a1d314cc77850e58a3a0d8c7d850e18aaa057a86fc5430ac9011e2a180469603017c58048cf8cda233a86ec3071f8d436e1cf83bca1b3153c7cc507985e2136483c906aa1af1b6c7ef4dbb9b763dba86ac49d091e108a869c4c30845434605082f51fa53bc625d846b1de12f0e16e8123178523ee10688faa19f07a418150cd859207a42c08e6b0605432e256886ca1930c4c7d24f338b223cca84dc5a10c4a19f22cbc05f0b2d1ee653a861b0f713cf617d86fa93bb0a3c4ee4d9183f23cf25f3c17317cd0aee17d8d90813b005404e42a9859a426a0d0c2bb000e15e415481a0853f0b2c14f49f185ee27c285cc2c72171391e2698e4709e127de17882ed05d627da862cd6906ea35d2861c2d30ced42fe16880dea17b155c33150b9a08a037a85bc6db113942be29983489f47105c1224f2580ae3e8a3b6cf250ed942b6177870e9dc722c436282b51dc53df61778f7c8b9b015c2e650a780e606ea69cc07b00f234e2852c55b0a29428e21384250c560d127fbc3b51fed425e039807b1a8541c68378d6920e235d284ac49d091e109a723ce470ee142160ee89b0933b07840f3899ca1030b7402681a0a0fb133433e507b805a058a60bc2df182d0ff623488cc8427084c1fe4b3b81ae2cea83bc2c701bd41be8378ead06ca3ad2838c3631add41be1b8837d1d5141ae1648776a0d3156c85047c787c60fa456442698f8e09a2832ceeb0605418e178898c966311942308b30a0bb27a451588f50d7e251a82cc891114e076c462500b85ba402a827c2e1212a19f237dc4d30df5411e26483b6a083132c1db46e589aa1b94078503585de0c6a80ec62b04850ff631183fca00b11842348ad8926712ac25684a912653fde29783489fdf0ab415182489fa7135437280f29f8f124c3464d878cda08446c3494d8a3a2e9a43ac87512993ede232846915ad3e96277811092ab008c0128fd2929b25344aa81dd10f131d600d8c74931b0b244c68ef290eb21d44a581e110e521d60ed81e710e93e8e17c908a9b270bac4fa4607848a181c5aa8d929f27386c6ad80b51bed3e062308465165d368e16282c9111d01a66ee8d6300d2368a681c2d50db63bbc36290cd0076340a7bac0a303621c3a6f9c6151be52a2609f8162930326045444f5985923bb2791c5350c5d3c0e29a86349e0314c40954c97992e2982138c2710c1d2fd61718bf49deb12e46ce4bff85f62ffa496c08912593b4e2758fc28cbf0c1c32f4ecb9dd21c3a064c2f709c2028406480f284530b0c1144ec18626043a4d1c2c3058a268a738c2c90cf139162ab8f809c870bd417e8a989c7305a416586ac9c0f167c5f74df3810a08a26f8c2850451)) (q (ReplayFast.packedGroup 6 0x6442a88d1103aa181c1b88783004603045ef41d5a1f214ec29b841906920dc40ea878708e634cc2f58b7f17562f5c1da8d2c83ab3de47cd90510782008c60441918326014c1b8834b21f214ec097816302aa00e42ae819103aa34dc23987871ef2414488241d58a6e19bc3358d1083230dc433687850f4e146428d85e30eb6177469681f503aa0642029c1930a6e04bc0b18155007219bc3358b8509fe344487c812f05560ae45d2851b0f1e020c201841916f2014c1108faf0406080451a8ba91f3a18043d14a3583b219ac33686390aa211245d1910714ce28fc534907914b11e3e1ae878517522e9c2a88ba289ff04bc87c8b9706da400c5d4855106cb2e8c3c1802316ed064e87c853b0a6e04bc0b181550ce2128c15f84990566124433682b903262e145c981151c8a154c13b8ba91746094c8838365172e13fc3c7875b153a2e7c39e87871dce04c42e28a828f1f04bc10181d5018a2de227fcba90cda2e9428d86011536205c550856103fa1e244fa85bf0e850d9609782ab05723fa41c38b790106105c5d2805304423ebc1018a34832704bc0b1878f03260d9467d41938f1e0554097816309fe14dc33884a3057e12642488e4503260d9464a80011a1a0e143d3419385560ae47f483870106105c0298faf032606423c7c03900561e3a5c5c0c719191e3e28c8155025e058c27f90f90a7600e4645878f1a0a2e2c3c38ee72066093461880c719e530c633684490cb92e2e87c853b0a321e3c68285510e7a33fa3c7c78f1f3913fe87c83330bc61d6c27f8c8b19f614642f28cff0aa234143c2835d070a020c37e84190182308a27fd0f90a6e19c425182bf09321244722855309fe34d42f2800089ff43e42a9833309fe34a464c85190f0a0e1437e8fe90c0f030461744ff8bca031c6868fe9032303046164155807204bc5c58c8302aa331487c8191198e154c0b18ccb19a6181c87c855319a6332c27f8ccb070630c20c8cccb025e2e2c641803906e2058c0c88c310f0e3de4828910898632eac66783658bfa1d6a0aacc83025e05546638163199614740978b8b06ca153c00781910ac61d263c487870f1a1d9c7bc827d00d63ecc30cc3d1006906462f1875b0be2333a0aacccb190600e40978b8b02aa33642a6837d02c606442a98cd309fe3e3c303c5e30bca1d6c66744ff8f0e3b9c3689108832304bc5c5800f0ce219bc28a8531024e333c0c887890ece1d5a0aac66f0cda11342ab8658807304bc33782b30cda0ae413a861909fe2e2c6418ccb187e150c0aa8cd91862181c66287490072331c2ab80bd0cc6111466447498cde19b47c785e30eb63c843a48cce8073150c01c87868c0f43e42a88cd30932124433884a3057e14dc7228cc7025e2e2c665866f0cd6382c66b860702463c8a705c51b174d181e7d782ab0cd60ae40ea80bd1992105c3034c3186fa0dc46628cc70aae43e20aac12f09fe2e2c6418c3f19960aac15c8fbb1dce1e1c0aa8c3106ba0e141be8371199233146638fe91f5e3e8c0414c318a52335c0ea80b518390646337866b06fa14a47918cd682ab186427f8ccb190630fc7dd8ee70f0e150c0978b8b0406064c667815506e2331c0c8873d19a5055628c8c83187e3eec77387870c72150c0aa856303221d262f28cd28753002428c83a889ff18643a484ff18624432688c4170c5930c630c874909fe30c48808d110eb614fc27f8f9d1dce1e1c39e8e0a9a2313fc2f18d11070615a2688c7871dce3e748804c318e92186427f8d11186217ec64c4c3198620e0c3d34d1198621d6c68885191c1702ec6274d118a7e15843c38ee71a223e747058c989a231e148804c318a7e178c3ad8c31192a30e464c85191c1615943c38f790d923442705c3711a2306446454c318bc61d6c29f8f9d1dce1e1c05d8c53189e3f441b8819118891d6e338866b1c150646338866d03211bf66798ce11a22154c87c44ff825e2e6c5c28b7d186213fc8838ba30aa62e4c7fe8fa106da2e5a27fcfbb1dce1e1c37e875b04a6150c09787a70ac20d7427f851d0a36191c5c78ba5086a020c20b8b96a20f19c433585e30bca2e7c705c193137930c67dd8ee70f0e150c09786710cde19b487c8b8f0a3a15842f185150a622e7c2f285d717451d2615c82b304ea04bc337866d0e9230c481b8ba89863440470585571861382e338866f0cda43e428a8517220e44347058663088a443a705ce0b18ad443e33784990cda127c32d8452a21b02ec62551078cde19b48838d2519ca198c1bd84451a11441e337866d070a0df46778ce1088a198a3a4c2b9056609d40978749220d442e1b8837d19b9441e337866d220e196c5d45107817619bc336865b18ad1d260978749170a440605d8c388e9304bc3a48551175230c605d8c568e9304bc15c82b304ea19b42ae8c3104a22df4625865d188a0dc4284853b0cde1264335849f085e11447cc87490e9a1d9c3c6847318aa18b420b8403188214747f94c318a7604bc24c849f20661bfc3a68c31085e11448808c4501762e4a880c12f1f320d747d08371189643bc05b8083216310646144fa186ba04bc5cd8b7d06c602dc5c78b790832020a618c66d0cb91cf628c90b08c3304bc0b1425584a6097c61f4155990630fc6638ffd19b104be0a5815502ae04bc39e801d04aa008430c4c1186fe0dd467046198c32) (ReplayFast.packedGroup 6 0x19ac1c3850704a643e427f851b197e0e0c6e3450783e6141c6538caf148632fa283d0ed0a86437c2b0838506fa17b437e43a98a3a0df47f9438780de3b9c3c386ff04fa014c2a1803902a607cc1d490f909fe146428d8cbf1a0234b41c190c7070e3c245eb44ff8706158c2fb90fe875300e40f9806f1dce1e1c37f827d0df21d9c029815321da0e0c2a18563075217dc65343a98a86158c007806b07ca00d2191c1990b6101be0298383007219bc3358253064600e40a9805300de0ea47e490291f3e069c5fb84ff1f76008c62044ff99d619c433690fb19dd0c8e01c815300a601bc1d484ff0f1a09f4007832289ff43b486f43a98a86329c28e81f3197e159428e87890ece3fcc0d98403183608ee11c809a83e719bc335825280df014c01c81530ce2128c33782bf09321244335853703e601bc11d8e45198614a41298cbe847701bc87c8cab06ba08ec65f435d8a3614a46618551174e32ea11dc5370cde19ac11d86350842105c60d80c3195d01be87c8543206609343c38f7906ba32ec2a985511956330c7d98fbb187a01bc1e18bf086bb1b445f887871ef214dc2a190330ce2128c15f84990922008c61e8fbb014a330c7cc8e45195507ce029854300723f240f985f700f60d7411d82391a6630bc28d800b1f4d0d767e49029181214dc2a19033049a19c425182bf09321244336835d1a6a391467f83a9218e2f4c20f8d2917561e1c7bc90d9014a12560118c5287531b0c7bc8fff21b10d767e49029181243e431c80270ab907ce029902921f23e7c0d38543206600e4337866b0aa20d741d490c7092a07cc0ea852909fe141c20f8f2317ad141e337866b1e4634b227fc5370ce219ac11d81231a5a2f5c1da85b083e7014c01c8543206640a487c855106ba3e7c0d383a9092a093433687870f163de438890d90c8617740f98123052227a40ed8ac483e700e47d781770bc601ec71881f2892b431c6078bdb0bee01ec01a800b186608e420f800117561e1c7bc90d9014a008c62b43a98cda09f43c690f086bb43e42a8855320522fec6828fbb00463112129c23b1e4507562f98baa80a7014c01c812f173632440a98cb300f6075468e8fc90bde1bfc37b827d02ee00d4007800b19ca30a411c8fae83ab00e40a9805319220754013825284ef0c9c330425382a632cc0978cf704ee43e402e82531a4909de67b85511a4a3ff487b425399ee153c5cd807b0cda33941c9800f006a1b0c5748ee71ef240cc32190d883ab32446598671057a0acc33681cd1802178477e81358aa633da029c12f1736014c1bb8ce480a70d740978b9b026a014c0aac36b19ed014e0418039192204bc5cd81530922127c0298faf047608e481d8426826b00e4648812f1736054c625815519ee014c7d78239026905561ae8083025e2e6c1b78d09083204d605a8c2880df3de486c842f0929014e0bb90f91966154c68e8053179a066468c85e900f61bda029d0f90aa634740bb8cb300ea17bc37b403980a6055401c86710cde19b403790f919ca0cac09a85150a2e14c429a81251a3234840ea844d0cb107566488115056619ac15c82771a4a15341298f9d0c021c0454f89ab0afa141a09ac05300de43e4648812f19ee43bc02e813480df01bc0298c91007204d42ab855103a90d9667b812f006a0d74877836f0182020c8588d0883ab347467b802318020dac3c14193818e342209ac053192204bc0b18155056619b415c82771a4a094c09a81fd0bf6347455089f50b8a2a1209ac75b026a34620c8c0c1185104d6335866d15362a7c2c089ab04021a92037c053025e2e6a02ec54f0cde19b432c806f0cb5014e0aa8039025e058c0298135170a2e3c097805d00562e4a02ec51d0a8604bc1b187851752064402e8f8f08e62e5c8838ba508923cac5d141918a3a0d8c3c28ba90a8619b43c38ee71ef204cc8198f99034e09342178fcf06c904d6029812f02c6055401c813506e20644007851d21ca1eb43c4878d0ece09f430c833683230dc42a08c87032233bc0ea81930ad107561b885410cda1e1c7738f79026640cc7cc81a7049a10bc7e78ceb0f06008c5fb41919f3a3e340ea413580a600e409a819083ab150c3d381939fa2178c3ad8ce8832300ac66e4135807214741be81350ece1e242b2802b21e504d601c8155032607541be83a9032204d464d81b3183104d61be851d0cde19b409a824d018213fc611844921790ea628e800f06fa0cdc1d18ff3080600e4338866b0136025c09381230b6200ac67d80e107522f120eac37d0a3a14fc2b287871dce3e740158c8a83270df428e866f0cd614d40c9853f0aca1e243c387671dce3fcc7ce84030c6a08fc0ea41938a6a0df428e8671094619bc15f8499092219ac0c985151c8a14ec2b287890ece3fcc0c88403047e18d20c9c37d0a3a19bc3358c8b21be1e243b38ff3080618b20c8c0c11865014e0aa819300a60644303803917161e8c51a851b018e344a51ac37121be1e34063827d1e86008c5fe460789fe108430347a382aa04bc0b18053032213fc25184990922127c063905b0f5d1e3e64680c31831181e29b866f0cd618d411f84ff818e030461241918326014c1b88537007219bc335819109fe344464d44ffa1f214ec23987871ef20d3c1e1802317d907560608c188323014c0c990f90a6e055401c866f0cd6))) (q (q (ReplayFast.packedGroup 6 0x4c467d8cf7028e32ac2fb805300f60524663812f0ce219ac199839303260e8c1d385b103322f120c9c51d001e0cdc3a0875907e613bc06380c119e610b461141318072002c02e853502a633dc0a38cab0bee04bc33884a30cde12442bc8131076e0e4c66e83a5158e3e5c2ff413180a600e4005805d0a6a054c0a48cc700c3031c0608cf31846105c35b405d807200b4030857900ba014c00580390292051c6638cf719561e6c3c48767018e03046798c230262337400787568263128c2488419205e3f941de4061807201840a090f880c304c402e80530072051c0308531024e33a465b8d2d0f361e243b383a90366100c04d8c2c80c304c402e8053001600e40a386710cd6054c6558d0119ba17dc239800f00c21e245e287671ee60e8c1918cfa82a719c433790a48263002c01c86710cde33dc68c855b03dd0176029800b007205240a386710cde14ec87c805d026207bc68c41318072051c0a4800b00a614ec87c805d02a604c4338866f0a7e064c0f7c5310a29064e66780011a5a15a43c48767148602ec6868239189d054e0058039028e19c425182bf093212440a985f70a7e32ac6618cb70a6239120a9c039028e19bc6598d190bde14c485a8d1c80bb01742fa85f11965017602e8131998a339466e853f19de02ec620844d00fd017627d800f074a0cdc3b387890ad200b467b4053801600e40a3812f0ce2128c337849117362e245c9855b21f214545c785170a6214d40928127173e2e942f985690f121e4c3b383b7074a0cd402985890c362932029c66b160a186c2be899e806b1e4c30b8588801704bc0058053171e00e4097800b1736147401a814717122e743c38f7900ba01d65d18fb30aaa19c433683c30bc2072c5bb405d825e002c4a68b9a80a700d401c812f00162e6c0a38b890ce219bc29b90f90bee3e5c2ac8ba3175215a43c38f7920261b241ae8b76806b04bc0058b9b06963e2a005c36b0072051c01a8cb30292332c1a586710cde014c29b8f971a3a01d43a5874f0eb21b2c02e800b1852064c20c902f00f60e8c1f84075806a00e402990f90ab23494338866f0a6e3e5c68e90130d9243dc6004053807200d41a58ce5001e014c02ec039028e32cc0a48ccb00f60d92029c6c31ef2014c692854b069e01741e08d1c80bb19c433685550bc2072c87e40538ce219bc336855900a6196c21781371f32151c2f08d1c806b00e40a386710cde0dc401a85371f2e01742b4806b8bee440a02ec05d007200d4338866f0a6e3e5c1b885410f0e3de41a783c1078602ec24a8c0880bb00e401a86710cde14dc7cb83710a8205240a38ca319a617b42b48fcd0f0d00d61b880390292051c02e81311946331466b851d02a6048c5ce800f0f121e343b3827d00d600d41d18075009e2efa098c05d06e215043328131001e099c0f98b6d018207ba11cc44900a507ce0a9823f04ce003c1b885410cca03045b381efa1ca1eb43c487870ece3de41d4806b1f3212bc1fb840d0736135c24441538cde19ac791413180ba33b406380c119c2308420d86b680ff19bc336855904e6198a02ec0390292017466280bb00c700a4620405d86e2003c3a4902480a719bc33685590cb100e6097803902a6014c02e8c81170a01fc64381ef1916018c3c4876700ba014c0978b8500fe321c1be803903e604c464d41ef86fa07bc64681f3193601bc64e85290f121d9c098c3a9080604c2037c66f0cda01ba0f7c37d0ce2128c15f8499092207bc64e8e450a6214d464a8c9b0be636fc52141ef86fa1474007866f0cd614fc85981a50f1230643b3823907523f142018f03193504c60d9823b183101fe097805d170a00e40a98c8100a604c464584990a6e124433884a3057e391464e838300f607bc64681f31fd2326c60c8529001601fa0f7c0bd005630e2098d0f9025e01745c2803902a63204029834b06e204c464683970bee01ec4b683c11932154464e8f27209504c60f98c9b0a360dc45ce807b0f1a09f401a800b183208e420c809a80bb04bc029854300ba00e40a98b8904a61e1c7738131049a3de43c481f3174a146c0f78b9706da2e4c1bf8ba5049a0e1c5d48601172e1d9c08a86710cde1244335849f049643e428a8b8f084614c41958405173e1d0c5a1857b0669092e126838717522e2415e82b30aa6073c5d1824b03560d5450043878cde19b481b436d8cda0db47f190d91ffe2ea20f7c053025e017401c81531712094c3c38ee720522ddc0f78ba91f760d760118b7c84972e2415e82b30cda073c5d181ab1456190c50d413182623fac0d381ab1726149c5d141ef83de093412541ef8cde19b40f78f21172638cc5d1425380ba04bc01c81531712014c2a185f70ac2146c0f98ba483ab0dfc5cb406f8aae111432c405d807207cc029806f1dce1e1c12983710072054c1ae838703aa1bfc13e90c70a8619c433590ed0ac6178c02e852917ae13fc696405d80a601bc773878704a60dc42a185630bc600e40a9835d070e1e740ea86ff04fa431c3a690d9085e19b402e85070cba154414690f5083e2f4a283c6710cd600045ed84ff833226f202ec6710cda175c02e8d34870f4394653435d80a6094c1b8806f1dce1e1c01c815321f207cc1c3835d197d0e1e029806f1dce1e1c12983711b8e014a129c06f1dce1e1c37c876700a6150c01c81530cde) (ReplayFast.packedGroup 6 0xaf424c82b3003e008400e801b027603fc0e681930352070c0be863719f5070e4cb888300b2252a0c9cc0106d22fea09dcc9106d2322a09ac37f191904c61bf81ef1919043625184990922127c0d490aa80eb002c25184990922127c7858c6f18e614640868ffb00ea0dfc635806f18fa054429f8c5b0ac21e1c7738fbb080e30d203ac00b18de31cc28c8f0b02a2316c8758074821b002c1b48c730a322e743c38f79029201d600d8be880bb0764007801700160174086813100ea3c2c6378c73170231a41c189b70a322e742ff878702be3de40a4812f17d101d60ec800b026a3e2c28f815f1b8e1e243c38f451ef210740068b93174e01d209acd19173633dc03d852506d6071a098c10d03b2005c338866b0a5e3c242d585b10bf204c45cd8bcd19ee2dfc68e41318262178c0ec800b0cde19b47c589bb136a42840af853b0276092c4ca87890b8a3d148308bd28263002c09a410d83b2005c00586710cd604342978f090b56178c2fc8131026b2e046348bb516fe31da098c17b179a2dc45e2807b1fcd0436005810d00f604c46398d190d8e33ea098c10d00f60764005817d0bea31bc6348519174e25b436883c317d2057c097c6710cda15540e585e0821b002c5c0817d173d01760ec800b005a057a00bc00b057a0aac0cd8f0908e5003e005800f18de339400b817700ba2e6c1bb807b0de10176005817718de14ac00c815119223ddc377805d004233da02ecf7906be414400d8c00802f003c6728335001e33940058c6f0a56006400b86710cde1244335849f03de342402e85b107462da43a281c302420864317813080bb3424248849f0a5a427c097400f802e076402e800f021a17e400d8192821b04340a88c9900360efc604410d821a04d20d9c1ef18d504d61ba851d001605443ce8c5a821b14f41ba85f70ce219ac11d84ff04960e8c3c48f4503e205dc2d8852d1c12147433586cd17ad003e00b805d06ea17dc338866d026a003c0868ba30bf20722086c00b17021474338866b0a7a409c27f878907463d140f881770b6214b43668ba4801f005c02e83750bee002c007807b03660edc2fc810d18ed0ede1ba88ca836701ec09a83750bee232c2fb807b1fce003c1ba85f9021a00b467f413583b2002c0af405d8016319428f85f700ba2e3c1c1807b001a06cc7f386ff190d01760058c650a3e17dc02e8ceb174e008466e405d8bf201740a88c870016319428f81d9057a0acc0d381cd004e374c023401783b2002c15e82ab033a005c6328ce902fa26e467281ef1821005e24884a3076e002c38880170a7204d41d28375159104d600582bd03b20aac0ce86710cde31bc0be83a50bea26cc4df835f0bfe04d428a40178e22124425183b700160af40ec82ab033a148c00b853f0a860dd41d289b302fa31f40308c5a8a47002c15e81d905560674637817d074a26cc19ac37303de342200bc3750be6148c3a083a5001619ac2b1855f0f12005c3b38c15066a08f43a4c4030b651d062f98523003205f471b4711801619ac6398d190bee006429583750e221d047c787890ece3d1411c8121080608642d947418a7e150c000806119291c4668c800b0ce219bc29c8d2d0e2214ec28a4711801631cc295866b1f1e1e24366c6cd15cd1bfe0168cdc8dfb1bf437f8a190b72287237fc5c50b7a2d3237ecb19141216ec58a46d1801631dc0be8d288d9b00643b38f450472186c09046cb851210b2364c3fb08d6108a361c0eb084a109c29983ad06891ab66068eeb17fd16be183816f12aa1b32153c2b5054e09021dcc5af0a5e0ee2331cff71ab219f2316c2bb1dca3da230cc1e70605185e10887128c0f13bc35345d989de1aa2226c2f109a612ac22643a785860e9a191c2c7064509a610682688baf0ca46ec455b85fe156a2bdc28b1ea115a62698b908ab70a2c76b455185fa1c3a2a5c329064e05922a3c2d1203d14de00581648a631ae433c4473857a11ca294c3690706359a293c4b107ee02343dc4507989a42b227fc51d0032157a27dc687138241aa257c2ef219d1256176831a891313bc355447380160672233c2fd1c8d00e601c90ee83030b440c080de86df07dc1b7444d85923d8a225c2c30512112a216d0ad1dd642a220fc4ef1d81105e23080a31fa510167b0831887e71d4c1544187841a061a1f8c5fd0cf90ea62338761081906c685680a303610e9e1448318854334bc3df829b180508961508224873716745d8438585ce03aa1bdc2d706f50df678b80dc86f70844145824486e30b24798427384e639ea1b7c3011f110db6837836f070a0dec755436589d2129a1b1c37306ce359a1aec76d11a9045e08b81190d590d560fc8e3a869f016423e4339a16e1dca19bc6dd0ebe102a191c2f106310afe30a80850b9109de01d8c8884e73a1c21b8e1a84a701c47ab41c7801a071a125c51f0ac508ee1d38efe8473006419c41f385aa3c6487341ef89f209da0e2c4ef0d45051e335866d028d06ce2a1807b0bee3e9a0c9c671057a0acc33685d70bba15540e6414987863eca0a3c3290d4904c6211812f9a42101456b40618cde19b42ac826f0cb5017633685dc80a719c433681c50bb100e68858b9306c62e3a005c039005a014c005812f17260e0c67b405380a6002c01c814900ba14d40a98cc70262018466e41318072017429a81530016)) (q (ReplayFast.packedGroup 6 0x11c6418c5b192a2fb464c8207078a1e244638f4500da3dc45dc8e531831011e00580c718ee31cc5f48519008d031e2a1824b0f0e3b9c0638bf3201200745f240c78a86092c3c38f791dce147c023903319a609440a48c53005633fa037c01b003a07f409a82b3057209d403780c7004209540c988b513ea016c54240c786fe3452053c00f0016057203cc00f0016051c0ae406f893219b424f8387151d01ae664821f1a250186680821f198d017614380a680a7002c0298c6118f6088460a40539f0a087c1118c1c8073002c63e821d1865005e007800b002e3a3c29b40178016003c00b8161005a332c5cd80390016332c15582b900a6410c121809b018e106468440538322332a01ccb9b001631bc67280390a56030461480531b6e2f32029c00b18de2dbc3228796802f00740058c6f001e332c15582b30572312c00b8219048609048218ce5029e14ac00c8275192204843778ee71f3a403c692838719ed005e625800b18de003c6658017043e08746908c29208633940a78c910042026c67b841b1a120d848064017801e053c62581d919960acc335866d057209d46488251147628e405f8d09065213e4516844d1465003e005866d001e017400b851f0a32043462f86b518e5005e037800f00a6044c00b805d00d601e4126800b00c204543c487871e8a3de41938133025e31f2099c00b0cda0e1c32e842f21b231a4097c00d078d04562a1866b0cda158c2f186a5064a440a030c05d001e014c089801700de01e4030878921bd01d6192815e80c3018403a805d001e014c089801700de01e42a181151e8a04bc3a14061801e014c089801700ba01bc035807904ba150c0308281001619ac33688351066057c192856510361e1c16483171dce1cbc7cf87c1057620b203ac01700ea01aa098cf7f062d04be00780530226005c02e806f00d601e412c825d00c20a0400586650cd619b40978aeb02be0c9455382c9062e1cbc3988eef026226ec0fa820314062b940b685b716d61c82098c16b0afa3734390412f8a86002c33285650f0e1e34773827d1f3e16fc0b68c7716d60034090841d04a60b2c1f74079825e326203ac66d0c7a2ba2035c05d002e003c0298113001619ac336806b197631dc64c83250a8640cc77386a50f0e178c125406b80ba005c007800b0cd619b429e806b206601d47738c5f0f0e0c942f58bab0d4a17f4639406b80ba14f4037801700a6003c0058671094612443358c5b1902147c00685eb04961e247a28121083a08640bb80791772047c0358c9480f3014c03c806e825f002c62d800d0a7a17ac12587891e8a147c090821920be2ee403cc1ef205a1e3a03ac53d20663b9c3c385eb049501be030805d002e003c029811300162e145d18b810bd6147c5d38b93008e009c5bb406b8bfa0ee42d5406180ba005c00780530226006c0ac800b1902317c65d8bf100d6147c023c1b5008d01760078cb300c2005c00780531922044c68e81ef1a12002c637800d1ca2300401180bd1895005e0078017196607bc03c401780a6003c00b805d070605645c2405d801e014c00b805d025e01bc03a412f801e014c00b805d070604bc0ac8ba8825f003c029801706ea0e0c097813102b22e3a098c66f0cd614cc688412f801e014c00b866d064a19ac35285fd02260a040868159174a18042a1811500161994335866d17462e045b28b9f0ad61cf43c487871e8a1d0c773800310ba209c42d841d024204cc34082c9062e086c04ece390e61005e089800b1902317c00b854300d60e0c1bf83750a3e15845c48caf194e1e243c3806f1f7e3d147738cc3197e02747dd8c1b187a111c8154113822632cc097837f026104be089812e826307bc657412f9966002c62f851f1902150c3368ae90aca057c3c38ee71ef204bc0108caa825f19bc7cc8feb085e190c8188cc2822719ac33683250bf61a92086c00b0a3e146c63d407980ba34241c0806182b22e6a02ec15907060752029c00f00ba01842fd805280c332cc0f7866f0ce23e5c28b812f195e2fc41bf800b18be05445c4800d04a609f43c690b300c2330a02ec00f00ba01e48818cb280f301742f1866b0cda0e3202ec00f029a32cc65d805d1956002c62f851f174d01760058c5f022632ec659853d0a3e0174335815302a2092c5c487891e8a01e40068121194e14cc2978cbf196e17fc2b58ae3105e2d5a03cc00b18be092c3c4851f0cd600642af83a5196e14b43668cbe80bb0174016807582b23e2c0aa8b9a80bb00b400bccb306d232aa007c6710cd60764007801700ba01d42978f091d6616ac2f185f9021a05440ec800b057a128c15584990566124415c849f039e01e45e68bb517722f4c0d5837f0f5e3efc20c824917ae2ebc11189ee80f3002c09d807918de0dfc0d9407982f604c464880790ded04c609890610dde3b9c7e4413b8016347463b8c990a3e41842a190ba821b01d433881d9001e005c335852f0b5617e4784805d057a19bc24c82b30cda05440e7813b0042007400d85150aba03fc086863912ae280c4ff83c5170504360d6810d17d904ee0058d1d18ee2f4c7098c9880eb04ec007805d00ea076400b82bd09320acc336801f0042007400d80ff039a06a43678c0517f62f94193817d1ffa21d45c189ba83530af40ec82b3039a1b3c5f6413b801e017403a81d9002e) (ReplayFast.packedGroup 6 0x1c8a06dc2c30112411406d44ff8986172477d80850f7a3e5482b401588ca29d400a87bd09021d5400b44b7850a0a1c520449f897e19f224dca5f166e186c5ac449983ea1bca248c2ff03f63eac83f8137056a18e448181ce890710d42188e1e88e71f040df44499c3e388c2188e20883b30ec24e87ba881b02e40618d4a828f051c7a744079ed63bac76c44059db2028469343f18a8600321f7c4df00b23d621dfc7c11dd213841df80f287cf0b746c343c78afe12d41788114877f3a9445d43b987f611ac229423789c608da15ec30d05790ede092903e87530b2402e43a5899219f2067c67b019d0e6e173907c83670bbc86781b3219904be09782a8866b076c19a40538016014a1c6c2c30d95077e0ef8b00870f0a1447d438580aa429a0d4c30f03510de617f857a86db12ec36443638992426a155c2ab08e50d862ca8c06849f0bcc12743518e66218219ac2ed09050c961778618864705bc7034317880a13c215ec66b1b110ae60208c88856f0c3c16042b185e207ca152c4b51ce1092e12590a88537078c2ef907484530a0c106822883770b940dd427d85ce13341f8426985c22cea01cc2c70071099e2558114825f1b6c3b9812e8473185411c426586261a92131c4b30225097639781d9063501861fb806083330a340cc408f8972418c83586150e62023c123424384860afc120425985d609945e5424b8e5e3ba43e0824a8393072414d8ca884ab13547b5425389563bca128c93d063101ae163806a849711f450b9072847712ac2784239810a3bc2111c4d30d0d088601f80da802f119400b421f8956263210ec44908e9086e2668384840f130c15982b107f61b2427183b083e303b408441ab8c8606aa0f7c20d1951075617881c9838629d20e3c2cd18e1070e3df86c1074d06ee0fc839a83671cbc23c8fb8835b135427084df164106ae10682628353174434641a5834a232c1ec88c6834b0fa41f383d311b1066609b8f50831b06ec8538d3882fb063416b82b702fa3b420cbc49b0942113c27c90c0831b065c0be81a5031a0664717418d860206341528f04834b0c040c68f05054a065c180816f031a05f40cc82470a5a06942ca8e4b1792405c87041a582fa065c0cc82470a5a0694180816f0b5215b472541a5860205bc16b84110e662eb4725419782de3c520c9c5a70d4505f60b7818d05ae0c040be8cf903420b020bec16f02fa048c770419186da0d8c838417d82fa16947de417d860215e4003816f05ae104472581990ada05f20c7c06503a5063618082bd202e14da0becf9702b905ee87180f282db12ec19d8f3508de1274212416b896e010485c41558b4e2fba0a9c66709621c8a0a8c2ef03c2342c2e6414f82e63cca0a4c5870229051e7758f68827f076c3da40cd8066033209dc46109e104d62678016826719443258514825f11843db411f89aa173208ec03f031a424a08ac2c91cd60c6a089c2c7007e337c85f410d89a612a435c8a7481cb40e420640c785e20e9a053c2c706fa0c8a047c08521ad01fe1788079858612e4638406f8db63bbc7ef8f0f0ced01ae822901e80c312cc04783a8801b0034072903280a7063c0cb82c0808f079c6429088807302241448c8501b5005e25484f080233fdc1a485330cf9003e00b8011001e002c24c82b3007205840ae84f90652043c00e80fe8073003c00b800b0036058200cc4ab09a614c200bc017001e002c7ec4017802213e41948660802b12c43dc4011808e00b40238011002a127c251800b093212447fd801700de006431c844f15b100660238015093e002c24c866f0cda1ea463e4017801610bc218843318fa01fc61a4015801e005c023801900de002c338866f0556126433682b9093e147c029853320861454120853b0ab2159422787891e8a00e45248a45024204fc00a8a2f0c8630ca01cc0170a3e003c023806f0cde19c400c80530a66145429d85650f0e3de48218559002200e47f1806080c71f0415d4061998e0874611403980723362029c0170a3e003c0238011003201bc096800b0ce219bc15584990cda0ae424f824300a614bc28a853b0ab21594227878715b22ba45238f7909b204fc030835114ee10c417b826880a7002c15c82ab001e090c0378053199e34b410f8a4680a7002c15c82ab001e090c00b851f008e0044037806300c2014c2a08fb10f121e1c7a28f79023e0d44035902d177d01ae10f802918a9018e00582b90556003c121806f148d004600c806f008e005c007800b09461264248849f18d6332428f807919e63ec43c48f451ee230948218d1300d63d2408e800d00222e5c3d7814f1e1232bc0be8d0c803301bc0238017001e018c670802d001631ac00c851f0cde19ac6798ba11f62086403587890ece08e420186350a5a1d5c686406380de011c00b800f00f2029c28f80c719ba15047d887871ef20d4403140c7818e331c2a0851f1f6206943c483791839031e28f866f093219b424f86b1003e04341338d01018e006428f866f0cd61d9c7a282390242100c10c86350a5a1d5c67d410d8a3e19ac5c98ba517423ec410c87890ece1d2411c40c78f1242cc3d48d04814f002c25184990922127c6328ffb0016099c00f8b8080f300b4023406f802e011c1bf802d06d233ca023c00f0016058400d800f002e01e4053806f040617ec2fe85e30016))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c31c8bba84870b7409182110485158617881e31dba2e422afc73106e1155617882c50576076c76e45438c162eb40e9453f84220a3467a451b82de0c1c3948bc108220aac0a28fca830312e436c87b30302439a282c16f03ea0552281c16f034513fe17f828b0c2d12be099832e884f0b1c798441d8056103e01384f4877f0fec276908309e906a632a81a887730bb465041c9851207221c8c4d904c10cde27580ad01fd070e0e18e7084533c441144239a19e08e43974331866e3be4198821a871313d4150c0270a71094e16484ab0542094a1c2c3570a710d2634e810e866f410c759839a865b0fec263832d0c5213140498c171e1210aa198cff707350cbe27483fb062202b484180fe865b13341fd8629012611b421342798622195413c432b83521aaa11cc137077d000e00187e907b6212211bc5d11979004617384cd0022086c4b583490a5e0e6a001c00310a507c61cf851480eb01d40b041cb9dde1b6c7ef82391df505b627183b882a718a478d40bf89620452001c00310621fa41eb88488177003c25340b786b614241a24091868a0db2002c1ed193d000e0018005012202ec05b87d10ffa0f7434d8800816f000c00280910176040c3e7869b016d02ee40381030fed02de3f983dd0fdd02463f480050122216c348885c8123001442d8091058e1a6c42b81ed1dbe2122053c4b301160cdc8104005800a02fc237845b016e2132002c003014e1fa405d80910fd212e40a984e3000a000c1958331100a2174426808b20421b7436d875f0e62103c30d8813062230341b8880f102e19546158211184e02bc0e5827e82a7000c053885102a6213422f80b682a71fa405dc005011e20f41e8855f0d2a212a047c33b09fe185437190d50af209dc7b64005811e13640a980bb017e213406880d90009054e04780910006029c26c866706620cbc06884b90e4a1b646e78fdf0d8a20f4042803b0c19023e428808f017602fc06880d9109a001426e8848817f000c05340bb800612e425887f102061ffa047c003011e12e4053408f8cfe024418986730d4a000c04780a7900a040c3fa408f85e2044c03f80a705020a1c4068813102e048c6c88561011d029e17882c9014e08e412840918176041404880030fa102ee3ec809181221a6441340b98c2a19e42bc86e2816f12e4195833101160cdc44e4091812204140018804812302dc001882910561fec40f809109ba02e41e8881c817312e4198832f0cce034439286d907460b5425c86c501ba00ec042808b0b5102de34f88268123040c3f6400380061a44048884b01221fac048800307ba1a6c42c409180061a7c05b80910fb102de04887df016e3b543e686c1095e16e4678832f065a13843e486bd0796017c04880a10faa1f4c66087d6816f0244001869b0fcd0246001869b10920f7442b40058cce0cc419787250db222743fa400390b6158c2aa85630006041c2bd87f48007158c00181f101a6199c41380910a3612d4197833102a60bbc16480050afe05ec77482890e5e0c6c3f481e7107a21344098bd11019001605180d30cce024428d84b5065e0cc40a98eef059220f4426800510a1024617782c909f21b9c39880f501e60c6c2c380bf01c20cac05c8091016e36aa05cc32d1b5a02de03687e8812307641c483850fd1001619d836d0c2a038433a85791f69000e2b1857b0cce034c198832f000620ac17e80050e461b9c40f834f0fb100163f684c109f212d4258881d1042150c1c887b31d96208a001c563000613e40768091000a0422048c2ef0cce034c198832f0e4a1c8c39786e70b0e024407940058962213425a84c105de158c00184f9000a1bb4079870f013e02442c3872f0f8208dc1c887e3186e210a048c32b065a02fc05d8e011bfe0e246a4400585de0b242b187cb0e6e0c6c1b8885d20e621740ec84f90b6a20f440b841d02da012412585790076203419a880e800715ec33384f901a6141400280030662140c1978085016e02e42bf86e70dd23ba43768eef02a6146c35d872f0f9612d42a182c905de0dc40bd83a7018a024429f86d50f4a191c7b7885c8a871fb441085a9103a0cec3dd804908521274404861518760b4c67e40b9816e15ec18986a1020e150c3f98cf10b721fba05bc4f9017202d405b8565064e02e405a80b70146027c413866709f2034c198832f059242a439787310f821c940a984b50b5608dc195832d06763aa40108d688b573ba44278841069e1f8211bc83f107208dc7b745a9904205b440e4587859242a22bdc66709f2034c198832f09720b5439287230db21cbc3d986e71fbe407c5bd86771ed6021430a857b0afe028c05b90a910423bc4411457f959a03cc177882a8af702142bd8acd102a0dec40c457b817202d405b83270acb0cac1968e951d220e246b145638ac6137c42445638fd21a5434c8563104a0f7440f45638d2a158c02c88488ac73d6442b456183c2203a2afc55f0ac220ec1ee87da8ac30f441e787e68abf20dc42283e50fbd155626f84e11095150e3f686990ff1150630a895a8a7f0cc419680a3087114e62758e0c8a6f14dc02d805712f114de506805912b90596101812502c914c630a90c28a5b174c86e452b9fb60922291c3db165104c6178866902d20b14098424b860e04dc0e7824b056a0a0467a451d84063fe228dc32f0662) (ReplayFast.packedGroup 6 0x1b2627780ad021d1b1e32386a68d6b42741b046658682434a323cbf5021e026c322cf1b0cd62fd426584eb01aa0fec20d84a7073e02b47b383590a7118ce1fd84eb0a72116422d86390df51826277810f033b177c35484cd09d603542ce8203033a0abc0b883a10c1218cc29a8c75066d067617180d5033a049431985130742182230ec465161d177e1cd859d0d5116de1ed83e315e516ae1ed8a5487c323441f088ee83df0a140f745a382463c540cf867b195915fe289850f0cb115867c08b48880b002c2b2869b080a2d2a27dc289011239ca23ccc852041101647383dd162d0f1e01481cc875f168c2c9851481df0b2407790a8855714843649000828f1b6c7714041840634fa01ac2ef0809002e5a7800b006a03144738565078e01042b0814703ce13ec18141478592276c0a383af0e5e3ba41554041859211e40f3804109f71cbc774898505de261461b8b1688f31a54164894f13ae0bbc0f6831b0e5e3ba461b89c4878f159400580c511ce0f1c4ec810308f2079c8358b5088fb12c473843c791ce1a5408183c688f31cc436d8bcb12710f1e2db8938875f0bc483583a703ce268429f894e855716ac4a74147935201744a7404188fa0c6a005c8e70aca031401a8041075e0f1c189861d02120c1c1e382c901ae32f42da8939001607640f681470b3e0aac5a8807f0bbe137423c8260828f0b2458a8b4d05e2137403f868704c229643e2828105ba15fa005c4b901ae3674005818f14a2297417884dd09f5002e0a384b91b3a0b2418d898d0e62185436d90211fbe02143228a5905ba1ca4108800a8c8b0b243228665001e1ca45288edf14b918764738565018a00d402083af078e0c4c08486b50b6a03142b2803500820ebc32388e7078e0b2430e81ed0d96063c36684b9038e294452e86c714611b3649d89230d8e243a30ec565006a010435a85b5018a0ebc32388e7078e0b2418d872f0f8218740c786cd0972071c528877d14b91b3649d877d12451b2e58a8a8b169a1b1e14386bd89ba098235ac035008218740fc8dd08c8f0bc41758a908c3b159406283af04c911ce29083e78c3a1e7c35743c785920c8c08185610d7a0c6c3978ee90f8211cc2da83c707ce30dc8398b188a3719bc7aa4473997a040c2b0832305921af418d872f0f823ba42b083c70d6a0f9e4c381bf12e90ebe4738695162e0f745a54041818a01042b2803507ce239c1898473021207e41f3856102de239c06a82e3130a0ebc3978587074e191c5a8851b14b50ebe7748c370d6a2c6418383ae88e7158416484730d7b07b45a6898300ba1ac66608a9a8ac30bc4177898687cf1a5447383e708e611f6177898488e70b2418d872f0e623ba477783c7179e2bb461b8970878f2c5461b8982808300d406288e70aca010434a8103061a035c49c81470972071c2ef83d115f1051e1788b508083159401a8103018a0f1c0b788e7028e07640f68af7169a24dc020807f191229642bc9080828f051c35882f120d6327c3978af708e62bb21e3c10311ce0f1c1f3c1ed16950f1e33680d702de24e425c8d9d078e0bac23c82950e621b6c6e78a4b07ce29e223cc6470e52296a1e3cc9f15f1051e48c8937078e24ea031c4790ac100d601a80c50aca11f450d86bd11ce1a5436381e1181a051c3978063130d1af635e8a1a8b17162c364c7950d711af647386950206303439787310f821b6c35e90210d92199458b82bb07ae2b6a364cb3305762c2235ec93b0576248a23ec035018a0b242b288e708fa1af450c8a091e0e2562363cb190d5a25d235ec8e708fa078458b8147130911f623e8a1a8c8b2c2476f8b3288fb239c0818939181a1cc436d8fdf010a12e483b803b20420784176898d0c2a04542bc84bd077a2cbc27c9094806b03142b2847d0c89000e00180348d73000c39346af80061d4233ac0030d5d11f623e88e7059219d45028aed05da078418d872f0f820aec34a8afa8ceb239c1dc8a1a88fb239c33a8a1b181a1cbc774898500ae1a5423e467591ce19d408183d11245191e1438a8c8c8b03142b288e70c8a191c5a586b9059207b418d87311dde2f3c57c46b985de0bb44ac464591ce1914473823515f1191e3238103126d191e32382c903da0c6c3988eef179e19d608189188c8f0bb408189008c8b2bdc1dc8a18818b15943238ab70d4203122d5c9db069e2712062c5650cea03145a58699020a239c39d86450b56253a322c985037a2d422d5c73b0b561ce44ed40c591ce19d42b2810500ce1a642ee86fd130a191423e86e7064e13e436d8ddf1bd203147ef447d88fa28747b48b188d6b1ad47a3834f14fd1ad654887a116311ac65a6823515f51a060b481dd031119d62b286a1126e1594473868111f2248c39c86748d0304142b246758d3224ea0c7c30d01ae0b740b781f9031d1996237808e8c8f15940838ab68c8b015c02c8a088c6f167c0248d1a864707e4191400b80160922208c1f902de0b8c18680d7031f1ccc2088bad031d18d66718c788c5f0124726461783c20bb40b48bbd112d183617681c68bbf07e452882dd06a2048c2c7903e8b5716ac49145b793b21cec5a545b1867611d484a45ab962a1cec4e245a9850e314205cc0b90ced15fe10888b08af70fb46ca424f85a6093a2b2cb4911ce0f6c58b424f82d2093a2b1c2fd01a619a45ff805702d2)) (q (ReplayFast.packedGroup 6 0x220402f88de828f3bbc0a341419dd2065c43f413d87c221fa020c141002204f434b80410d91057631688da8283004409e820502820c9c3ab8c2682830104008813d02ba1a5c08088f50282432c2d180f7004e18ca2d1c74d0021152e014816282830bdc0a0415d802204f402083270d3a08140ae8fdd0e050576193815c87c3228c02f88da832f228c7b488da828f38d40a3414185f6225209ec141003604f20a0c13d002200943ad413d87c20504008828f09de1d8409e85a30d4505063a8803707c200442778767032e17741b086a30282048c2a541418e9e3c6c5fa81411ece026a0cbc327005a00a40cb476780221d6e1008759864e058a3a8c041034905760ae81230e050f8602083e08e8b375c0388d5a8ddf16f45b046d19646289c2e28b608d6b11a4500454f8e8a283c02c895e86a7153c1a945b780ca042a2d2c13902c5064e2cf819286df050c1b743658cda0d9229cc3db164514362458fd4884713a461541658a1a3ca2020c04100221d4410087568083004402081650b3e16dc3ad84ef0eb21d3c5fa842308320eea211cc6d0ded0596020875b0b6e004427784c307f643043ac84230d6a1d3c21186f707f62fd400e841902ca0eec01086a30b4a1b42211c4e9032631b2020c5b709de00443a8875b0dde14e401b869d07f6007400f80210dee1d3c020845509160d14212842301263eb237bc01d0042383209ec7610d463c6c058813d0cae1bdc7b3475b802213bc3b382010eb51d9e2db80110ea21f1c100846d20f60e5a2d1c201184e1d640858bf50b46026a3b0c655016204f609e827a86430fa410bc3db15a1065e274832104020b642a58163176e04940998141032e085a1c5c38b20f516de00884ef0ebe16dc3ac82010b3e06340cf83bb006e020a3afc3db07da2c8a3adc18d0eb301243a74217842e11623a4c75900ae1d223acc97d00b625821c2c3851d091d5e0128bc68ea703dc0854751864e00423a7c10b0e9b0c8419b474b824632b478a474980b2284a10bc3ff042e318c28a474580b6015c4bd4741841a02246f843398672005a399c48d17a91b2643f86c911e91bde2ee836082671a24099444f87f6113c0158fc28d6f1324827464593823032099c361026512560f084948c6b256c15f897687a721941e98866835313a40d44409895a12a448943859bee102473c42bd82de0af215bc2b711c90cbe35b88e0856f21c44578c8f11ed067616482c710dd00460088fa48027004c4348089115505c6336816f056d059602485a707750046277810f033a13bc008817101aa19b427483fb098e129c17183110dee05945e88ce7070a11b41d0850b18c60d142158203201505960088171033a0cbc32a84e90622035433683fb098e129c3a1829318921d0435a816502650676277810f02e2067427786ab0c8a0f820b8c4ef021e00440b887330c6a1bdc39ec689040617fa31ac6ff189218d2399c19d002205c4347870391e6238400a88ac82e313bc08784ef002205c40ce83e082e32fd4355817101351bfe2fd8c1e8dab14442ed448987da0fa47c3419d89de043c00884890daa19140ce46d58022122436a868f0dfe1bba2c9c5930de3159c1cd46d589de043c008848902e206761f6868f0da905c626684e905c601245fa85a71e3602b40ce862709ea05c401381330de112262778489021d12de38184b687131d0c07b838889130b8c00884e909120c4439980d50cda0fec26384a709de1aac39e832f074219543078c628e870c4419b474185c60fec06a802701ee11643078c6307411cf600884890e66035427483fb098e1ad41978c490caa04cc1498164896f12dc538473389de2f44087853907091c9e2328a148e4b0f6c30e472383da07845134703896e1c0a388c12304063b82244c4ef0912043a381c289146d122624485b70dff026c5fa46fd850e2a7a244c01109121bdc7ae85b68c372904561861b15691bde2c78599026617e460f46f19cba1162368c13308b11b2646d814d8c5a228a008c011029a0f361e688d08d8f0b8c06a82c118c605bc2f04385898e339c0568384879b0f3446d46b791e6186c456464788ca2382303c8dd1152005446945df82ca145223bc5a50b2a14520a6c4ef029a191c30343af8646019a1cac657055f193c28a419b82de07d40cd41a3840618ba0a6c04909de05320cec5a71e361adc0d1401189de06740088049029b181c2d38e5f0d51004627786c7029a1b240ce86d10022181c07081230bbe188408784eb01fe0abc171839506b20ebc6528ee0872b043c27580ff055a090431082af184e1154666802f02b23e447704011829a1b1c013801b0c0e00441ca87c6829b13bc087819d0da213ac36480e10d8e0b8c23b83570de203fc15682af0c0e177c3108123048200dc0178141029a0ebc77046f18c0e13bc3638011003611dc1ab83928da31b4410d86068ddf0fb436ac3db07c62bc2368c19d0d8e1b4430384ef0bbe1adc11e801b004a0582368c60709de043c27586c901fe0abc36382e30bbe1adc71e46cf85e20bec4f846c789de067419686a6870b0fec1c290a2833b13bc363819c8d9b0fa41ed8ad4833b13bc0ce86a68d970c343814015811a0052304c3db164d06760ce86088cb70f6c595419d833a14e623687c6833b13bc08786c90bbe067476985390c3e155c32d8027184d) (ReplayFast.packedGroup 6 0x12b4849803f03ba1b8436c86df0db6047408c87c10e0e1dcc3428223030a151430285bf0a4a19d43c885890c0606ba040c9cb08ca11a43a789c2807b0bec26986690bc612b40688e471e7a13c42df85c30ee61b6c77780810d86045c3ee88dd110e0b5400c83390d8a3f7c33b8585007a021c30086af0d720fe41ce8dc8822f134c25684f10ee63bbc36d80d92122099c16a86770c02045a040c4ad05f6391c2e185bf1e7a178c31d820f11ba020408b420f89a6178c8488b29022f134c25684f10ee63bbc723866901a20b5400c8677022e0aaa06ecb2b01ba083c232846108d21f9c314840512b62b4206ecb2b05f613bc06e878108ca118423485650f6e1f9e46983ed16191ede3db83ed11b51ede5928635159d1e0626984ad1c8e424438140dd965613bc107846508c211a4361856501ba272c3a7c6351369083e17d84ad1c8e16ec3a740dd939e0fb4444408185f619a40b482d1095a03443db8e471e7a00643b887730ef616fc32185850e421b6c08b820f010203723a4c00b099e2cc43db90910ee61d24471458b8a42162a257c341095d0f8e17083e284f30a3413c45698ad22a6c3b789368ddf1bbc595474f8b8a2c8a1f1c62910f61aa210fc21f07c6228a371c3ed144d0f8e10f823f87b6283a11ec5ab1159087e10f88ad0b56087e11f821f062608f41f1864d91b60f6447743e38d1e0f8a295c55511c91216323832d1b890f8e46d888d0aaa23d219ac3ed07b6249a11fc335043e0c4c11ec4ef21920f8c1e68f1b17ea1aa411e823f19c61e021f1d0c9079a16747ae4335843e432419a82410e9e1cdc3aa83e3095211361ed8b0e87c70f6c30e83ed10d62c8c3478b2a866b131460b857900760cd4120c3db139108ee25684a91261087e11d90c9043e004400582df11e612ac1e6813b0c9a2f443b988b511c21d74120421f9b460bb447988db111a12ac26881db079a087c7b186150c8e0ff44ad8dc484cf272c849892a8477432411d86c3099e00440f082ed0a4612ac16483ed1ec60f6c1f18d951f02401431b8af28477078417684ef04761594267852309560b24133821f1ec60f6c1f185790c2a116c7c090050dc62bca11dc44d03c20bb418980d709de0f3427585230cce0b246068267043e1cbc39887370af21854382875507b61f9c30e823b090a132c16f80d716562724336831102d21c8410582c1196a0ef401d80e10a551f9e1fd8ce7182e25dc0078d22889b0f6c0f084ef0fce15941e687eb03c203a405284ab05923034226873108b640143f6ceef017102960528a9e8fcf0f6c0f083cd0fce1fae30e844d16511f9e27583db03c20bb418980d709de0fec6738c1712ee003c6918615043e2ca23dfc94913d6424c47b465387b2237a301c6030232134c34380170b860f9a326c287099e0bac16484ab0f7d141e1778506844f194c32690a10fcd05e610682cb0e6205e438b8226844b0834179822482f3199c39787310e423bbc0bc47e98af227ca3f3c3bb1ea60d040f847e3a18a1f861b9837f070235aa2d0c5a1169110367c9840d1bde02f46a345619b661582116c2c3045a0c623efca890a291f6e7b3887a8f5b0e4c23a417382e63cba2d0c46315bd164627685910b421eb486e85d30cf6370a332c6250cc91f660798ee90e5e433a3d6c5910b42124a3a5c2891e261f5a15fc2e7099a419c09542838506089a153cab914c501be16a806e8293048c78a874b057e0a9a09fc4b5029102761768283041a027409f472b83b60a0c1068130845b3c4411645878502161a0a4c1db05da052216ec2dd0f59029623084d305ee190c052847b0df51c7e1948f3e814b1dbc052871e841f19a417d8f3d0e5618ec31f820e8faf0a2416183148fab18543a047d381561b2a09dc4cf02751f460f589ae84af08441468256819702140658291813e1b2a0bec29102f91f3e3cd88a28f8f0aa443647bf88c20c5a3b0c1370de607443c481730ec10906108828d024609046498b748f730a1c55047b58332266a107c20f0d5d1ebe32188b48f5b048c0cd47a991c21e9e810886c8f4b07e40b78309028601940e647a38c72066238fc6430e3d1e86080887e8f3f1dbc45a479d864e388a20bc2fd082d1e6e17c84168f2f257c2e2897a83031cbc0c083028f2b16e467841a983521aaa2d4c2ef0b511e4e468873915e51e3e1448a6c8f1b0a1c45a478b858a0b0c4424491851e12422d6c56f0b591e260fe85cf12a11e1e17889928f0b2ac400a8aaa8dc3034437090888e931b6c2a3448f874215d416041978e92065a06dc28901b5122624e848e834b12240d2440f888e103a3a0c2cd0e8104d622e81348f070b1482a452788be149a0d5c2f703551b0e0088404893305bc24c4199860e06620bec1f702f9000e290800284a30b1c128417b85de05ea247c48f0d850d460fe8350835702940d5411d85a2047233ec2e50b3a19f23bec2ed05e20bbc4b0476d89561db23b3c46509521d9a3b6c2c9062d0f361e68af307b623423b3c28905860c5a1e6c3e307991d867b385f907351d6e0918d028ea31194498414785ba051a3a7c2ed03b60c0a3a6c465021904fe162813e8e07236444c85bb11bd1b2684289fc8b4b0a4c0b043bf98fe269a020c0af0caa0efa008c01100820c040fb816f064e405c2d2463390be18b443345a3912618b44544197914e))) (q (q (ReplayFast.packedGroup 6 0x20210bc1dd0ac508467758324836f08447d541a78a7e22d20d2c4f107da14920bed0410a1a40f208cc4ed0655000e0db84ef021e000c10c817d0021000e00183cc814b13bc1a44003878e0d94001846108d21014155809312ee085c1fe400386ca029425581a5043200440ff800309aa13c43b887731dde0464145865f03fe0a2c34b821113d223d4861861506f603841bc8fab003a063208cc0a5000612ac86888b500330f6c542400386ca03540d28219002207fc18082d70006084414586490032024c6878b550c463eac00e87de8033069410c801103fe000c1458211036e13bc43f83791f5602c400e84710489000e0d281b70232000c20180a5095608640db84d309e21dcc77789531006259c16990c305ee00644bd8e470df614842be85c107cd000e0d281b70006046634b89928007029425581a5043200441d185e3036e069c269887f09e21dcc777897f12a6200c4b382d321860bdc00c8e470df615f42a280030f320f6c2e340a5834a1a741b280a508c2119420b840507c22d0a052c1a507f20d94052828b043200440ff8211060210ac68781991f56188c31c809f0162046420280550dca11ec7af442b834a0fe41b280a509aa1a7410c80110856005c27888e307b613fa215c28b03fe1a5c34e87710cbe2d8a052c6970d3a10ac5a18093014a10144bb8ae707d223ca215c4a908ca1a748688523116d105e2348ae687f3069434e81b713210f1e27781b7021d06960db84ef1fea08640088139034a06dc2778759021d0ed6051887e86f30c04145895486cb06dc565435182de1c442c7835085bf0dac75a42479af6353421b8d6e848b425c3a241d3891a39720e2c097048d04663c482df023207340e985cb1f2e18ac54941b7879a0ce410c801103fa03a40e28339043200440db842f09de0d94088806504890d961868697064e1974109806505ae1e248508119039a074c2e58f970c56049c2c14119856a04646e041c58432004403281c50432004419c81fd043200442778339048b0b7c1868101048a13d4353887b0c4e18845d681d30f123702122c10105be0c3406b83790c921c742e885cf0bf21adc35341c589de0ce410c8011038a07fc08841c586720864008818f036e0c3412280ff0916125c21784cf09de044434e83651f0224cc27883db03890d967c0893309e21dcc77786db10da0d9401d83bd0af2439c1da4245836e133c2178f81067213bc088869d126613c4193821900220b5c0c7830d06f2071404b82450c2a3e0449984f10ee63bbc1ed886d1df60ed63a4888e87173a041c585e90bda3b0a1c5cec90be63b120d2c03703490de615a83c686cb1b1485f888e84cf0fec06b84c306ca0e7c25741df861a0cda0e2c7730db62c3c4948547139106de10c801117c61012014c0290c1223c2014c3ed0ca5004600883f904aa00f4230863d05f2028c3cd847b0e8e18e40db855b00520de20dbc63d0f3612ac0db869d0d2e02960528b62836f1e6c25583cd085e13bc0e281df0d2606dc17c870f0dda1f2c3cd84ad085e15a44a341df96be0fb447941c585f21c3c37687cb0f3612a42558b430d262cf43f28b44836f024c60b84c50c520ca419383b5085211d41c5842a832f3d940db40f5a0ca42b2008c4050022193202fc63515a100461fc8255007a03d401e82550d2e0f3434e81c50022170c255805f07fa25dc31a80930c6621c202fc2f909aa422c278805f082e065a008c3cd0d3a004426a85cd0dce1b6c0ef84ab07d2099c3168aeb07c21efa133c26715a60f86049897683bf13542e686e71dde0f3434e801109de3c941ed83e908b6180c1fd897720362b4c29889b4838b095434b869d0b7e07140ef405f85f2422c02f90d11165077e12a82f90c8e0f8484541c58d3a1a5c2df87251e4903d60ef80f50389077e277810b065a03d40ef84a90aca0f644698e4f1625077e0ef87250909077e17c8f252116017c0cb870308cd03d61e684ef021603d40498977034903d634980f509560be40ef853721160aae392864683bf0fb415540f580220be426a858501ea3ba43b88017167e2c440ef89d28c9b00f431ec87f0c0b0f6c4bd46038126042a2e1c8dd0c5a23da2d8c5b1162116fe25584a909fe16c63168b468b0b017c02b88dc8a6f14dc02f88d88acb2c343168b408a4b12b4254892e89ff12ac2548b1087cf18f41f3425593de00f412a83f8882f13fc3b84255879a13bc08585250d3a257c51484ab04aa266c3618697082e28aa12ac69d145212ac26a82d304aa27d4108828b0aca1dc43d980172186345c50a456585fe1c4c34b8a2a84ab12ac12a90d10dce116c35a87ed0e4d149637188a2885700dc1c943f99b2e00f601e823f847e228a01ec03d04790f8e24e83e28233049c80e403d807a0e7408c43e3898616c4215439d8d2e0ce63af864c85570f6446d421f87b6083e49090911385046610f80dc807b00f410f8119023b21b41ed89288233040406ec8c1010f0f6c557408189461d9201ec21f007a0f3404083db11ea0aec3e5875509a20f64277801711de1a741f188bc81030f341ed88f50b8a0aec3e5875505f612b4277813b1c8e159447986470c6a0ff201ec3cd043e037401e869d155d00f659583a309de00f423086c30aca020404388dd08ca11a446981178c6a231a043c16905a20bec26986690bc6) (ReplayFast.packedGroup 6 0x5c043823b079a10bc063869d002e0264014886d085e005c27784711262134c27887730eba005c1fb808d01ca102c4a188fd0c2a0ca419981eb0709031e00b8011019613bc0b78f1b03ee14443799015051e1d4c83f40298196021c34e8028810f005c7d240199596005e00c8017000616aa00cc017000622b200bc0870512005c066811909a60bc4063872f0e6e1f043aa8f6f0c720064255876d0276116c20280ad1da5006608f80190a45047e00c88f2817300541954019802200642028be3019900661e680b90022021c08c84d305120b0c13085b5029e005c05280c70e5e1f047b78639062613bc1c3810f023e00643cf411f815605140328f1e802f021c08c84d3018e1cdc3aa8017089a021c08c80c70e6e1d54269801711c1037636688f4819b107c04340b9810e0c4c08f40a585ce1f6a043c08701ba1e840808604810f02941678119002a0374008808703fe1a7418080cd01720f6c58784ab07b60f340088a8521a2096c1f4845b0f66057205cc0cd0022021c06e80a502320b3c00a81ff0602238425583cd002222d4868825b08b60ff43d980b8819b037408c8bb30021029604380dd014a1a7429140a581ba021c34e88f2810f029429c8086814b0fb4043c0dd02020464065801110fe115c67880a1176622d2040c9771be6256a02fc1fb051e2b7201ec16f060e146c5d6830702861192008c23f014a0f6c04080cd0d3a021c0088461001611a41e682ab1252017c5944011810e004408c80a507b600f4098c4d3125204bc84886c3139103363af80a4810f00440808081814a0f6c008803d010203345574081823e046405283db079a004401e81310102116c2308469080a021c55782c3018e1cc4777815d96522b4425580b8810f3b6c568408182320294008803d01020f6c269808708562ca2040c131023e04641e682fb09a6004401e80d70cd60b9c43d8081080a13ac1fd8305073e3d9c056815d018e1cbc3e086850c720d6422c415d810e0292040c3cd023e0b9c2cd8131023202941ed82fb09a619a4008803d070e05741f484f108fe2abc5688a85018e18dc61d83090e6202044e4415d8ef61b040638aae826302941ed861d023202941ed84d3002200f409884ff044613c2098c11f023202941ed83cd09a6004401e821901ae19ac173887b0c2a159c0ae86c3032e005c27889c9155611fc395828914fa04c4184820b0461065e0528011007a04641ed815d0d861dec36080c7069105760728b0e822f1c0481940a58232004401e815d043a1a7405283cd09a6432c0cb8241027613c4473845b08d2045c15d87c50db63bbc15483d304ce21ba08bc867022e2372120c7710ee61f0436d82bb0552219a0cbc4d3032e0aa436c86db0f821dcc15d801711a50296052821d802200f408c821d0576236a111c7710ef61f0436082bb018e1e120aec24102320bec008803d0196057411187c50db61f1a120c0110202032c08c82fb002200f40ae8223043b1f3436080c71181065e437801510d105762e28702823f032c2ec4119843a065a072c08d01c9029608080118022181443f8011959608fc08c86c3080a057408f86e71dde0f340528011043a18b41f4825309560904861854115a1094e10e862d16510876065865a8387032c5b1415d82ba065e06588f48233070c0528119023e0874054862d07d21ba435d86eb0e16015c17c84d508c21e6c051847b095610e40cb89e6843b032c3cd84ab16c5065e0ee8169032d070e00881c302320fa410e862d079a18dc568421d8022070c06583cd0c6e1b3208cc0a508ce23ca008c0a5002204641ed8a0704aa00545084119814a00441ed8119043a12ac30e8f24843b032c2d84119823e3ba43b881188023029410e801104a6095444d874d1149094e3168606843b032c47288f70022005445740a5814a070e10e81c30c09087643f81c38386087451341c38386094c1ed8e4f1645099e16780b884a7032c5b0821d87da070e451815d06f6032e00180cb0479046626a801681cb12a409a83f708ba0392066c929141e12b430640cb81961a3c19c40819c72082c04040cb890a0f6400a848b01960e7427780cd0232070c1e680cd094a0a2427783fb04a611b410e806509e9033600a84a5079a132c06681c3889a2382066c289059e12ac1e682190082123418c81c304ce1cc42bc8eef0cee18541dd902d1e71032e24584ed07b2005416784ab090a0f341ce866d09de1014267846102761dc43b987750ef61d8c77786d70d8219dc30a84a5051210ac14a80cd023218e406588e107da079c59e832313a1032e26580d501960f8c25383f5052210ea066ca1511461c8c0f3899b0c6e2fd45008085019912961ce80dc84a7035c274866d060a099c86a82531e7512361768d9284a7021430a825289170e746cb4485873a3e92233c4ab0f9d11960fc8f2c85170a2c4a3442b85120bb43b644178ae21bc2179c6cf13fa0bcc53943f9933a1b22141c2c305050f9e7c0856087933edc1e442bd81ae0af21f0c25513d9004610c80108263076c0984241848222321ecc52311e50f1e1f6887e862f134c18b422984520bac695437b91be0f64478431785e20c5a125c5b5049508461088dca86f33d2c80343658e0617142dc88a086932abc4fd8b8d135d0cae1ed8b1285af1dbc4e0844a8517190c4884081894a)) (q (ReplayFast.packedGroup 6 0x4bc20d86f700d104be609806d1b51016e129805b0471047608782290d1e04740398043005210e432e82931ced0476088805503be02b402182bf025e10e41498e17023a40b46fa80b51d1e355a08ec06d1b3103ee02b8059047503e6114809d8d3a0f8a001c34b1b1a00b4621810f04120c5c17482a303b200ec07d80f90622000c43d8233047e185404e82db047210ec10a409d852a1cbc3e0809d041e087a04ec2950e621c5c38281db06420a7c08d85a48007047400183db048208f40ff40038952000c16d8239042a0f1c19c825305a605a402d85c509ba0834492826d0e1a121c39683ca8007087c254823d03b60c841dd81fb0006027402d825917c22dcc15580e1016a2f7211ed06b0e5e1f04107c2bb046d0476107830107d208f41ac811d0522016c2e28616862f010c18b83ed07b6043c18882410aaa07fa16fc49b05be127c6b744cf96c2361454d44cb96c222ec4c74173839a05cc0e844c99d12179c745432f84063eba009c2930b660264009832f1bf912be3c688c0879b36846cf8da7129a36921cac28705120f320f7c33906b20e540f783c6895b078411b43e187c2078419c44ab81160d22254c6690cce083a252c4a51d220dfc74944a586e60dd474d437d858e0df424a436386c6187c296449f89360da46ba449b85be0dfc1b38d7085bf0e0c1c082de8907120c74c430b86163f1a248c431086638b2246c2a31c2911fe23f83750a51122e299849e890b283c2dc8a2a88ff11fc1bb835f1ae111fe6b5836b1d55005600a851488f70b1c27d446985e236ea233c3fb013511961778a7a836f0a340db44618232040414b445d87a2087a133c2c104fe15fc0ba42319f52099c1e8823088b302ac27a445789da1f4a226c2d9040a37b221dcb8d04a510e60a28289066a10ae021823e854f17d42f785f71d9d000e00182a68853000c496441f80061682205c003143d1026001849a87fb000c4c043f58006390a1f9c00318cd08ce001823287db000c44f43e98006288a1f1c00316b10f6e00188be87b3000c57743d380062bfa1e6c00314650f1e0018a6e877f000c54b43bb80062a621dbc00315e90e760018a86872b000c559438580062cda1bdc00316710dbe001896486b3000c55e43498006295a19cc00314790cd60018a5e8657000c53043218006298a18bc00311150c0600189e085f3000c4e342db800626b216bc00313990ade00189de8557000c4a042a98006241a14bc003127d0a460018b1e84cf000c58d425b80062c2a12ac0031501094e0018aac8483000c46b423f800623a211ec00311d508ee0018a0a8473000c4fc423780062882118c00315f908a60018b528447000c529421f80062c7210ec003131508560018abe841f000c5ae41ff800623b20fdc0031449076e00189e28383000c56f41a585a208820adc4e105de0a1c050805d1ed60a5c0ad41a188de10a201ec39703420e4a003c1f5000e00f465e81c105c60b6402641a188de40ba01ec1f5000e0c1c0d0816f197a00f45d6851b05b21f0c0d28237042a1b1c026c49900ca042201ec5991abd001e0fa804d01aa0b8c0ed8007076e00f20edc04d03b60c1c171816f01aa146c0fa8cbd0932174c09288c883b701340e1c6a5020e1a8a003c5790b32001c01e41c182de34ec78e41a58cde19c428a4197854638420aec00316b5031e06387d11581053e3f187e107060ddc756414580062aea0a1c0711ba904be097813b8006266209ac003134504c6039807b1a8104be00188bf1116076c44f411f8006336a08ec003192d04660018988821b0b0c11440e580062a5206ec3bf149d033625890cc819727a463f8b06818f07b40f389e4810f0bc411c40438006010a028c7af11e900a600180508033190c4b3401780061a6c3478abe8023133433e87a50f620af2001c003047a00640088017079a118400582ab07b218d419083fc802f005c08e4019810e004400c869d005211841e680c705560aa436e87190ebe0ff445a87d512b500a600b875101ca118436183cd127223f41658469122e24441068285019a1c540404019810e1a7404382db0cd6004422d8029079a132406382ab06c60fec00c80d7015e13ac2538fc3073e0e52063c57b11cd00a62308010802b3d9c6e140118022134c0638011002e21b41ed81308023004401480150386032c097800b079a18d406e40e58196251a066c2f709a61f0434389430b7224a2014c02909a6031c043869d019a005c19a40cd802e21b200ac0cb002e251a008c017002224cc00a84d309e21dcc36d82a9002e24c40088017002a04344a240b980ca0dba00ac011002a032c00b82b7018e134405c8b2c802b005c0658935002a2522008c0170052134c00880cd0d8603941618289062e12a410f90ca81cb00a42698011019a031c361801701ca12a420490cb121a1a7417b8525034a1dc43e08e41041d0396043869d0052134c00880c7002e250c26984f10ee21f0400b8911038224a2066c0cd025e0b5c17884d3002e1d9c48640cd825e134c00b80cd0ee21f043b78910819b005c09a891310d21a740d240118052134c00b84ef018e2cd400840c7895a0fcc2784011818e00a42698017019a1024865869d034a1dc43e08010819b031c01484d309e21dc43e080870d3a00462698017002210144a18bb3092202bc1e340c7825e) (ReplayFast.packedGroup 6 0x1c8c096832d0a0a2f040b781231e2a0ab47de8249019e3b8212ccf471dd21cbc14382f5112e23ba129c691045109465608a65058608a4348805d16c102be05786a8849f09cc21984311c39091e2488e29086e3b1a121ce1904e610d473e42419c4e3ad421a8ebe846708cc477423d891e129a019c0330269074e1eb813482630a9c09884c88287074c63683bd08a60e7c15741318bd617c474641298262050c6ab406d80da04a46c5423b91820a24456423386ca1c0c2de88a6827b153c09e408b81162ad2115c4850b761bba0a7c14f073204d210dcb3d0116250a10cca6505122b0210acf0d09160d120edc1db0c5a0be2107c02d040b009c0e64191869a04d20b9c69d02fa05cc11b83e30aee1b643e0821f05761a5c0ae4173840a03640b785b70de505564ee81370b6e05ca09dc2bb0641014602888e6815f178c05740fd81ca0a1419a40af8d4e19cc001406d80e201b469e40a5872e0b7c09a402f83be005633985e300060c2417384cd01ae10ac43d80150a22159c04d80ab04362fd401780a50cc63f04305851b04fe04e40ba40a58b36411a017c0ab0612125c1d680ff004e006c00fc39308fe04d200ac6730bc6000c05580a505ce21ec30f859b08721a3c06b866b002a19642ab801f003600bc61d813508ea064407e8412805f02942cd82e710f600bc07084210836346c0c88134805f1274266821b075a1eb4212401f8d1e0b9c43d861f014a1964795859b0ce6178c001830901ae19ac07f84971876107c23a81350aae1564202802f0f12007c6ee8e9f1cc23a540da834d0475007e135815902ae18bc1334015814a10142cd83a30ce6178c0018309049a10ac11f801501fe125c61d8135083e11d4019801f00420d6c016904d1a8635dc6ba853b1aa635e42b585190b1206d465c8790803f19cc2f18003047e091c00f827b04fe056415a876102aa04ec139401586120b9c43d86250b36009413f82b5015e0054799839f0bf6414c0aa8faf119102be01280270aba17ec0aa82bf1191029633985e30006035c3358c27015e13ac1fd8305073e029432b908283ff10fc240843c8383130c25c82d50db63bbc03780df21ce12743f4419f875a43520c7c0af0542309a0bdc28d0485054617883a70e5e1f0414484e1071a22ec0a8817a80d30a1c17882c900f201ac0f9825108d201a41304151813e18e40b68404826b233409a8ae9033e2a941158917058e05445708cb115a105460cf8aa50456245c163813515d207040c7896f09c207fc0a88a01041e26e434d859f15ce12e45688219069e00ec3738ee906aa1cbc0778a46841f067c1078aa4831f08ac48b813515d2067c55282f10382063c4dc8113097208520c7c19f154a08ac48b813515d2070434d8ae7031e28040fd8ad0831f070434d8ae7033e2a9409a8ae9031e01fc523422b95a204d457481c104662b8439c822a84670704115813515d2067c55281ff0c5a084450083231371067e0e0819f0d422b8210cc13515d225bc06f873f069d067e0e0819f0d3e2b9a0cfc1c1033e04144b7419f826a2ba446681c11c9e28040cf81bd0431067e0e088cd13721cec10c4135826a067a115c10312dd08660838916841710a425582a883ff07fc564820b07ca2b82105c1c104161a54574420b9592070410582158d362b9a107c21115a1082e63f86ad1372330450041ff838229dc0ff81ed15c21a5434d8ae907522b9a0ffc40709be2b420fdc645057507e60c6823e83bf05a411f41bb868a43a41a1419f919a2b841ee8ad0826b1a540e0412f861e139208ecef90a663f04209839f06890436333824e81f316dc61340698c0215ac320847280b71384203401785063c442254011846e077415b4003847e0f8c07c82290006004400b84cd00b61a3c33e82330c2a043c0a2829500861cd414986d302fa01a4042821b007601f405a82031baa03dc70b405b828a05f4021813504521a3c0728169041a0fcc3eb87350da61cc438b872f0e360a24173887b0c2a0434042808d043600ec03e8033016a1dac01483850102070200bc0f9022100461f180f904520444008814503ce0ada008c10f0022005c2088334802f010c1f04011825e133433e8615087216740ec8085002203840cf811b095a0f1c00b8239041a08ac38a87c10576094a001c3e301f208a40018111023a043c0ec859d073601540dd84ad00b506ee0dd816f061a0af429a8542823b04740bec04306690476088810f023a0214097cbf502d1047610c82930b3a0e6c30a868f087201a402d81f9002237d2034c3f30fae0434161872f07761d2c3e0820b057a083c12a400387c603e4088811d021e08a42fd8043057e1a3c21c8293000600a432e8e491d46147c0388d651d4e2e9c0108e98800708a4021829308720154034812f0006013e0e083d7043d000e10d84eb00861a3c13e82e7099a035433d804f08da086c0218c1302d20cdc056830d02fa0084001412f843613ac114827d05ce133406a812f009e311a0b4c45d07a5013e335804f215e198c1ff83b2809f3b6c027412f85ce0354335812f06621224209412f894a0702034c04305261a3c21c827d205a01a422d81690792410c30f812f1e4231642ab806d079905a63478f4d211e31640b4406984fa010c81684eb05261a3c21c80690c7205a604d812f89d6106c227406980aa)))) (q (q (q (ReplayFast.packedGroup 6 0x35c1fd84eb008600341498661098e129c011802700ca426430786510c960b0411e85750bbe32d203dcc49005e005c021800d0526044426380eb05c601ec013802502c23ebc00f407b80860034149843900d901de10e800d077d01c608380710262002c08080770146046203bc07700f600c414783290a9501de194807680f701ec080810700e2010c05983fd01fa1c7a03bc07b00ee030438f407780f637bc03b80e11b1d01c603880c308da00ca061c107008604c42d9840901360c9c194807b1cea03046fd40bd800e019a038c107065201c401180c301c201dc03d80bd1b35030e018807b081901c601881f9048a0384038807b018636d2098c69f0d3a08a434980d908c2087c39c815c814f0fdc22f80a6824b357413e8e7e823f08ac36840f981f209f41238b9881f30cc45ca40b985de1f62055c2f517d5027613d81b080bf095431683ba808304ec1114015801a040c006801514d6279c4a28695007e11ec1788b62802b2b0c082800d802a003434b805e801b077c04e86ab0082005408884ed001a0b9c2c883010749027602080150ba207f41174041802a1164020814480fb14541a08c49003d010600a805f087208fc074868f046e078417682bd0e6a1b4c02a809d0c2e16d460f816900aa0054006823f0082089c20e803b00fa31243bc8032813b0054088823f00be08dc0f081df083a0adc00a800d008210141018637009211d411380f70485017e11f802f84520f7410f4015802a040401785b70156017a017c02f01f208fa017c015005e0404169402f802a0274100802f045202e42ee8130813b005411f86a3020202740aa80f982ba087c15b8b8d046d02761948014805f00bc15b801502020a5c11f8173032608c411f402f847e00540808297007e0b442bc802f0dbe1c1c3408329046e27742db813720460742030c03f0ba900be14b8277044100560ae81110d5200bc11b821f047e05140fd83d107c600541e9402f828a10ac19a82c308721aa410f84dd026e07f418486bd08d216d431c81cf210e0ad407b827e801b03e422b80f909da00bc114842b013a01840ba817702f210e42c9811f0b6a307c211830b1a620f9c2388517024a0e2c00681591d3a179474d400d849a068c74d8e551aea09bc73185490019068e12685e50a7a3a7472b8d7704de0034732411f82ea05e401782290856027407c859300c210e40bb823f023e13b412681a30352307c211830b07ce11c428b81251d3e3a0c7628e5904de056473383f11af1068e0d1823e835300bc0ba8179085602742c986d483473c6c7d44179805e01843554175805e018435580f90cda10ac04e830901ae0b9c0bc8175058105e604e806101f210e4017842b057e082411f811f034605e460f85db189243820d1c65504d60f9c7c14179899a035c2b3839b0ada15bc60f842320da093a0bac41702e903e6030802f0d5102760308110813313641788edd1edd01861948101052e10ac11f817d041605e407c8099080a0f9c0308384813300bc0808099041602741f140f9805e08a4215840902020264105823f013a0f9c2388df703ca07ac15b82370b6e126204ec2290d26040411f80f9081617746fc81e5046d00be017809d052e10ac10581798ce610242e4409d8202005a017c09d002f04440878017005e1a9a00bc697021e1a5c11f842b002e1a3c20485b302f206a432a809b0dfe068c0a2835f0709068e1ac832b06f60fa404681e11bf505e634783e308560cd420285270709005e2f180030ce610ac34b8285047e0a4c20485b305f2335400b842b0bc6000c339869703dd005e2f180030ce610241af839d04b60d241758371002e0f440bc811b076e068c16b435f83920cd21aac45f11c1093e33684ed094d090e127824284ef09dc14b434d92ce2a7c5388a8507de2a6a155c54d05550abe15788c11146078c477429f85420a7c46d433984a60ce21a5c345062a105219cce03016a38a2198c2531a0d045e280854d022e1eaa196c4f9029d0c86161850684e735dc1398eb6862f36c4826802b1e3d0a46148827d1d5d0c56285834107410c1616382c511f9022e045891486032f9c1b14277811205f20ffc19104f607fa0aac69d05fe05520a4c27702910be62d9820b013210246fe42f388de0b8619d8c4685bf3bec8738bcb0b150b6e1e083c31bbd0b4e11f8173052d0af63eb831505920caa142c395078e0a1419c407380e60af41698435086e3782169c6b31b710af66f28deb086636f209ac13503a60f620a3c14714c90aee15d824704ce378a15dcde104da379a157c72313f607945604239804e383208fc11f0452079411c40bd817a363a156c4e306090aae7f6825f0efd0aa622482a91d2a10dc75042a98866120a0a3c6e71dd2051c3978586854f04b46bb42a385aa0b4c47e411d89c60474706413587be04d2150c3d502690a7e1f5813485230ddc09a428386ea04d213ec381026909ee231813484e70dac09a426d86d204d2133c367026909661af813484a70e0c09a424786fe04d2120c247048109461fc9058849327dc179415b8d2210aa037c4b900dd047625d84e302da0fec7788557023a1092096c3730269033e56080cf16be0b242d484df1645033e560828701da0944170825316c213847a38ee90dda1cbc3e5825913ca23bc7be84cb080e056c4a18d8503b2) (ReplayFast.packedGroup 6 0x10433583fb00e202ca0abc0950189055645a80a110fd054601580270089052e02e904d004e35e41e28d42828b26c44ea847911f9050e0368992827718b402e40b1807a0ef405881430cae423209cc0a30171044602e82db02223a5a09ace3f153501c6297807101ae129c1d885ac814b41ec05240e3804a038a098c40503220172097cfeb1fae0d4a093c049024d02be0578d60824f00f428a847721b504960938124825b3ba41a7805c8257074c02e412985120c82093c24704a6356a090c9151586186c2e4411d8e722d8a02ec065155e01ec594805d125212e403b8b2b05e2236c08989c900f229540bd8203150a1d6c2af405d80f62ca40328aaf059201dc595806d12f6017454288db0d5a283c0908b0f01a20472090c065155e01dc595806d12f601ec59486ad141e0b2402e8a850392047629f8a5481fb023407e40f9829e03e40524119806e0292088c3c51bb5041e09381c481ff0a2448440c9897212d448f40b785de1e1a00cc4d9003211a2037c07d00dd02d613e810d048e10d46a740af84ce358a022c07101fd0026046814e80030004022827d001101160008d7304ce0026012827280030004012833305220a9a000c0b7020e346408c80c9005a39a40228111207618c471580011fda1be47a2811d015e110404680b50766020c7028daf1cb613cc00485172092048208ec111207638ac0878419016a3812088c27d1d8503260838eb0816f041c68c80451d6202dc0578111019104666be810784a635b408382471aed041e08c84471aa21114000842f005a35540838fe11b0504660168d55004e351481d8631209a35440008d8104be06d41e28a85062e283a088c34b0685043e1ad8509068d0436123827d1afd042e562855112d1041e30082aa820b3fbc14940f9868602dc00783fb015e01f407c84a7062a0d1207ec0af0ded038e07e80e282072b044778b03193e250a080c21113c903f61238267025a3aaa073c0e70256080c83d40fb95e62ca45918235125103de182877681db2c3c4e4892904c62aba075c2a103a623ba073c02d02c10396072824704da3ae2072cec504ce3af2071c0e31d5209b475640e384b20a0c75a400385e6000a070c2ad0005034e08e800281a3054400140c98376000a048c091000503160d080028187072c00140c182da000a05ec207000502ce1b68002815f138c001408d88d6000a040c46f000501f625d800280f71a6c00140778d2a000a039c691000501c6273800280db040c00140658d42000a030c69f0005017e34c800280a70414001404f89ee000a021c4c10005010625f8002807b12f4001402f825e000a011cb630c862a7a00fc139003e00341498023004a07d4001800d007a007c171816f0206010481f801b02ae07341878021005d0106551803d080a007400d80212046090c12085f900e617dc477402f896e00ba01ec003003a138c01e84670042114201ec1f50006130400d8bf509c6007c00e816f01aa07440e68f5b05660c3c253802107fe3c8422a402f880a02cc32e82a880530cb4001402383ea058a00fc023093214140fa816f060e083c171801b1192000c00f803d0429009627c8002804703540b7830705c6146c0068007197a0c8c3b485d30d49005e00184f90149004600184e308d608e2006c107000708fc00b8025001a000c008811917660572001c00d023200bc2f18003043e008c01283f5186e1b9c36d8029052e2f2c15b4029843e00941fa8c370dce1c5c020802f0bc6000c006801700860c4c03880fd066a00a406282cf01ca083406483d1011a0f4c1c2808103a501060ae8025802e1a5c017400d802e040414b817d01da010425c8b7b0dba1c6436c871b0ce60034017869700460a8c02180fd043e03940ae83d1041a1d040d583d308121014040804e8023008c021801706520044012800d02020a5c07e817d01120adc1938060804b009408c4041805e178c001824d001a014c03b401180460042012c02f0bc6010400180ed00ce03ec069801706521a5c1938237035a009402f85cd03ba04346ea4041808600bc00b82ff0d2e0c9c11b81ad0b9a1bb43e5804100be0b2c10b815c80bf008c0ed4053802e04c40854023802e008c006810b005e0bfc1948053051e05a4024818d0c5e381c0a582b5003a09d2029c017004600340858131005e0ebc05e4023802e00bc34b80228053010c07e8017085e0ff405980290cba1e72011c169005e178c00180170086008c19a82cf021603f4333832917ea18bc1918e07010a046c11b8167004a08940698118804b017c1b74023802e010c07e802f0bc6000c333810102fa0a5c166857701a212e40ae80e50db2061c17b820d02361c840b3844d03bd005e0878439005e178c00680030ce6010c14980170d4e008c20f8475006631246b14023805e10e42f1800d000619cc0218293002e1a9c01180f7004a1bfc01b8128804b003462e82710622035c01282030e7a014c7a0402599c604ac2214023805e178c00680030ce61a9c27a802f0086003414985e3000619cc3538c49004e00943ab8161065e007a00bc02f002e008c2368389001a02ba011c00d015e035c017801707f613ac3308111098e129c03280e701c21224207874300464264328864b026a0e7c03e40658872010c0068293189201b4088807b01c600bc00b8c490622)) (q (ReplayFast.packedGroup 6 0x262da80090af22fe448285c500b9002643680650212009c17880111c1e0054004891d18fe12d447e811503c200a448240158022009c2ff802b03b202fc498400990da0194084802705e20044164801b080a009400080770b3e23f40f38099022a18e414584b1051a0c244988f510676084c834838e8007009c00882c900361014000801505e2000c0048391063216d43988eef004601fc2938931005615e47bd82a50c2a247419d8156805700440138bf90bfe2414101801d11fa04fc48e4023804e004416482f106321cc477786db0036101426c84690c7618fc1c885e3121222b440882b10ad6053a004c0650006009c008801505e208ec14480ff096e12e402e811303f6269401689ee8007009c00882c90036101400a806500da000c11d8289096e258c35680a313de33c40fe824a800701b401380110592006c202801505e2000421683910632258c2da8731028e3bbc004800312e50026008802700f6002448d82a4802b009c00882c90036101403b8023085a050c00a4023804e01dc3c74015802a0044012800100ee251c5368c8f011e2d1200ac011004e01ec03b80c9006200ac00a8b07128e23d463f81c713d20bac0114031802201dc01382ed006201e44a34031804e01dc527890b077222ba015c0771455008e0038aa0802b0044013807b00ee293c48588af02d6037417580071475004603d807716c6008c013801b080a01ec03b84d905e223cc5358159071a0e9c16189910e6211a4130806d0db600542da89450056374400880da804701ec03b8b63004e00c4163801b080a01ec03b84d9008a1bf40118468808b00c403280d901d20422018c07b11e600c4013801b080a01ec000894500da264409680a90e5e2a7c192828d13ce00dc27e403180f601dc5b1402b804e01ec6e78b04804f00ac10180270036101403d806500ee2b1456188c105f600c455484b5008a2454036810b12d21b9c02b80a91dde062c53885b50bfe15e433c82cf14820a347fc40458036101426c82d50c260ae436c85790f8240442ff4031804e01940008077158a0bec00d840509b201ec561802b040600946e885b50d0e1f143e586db0dda042c03689151fbe023c045402b804e019403b89af158a024c460402780ca230403289fb004e00aa016c07b00ca001c191804c805707f4012807b00ca00044d7816f005629c41838137000e3644102832314820e3c48a808906760482015c06500ee2b1400d84051c1e02a41c38969148200a61868350804f0174032802713f601b400d840509ae009403d8065000201dc0fe8915158a2b0c2c68bcb06ba06bc2bc86d9155217fc3e0808f0b6a1dbc30d86830f4629c2013c065004e25a40fe806502ee006c202807700b22b14054818b14e216d409b853f0bfe2a8c780815e804f01944fd402183fa080c03b84b9096223f447f8555126900762fe82030002012c68d401b804a00041ab8118802f0b7400f4011807e279a007c66b04d1002619481fd040625a44a9895f027e2642000c065013a04240958001050212bc0c1823a8003000404e81090612054404e81090612005c00d801d0089000603b80270042197407e8017009e003c707802700fa01dc010865d07f6129c07e81650c7204ac012807b013a0424004802b0aae004462c8045012202f40cf82e9061a065c092800104a2223402e817f09ba39b423487c510c6030c4614021804e02740848021015a0302010c12b00ee0094098805100423aec1238ebe804300840868d7b04a63b1a013c12b00522382004c0290652009c08480090bc601ec01881d301cd005610181d9002a008a013c05d004a17ec013801701ca006c1e282ba804f17ec0128077005a101402e8021005636c401381510612074c05a80511d9a0f146f5402d809e017403683291c1e07f4016807d011a0fec05d80770946052c056824908a6034c31c808503a601ec194820303b2223403a8303118a218c4618e6d00de1f1203ac72f0e621f0436d8e6d11ee3f7c438402d80ba07f41948203005201dc0e9888d113614ac45e4029809e02742018029012e00b40418ef9004200741a3801b0a12142c032810918921b2c02285e106123fbc14984b7022100b6014802101c500a62018017005200b4041807502c2043c04e81090806020c0138097184e3be40828336813b01ec04e414f9fe20b7a069c08d01a5052e046818e8277035c12740f981021eea073c05d161902c602e8b22815f0a24116409d825600c2049cb8d00b900ce01982fd05de2312019c87905e22202018c0330062010e03b88f4806701b443f403180120034018813b114500c627088e1118223cc0ea82c9115a16a40d34009804a00240368031080a04c413d80331ade007402e8e2503a60ed2019c0090062101413d8021029500c601880fd01f100c602780d500860fec05d80fd001e0024006809d029e0d041d980b1182e12dc14980e7015d0026027804301aa00c4019808d07f602ec0498009013b0eac0a74009806200cc00b800f0126013c1fd808d001a03540048341076602c460b829301cd024e0188033011a03e2019c031002e009401988e704f60034036802b0672021404988c10476027443f4159851229aa0a3c1c9071a25fa080cb63168a05ec6478a6c81df1e5446d40b39dd21cbc37380ef028d01c60808b228083) (ReplayFast.packedGroup 6 0x454d40498002289a022c00116bd010e0008854807b000459e403780022b02019c00114c900c600089e4805f00044a1402d8d7e000a015c1ed000500a61ee800280470004581401980021a92006c0030002002c189898f016201c40068b610c5a289c06786b0801b000c000800b131e02c46e58ee90e5e01c40068943058e00640398b5e801b0004001866d0626033c54d807300222d7c6068a26801700040058029131e00344a180b100562d84011806116bd00ae02f802982120036000800b001a2b0200fc01f0005002e001800b001a007e1ee8aae80170424001800b07ba25ea005c00300be00a400f873900b2137c4a3802b00c2002a015c0030002019c08f8a2b0bba07942eb400b809e2d8c16c81f703ae1b9c5c380f10156002c04f8aa1093204040128238803f000c014805f12522cac7278a0f00c206f400f40298052018401340298006017c39c894713d21cec030801e804f000c59489290e762722008c0d50021008e0018001069e18b43738a270db606f45e589e4803f000c594811d1321006600180011286263c6e5807105de3ba412e80b2800f000421380071535005600182c700c60df2009c00100062cf410d89431582347c513400391b6000400188d1079e23ba008c729003d000e00c807311e6009c01180150676000c009888d00222382013c0010046005419d88ef0006004c00c888d03d201cc6d1887f206a1cc477780270b0211f44704027803201cc4794015804a311c0114013804600941708013004a311a009c019067a00ac01380130052307c00a40138056004c1d58019007a04ec00a402780060064015801307560c4c01e802702760422013c33d003200b42e9816f0d16004c250861102e206541078026805b00040098595005900ae02780010026165419e80190cda03545fa83b1013600a401588cf005b176c2a980268057013c00c830b005e0004001831300da12bc47788a303c60a540a0872e805304cc8364013809e0cf400c8003062600a41b0830b002621fc177801500922fd42578085013600ac346813311ce0d547ba402b82461232009c04f067a00640148361061601cc33680030626035c0368c1f012e12bc099906d1e6e0ecc5e1801280530cf40128019007a1a2401485130a1e15cc5f381270056005409d8ef7080100ae001801900e60cf4093819d06ae239c20e887f003a04f4232401d80020072014c001004e006434585530bb605bc0fa820e804f009408c401d86260aba00cc01911e9006e21380690e62136406184048033000400c8001003a006c00188ef11b61e0c011806d067622340a985a70e66025407c402391b6008600080ea803b005400183130066007446f888109be008400088ef0006006c5e8889103d2137c20388b904ae070a010c00101aa000c47788af004207a40f18891003e229a010c04f0002000c00d802506261f5c094872f080a3ba41fd8f6b01e622e404f8fc30cae193c352866b0cca07c4070401d8002006c00188ef00420074162878310fa0344454401d8002008c00f8233003a0a242d1887680471e2c43980d1110900860018bd10041006e00d88f50006008600088ef111a1e0c46d401d800223bc00e84e1053609841618892803b21f443b82c30d79006e000801b11ea0074119887f027a062a00ec0030626042400bc049002d006e46d8001000601b447788f5037e1f1436d87a9000500661328002802b40640014011800223bc2c0847d0f7a01b418f87a68007000c460805f11ea236c029887f17660532001c0031182017c47a40098102023a001c8c1000223bc029887f02aa03ba000c0270036101403b80030012000403680190022147400a81e7016e03d44c94011800201b4004802700220b2400d840500ee0a04216899280330024021400180020074004802700ee00540f388f4802b002403b89e88003000403b801b00461974010801d003200540048011004e101401280651d0e0a2c02884b9011e00a41408047028900a603b8023004200540048027004a1ee4737402380ca042407480028043007400c80090022006c2028025000201dc22f8b45011e251a00ec003024600540048011004e01dc4a3817b1a06157c5504019801200440138077019623d200ac009002201dc10181fd002a00740648018803b00540fe820300120044013801d00ba008400cc02700ee417200ac1fd03b2002401380110592006c202807700da1df418d872f1dd21c3c4c94009804e0044164801b080a1364178800900da00540ec81fd0eee1cbc77487c10e1e1e5c3434015802a000401b802501490056004806d0006009c00882c900361014140828d085a0062004c02705e2000c0088009002a16d40148023040617fc2bc81f305020522014c011001212e4013801b080a0bc4012800106ba044c468808f11c2029c1998c468047004425c80270592006c20284d900060094000880b00d226ac011889d01be2744047831c8047223401382f10036101426c80110db21b6c3e087310d0a303431c87b4802b004400484b9004e0b2400d840505e21364001802500021a1c3e287c10db63bbc0c0889d1fbe037c77d90e7010a18542bc8bd906f2023c4e8400980ca042401380110592006c20282f109b2000c707886d00121a1c1c887cd050e1b044888c0d0c320c24482835111f9))) (q (q (ReplayFast.packedGroup 5 0x2c3c0028073002e2ca2003c001016200ac001806d1252035c17882ed05d62cac5078a850cda01cc3948b291dea2952002c003000201b449480b115e6024400282f100e62caa000c00300da014c0058029000e01341788001001a008c049807503b2007414080970b5e022a000c04d001201141788003058e01b4029807b006203dc01f80710e5e1cc401c84b30f821c14019803d1cda13143148579000206240468167001d0036014800b000e0134004804509ba0bc400182c700a6169c78d82e50c2a0034045803304c2022406d80af00fa00ec08d8502801b19ac001806d00a6035c0a9803d002601ac3948096801313741788043097201fc03480710066012c0bd8030800f00a400582c700e6011400680190e6201dc00880490066001c0e4803d0012008200cc029001601cc02286db00de2274011803d002f00940e04011884e05ec025400d80e6011425c8003058e01b4029807b0062367402c803f00ae017402f804700e200b401980230db21b7c2bc86150502025c14e80490ec61c1c5f38279030a06640db8405023618e4249809f03fe0cfc083400b800601b4014802e8007002c1898109000600340058011002e25ec020802b1dbe06fc3c182990f92254c385850500c6257a00bc01100e60044001800d003200d40308065002e14145074035806a003200cc00d003200d60148b2a8033027c008800300160034015806109c20194507850500b6272454282c5010e0144140805504c211a42da86391815005e006800b09c2019405c89c88023002c1898019001a013c00583130132101400682ef01362ca400889c90366033404f80a1161e023c32a80c08023002c006802b01362ca416483130132000c008808f006a005c09e40118016003401590350e5e1c24202866d0cfe000c1268655084600442da8079027a283c04080670372049c08b812f0aa6379204dc0290019026604c84db00160bbc001800d005642b409c8ee90e5e0c6c14c82c91652279c00b859714510266006804f805225ea001c099009e002c006809b160a000c579409b801a01cc3c98b06813325cc027c04f00190106039899280070fbc00140018002010204bc001026902560768002812700040814091800203ec001408f800600041a6408d8002133a045c0010431020e0d2800281030004668407d8002047a03dc0030002031a03cc0010de901de24a8002800b00140014047808e000a03ac16b000501c6089800280df373c00140658e72000a031c92500050186727800280bf06bc001405d8b1a000a02ccc7f0005015e5e5800280a33bb4001403f807e000a027c3e5000501360008b608097) (ReplayFast.packedGroup 2 0x1b40008929058e02c4015800706361cc436d9021161e0024595800b16520b9478d81530c2a295404480db015e005401d811b0336283a005c00100122cac001806d125202c401582c7000e0c6c39886db20422c3c423807f003629540bd8a8480130004001806d125202c401582c7000e0c6c39886db2042)) (q (ReplayFast.packedGroup 1 0x6001806d00a60004058892900560b1c0028007004e272401f803914aa056c59582f10eee025439886290db6020c14f808506760312003c0050006) (ReplayFast.packedGroup 0 0x6014c000801f006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28351 : (runProg 6 (evenMask 217) (s28351,get4 s28351 0) p28351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h67 h72 h76 h80 h84 h103 h116 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28351 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4239,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1238 84),(R (R Z5548 u60 60) u124 124),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6148 u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u49 Z2895 49),Z7258,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4783 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z5682 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z6404,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3229,Z7668,Z3229,Z3229⟩⟩,⟨⟨(R u80 Z806 80),Z5109,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1581 93),Z5810,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6592,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3506⟩,⟨⟨Z1111,Z5298,Z1111,Z1111⟩,⟨(R u40 Z1836 40),Z5976,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2749,Z6874,Z2749,Z2749⟩,Z3769⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4527,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1323,(R (R Z5578 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2182,Z6196,Z2182,Z2182⟩,⟨Z2979,Z7346,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z518 12),(R Z4822 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1483 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),Z6451,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3310 128),Z7716,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z5165 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5831 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2527 49),(R Z6664 u116 116),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3589⟩,⟨⟨Z1145,Z5437,Z1145,Z1145⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6014,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨Z2777,Z6983,Z2777,Z2777⟩,Z3848⟩⟩,⟨⟨⟨Z262,(R Z4623 u103 103),Z262,Z262⟩,⟨Z1354,(R (R Z5605 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2217,Z6256,Z2217,Z2217⟩,⟨Z3017,Z7508,Z3017,Z3017⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1499 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),Z6486,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3339,Z7789,Z3339,Z3339⟩⟩,⟨⟨(R u84 (R u67 Z972 67) 84),Z5186,(R u84 (R u67 Z972 67) 84),(R u84 (R u67 Z972 67) 84)⟩,⟨Z1755,Z5849,Z1755,Z1755⟩,⟨(R u49 Z2578 49),Z6737,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩,⟨⟨Z1178,(R (R Z5478 u60 60) u124 124),Z1178,Z1178⟩,⟨(R u40 Z1983 40),Z6062,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2804,Z7083,Z2804,Z2804⟩,Z3880⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z4755 u72 72),(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1381,Z5645,Z1381,Z1381⟩,⟨(R u12 Z2249 12),Z6360,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3050 u124 124),Z7581,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),(R (R Z5783 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z6544,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3456⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z5234,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1820,(R (R Z5870 u60 60) u124 124),Z1820,Z1820⟩,⟨(R (R Z2650 u20 20) u60 60),Z6830,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3715⟩,⟨⟨Z1209,Z5501,Z1209,Z1209⟩,⟨(R u40 Z2044 40),Z6105,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2839 u103 103),Z7138,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4327,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1251 u72 72),(R Z5560 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2156,Z6156,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7307,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4806 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1425 12),Z5693,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3242 128),(R Z7673 u116 116),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z5124 u60 60) u124 124),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5817 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R Z6632 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3536⟩,⟨⟨Z1119,(R (R Z5304 u60 60) u124 124),Z1119,Z1119⟩,⟨Z1848,Z5984,Z1848,Z1848⟩,⟨Z2755,Z6889,Z2755,Z2755⟩,Z3794⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4547,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1330,(R (R Z5584 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2186,(R Z6212 u116 116),Z2186,Z2186⟩,⟨Z2991,(R Z7377 u116 116),Z2991,Z2991⟩⟩,⟨⟨Z531,(R (R Z4830 u72 72) u103 103),Z531,Z531⟩,⟨(R u93 Z1487 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),Z6458,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7734,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨Z927,(R (R (R Z5169 u60 60) u103 103) u124 124),Z927,Z927⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3595⟩,⟨⟨Z1154,Z5448,Z1154,Z1154⟩,⟨Z1943,Z6024,Z1943,Z1943⟩,⟨Z2781,Z6990,Z2781,Z2781⟩,Z3855⟩⟩,⟨⟨⟨Z293,(R (R (R Z4639 u60 60) u103 103) u124 124),Z293,Z293⟩,⟨Z1358,Z5616,Z1358,Z1358⟩,⟨Z2225,(R Z6270 u116 116),Z2225,Z2225⟩,⟨(R Z3024 u60 60),Z7520,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4862 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6508,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3357,Z7823,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1017 84),Z5192,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z5854 u60 60) u124 124),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u49 Z2588 49),Z6757,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩,⟨⟨Z1187,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1187,Z1187⟩,⟨Z1996,Z6076,Z1996,Z1996⟩,⟨Z2815,Z7088,Z2815,Z2815⟩,Z3884⟩⟩,⟨⟨⟨Z354,(R Z4761 u72 72),Z354,Z354⟩,⟨Z1386,Z5649,Z1386,Z1386⟩,⟨(R u12 Z2260 12),Z6368,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7618 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1553,(R (R Z5787 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3463⟩,⟨⟨(R u29 Z1044 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1824 40),Z5935,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6841,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3733⟩,⟨⟨Z1216,(R (R Z5507 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u40 Z2048 40),Z6116,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2844,Z7154,Z2844,Z2844⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4457 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),(R Z5564 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,Z6172,Z2164,Z2164⟩,⟨(R u113 Z2939 113),Z7311,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z484,(R Z4812 u72 72),Z484,Z484⟩,⟨(R u84 Z1450 84),Z5697,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2316 109),(R Z6428 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3293 128),Z7690,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5135 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),(R Z5821 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6640,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3547⟩,⟨⟨Z1133,(R (R Z5310 u60 60) u124 124),Z1133,Z1133⟩,⟨(R Z1866 u104 104),Z5994,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2768,Z6946,Z2768,Z2768⟩,Z3810⟩⟩,⟨⟨⟨Z141,(R (R Z4579 u60 60) u124 124),Z141,Z141⟩,⟨Z1337,Z5592,Z1337,Z1337⟩,⟨Z2197,Z6224,Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7489,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u67 Z558 67),(R Z4839 u72 72),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u93 Z1491 93),(R Z5730 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R Z6470 u116 116),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,(R Z7754 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5175 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5841,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6683,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩,⟨⟨Z1161,Z5463,Z1161,Z1161⟩,⟨Z1967,Z6038,Z1967,Z1967⟩,⟨Z2785,Z7029,Z2785,Z2785⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4683 u60 60) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1368,(R Z5626 u103 103),Z1368,Z1368⟩,⟨Z2237,Z6278,Z2237,Z2237⟩,⟨Z3042,Z7534,Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6518,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3385,(R Z7835 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1023 84),Z5217,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1789 u3 3),(R (R Z5861 u60 60) u124 124),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u113 Z2612 113),Z6774,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3665⟩,⟨⟨Z1197,(R (R Z5491 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u40 Z2034 40),Z6086,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2822,Z7092,Z2822,Z2822⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u40 Z360 40),(R Z4767 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1402,(R (R Z5660 u60 60) u124 124),Z1402,Z1402⟩,⟨(R (R Z2291 u76 76) u124 124),Z6382,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7638,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4900 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5792 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6574,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3489⟩,⟨⟨(R u93 Z1077 93),Z5279,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6850 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3758⟩,⟨⟨(R Z1226 u20 20),Z5521,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2053 40),Z6124,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2852 40),Z7202,(R u40 Z2852 40),(R u40 Z2852 40)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4511,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z5573,Z1307,Z1307⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,⟨Z2953,Z7334,Z2953,Z2953⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z4818 u72 72) u103 103),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u29 Z1470 29),Z5701,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6436,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3300 128),Z7703,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5159,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5827 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6656 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3566⟩,⟨⟨Z1140,Z5426,Z1140,Z1140⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6006 u116 116),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2773,Z6971,Z2773,Z2773⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4599,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5596,Z1347,Z1347⟩,⟨Z2211,Z6244,Z2211,Z2211⟩,⟨Z2999,Z7501,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z569 12),(R Z4848 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),Z5743,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z6478,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3331,Z7778,Z3331,Z3331⟩⟩,⟨⟨(R u84 (R u67 Z968 67) 84),(R (R Z5180 u60 60) u124 124),(R u84 (R u67 Z968 67) 84),(R u84 (R u67 Z968 67) 84)⟩,⟨Z1736,Z5845,Z1736,Z1736⟩,⟨(R Z2574 u116 116),Z6713,(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3619⟩,⟨⟨Z1171,(R (R Z5470 u60 60) u124 124),Z1171,Z1171⟩,⟨(R Z1972 u104 104),Z6052,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2795,Z7059,Z2795,Z2795⟩,Z3876⟩⟩,⟨⟨⟨Z309,Z4719,Z309,Z309⟩,⟨Z1375,Z5639,Z1375,Z1375⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨(R Z3046 u124 124),Z7548,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4879 u72 72) u103 103),Z671,Z671⟩,⟨(R u93 Z1528 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),Z6528,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3451⟩,⟨⟨(R u84 Z1032 84),Z5229,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u67 Z1811 67),(R (R Z5866 u60 60) u124 124),(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u113 Z2616 113),Z6820,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3691⟩,⟨⟨Z1201,(R (R Z5496 u60 60) u124 124),Z1201,Z1201⟩,⟨(R u40 Z2038 40),Z6094,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2835,Z7114,Z2835,Z2835⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u40 Z369 40),(R Z4773 u72 72),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1409,Z5674,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6390,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3182 u64 64),Z7645,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z5067,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6582,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3500⟩,⟨⟨Z1102,(R Z5288 u103 103),Z1102,Z1102⟩,⟨Z1832,Z5964,Z1832,Z1832⟩,⟨Z2734,Z6865,Z2734,Z2734⟩,Z3763⟩,⟨⟨Z1231,Z5537,Z1231,Z1231⟩,⟨Z2107,Z6134,Z2107,Z2107⟩,⟨(R u128 Z2868 128),Z7234,(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4241 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1240 84),Z5550,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R u49 Z2902 49),(R Z7272 u116 116),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4799 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,(R Z5683 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2304 45),Z6408,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3232 u64 64),Z7669,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z807 80),Z5110,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z6594,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3527⟩,⟨⟨Z1114,Z5299,Z1114,Z1114⟩,⟨(R u40 Z1837 40),Z5978,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2750,Z6875,Z2750,Z2750⟩,Z3771⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4531,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1327,Z5579,Z1327,Z1327⟩,⟨Z2183,Z6200,Z2183,Z2183⟩,⟨Z2982,Z7351,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z519 12),(R (R (R Z4823 u60 60) u72 72) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1484 93),(R Z5709 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6452,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R Z3311 u124 124) 128),(R Z7721 u116 116),(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u84 Z920 84),(R Z5166 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u80 Z1649 80),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2528 49),(R Z6666 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3591⟩,⟨⟨Z1146,Z5438,Z1146,Z1146⟩,⟨Z1924,Z6016,Z1924,Z1924⟩,⟨Z2778,Z6985,Z2778,Z2778⟩,Z3849⟩⟩,⟨⟨⟨Z263,(R Z4627 u103 103),Z263,Z263⟩,⟨Z1355,(R Z5609 u103 103),Z1355,Z1355⟩,⟨Z2218,Z6258,Z2218,Z2218⟩,⟨Z3018,Z7509,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z580 12),(R Z4857 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),(R (R Z5750 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6488,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3351,(R Z7818 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u67 Z979 67),(R (R Z5187 u60 60) u124 124),(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z5850 u60 60) u124 124),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u49 Z2579 49),Z6741,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩,⟨⟨Z1179,(R Z5481 u103 103),Z1179,Z1179⟩,⟨(R u40 Z1984 40),Z6066,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2805,Z7084,Z2805,Z2805⟩,Z3881⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4757 u72 72),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1383,Z5646,Z1383,Z1383⟩,⟨(R u12 Z2251 12),Z6362,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3051,(R Z7612 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z709 80),(R Z4887 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1534 93),Z5784,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R Z6546 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3458⟩,⟨⟨(R (R u84 Z1040 84) u116 116),(R (R Z5244 u60 60) u124 124),(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1821,(R (R Z5872 u60 60) u124 124),Z1821,Z1821⟩,⟨(R Z2651 u20 20),Z6832,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3716⟩,⟨⟨Z1210,Z5502,Z1210,Z1210⟩,⟨(R u40 Z2045 40),Z6106,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2840,(R Z7139 u116 116),Z2840,Z2840⟩,(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4357 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,(R Z5561 u103 103),Z1254,Z1254⟩,⟨Z2158,Z6158,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z7308,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4808 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1440,Z5694,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),(R Z7674 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5126,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R Z5818 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6634,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3540⟩,⟨⟨Z1120,Z5305,Z1120,Z1120⟩,⟨Z1853,Z5988,Z1853,Z1853⟩,⟨Z2757,Z6890,Z2757,Z2757⟩,Z3795⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4551,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1331,(R (R Z5585 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2187,Z6214,Z2187,Z2187⟩,⟨Z2992,(R Z7383 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u67 Z555 67),(R Z4831 u72 72),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u93 Z1488 93),(R Z5725 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z6460,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7735 u116 116),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z5170 u103 103),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6678,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3596⟩,⟨⟨Z1155,(R (R Z5451 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1956,Z6030,Z1956,Z1956⟩,⟨Z2782,Z6994,Z2782,Z2782⟩,Z3857⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z4647 u103 103),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1359,Z5619,Z1359,Z1359⟩,⟨Z2229,(R Z6272 u116 116),Z2229,Z2229⟩,⟨Z3037,Z7522,Z3037,Z3037⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4864 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5762 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),(R Z6512 u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3359,Z7825,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1018 84),Z5208,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1765,(R (R Z5857 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6767,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩,⟨⟨Z1193,(R Z5486 u103 103),Z1193,Z1193⟩,⟨Z2003,(R Z6078 u116 116),Z2003,Z2003⟩,⟨Z2817,(R Z7089 u116 116),Z2817,Z2817⟩,Z3885⟩⟩,⟨⟨⟨Z356,(R Z4764 u72 72),Z356,Z356⟩,⟨Z1390,(R (R Z5650 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2269,Z6376,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7625,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z722,(R Z4896 u72 72),Z722,Z722⟩,⟨(R u29 Z1554 29),Z5788,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3464⟩,⟨⟨(R u29 Z1051 29),(R Z5269 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u40 Z1825 40),Z5938,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2682 49),(R Z6842 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩,⟨⟨Z1217,Z5508,Z1217,Z1217⟩,⟨(R u40 Z2049 40),Z6118,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u40 Z2846 40),Z7156,(R u40 Z2846 40),(R u40 Z2846 40)⟩,(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4459 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R Z5565 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z6178,Z2170,Z2170⟩,⟨Z2942,(R Z7314 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z504,(R Z4813 u72 72),Z504,Z504⟩,⟨(R (R Z1462 u76 76) u124 124),Z5698,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z6430,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3294 128),(R Z7691 u116 116),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5141,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z5822 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2515 113),Z6644,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3559⟩,⟨⟨Z1134,(R (R Z5311 u60 60) u124 124),Z1134,Z1134⟩,⟨(R (R Z1867 u104 104) u116 116),Z5996,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2769,Z6947,Z2769,Z2769⟩,Z3811⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4583,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨Z2198,Z6228,Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z7490,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R (R Z4841 u72 72) u103 103),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨(R u93 Z1492 93),Z5733,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z6472 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z7761,Z3320,Z3320⟩⟩,⟨⟨(R (R Z959 u3 3) u20 20),Z5176,(R (R Z959 u3 3) u20 20),(R (R Z959 u3 3) u20 20)⟩,⟨Z1712,Z5842,Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6692,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩,⟨⟨Z1165,Z5464,Z1165,Z1165⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨Z2786,Z7039,Z2786,Z2786⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4699 u60 60) u124 124),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1369,(R Z5627 u103 103),Z1369,Z1369⟩,⟨Z2238,Z6280,Z2238,Z2238⟩,⟨Z3043,Z7535,Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4876 u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5766 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2385 45),Z6520,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,Z7844,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5219 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1791 u3 3),(R (R Z5863 u60 60) u124 124),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3684⟩,⟨⟨Z1198,Z5492,Z1198,Z1198⟩,⟨(R u40 Z2035 40),Z6088,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2828,Z7093,Z2828,Z2828⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u40 Z363 40),(R Z4769 u72 72),(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1406,Z5662,Z1406,Z1406⟩,⟨(R (R Z2292 u76 76) u124 124),Z6384,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3158,Z7639,Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4901 u60 60) u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u128 Z2467 128),Z6576,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3495⟩,⟨⟨(R u93 Z1083 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1829 40),Z5957,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2719 113),Z6851,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩,⟨⟨(R Z1227 u20 20),Z5527,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2056 40),Z6128,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2853,Z7206,Z2853,Z2853⟩,Z4175⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4515,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1316,(R (R Z5574 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2178,Z6188,Z2178,Z2178⟩,⟨Z2965,Z7336,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R Z4819 u72 72),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1473 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3304 128),(R Z7712 u116 116),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z883,Z5160,Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5828 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6658 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z1142,(R (R Z5428 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u45 Z1873 45),(R Z6008 u116 116),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2774,Z6975,Z2774,Z2774⟩,Z3823⟩⟩,⟨⟨⟨Z247,Z4607,Z247,Z247⟩,⟨Z1348,Z5597,Z1348,Z1348⟩,⟨Z2212,Z6246,Z2212,Z2212⟩,⟨Z3011,Z7503,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z573 12),(R Z4849 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6480,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3333,Z7780,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z969 84),Z5182,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1749,Z5846,Z1749,Z1749⟩,⟨Z2575,Z6719,Z2575,Z2575⟩,Z3620⟩,⟨⟨Z1172,Z5472,Z1172,Z1172⟩,⟨(R Z1973 u104 104),Z6054,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2796,Z7061,Z2796,Z2796⟩,Z3877⟩⟩,⟨⟨⟨Z310,(R (R Z4723 u60 60) u124 124),Z310,Z310⟩,⟨Z1376,(R (R Z5640 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2242,Z6352,Z2242,Z2242⟩,⟨(R Z3047 u124 124),(R Z7552 u116 116),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),Z5778,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z6534,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3452⟩,⟨⟨(R u84 Z1036 84),Z5230,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5867 u60 60) u124 124),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2617 113),Z6822,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3703⟩,⟨⟨Z1203,Z5498,Z1203,Z1203⟩,⟨(R u40 Z2039 40),Z6096,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2836 u103 103),Z7119,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u40 Z372 40),(R Z4774 u72 72),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1410,Z5675,Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6392,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3195 128),Z7653,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 Z758 80),Z5097,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),Z5806,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),Z6584,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨Z1107,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1107,Z1107⟩,⟨Z1833,Z5966,Z1833,Z1833⟩,⟨Z2742,Z6867,Z2742,Z2742⟩,Z3764⟩,⟨⟨(R u84 Z1232 84),(R (R Z5539 u60 60) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2110 109),Z6136,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 Z2875 128),Z7235,(R u128 Z2875 128),(R u128 Z2875 128)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4243 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1242,Z5553,Z1242,Z1242⟩,⟨Z2150,Z6152,Z2150,Z2150⟩,⟨(R u49 Z2908 49),(R Z7278 u116 116),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z459,(R Z4800 u72 72),Z459,Z459⟩,⟨(R u12 Z1416 12),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2305 45),Z6410,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),Z7670,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5112 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6596,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3528⟩,⟨⟨Z1116,(R (R Z5300 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1838,Z5980,Z1838,Z1838⟩,⟨Z2752,Z6876,Z2752,Z2752⟩,Z3774⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4539,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1328,Z5580,Z1328,Z1328⟩,⟨Z2184,Z6208,Z2184,Z2184⟩,⟨Z2989,Z7363,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z522 12),(R Z4824 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6454,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7725,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R u84 Z922 84),(R Z5167 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u128 Z1650 128),(R Z5833 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2529 49),(R Z6668 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩,⟨⟨Z1147,(R (R Z5440 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u40 Z1936 40),Z6020,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2779,(R Z6986 u116 116),Z2779,Z2779⟩,Z3850⟩⟩,⟨⟨⟨Z267,(R Z4635 u103 103),Z267,Z267⟩,⟨Z1356,Z5611,Z1356,Z1356⟩,⟨Z2223,Z6260,Z2223,Z2223⟩,⟨(R Z3022 u60 60),Z7510,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4858 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1502 29),(R (R Z5751 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),Z6496,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3352,(R Z7819 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z980,(R (R Z5190 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R Z5851 u60 60) u124 124),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u49 Z2586 49),Z6743,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩,⟨⟨Z1181,(R Z5482 u103 103),Z1181,Z1181⟩,⟨(R u40 Z1987 40),Z6068,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2807,Z7085,Z2807,Z2807⟩,Z3882⟩⟩,⟨⟨⟨(R u67 Z343 67),(R Z4758 u72 72),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1384,(R (R Z5647 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u12 Z2255 12),Z6364,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3105,Z7613,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z710 80),(R Z4888 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1535 93),Z5785,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R Z6548 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3460⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z5253,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨Z1822,Z5874,Z1822,Z1822⟩,⟨(R (R Z2652 u20 20) u60 60),Z6837,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3719⟩,⟨⟨Z1211,(R (R Z5503 u60 60) u124 124),Z1211,Z1211⟩,⟨(R u40 Z2046 40),Z6108,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2841,Z7143,Z2841,Z2841⟩,(R Z4033 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4359 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z5562 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z6162,Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z7309,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u84 Z1441 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),Z6424,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7678,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5131,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1593 93),(R Z5819 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6636,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3542⟩,⟨⟨Z1127,Z5306,Z1127,Z1127⟩,⟨Z1859,Z5990,Z1859,Z1859⟩,⟨Z2763,Z6918,Z2763,Z2763⟩,Z3799⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4559 u103 103),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1333,Z5587,Z1333,Z1333⟩,⟨Z2188,Z6216,Z2188,Z2188⟩,⟨(R Z2993 u124 124),(R Z7386 u116 116),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u67 Z556 67),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u93 Z1489 93),(R Z5727 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z6466,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R Z7748 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z936,Z5173,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5837 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩,⟨⟨Z1158,Z5459,Z1158,Z1158⟩,⟨Z1957,Z6034,Z1957,Z1957⟩,⟨Z2783,Z7002,Z2783,Z2783⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z4663 u60 60) u124 124),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1360,(R (R Z5622 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2235,Z6274,Z2235,Z2235⟩,⟨Z3038,Z7532,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R (R Z4865 u60 60) u72 72) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1506 29),(R Z5763 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6514,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,Z7828,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1020 84),Z5211,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u49 Z2590 49),Z6772,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨Z1195,Z5489,Z1195,Z1195⟩,⟨(R u40 Z2032 40),(R Z6080 u116 116),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2818,Z7090,Z2818,Z2818⟩,Z3886⟩⟩,⟨⟨⟨(R u40 Z357 40),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1393,(R (R Z5651 u60 60) u124 124),Z1393,Z1393⟩,⟨Z2270,(R Z6378 u116 116),Z2270,Z2270⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7633,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,(R Z4897 u72 72),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z5790 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6560,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3465⟩,⟨⟨(R u29 Z1057 29),Z5271,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1826,Z5942,Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3737⟩,⟨⟨Z1221,Z5516,Z1221,Z1221⟩,⟨(R u40 Z2050 40),Z6120,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2847,Z7165,Z2847,Z2847⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4467,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6180,Z2171,Z2171⟩,⟨Z2946,Z7315,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R Z4814 u72 72),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6432,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3298 128),Z7698,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5145 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5824 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6648,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3563⟩,⟨⟨Z1136,Z5421,Z1136,Z1136⟩,⟨(R Z1868 u116 116),Z6002,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2770,Z6948,Z2770,Z2770⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4587,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1342,Z5594,Z1342,Z1342⟩,⟨Z2199,Z6240,Z2199,Z2199⟩,⟨Z2997,Z7492,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z567 12),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1493 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z6474,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3326,(R Z7776 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z960 u3 3) u20 20),Z5177,(R (R Z960 u3 3) u20 20),(R (R Z960 u3 3) u20 20)⟩,⟨Z1733,Z5843,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6696,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩,⟨⟨Z1167,(R Z5465 u103 103),Z1167,Z1167⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨Z2787,Z7041,Z2787,Z2787⟩,Z3874⟩⟩,⟨⟨⟨Z300,(R (R Z4709 u60 60) u124 124),Z300,Z300⟩,⟨Z1370,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1370,Z1370⟩,⟨Z2239,Z6284,Z2239,Z2239⟩,⟨Z3044,(R Z7546 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4877 u72 72) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5767 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2386 45),Z6521,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3412,Z7846,Z3412,Z3412⟩⟩,⟨⟨(R u84 Z1027 84),Z5224,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1799,Z5864,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6813,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3686⟩,⟨⟨Z1199,Z5493,Z1199,Z1199⟩,⟨(R u40 Z2036 40),Z6090,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2831,Z7107,Z2831,Z2831⟩,(R Z3995 u72 72)⟩⟩,⟨⟨⟨Z365,(R Z4770 u72 72),Z365,Z365⟩,⟨Z1407,(R Z5664 u103 103),Z1407,Z1407⟩,⟨(R (R Z2293 u76 76) u124 124),Z6386,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z3180 u64 64),Z7640,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4902 u60 60) u72 72) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),Z5797,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2468 80),(R Z6578 u116 116),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3496⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z5286 u103 103),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u40 Z1830 40),Z5958,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2726 113),(R Z6863 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3760⟩,⟨⟨(R u84 Z1228 84),(R (R Z5529 u60 60) u124 124),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R u40 Z2856 40),Z7227,(R u40 Z2856 40),(R u40 Z2856 40)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4519,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1321,Z5576,Z1321,Z1321⟩,⟨Z2179,Z6192,Z2179,Z2179⟩,⟨(R Z2970 u60 60),Z7341,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4820 u72 72),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u29 Z1474 29),Z5704,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),Z6444,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3305 128),Z7713,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z5162 u60 60) u124 124),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z5829 u60 60) u103 103) u124 124),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z6660 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3575⟩,⟨⟨Z1143,Z5430,Z1143,Z1143⟩,⟨Z1894,Z6010,Z1894,Z1894⟩,⟨Z2775,Z6977,Z2775,Z2775⟩,Z3830⟩⟩,⟨⟨⟨Z255,(R (R Z4611 u60 60) u124 124),Z255,Z255⟩,⟨Z1349,Z5603,Z1349,Z1349⟩,⟨Z2213,Z6248,Z2213,Z2213⟩,⟨Z3012,Z7505,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z574 12),(R Z4852 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1497 93),Z5745,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),Z6482,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3335,(R Z7783 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u84 (R u67 Z970 67) 84),Z5183,(R u84 (R u67 Z970 67) 84),(R u84 (R u67 Z970 67) 84)⟩,⟨Z1750,(R (R Z5847 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z6720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩,⟨⟨Z1173,Z5476,Z1173,Z1173⟩,⟨(R Z1974 u104 104),Z6058,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2797,Z7066,Z2797,Z2797⟩,Z3878⟩⟩,⟨⟨⟨Z316,(R (R Z4727 u60 60) u124 124),Z316,Z316⟩,⟨Z1378,Z5642,Z1378,Z1378⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R Z3048 u124 124),Z7559,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4881 u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),Z5779,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),Z6536,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3454⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z5231,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R Z2626 u116 116),(R Z6823 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3708⟩,⟨⟨Z1204,Z5499,Z1204,Z1204⟩,⟨(R u40 Z2040 40),Z6101,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2837 u103 103),Z7121,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R (R Z4017 u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z374 u16 16),(R (R Z4776 u72 72) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1411,(R Z5680 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2300 45),Z6396,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3209,Z7658,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5099 u60 60) u124 124),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),Z5807,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2491 49),Z6586,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3503⟩,⟨⟨Z1108,(R Z5291 u103 103),Z1108,Z1108⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨Z2743,(R Z6869 u116 116),Z2743,Z2743⟩,Z3765⟩,⟨⟨(R u84 Z1234 84),Z5541,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2115 109),Z6144,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 Z2881 128),Z7245,(R u128 Z2881 128),(R u128 Z2881 128)⟩,(R Z4223 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4247,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u84 Z1245 84),(R Z5559 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2151,Z6154,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7285,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4805 u72 72) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u12 Z1419 12),Z5688,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2310 45),Z6412,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3235 u64 64),Z7671,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z5122,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1590 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z6630 u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3531⟩,⟨⟨Z1117,Z5302,Z1117,Z1117⟩,⟨Z1846,Z5982,Z1846,Z1846⟩,⟨Z2754,Z6887,Z2754,Z2754⟩,Z3793⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z4543 u60 60) u124 124),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1329,(R (R Z5581 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2185,(R Z6210 u116 116),Z2185,Z2185⟩,⟨Z2990,(R Z7364 u116 116),Z2990,Z2990⟩⟩,⟨⟨Z524,(R Z4825 u72 72),Z524,Z524⟩,⟨(R u93 Z1486 93),Z5716,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6456,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7728,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u84 Z924 84),(R Z5168 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5834 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3594⟩,⟨⟨Z1148,Z5442,Z1148,Z1148⟩,⟨(R u40 Z1937 40),Z6022,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2780,Z6988,Z2780,Z2780⟩,Z3854⟩⟩,⟨⟨⟨Z269,(R (R (R Z4637 u60 60) u103 103) u124 124),Z269,Z269⟩,⟨Z1357,(R (R Z5614 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2224,Z6266,Z2224,Z2224⟩,⟨(R Z3023 u60 60),Z7513,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4860 u72 72) u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1503 29),Z5757,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6500,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3353,(R Z7821 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z5191 u60 60) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5852,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u49 Z2587 49),Z6752,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩,⟨⟨Z1184,(R Z5483 u103 103),Z1184,Z1184⟩,⟨Z1995,Z6074,Z1995,Z1995⟩,⟨Z2810,Z7086,Z2810,Z2810⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4760 u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1385,Z5648,Z1385,Z1385⟩,⟨(R u12 Z2257 12),Z6366,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7614,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z711 80),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1536 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z6550,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3462⟩,⟨⟨Z1042,(R (R Z5255 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u40 Z1823 40),Z5886,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6839,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3722⟩,⟨⟨Z1215,(R (R Z5506 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u40 Z2047 40),Z6114,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2843 40),(R Z7152 u116 116),(R u40 Z2843 40),(R u40 Z2843 40)⟩,(R Z4035 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4411 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1278,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1278,Z1278⟩,⟨Z2161,Z6164,Z2161,Z2161⟩,⟨(R u113 Z2934 113),Z7310,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R Z4811 u72 72),Z478,Z478⟩,⟨(R u84 Z1444 84),Z5696,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2315 109),(R Z6426 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3292 128),Z7680,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5132,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1594 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨Z1128,(R (R Z5307 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1865 u104 104) u116 116),Z5992,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2764,Z6920,Z2764,Z2764⟩,Z3800⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4575,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1335,Z5588,Z1335,Z1335⟩,⟨Z2189,Z6220,Z2189,Z2189⟩,⟨(R Z2994 u124 124),Z7390,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z557,(R Z4837 u72 72),Z557,Z557⟩,⟨(R u93 Z1490 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z6468,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7749,Z3318,Z3318⟩⟩,⟨⟨(R (R Z957 u3 3) u20 20),Z5174,(R (R Z957 u3 3) u20 20),(R (R Z957 u3 3) u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5840 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6681,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩,⟨⟨Z1160,(R (R Z5461 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1960,Z6036,Z1960,Z1960⟩,⟨Z2784,(R Z7022 u116 116),Z2784,Z2784⟩,Z3866⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4671,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1362,Z5624,Z1362,Z1362⟩,⟨Z2236,Z6276,Z2236,Z2236⟩,⟨Z3041,(R Z7533 u116 116),Z3041,Z3041⟩⟩,⟨⟨Z618,(R (R Z4868 u72 72) u103 103),Z618,Z618⟩,⟨(R u29 Z1507 29),(R Z5764 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3382,(R Z7833 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1021 84),Z5216,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1788 u3 3),(R (R Z5860 u60 60) u124 124),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u49 Z2591 49),(R Z6773 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨Z1196,Z5490,Z1196,Z1196⟩,⟨(R u40 Z2033 40),Z6082,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2820,Z7091,Z2820,Z2820⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨Z359,(R Z4766 u72 72),Z359,Z359⟩,⟨Z1395,Z5658,Z1395,Z1395⟩,⟨Z2279,(R Z6380 u116 116),Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7636,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5791 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6564,Z2435,Z2435⟩,Z3488⟩,⟨⟨(R u93 Z1070 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z5954,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z6849,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩,⟨⟨(R Z1224 u20 20),(R (R Z5518 u60 60) u124 124),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2052 40),Z6122,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2850 40),Z7176,(R u40 Z2850 40),(R u40 Z2850 40)⟩,(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4503 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5572,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2176,Z6182,Z2176,Z2176⟩,⟨Z2952,Z7332,Z2952,Z2952⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R Z4816 u72 72),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1469 29),Z5700,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3299 128),Z7701,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5154 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1628 u64 64),(R (R (R Z5825 u60 60) u103 103) u124 124),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2522,(R Z6654 u116 116),Z2522,Z2522⟩,Z3564⟩,⟨⟨Z1139,(R Z5423 u103 103),Z1139,Z1139⟩,⟨(R (R Z1869 u104 104) u116 116),Z6004,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2772,Z6950,Z2772,Z2772⟩,Z3818⟩⟩,⟨⟨⟨(R u84 (R u67 Z177 67) 84),(R Z4591 u103 103),(R u84 (R u67 Z177 67) 84),(R u84 (R u67 Z177 67) 84)⟩,⟨Z1343,(R (R Z5595 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2209,Z6242,Z2209,Z2209⟩,⟨(R Z2998 u124 124),Z7494,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4847 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1494 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z6476,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z7777,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z967 84),Z5179,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1735,(R (R Z5844 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2558 113),Z6704,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩,⟨⟨Z1169,Z5469,Z1169,Z1169⟩,⟨(R Z1971 u104 104),Z6050,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2791,Z7054,Z2791,Z2791⟩,Z3875⟩⟩,⟨⟨⟨Z308,(R (R Z4711 u60 60) u124 124),Z308,Z308⟩,⟨Z1374,Z5633,Z1374,Z1374⟩,⟨Z2240,Z6288,Z2240,Z2240⟩,⟨Z3045,Z7547,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4878 u72 72) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),Z6524,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3434⟩,⟨⟨(R u84 Z1029 84),Z5225,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u67 Z1800 67),Z5865,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2615 113),Z6818,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3689⟩,⟨⟨Z1200,Z5495,Z1200,Z1200⟩,⟨(R u40 Z2037 40),Z6092,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2834 u103 103),Z7111,(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u40 Z366 40),(R Z4771 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1408,(R (R Z5669 u60 60) u124 124),Z1408,Z1408⟩,⟨(R (R Z2294 u76 76) u124 124),Z6388,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3181 u64 64),Z7641,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4903 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),Z5803,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6580 u116 116),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3498⟩,⟨⟨Z1095,(R Z5287 u103 103),Z1095,Z1095⟩,⟨(R u40 Z1831 40),Z5960,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2731,Z6864,Z2731,Z2731⟩,Z3762⟩,⟨⟨Z1229,Z5531,Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2859 40),Z7231,(R u40 Z2859 40),(R u40 Z2859 40)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4523 u103 103),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1322,Z5577,Z1322,Z1322⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨Z2978,Z7344,Z2978,Z2978⟩⟩,⟨⟨Z512,(R Z4821 u72 72),Z512,Z512⟩,⟨(R u29 Z1477 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6449,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3306 128),Z7714,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z906 u20 20),Z5164,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5830 u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6662 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3578⟩,⟨⟨Z1144,Z5434,Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2776,Z6982,Z2776,Z2776⟩,Z3847⟩⟩,⟨⟨⟨Z261,Z4619,Z261,Z261⟩,⟨Z1353,Z5604,Z1353,Z1353⟩,⟨Z2214,Z6252,Z2214,Z2214⟩,⟨Z3016,(R Z7506 u116 116),Z3016,Z3016⟩⟩,⟨⟨(R u12 Z575 12),(R Z4854 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1498 93),Z5746,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),Z6484,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,(R Z7785 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5184 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1752,Z5848,Z1752,Z1752⟩,⟨(R u49 Z2577 49),Z6736,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩,⟨⟨Z1175,Z5477,Z1175,Z1175⟩,⟨(R Z1976 u104 104),Z6060,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2802,Z7082,Z2802,Z2802⟩,Z3879⟩⟩,⟨⟨⟨Z320,(R Z4754 u72 72),Z320,Z320⟩,⟨Z1380,(R (R Z5644 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u12 Z2246 12),Z6356,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3049 u124 124),Z7567,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4882 u72 72) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),Z6542,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3455⟩,⟨⟨(R (R u84 Z1038 84) u116 116),(R (R Z5232 u60 60) u124 124),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u40 Z1819 40),(R (R Z5869 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2649 u60 60),Z6825,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3710⟩,⟨⟨Z1205,(R (R Z5500 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u40 Z2043 40),Z6104,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2838 u103 103),Z7124,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4019 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z5681 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6402,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z7667 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z776,Z5108,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6588,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3505⟩,⟨⟨Z1110,(R (R Z5295 u60 60) u124 124),Z1110,Z1110⟩,⟨(R u40 Z1835 40),Z5974,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2748,(R Z6872 u116 116),Z2748,Z2748⟩,Z3767⟩,⟨⟨Z1236,(R Z5543 u103 103),Z1236,Z1236⟩,⟨(R u109 Z2121 109),(R Z6146 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2889 u104 104) u116 116),Z7250,(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩,Z4227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28351 ok28351)
