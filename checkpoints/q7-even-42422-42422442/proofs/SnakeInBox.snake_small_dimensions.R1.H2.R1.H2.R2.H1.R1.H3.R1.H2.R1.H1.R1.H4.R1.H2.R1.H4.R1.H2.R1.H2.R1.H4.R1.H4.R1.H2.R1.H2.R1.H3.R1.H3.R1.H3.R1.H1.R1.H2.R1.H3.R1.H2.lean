import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738192) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 12215189558) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 90170355810340) (lf 112713566560397) (lf 112713566560397)) (lf 9224480056519836713138)) (node (node (lf 900812293645844612) (lf 11678277678) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148170899) (lf 8264961095818015064110) (lf 12148170899) (lf 12148170899)) (node (lf 6510272585) (lf 1044949473161969744) (lf 6510272585) (lf 6510272585)) (lf 66528306077753)) (node (node (lf 10182981059645553156100) (lf 1376272) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564851) (lf 139650862661696) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 792710503989641228) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 1843393) (lf 918820091125661724) (lf 1843393) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 1130534357481406472) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282196222757368004680) (lf 8560226089090658467876) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178821))) (node (node (node (lf 1089541) (lf 138549404860432) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 1117004869049188428) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523156041) (lf 1130531060959739942) (lf 44535523156041) (lf 44535523156041)) (lf 139104933028021)) (node (node (lf 112710479093899) (lf 12215148598) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 8265105211006091182126) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (lf 2072827)) (node (node (lf 10256777044238822162438) (lf 900818886352863248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 6493992585651732906004) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 95119098552453) (lf 7527046288075924013086) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503908999) (lf 936825696562053132) (lf 15503908999) (lf 15503908999)) (node (lf 1117020816129196200) (lf 9002893904764476096550) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277145))) (node (node (node (lf 11074117765) (lf 819741998096760862) (lf 11074117765) (lf 11074117765)) (node (lf 91277957943850287122169894) (lf 7822203208151649861676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16309199059) (lf 1130517867491098672) (lf 16309199059) (lf 16309199059)) (lf 113039213253971785714155574)) (node (node (lf 3154370571) (lf 14362001475) (lf 3154370571) (lf 3154370571)) (node (lf 93694038668630720082395158) (lf 139650057355316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 7674584199774221926408) (lf 6510321693) (lf 6510321693)) (lf 140204310388959)) (node (node (lf 1220745) (lf 954875276826345488) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 9003056024455457079316) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 10847144912192639614982) (lf 1008893184392675358) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028745) (lf 85222083723284) (lf 7047028745) (lf 7047028745)) (node (lf 110016824868412175078228012) (lf 1044942872669356088) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3228009))) (node (node (node (lf 1237127) (lf 1376419) (lf 1237127) (lf 1237127)) (node (lf 1369129474381430800) (lf 7822338316140471222316) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 990909030104334484) (lf 138004547862584) (lf 990909030104334484) (lf 990909030104334484)) (lf 135805189939383)) (node (node (lf 10035389090457605734408) (lf 92369445945360) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136309) (lf 7822338327135587500096) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 6493920523659648335884) (lf 16980353181) (lf 16980353181)) (lf 8120967233)) (node (node (lf 10537312397) (lf 1116985077034582044) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 738675560167014408) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 8707908120375079010326) (lf 7986815079) (lf 7986815079)) (lf 3408183)) (node (node (lf 128104447385737) (lf 94569274916908) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 738675561106538518) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 9076897092324469669996) (lf 69826438291503) (lf 69826438291503)) (lf 3342711)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994902544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 12886278208) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 1044925283906158628) (lf 121509793800333) (lf 121509793800333)) (lf 68727329169461)) (node (node (lf 13624254603) (lf 1135002771931029550) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 105564793733166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967253) (lf 1071971070926241872) (lf 8120967253) (lf 8120967253)) (lf 991289)) (node (node (lf 10537312389) (lf 900814488306286608) (lf 10537312389) (lf 10537312389)) (node (lf 1466539) (lf 13422411848) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 882782497342423052) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 698139315498287116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621361843598311496) (lf 9076734923155465437220) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 734173611149213724) (lf 4630585349) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 1135023665605214292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523123217) (lf 1130534359494672422) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461525)) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (node (lf 846776247694688404) (lf 9298167915131978907694) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 1108015261108060268) (lf 1827019) (lf 1827019)) (lf 2072701)) (node (node (lf 10671546503) (lf 918834384642424848) (lf 10671546503) (lf 10671546503)) (node (lf 8389107741) (lf 14227767374) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 7231871355800711905300) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 99517413499013) (lf 8264925058224903012382) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200129670) (lf 1062934733606715404) (lf 126458200129670) (lf 126458200129670)) (node (lf 15906726091) (lf 9002947947960004640806) (lf 15906726091) (lf 15906726091)) (lf 3391835))) (node (node (node (lf 13221798021) (lf 1134993975838007326) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 98967589650476) (lf 131403384971431) (lf 131403384971431)) (node (lf 5704933445) (lf 1130533260654116912) (lf 5704933445) (lf 5704933445)) (lf 140204444672231)) (node (node (lf 9961593097067841011718) (lf 1144037461594194016) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 135801968418983) (lf 9150485880549023481910) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 9002758780282980319240) (lf 8389369933) (lf 8389369933)) (lf 1148555360443547838)) (node (node (lf 253979) (lf 14227767312) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 138553498501216) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 7674584207470803320854) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 127005875314855) (lf 7896161313535881281566) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638077641) (lf 936833944576983060) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590605) (lf 1044949469739221048) (lf 139104127590605) (lf 139104127590605)) (lf 3195245))) (node (node (node (lf 1188959098322862084) (lf 783720904101576748) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 106114751783081) (lf 9371864818334892130348) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653250196) (lf 936856485035114564) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9372058511608756486326)) (node (node (lf 82814444134824463330082835) (lf 92369580179472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405189058732695606) (lf 12885540928) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8523620447) (lf 8707529812508821061644) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 121506572181645) (lf 94568469331996) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325151) (lf 1130500272620437512) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 7674593222366639472676) (lf 16040927463) (lf 16040927463)) (lf 3277113)) (node (node (lf 8560081976655523119240) (lf 900815594260594734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 137998776074262) (lf 59928820162629) (lf 59928820162629)) (lf 140203773452463) (lf 3391869)))) (node (node (node (node (lf 1335429) (lf 112161125400592) (lf 1335429) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 918844286421270600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 792724804284579878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676557187076642734132)) (node (node (lf 42334217674763) (lf 1008905283517022260) (lf 42334217674763) (lf 42334217674763)) (node (lf 29140480991253) (lf 8265060175009817395246) (lf 29140480991253) (lf 29140480991253)) (node (lf 1549304248956272712) (lf 1062977065811017832) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 136905708437736)) (node (node (lf 14295670933) (lf 819750793317302288) (lf 14295670933) (lf 14295670933)) (node (lf 2056363) (lf 9298276015816687157320) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 1098955282677432332) (lf 827459) (lf 827459)) (lf 3195157)) (node (node (lf 1351717) (lf 136349911810076) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 747682759690207244) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899593) (lf 7674638259462424887334) (lf 136904835899593) (lf 136904835899593)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 89620667285532) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 16644374648) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 1130538757541249062) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9298276040563618513076)) (node (node (lf 918828892453707914) (lf 1117004865827602499) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (lf 1139548161054703836)) (node (node (lf 14429642887) (lf 12885426192) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 16643981390) (lf 16980123837) (lf 16980123837)) (node (lf 1089999768121016482) (lf 9002803822876323872788) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490079)) (node (node (lf 8412490009117514285188) (lf 819741998834958366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1098963530625744908) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 1062946276330897456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 95668787241006) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 7822284272944942678060) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1107982275759226928) (lf 64327135043605) (lf 64327135043605)) (lf 136905775440055)) (node (node (lf 5435957261) (lf 17046986878) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 9150539923744552026166) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 936823494652919816) (lf 15101305037) (lf 15101305037)) (lf 8523849825)) (node (node (lf 1269907) (lf 16912449552) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 139654620758136) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 792716001547780118) (lf 16443613413) (lf 16443613413)) (lf 3506477)) (node (node (lf 97318121824421) (lf 9150548917749667250206) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455598217) (lf 1062934734143586324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930598604) (lf 8560226106682844512324) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162479))) (node (node (node (lf 1188989885118226438) (lf 1116987273641484332) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 105564995961000) (lf 9371954890327439704108) (lf 105564995961000) (lf 105564995961000)) (node (lf 16577650899) (lf 1062957274601717828) (lf 16577650899) (lf 16577650899)) (lf 991351)) (node (node (lf 12013723795) (lf 1144001175226662928) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 9150539929242110165056) (lf 516147) (lf 516147)) (node (lf 6376054815) (lf 738667308461096972) (lf 6376054815) (lf 6376054815)) (lf 3350935)) (node (node (lf 6375596055) (lf 95667980976156) (lf 6375596055) (lf 6375596055)) (node (lf 12953575601) (lf 1130511267736879112) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 8707655926492527198244) (lf 16577847527) (lf 16577847527)) (lf 3473723)) (node (node (lf 1400875) (lf 11678318638) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1130517865746268182) (lf 59928551661581) (lf 59928551661581)) (lf 139654017663150) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 286736) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 112161460961356) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1130511269750145062) (lf 6376005711) (lf 6376005711)) (lf 139104664576213)) (node (node (lf 42334217805837) (lf 864791188510081078) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 1008901980485697582) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007699) (lf 1099005862830047336) (lf 1007699) (lf 1007699)) (lf 1024123)) (node (node (lf 30238650327047) (lf 954858784151683088) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575925) (lf 8265096220299510841420) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 9002947933666353479692) (lf 843843) (lf 843843)) (lf 3277079)) (node (node (lf 10773348923200854310916) (lf 819747501761806366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276696404100) (lf 85221546852364) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117020816129425608) (lf 936839987327336486) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 774708756708950046) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 1144050656069271672) (lf 7449485359) (lf 7449485359)) (node (lf 15034097868) (lf 138000520904752) (lf 15034097868) (lf 15034097868)) (lf 66528440148023)) (node (node (lf 3154255879) (lf 138546787237955) (lf 3154255879) (lf 3154255879)) (node (lf 31339772698647) (lf 1116991671688085556) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 8559919828922833928200) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 7896026205551422750854) (lf 1008916274136809488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1062930883168108564) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 56628540203047) (lf 109961766567966) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 747682760227078164) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162339885) (lf 8560172052492199690288) (lf 59930162339885) (lf 59930162339885)) (lf 3309923))) (node (node (node (lf 2617434119) (lf 109962438402120) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622097) (lf 7527172396562072010796) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 138002668585016) (lf 134705007206597) (lf 134705007206597)) (lf 135805995245751)) (node (node (lf 26939175837705) (lf 1144050653250650179) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 139650191573046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 8560172030501967134728) (lf 16980353237) (lf 16980353237)) (lf 8523620417)) (node (node (lf 10478020865789331144716) (lf 774711505353801756) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 1044917583901818902) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 128104984289447) (lf 139648580960286) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302231115) (lf 1098963531162615828) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 9003056057440805912656) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3277173))) (node (node (node (lf 11342520453) (lf 819750800632234030) (lf 11342520453) (lf 11342520453)) (node (lf 3557187603) (lf 8264952088618760306734) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 1098986071620747332) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121147449)) (node (node (lf 46731190509587) (lf 109962437656592) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548467) (lf 123158187999296) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 9002749775282748817420) (lf 15101321375) (lf 15101321375)) (lf 3178761)) (node (node (lf 1581215) (lf 8265006121918684200988) (lf 1581215) (lf 1581215)) (node (lf 614467) (lf 1130531058946473992) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 936838887815708708) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 15772000427) (lf 900819992307105846) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130537656955863062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691) (lf 11275624464))))) (node (node (node (node (node (lf 155653) (lf 98966985670672) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1116992774421282870) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 882795697320525860) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (node (lf 16308936883) (lf 100067235512366) (lf 16308936883) (lf 16308936883)) (node (lf 8120967255) (lf 1130531063778312272) (lf 8120967255) (lf 8120967255)) (lf 8121131065)) (node (node (lf 10537312403) (lf 136350717116432) (lf 10537312403) (lf 10537312403)) (node (lf 1564843) (lf 9372081002112122585152) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 7674638245168773726220) (lf 794719) (lf 794719)) (lf 3326217)) (node (node (lf 123158188507292) (lf 10469621788) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926090784102505085681668) (lf 1098963530357309448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1621361843598311524) (lf 8707800041680603316260) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3195205))) (node (node (node (lf 872488965) (lf 138546787147792) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 1376334) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1062940781927301158) (lf 53331750412365) (lf 53331750412365)) (lf 136905641205973)) (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 117659421818926) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056413) (lf 1099008061853302892) (lf 2056413) (lf 2056413)) (lf 2089211)) (node (node (lf 10671546515) (lf 918833285130780688) (lf 10671546515) (lf 10671546515)) (node (lf 4094074909) (lf 123158993305676) (lf 4094074909) (lf 4094074909)) (node (lf 1876131) (lf 738671706507608084) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 125905692598437) (lf 94568603549726) (lf 125905692598437) (lf 125905692598437)) (node (lf 15436792008) (lf 1130517865075179532) (lf 15436792008) (lf 15436792008)) (node (lf 1117020815994978472) (lf 9076680881059448520742) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293529))) (node (node (node (lf 13221601413) (lf 1008895937332641822) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 8264925065921484406828) (lf 97318524510375) (lf 97318524510375)) (node (lf 16309215443) (lf 1044931880975925296) (lf 16309215443) (lf 16309215443)) (lf 140204444672243)) (node (node (lf 3154370567) (lf 1117010363385823299) (lf 3154370567) (lf 3154370567)) (node (lf 93696104730989123407855638) (lf 8265006136212335362102) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 747672308692598792) (lf 6241820749) (lf 6241820749)) (lf 140204310388927)) (node (node (lf 10067542152) (lf 13690830864) (lf 10067542152) (lf 10067542152)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 9076861015148939018260) (lf 7852564549) (lf 7852564549)) (lf 3227943)) (node (node (lf 100617059377319) (lf 10603839518) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 137998641856532) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 1062957271447273528) (lf 139104127639757) (lf 139104127639757)) (lf 3260777))) (node (node (node (lf 1368199) (lf 136350717468792) (lf 1368199) (lf 1368199)) (node (lf 1369129474381414416) (lf 8265060173910305767468) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1098999269653364884) (lf 138004682096696) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372063017957968363734)) (node (node (lf 1204243) (lf 900805692213133328) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 112163071557696) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 666609714423037964) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 12684861581) (lf 1144006674798854172) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 747682759421771784) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 9076861016248450646038) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 128104984289417) (lf 954857690277511212) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 747682760361295894) (lf 44535388921869) (lf 44535388921869)) (lf 69826438094895) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 109962102112272) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 1116998271979421760) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 1062939682415673380) (lf 130305886822541) (lf 130305886822541)) (lf 112434676557187077582389332)) (node (node (lf 909820593553113227) (lf 1144009973803499566) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 1482805) (lf 900815588220796974) (lf 1482805) (lf 1482805)) (node (lf 8120868937) (lf 1130534362313244752) (lf 8120868937) (lf 8120868937)) (lf 8121032761)) (node (node (lf 12147990677) (lf 918828887084204048) (lf 12147990677) (lf 12147990677)) (node (lf 1466523) (lf 9150593976835685220424) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 936825693676175372) (lf 843877) (lf 843877)) (lf 3244303)) (node (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1130484879725854732) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598295112) (lf 8707908128071660404772) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 92369916755996) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 14362673238) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412305) (lf 1098969578946330662) (lf 53331750412305) (lf 53331750412305)) (lf 139104664461493)) (node (node (lf 774704907278172292) (lf 1144019866924638272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1098981675319574692) (lf 9371954891426951331886) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 1108015258960576620) (lf 2056415) (lf 2056415)) (lf 8389566573)) (node (node (lf 12282224791) (lf 1008906378532012048) (lf 12282224791) (lf 12282224791)) (node (lf 12953559221) (lf 14362001486) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 8560036929110215540756) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 15436791942) (lf 1130533258238197772) (lf 15436791942) (lf 15436791942)) (node (lf 15906726059) (lf 9076861025044543668262) (lf 15906726059) (lf 15906726059)) (lf 3473755))) (node (node (node (lf 7231862348606289805445) (lf 1144003926154002462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780697969082534) (lf 7527091331768779194412) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7852433477) (lf 1071953478740197424) (lf 7852433477) (lf 7852433477)) (lf 140204444672215)) (node (node (lf 9961593105863934033926) (lf 16643981379) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 135801968418967) (lf 1008906378532208694) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 7231916385199915925512) (lf 6241755165) (lf 6241755165)) (lf 1148555359906676926)) (node (node (lf 221203) (lf 14362001424) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 139653010145376) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 8707601875600417259542) (lf 16443580645) (lf 16443580645)) (lf 3375405)) (node (node (lf 8486285992611741450374) (lf 116558836432926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399305) (lf 1130517865612050452) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 1098992666072973368) (lf 139104127590573) (lf 139104127590573)) (lf 3244397))) (node (node (node (lf 9740205138888510980100) (lf 94568939372588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 106114751766697) (lf 11543363628) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 1130517868833275972) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 10134659219) (lf 900806791724777488) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695604) (lf 7896161332227578953792) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6510338079) (lf 7231799293808627335180) (lf 6510338079) (lf 6510338079)) (lf 3260675)) (node (node (lf 8117414155484147122316) (lf 9150359765465805717532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 85221278416904) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 8707610890496253411364) (lf 16577798375) (lf 16577798375)) (lf 3309881)) (node (node (lf 1044928033423917192) (lf 95668786544686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 882790749182656534) (lf 44535388872717) (lf 44535388872717)) (lf 139654017663206) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 116559171977232) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 954873083440300104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 1130500274633703462) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028083)) (node (node (lf 24740957921293) (lf 12080930868) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 1130533264412213352) (lf 778333) (lf 778333)) (lf 16712122612)) (node (node (lf 7822230220957683957892) (lf 900815587817930768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 9372062992111659581512) (lf 2056347) (lf 2056347)) (node (lf 827427) (lf 7674728317161321299980) (lf 827427) (lf 827427)) (lf 3277077)) (node (node (lf 29140078338053) (lf 138548935098396) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026937276964864197) (lf 1130494775330652172) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 136904835899561) (lf 8707655927592038826022) (lf 136904835899561) (lf 136904835899561)) (lf 3408207))) (node (node (node (lf 4630683653) (lf 10940022812) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 16912810108) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396644407632368042000) (lf 96760781733915) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9150688575524852891828)) (node (node (lf 7527046286980775231620) (lf 1335374) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098981675319459988) (lf 105565196386356) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 1130538762775740532) (lf 1728667) (lf 1728667)) (lf 1139548161054703804)) (node (node (lf 14429905047) (lf 918844280247222288) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 16912449614) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 882786895388934164) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 100066161770526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1130537656284774412) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1071953475719856176) (lf 1941613) (lf 1941613)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 98967322124340) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 7896071249239915102252) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 107762541953080) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 136905775308983)) (node (node (lf 3288473609) (lf 17046683715) (lf 3288473609) (lf 3288473609)) (node (lf 855784546461073558) (lf 123157516910646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980386013) (lf 1062924286098341896) (lf 16980386013) (lf 16980386013)) (lf 8523849793)) (node (node (lf 1269899) (lf 17046683664) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 8707655918795945803798) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 92919941079177) (lf 123155906297886) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1130533258775068692) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413930598572) (lf 9003056050843736145988) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3285391))) (node (node (node (lf 1188989885118226436) (lf 1135001672419401772) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 105564995944616) (lf 136350985551916) (lf 105564995944616) (lf 105564995944616)) (node (lf 135804116164759) (lf 1130533261996294212) (lf 135804116164759) (lf 135804116164759)) (lf 8121147449)) (node (node (lf 7748434236364146507923) (lf 94569274638352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 8265105220901695832128) (lf 417835) (lf 417835)) (node (lf 8523603999) (lf 7231862344203410636812) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 8264952078723155656732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559217) (lf 936833943771676680) (lf 12953559217) (lf 12953559217)) (node (lf 1958119) (lf 8781442902787499622436) (lf 1958119) (lf 1958119)) (lf 3506491)) (node (node (lf 3154485291) (lf 954862088324022324) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1130531059885998102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139654017630382) (lf 89620666875920)))) (node (node (node (node (lf 1335435) (lf 1335312) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 954875282463555660) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 936839992360697894) (lf 7449747535) (lf 7449747535)) (lf 139104664576181)) (node (node (lf 80999653353768227677749252) (lf 100060793167926) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93089501971846011145191444) (lf 11677581358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608356753915930) (lf 1130537662458789992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 47832447049751) (lf 11677319184) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 116561923440716) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 9076861010750892507148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326231)) (node (node (lf 10773348927598900822020) (lf 864783498035593246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839556) (lf 882790748511567884) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1117020816129425576) (lf 1044926379994841126) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 1144052855092527228) (lf 3154468903) (lf 3154468903)) (node (lf 15034097864) (lf 882802294390292528) (lf 15034097864) (lf 15034097864)) (lf 69826975031351)) (node (node (lf 3154370577) (lf 963886874261880899) (lf 3154370577) (lf 3154370577)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 7231799291609604079624) (lf 1810525) (lf 1810525)) (lf 2089087)) (node (node (lf 1237141) (lf 13422362640) (lf 1237141) (lf 1237141)) (node (lf 16980091053) (lf 136353669906516) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 8560172037099036901396) (lf 7047258149) (lf 7047258149)) (lf 3309861)) (node (node (lf 10846928735012479320070) (lf 112160789856286) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094345) (lf 1130494775867523092) (lf 7047094345) (lf 7047094345)) (node (lf 68726792233005) (lf 8781587024572645507120) (lf 68726792233005) (lf 68726792233005)) (lf 3342691))) (node (node (node (lf 11208302727) (lf 11275624526) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605713) (lf 7822320301741961707564) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 127553751547960) (lf 121510330671253) (lf 121510330671253)) (lf 140204310323415)) (node (node (lf 44531361882121) (lf 1144052854756982908) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 9298276005921082507318) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 8560226073697495678984) (lf 14832803997) (lf 14832803997)) (lf 8389599329)) (node (node (lf 10478164998020038606868) (lf 92369446354972) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 698139315229851656) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 7674728322658879438870) (lf 15369543845) (lf 15369543845)) (lf 3309873)) (node (node (lf 128104447402121) (lf 783720904437121068) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 1130537656821645332) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 9076861048134287851600) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3162487))) (node (node (node (lf 13490004101) (lf 918829992434565166) (lf 13490004101) (lf 13490004101)) (node (lf 7717953587) (lf 98967723868206) (lf 7717953587) (lf 7717953587)) (node (lf 6510272597) (lf 1130537660042870852) (lf 6510272597) (lf 6510272597)) (lf 991349)) (node (node (lf 46732801187861) (lf 112161460944912) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 9371954901322555981888) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 7231871351402665394188) (lf 17114587351) (lf 17114587351)) (lf 3211529)) (node (node (lf 1843359) (lf 105563585773596) (lf 1843359) (lf 1843359)) (node (lf 680003) (lf 1062934733338279944) (lf 680003) (lf 680003)) (node (lf 1892519) (lf 1062939679261130788) (lf 1892519) (lf 1892519)) (lf 3408193)) (node (node (lf 15772016811) (lf 918834390816620598) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1130538756467507222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443662515) (lf 11274838032))))) (node (node (node (node (node (lf 286725) (lf 100066497314832) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 105564391194688) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 936838892849070116) (lf 114912724033677) (lf 114912724033677)) (lf 68727329415221)) (node (node (lf 106507) (lf 1116988376039227438) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 7822284274044454305838) (lf 12282388627) (lf 12282388627)) (node (lf 8120885321) (lf 1062963871671484496) (lf 8120885321) (lf 8120885321)) (lf 991337)) (node (node (lf 12147925139) (lf 139649252048912) (lf 12147925139) (lf 12147925139)) (node (lf 1564827) (lf 7822338331533634011208) (lf 1564827) (lf 1564827)) (node (lf 794705) (lf 8707655913298387664908) (lf 794705) (lf 794705)) (lf 3195149)) (node (node (lf 303139) (lf 8265096193911231774748) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1130537656016338952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 8781587017975575740452) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 139648916504592) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 14228455508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523155985) (lf 1130533259983028262) (lf 44535523155985) (lf 44535523155985)) (lf 136905641205941)) (node (node (lf 112710479093893) (lf 1116992771199623222) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460757) (lf 123156980039726) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 1130537662727225452) (lf 1810587) (lf 1810587)) (lf 2056435)) (node (node (lf 12282159251) (lf 12080021520) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 136353133035596) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 7674584206371291693076) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 99517145063557) (lf 9150359766565317345310) (lf 99517145063557) (lf 99517145063557)) (node (lf 14362935430) (lf 1044920335097200652) (lf 14362935430) (lf 14362935430)) (node (lf 7449976939) (lf 8707800042780114944038) (lf 7449976939) (lf 7449976939)) (lf 3342681))) (node (node (node (lf 11074183301) (lf 10940039198) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155303) (lf 95669054717996) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1130531061630828592) (lf 14430134419) (lf 14430134419)) (lf 136905775538391)) (node (node (lf 5301985311) (lf 15033720928) (lf 5301985311) (lf 5301985311)) (node (lf 93696104730988573316399126) (lf 105565330604086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369941) (lf 7231871349203642138632) (lf 8389369941) (lf 8389369941)) (lf 1148555360443678942)) (node (node (lf 1269787) (lf 638992) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 139652339056726) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 6493992586751244533782) (lf 7852564517) (lf 7852564517)) (lf 3260711)) (node (node (lf 127005338443943) (lf 1116979577060179998) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012101) (lf 882790749048438804) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 1098986069003108408) (lf 139104127639725) (lf 139104127639725)) (lf 3309929))) (node (node (node (lf 1122313) (lf 138549740724348) (lf 1122313) (lf 1122313)) (node (lf 97318524526761) (lf 9150503889449974857772) (lf 97318524526761) (lf 97318524526761)) (node (lf 1098995421161226388) (lf 138005084799032) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9372063017957968363702)) (node (node (lf 1543675923) (lf 954848888546885648) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023605) (lf 954868679756595264) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338135) (lf 7674512144379207122956) (lf 6510338135) (lf 6510338135)) (lf 3187075)) (node (node (lf 14832345229) (lf 7527046286976412385308) (lf 14832345229) (lf 14832345229)) (node (lf 12819226783) (lf 1130494775062216712) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 6494001601647080685604) (lf 7449927719) (lf 7449927719)) (lf 3178809)) (node (node (lf 792726454291169416) (lf 11544100908) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 1130494776001740822) (lf 42336231399437) (lf 42336231399437)) (lf 13503516619794991923246) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 109955995164688) (lf 1138821) (lf 1138821)) (node (lf 59926403915789) (lf 1135012670488936512) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1071946881670430756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 112434676557187077582258228)) (node (node (lf 1155085) (lf 1144009971319988270) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 7822320302841473335342) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054145634376) (lf 1130537660848177232) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 136905775554793)) (node (node (lf 12147925125) (lf 11543085072) (lf 12147925125) (lf 12147925125)) (node (lf 2056371) (lf 136352864600136) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 1044912086343680012) (lf 876645) (lf 876645)) (lf 3408145)) (node (node (lf 1400995) (lf 9150593952646429409308) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 698140415009931276) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915977) (lf 9076861023945032040484) (lf 136904835915977) (lf 136904835915977)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 783715955829489692) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 15033761888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395921) (lf 1130537658029604902) (lf 53331750395921) (lf 53331750395921)) (lf 139104664330421)) (node (node (lf 918820095354028164) (lf 112161125417036) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1098981675319574676) (lf 136351119769646) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 1130538762238869612) (lf 1826971) (lf 1826971)) (lf 114852565098911132447113276)) (node (node (lf 14429708439) (lf 12214255632) (lf 14429708439) (lf 14429708439)) (node (lf 12953559213) (lf 15033172046) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 792714902036152340) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 6641602578041397330052) (lf 9150368773764572102686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1071941932861472780) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 882802288551723056) (lf 16040943819) (lf 16040943819)) (lf 3490139))) (node (node (node (lf 1105927) (lf 1144001175226966046) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 1098975076504469552) (lf 5704818709) (lf 5704818709)) (lf 140204444672183)) (node (node (lf 1140957193) (lf 16912769148) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 12214452278) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 8560081958509419560968) (lf 8389369885) (lf 8389369885)) (lf 9408965512754617893054)) (node (node (lf 1286299) (lf 15033171984) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 9372081019704308629600) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 6494001593950499291158) (lf 15638241477) (lf 15638241477)) (lf 3391789)) (node (node (lf 8486322021408760414342) (lf 9150539910550412492830) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012041) (lf 1044920335634071572) (lf 15638012041) (lf 15638012041)) (node (lf 130307497500845) (lf 1108013059601662008) (lf 130307497500845) (lf 130307497500845)) (lf 3260781))) (node (node (node (lf 9740205138888510980100) (lf 11544059948) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318457409704) (lf 116559775957036) (lf 97318457409704) (lf 97318457409704)) (node (lf 7986667543) (lf 1044942876092203076) (lf 7986667543) (lf 7986667543)) (lf 66528440393833)) (node (node (lf 12013707411) (lf 918821190502694928) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 8265096213702441074752) (lf 499763) (lf 499763)) (node (lf 6376054863) (lf 7674521151578461880332) (lf 6376054863) (lf 6376054863)) (lf 3285391)) (node (node (lf 1302559) (lf 7822203199355556839452) (lf 1302559) (lf 1302559)) (node (lf 4362543153) (lf 137997836550152) (lf 4362543153) (lf 4362543153)) (node (lf 1908967) (lf 792723698129174564) (lf 1908967) (lf 1908967)) (lf 3359035)) (node (node (lf 1044931881915957384) (lf 954858789789138990) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 51132727140365) (lf 1130511268676403222) (lf 51132727140365) (lf 51132727140365)) (lf 1144045712696983726) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 123156241842192) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 13423149128) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 137999849816102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641320661)) (node (node (lf 42333143965709) (lf 12080144436) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 954858784151945262) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 1071984265065775208) (lf 761931) (lf 761931)) (lf 16712122600)) (node (node (lf 1237015) (lf 918829986595848208) (lf 1237015) (lf 1237015)) (node (lf 9224227824150015983770) (lf 13690847308) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 8560172032700990390284) (lf 876647) (lf 876647)) (lf 3162391)) (node (node (lf 55528894341157) (lf 139648446742556) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284611965060) (lf 792718755963994124) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108474212521) (lf 9076590809066900946982) (lf 128108474212521) (lf 128108474212521)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 10469531676) (lf 4630814725) (lf 4630814725)) (node (lf 3288719399) (lf 17047027838) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 96767425577008) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 918828892453707908) (lf 639043) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 1008905279020580916) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 630578718380752904) (lf 2056395) (lf 2056395)) (lf 1139548161054572732)) (node (node (lf 118209782145171) (lf 109956397858832) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058205) (lf 17046683726) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 936830091722686484) (lf 7315726437) (lf 7315726437)) (lf 3195173)) (node (node (lf 8412526040113556504708) (lf 105563719991326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 1130538755796418572) (lf 7047028805) (lf 7047028805)) (node (lf 68726792478797) (lf 1098975073886732336) (lf 68726792478797) (lf 68726792478797)) (lf 3162467))) (node (node (node (lf 188423) (lf 100066833752118) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470319301) (lf 138001863180344) (lf 134704470319301) (lf 134704470319301)) (lf 140204310421719)) (node (node (lf 5435957257) (lf 1135043456478969976) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 1098953083654176776) (lf 15101304989) (lf 15101304989)) (lf 8523817057)) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 129752774959212) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 9076590800270807924758) (lf 15906676901) (lf 15906676901)) (lf 3178801)) (node (node (lf 128104447402149) (lf 136350046027806) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 1071941933398343700) (lf 128107132035209) (lf 128107132035209)) (node (lf 1067481769849749676) (lf 9003074065242245660740) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3482023))) (node (node (node (lf 11342520455) (lf 1144008871808360492) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 138550008840236) (lf 1466419) (lf 1466419)) (node (lf 16577716439) (lf 1071964473856475204) (lf 16577716439) (lf 16577716439)) (lf 8121147497)) (node (node (lf 1220629) (lf 95668786282512) (lf 1220629) (lf 1220629)) (node (lf 94905178124558540946620442) (lf 117660629778496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 7674584201973245181964) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 999903581552459926) (lf 8264961085922410414108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304816) (lf 1130517864806744072) (lf 106115624304816) (lf 106115624304816)) (node (lf 16040911015) (lf 9002803831672416895012) (lf 16040911015) (lf 16040911015)) (lf 3522875)) (node (node (lf 11745468587) (lf 12080971828) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1062934734277804054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144045712696983726) (lf 89620801110032)))) (node (node (node (node (lf 1335443) (lf 548880) (lf 1335443) (lf 1335443)) (node (lf 130304007577765) (lf 1008918477992099916) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920488879407095882) (lf 1130517866820010022) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 139104933028069)) (node (node (lf 81000834017446539126980612) (lf 963870381587324982) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337364) (lf 8265096203806836424750) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (lf 1007731)) (node (node (lf 10256632915856606773254) (lf 1144009971319816208) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 9150539935839179931724) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 7231799298206673846292) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 88255274414894044026257412) (lf 11275583518) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909065) (lf 1130511268005314572) (lf 15503909065) (lf 15503909065)) (node (lf 1049465172316979368) (lf 7674728331454972461094) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178841))) (node (node (node (lf 13221568645) (lf 810737553727979550) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 7379481350381815316524) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1130511270421233712) (lf 5839167571) (lf 5839167571)) (lf 113039213253971786519461942)) (node (node (lf 5301854225) (lf 14227767363) (lf 5301854225) (lf 5301854225)) (node (lf 65424767508503) (lf 136351522422836) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 9002686722688942260232) (lf 6510321749) (lf 6510321749)) (lf 8523800687)) (node (node (lf 10134659209) (lf 1117002666804314128) (lf 10134659209) (lf 10134659209)) (node (lf 16980091037) (lf 138552693194836) (lf 16980091037) (lf 16980091037)) (node (lf 7852630117) (lf 8560226080294565445652) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 10847144912193109418018) (lf 9150503881753393463326) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5436416009) (lf 792718756500865044) (lf 5436416009) (lf 5436416009)) (node (lf 13429788191944845590572) (lf 9076843016143592292400) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178857))) (node (node (node (lf 1122439) (lf 123156577935456) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681342992) (lf 109962706092076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704470204565) (lf 138004279394360) (lf 134704470204565) (lf 134704470204565)) (lf 140204310323383)) (node (node (lf 44533509398541) (lf 1144052852273938499) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 9372062982216054931510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 9076861008551869251592) (lf 16980353229) (lf 16980353229)) (lf 8389599297)) (node (node (lf 10478164998020038606860) (lf 954855490448949276) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 698140414741495816) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 8560172038198548529174) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 97318121808009) (lf 810742502201393196) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980235) (lf 1107970730417373204) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9076861061328427384936) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 110512261111941) (lf 954858789453594670) (lf 110512261111941) (lf 110512261111941)) (node (lf 3691405331) (lf 7379517380278345973806) (lf 3691405331) (lf 3691405331)) (node (lf 5839167561) (lf 1107993270875504708) (lf 5839167561) (lf 5839167561)) (lf 8121131065)) (node (node (lf 10182981059645553156114) (lf 11274928144) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548443) (lf 136352327729216) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 7674593209172499939340) (lf 14967038111) (lf 14967038111)) (lf 3227913)) (node (node (lf 1581213) (lf 7822320292945868685340) (lf 1581213) (lf 1581213)) (node (lf 1613893) (lf 1130533257969762312) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 7674728330355460833316) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 8633859947400709554314) (lf 100066833055798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 747687708499165220) (lf 114912724082885) (lf 114912724082885)) (lf 16577880275) (lf 94568939094032))))) (node (node (node (node (node (lf 155655) (lf 100060054863888) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 954868685393788992) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1130517866685792292) (lf 130306155323533) (lf 130306155323533)) (lf 66528305913909)) (node (node (lf 11476770955) (lf 1135002774548742190) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 8265006131814288850990) (lf 16308953267) (lf 16308953267)) (node (lf 6510256201) (lf 1130533262801600592) (lf 6510256201) (lf 6510256201)) (lf 8121032761)) (node (node (lf 14295408787) (lf 783720896249823248) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 112163608428616) (lf 2056383) (lf 2056383)) (node (lf 15101305041) (lf 9002803818478277361676) (lf 15101305041) (lf 15101305041)) (lf 3244301)) (node (node (lf 319523) (lf 116558702215196) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1130538755527983112) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 9002947946860493013028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 139646432993296) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 1117009267095699540) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750412361) (lf 1071947981182058534) (lf 53331750412361) (lf 53331750412361)) (lf 136905641074869)) (node (node (lf 112711552835717) (lf 12886237248) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 9150593962542034059310) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1108015258624950299) (lf 1827027) (lf 1827027)) (lf 2056427)) (node (node (lf 14429642899) (lf 1116991671687872528) (lf 14429642899) (lf 14429642899)) (node (lf 8389107757) (lf 139651667968076) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 8560027921910960783380) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 125906229469349) (lf 783713201815928862) (lf 125906229469349) (lf 125906229469349)) (node (lf 15436677254) (lf 1130531059214909452) (lf 15436677254) (lf 15436677254)) (node (lf 16040960235) (lf 8781587019075087368230) (lf 16040960235) (lf 16040960235)) (lf 3359067))) (node (node (node (lf 13221666949) (lf 10603749406) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 7527082324569524437036) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 1062946279485440048) (lf 1744981) (lf 1744981)) (lf 136905775538359)) (node (node (lf 9961448981879765155846) (lf 1135030262339436640) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 100617327796375) (lf 7896107283534492270646) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 8707610875103090622472) (lf 6241820701) (lf 6241820701)) (lf 1148555360443678910)) (node (node (lf 237595) (lf 139646433083408) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 136354475212896) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 7231862349700968775702) (lf 6778560549) (lf 6778560549)) (lf 3309863)) (node (node (lf 100616656707719) (lf 1144001175227056158) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490495625) (lf 1130511268542185492) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 1107993268392067128) (lf 130307900154029) (lf 130307900154029)) (lf 3342697))) (node (node (node (lf 40133315338245) (lf 139649252352126) (lf 40133315338245) (lf 40133315338245)) (node (lf 106114751783085) (lf 9298077842039919706156) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 138005219033144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9150697582724241866934)) (node (node (lf 5570207763) (lf 10469212176) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058262908980) (lf 963875879145553984) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510338127) (lf 8559955859918876213260) (lf 6510338127) (lf 6510338127)) (lf 3195139)) (node (node (lf 103914386137229) (lf 8264916049926136627228) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 792718755695558664) (lf 17114325167) (lf 17114325167)) (node (lf 7986798631) (lf 7231871364596804927524) (lf 7986798631) (lf 7986798631)) (lf 3211577)) (node (node (lf 1044931881915957412) (lf 1116987276863143980) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 59928551710733) (lf 1130500273559961622) (lf 59928551710733) (lf 59928551710733)) (lf 140203773485231) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 112155286593552) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1144019869743693888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8117504253868195217548) (lf 1098968479434702884) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434528969722038816768052)) (node (node (lf 15944059559947) (lf 819754099167117364) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579221) (lf 109962840309806) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248285167688) (lf 1130538760359821392) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 136905708437736)) (node (node (lf 14295408773) (lf 1135001672419213328) (lf 14295408773) (lf 14295408773)) (node (lf 1400987) (lf 139651399532616) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 1062926485121597452) (lf 942181) (lf 942181)) (lf 3358995)) (node (node (lf 1466531) (lf 9371954881531346681884) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 738675560435449868) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 792724797640802342) (lf 136904835915945) (lf 136904835915945)) (lf 3457357))) (node (node (node (lf 4630618117) (lf 819744752848519196) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1144037461929738336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750363153) (lf 1107976778201088038) (lf 53331750363153) (lf 53331750363153)) (lf 9298276040563618513108)) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098977826827436180) (lf 138550143057966) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 139104664527037)) (node (node (lf 12282159239) (lf 900825483422728208) (lf 12282159239) (lf 12282159239)) (node (lf 12953559197) (lf 1117015860944044110) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 8707655917696434176020) (lf 1990819) (lf 1990819)) (lf 3473695)) (node (node (lf 8412526040113757855906) (lf 98966650126366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416069) (lf 1130534357749841932) (lf 5436416069) (lf 5436416069)) (node (lf 16040943787) (lf 1044931877552980016) (lf 16040943787) (lf 16040943787)) (lf 3539291))) (node (node (node (lf 73735) (lf 94569275613228) (lf 73735) (lf 73735)) (node (lf 1071961176731410602) (lf 9150404810258172526636) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 7852433429) (lf 1130537658700693552) (lf 7852433429) (lf 7852433429)) (lf 136905775440087)) (node (node (lf 3288473613) (lf 16912449603) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 116560447045686) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 882780298319167496) (lf 15101305045) (lf 15101305045)) (lf 8523849849)) (node (node (lf 1302683) (lf 16643981328) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 138555109113976) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 7231871356900223533078) (lf 15638241445) (lf 15638241445)) (lf 3457325)) (node (node (lf 8486322024707295297670) (lf 117658348077086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 1130531059751780372) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127393965) (lf 1108015258624950328) (lf 139104127393965) (lf 139104127393965)) (lf 3309933))) (node (node (node (lf 1188989884648439812) (lf 11543273516) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105564995961004) (lf 123156845821996) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 1130531062973005892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528440393785)) (node (node (lf 14161191059) (lf 10603446288) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 116561118134336) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 8707538819708075819020) (lf 8523604055) (lf 8523604055)) (lf 3293443)) (node (node (lf 4228112407) (lf 8264925057125391384604) (lf 4228112407) (lf 4228112407)) (node (lf 11806208975238779568176) (lf 882790748243132424) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 7674638258362913259556) (lf 15638257831) (lf 15638257831)) (lf 3391803)) (node (node (lf 1044931881915941000) (lf 963865989043896366) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928820162573) (lf 936833944711200790) (lf 59928820162573) (lf 59928820162573)) (lf 131407344877742) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 123151745310736) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 1117002670025932872) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 882796796832153638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641320629)) (node (node (lf 42334217707533) (lf 1116991671687995444) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 963865983540903982) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 1130534363923857512) (lf 1007709) (lf 1007709)) (lf 16712106216)) (node (node (lf 30238650327059) (lf 95662746484752) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 1117004865827618892) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 8560226075896518934540) (lf 942183) (lf 942183)) (lf 3211543)) (node (node (lf 10773132750418740527108) (lf 783718704742776862) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026932878649892996) (lf 792710508485935116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835670185) (lf 882796790993584166) (lf 136904835670185) (lf 136904835670185)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 92369916772382) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060967) (lf 1135043456814514296) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027423944) (lf 96765278093360) (lf 14027423944) (lf 14027423944)) (lf 69827109511223)) (node (node (lf 3154255883) (lf 136347495546947) (lf 3154255883) (lf 3154255883)) (node (lf 31339772796967) (lf 12080234548) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 7674476113383164837896) (lf 1663131) (lf 1663131)) (lf 1139548160517701820)) (node (node (lf 118209782210711) (lf 954873077803057168) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091061) (lf 117661971955796) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 1044916484390191124) (lf 7852597349) (lf 7852597349)) (lf 3227941)) (node (node (lf 1368103) (lf 9371810767442782191646) (lf 1368103) (lf 1368103)) (node (lf 4899512329) (lf 738675560972320788) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 1107982273275691056) (lf 68726792478765) (lf 68726792478765)) (lf 3195235))) (node (node (node (lf 319495) (lf 105564391891008) (lf 319495) (lf 319495)) (node (lf 26941189365777) (lf 105564659515436) (lf 26941189365777) (lf 26941189365777)) (node (lf 117112149942421) (lf 114359611818040) (lf 117112149942421) (lf 117112149942421)) (lf 140204310421687)) (node (node (lf 5436219409) (lf 1135043453861691459) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 138550679928886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (lf 8523817025)) (node (node (lf 33537050976269) (lf 9371657643955939688476) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 882787994900561942) (lf 16443547845) (lf 16443547845)) (lf 3211569)) (node (node (lf 97318121824393) (lf 138549069316126) (lf 97318121824393) (lf 97318121824393)) (node (lf 1044949476249731208) (lf 1130534358286712852) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930401964) (lf 9076861041537218084932) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3195253))) (node (node (node (lf 13490004103) (lf 810743601377476654) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 139649520484396) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 1130534361507938372) (lf 16577650839) (lf 16577650839)) (lf 66528440295481)) (node (node (lf 29139004465171) (lf 100066832859152) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564861) (lf 9150548936441364922432) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 8707601870102859120652) (lf 17114603743) (lf 17114603743)) (lf 3514795)) (node (node (lf 1302685) (lf 100066027552796) (lf 1302685) (lf 1302685)) (node (lf 565315) (lf 1044920334828765192) (lf 565315) (lf 565315)) (node (lf 2023655) (lf 882795691481956388) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 11611234443) (lf 1116991674909655092) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1130534358420930582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986913395) (lf 11274575888)))) (node (node (node (node (lf 729663413244969092) (lf 136350381572112) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 103915728511117) (lf 13691584588) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (lf 139104933028053)) (node (node (lf 95118293049483) (lf 1008906383028650038) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025196665124454420) (lf 116559910174766) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810643) (lf 1071986464089030764) (lf 1810643) (lf 1810643)) (lf 1007723)) (node (node (lf 10256777031044682629126) (lf 864790088797028368) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8389140541) (lf 9298113888429124780108) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 8559964871516177481748) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 99517413531813) (lf 1116985077168799774) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430052487) (lf 936833944040112140) (lf 14430052487) (lf 14430052487)) (node (lf 9150634525732254580904) (lf 8560172046994641551398) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211609))) (node (node (node (lf 10000375941) (lf 819744752982736926) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 7527055302971760164908) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 936845489918836784) (lf 14430150867) (lf 14430150867)) (lf 113038991888536552793096246)) (node (node (lf 5301985297) (lf 1117009263874179139) (lf 5301985297) (lf 5301985297)) (node (lf 65424633159703) (lf 138550545711156) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 6125057697579801018376) (lf 6510321741) (lf 6510321741)) (lf 115457101795695841518534718)) (node (node (lf 1237129) (lf 112155421147152) (lf 1237129) (lf 1237129)) (node (lf 9298023808193998979228) (lf 139652204838996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693637) (lf 8707908119275567382548) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 10847144907794593103878) (lf 9371864810638310735902) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 792714906532446228) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429720636300764741676) (lf 9076861030542101807152) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1376291) (lf 11208417415) (lf 11208417415)) (node (lf 1369121227842879504) (lf 918828887218683948) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653364932) (lf 129752774836280) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310192311)) (node (node (lf 44533509398537) (lf 711654505045000208) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 109964048269376) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832738461) (lf 6051198665889813790732) (lf 14832738461) (lf 14832738461)) (lf 8389402689)) (node (node (lf 85837127663780156267462668) (lf 11275567132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1130485978969063432) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 9076680872263355498518) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 128104984289445) (lf 918828893258481708) (lf 128104984289445) (lf 128104984289445)) (node (lf 128656552321162) (lf 1130538756333289492) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826438324271) (lf 9076870070726705397868) (lf 69826438324271) (lf 69826438324271)) (lf 3277175))) (node (node (node (lf 13490266249) (lf 1008901984982138926) (lf 13490266249) (lf 13490266249)) (node (lf 12282405043) (lf 819750794927980590) (lf 12282405043) (lf 12282405043)) (node (lf 8120885333) (lf 1130538759554515012) (lf 8120885333) (lf 8120885333)) (lf 8121131113)) (node (node (lf 10182981059645083369476) (lf 116559507521552) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056381) (lf 138551351017536) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 8707610877302113878028) (lf 17114587295) (lf 17114587295)) (lf 3260681)) (node (node (lf 1843357) (lf 9371846795140289593372) (lf 1843357) (lf 1843357)) (node (lf 46734412161093) (lf 1071941932593037320) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738633) (lf 8560172045895129923620) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)) (node (node (lf 1417261) (lf 954863187835650102) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 792723704772952100) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243) (lf 94562496643088))))))
set_option maxRecDepth 524288 in
private def p25802 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c03886fb0fce1e0c38087b10d121be43f287150ed60ae4173828b01c5190602980710df61f9c3c187010f621d1c344876b030e15b415a864103820b9c6a485190ace0a2c6c48f051e0e3bfc77e4f0f856a0ae47848f0d88ee3522075cd7901d6360a76ac44b089e35f47408d2481d703ac6a4856d074e0f146be802900e61bec3f3878306ee0e1c2268ed49e171c7c39540eb831603ac3cd81d91ade387411880511df601c2784c56d0752199c1e285f91afa3c046c340eb831615b415a86890c82352416382cd01d638f671e8d7c81d700a407580731d1b3a343c14f0782660ea2075cc07180a0ddc0148387070a1134039844707e234943808cf501d61ec401f876b003e0b9c043828b062a059e0b381128c830ad402880710df61c0c38086f90fce1ddc3d887e50f061e943f0876b0e2a0ba4173828b01c63c146c4846d09221b6431ec6410a2e18f2782c56d0ca63c0e34683a91b0e0f146be8f0180523b62071c051127a35f41bb8029070e0e1477f8447089a0fc46c48d2519ea11b401f812101c60584089493d878a24f277fc029070e3b642238d870a963a7a77ec3c51af93bee38087b10eb6098277cc36d1add3bde0ec82311ade09861b682609de7061c15c81c11de61cfa77ac235037d3bce3f286f900e13bc615a8eef86da0ba2776c2470ed13bae02381429dd3165c4804ee78d0a161a762cec50e913b9610f806e9dc7158c15c868b1d7a3a1476e421f8e061ddc3e385848433087c10c83149dc312a42064edf844202bc1f0840b1afa00a41c24edd8a6a161a76dc237037d3b661bb85431daf112c1c34ed582763492741c3c71d053b4e0318e2a9da310fc23c4ecf8bf2155c2984ecd82823492765c44d070d3b260288121000601ba763c2bf1d793b163bb87c70b053b0e013802319e93b063e2806f1d7f1ec438042db8aee01741d442d985b20c0416d4e73830a39ca75ec1871d653aee0c382bb03823a142c44eb98d9217d2385c7430fba1c2a75bc187037e3ad6748806e9d67158c02c81c09d63061c07282b9038204843a282b38fa61c62157c2b305f20aba3cdc0630f353abe1e7854d0b313ab6251849d06c61b22755c64d1ca9176e0c480410359175e2ed851f0bad3aa617f82f70d951d3e3ea874e9d4f156c0da4ea588ae12e2751c35f05a53766297801e9b97372c6ec8dcb1b9137663418dd89d431ddc3e34199830a00b410681989b971a2c33f8dca9d3f17e43194e9d8af2073a3bac2f50efe1dd23b1c7e30ec53a6e0a9814d01593a6622086009cbf1f9c3eb4dbd9cbe36f20fbc18d03ee007a74bc2bb03811f6639c87d30fb13a5613f83149d27062c2ba85309d2317cc37c4e8f80da1cd639a8e8d8fce1bea745c7c10eb31f743ac4e898b0a3a1e0df8e858be61ef23aac7e50ea93a0e01e83988bfb14c435285fd09713a0602383989cff15a42cd4e7d80121ccc3f286e2833b0614707819c9cf70ddc1c24e79894a12dc2074e77830a066273ac3770a720ec41c24e73852614ec018819a9ce314e41da85869cdf0b9c39f87e50ec939b631686b49cd70f6425f83f4816b04b427e8174816313fc1b486ca801b02c400680b48cbf1a8c27d865f0d9139a635186430d91125631486190a610fee2d386e887ef0fdc24a83fa9ccf1a8c1ae86ca8de71bcc3964e6595f22d2c3698b488d6f137435b46e98d421ad435b85f90aa214c2373c0090dd21b9a239c473097139860308e609cc71a8c32186c9094e1802730c4771c4536f66d786791b79397e34586751b6d39761b386cc9cb715341c94e598a9e07542ce4e578a76066272ac3631c0d394e2bb869488b30f242d0445588aa116425c4e518a02060a3b4c18b0ade07640e546ed8abe1622372c7650ed21b9437687db0f86393e31f850f0b0d39362a5859a9c9715b41d44e498d2a280a3b3ce370ecd391e0ff826e8d9b1a8c3664e458f86390e3e9876895bb1a5435e8adc9c830624024801e9c7f0f1439e4e3d878a0e9a388c7e70e211f463f287d09c7738dc3df4e398ab601241cb47898f621e2271bc7e70e6938d6235848e9c670f2439ec56d074d1bc6378873c8117054c0454243848a090c18a4969812a025c4b44e318fa61e82717c35906e91cbe37a872e9c5b1a8c3654e2b8af60e9a714c5790399389e0c581ce821f0cb41358374820f041c087801e9c4b135c2304e238aee0eaa710c17d12a9387e2bd83aa9c3b062c2bd81ce9c371e14383c7dd0e0d1c4e3e987128f971f743e54e199c16123270bc4d3066e385635086b69c271f9c3c1479b8af607323cac7cb0fba1e1237ac6f50f291d363f5874c8de71bcc3cd4e1184d20dd2707c7890f621cea706c59707ad382e3c187e70f3d38263ae87e30e41381e35186c69c0b161c701c7830fce1efa700c5a70ba537fe0fa824c8b4715ac2cc45a18b4214742d14dfd861209426fdc18d031e0c526fcc1f50455297649d825b14b937de350833b0b9e1ae26fac3431bd537ce3bd871f8fd61c7a405c80b003d37c605381a9045937be13f8ded83ea0ccc18a4935828e13340ad48eb926a03144754deb84ee0b0a6f4c5570731379e39985f38fca1cfa2f8c5f10a4a17ca3dac6e50f6a146a3a9c7f10ea5379621f84628fd31fac3f44de38ef21ca63f887288e631ecc39847ef8fe21fba37bc6f70e491c3638f87eb0e19) (q (ReplayFast.packedGroup 6 0x142c2b38d89059235f4014806f0df61c043f387b10f061d1c3b586890eb50b262b682c88d8f0ae40c3856d03821cfc3f286f900de00a43634ef7830e034c11a80011d2206ea75ac3e11d693bd6072844d006603fa776c5af0bdd3a060c38ef49c9b152403949058a5617ba038cd8100e233043b4c56d079a0e9a3aac18b0f351abe71a85f70c7e3bdc3a444698ca60b62232c465093e11a2289c32d0449098638d87770f49091628f85ee839b1d5439f40eb80661134072838702421e04071c7e50e2901c66c080710d5e35e407182610ada03ac289850b039a35a4029806f0e021ec43a38e3503823624784868d0752361c1e285431af90736071826101d614cc287850b120a35240e68219809e01ba0e6c18b0cd615b46038c050e021ec43b580d31ade07643b481cd048a0ad4163821905d20dac13949058cd60984028806f0e061ddc3f089051d02362267ac46d0c7d241638187770f4a1bec3f38783031619ac2b6868d1b0e3c1448285970f351abe0668cf481c7013c07586af1a9239346c4826100de1c043d887471c6a038a726c2610ada144c285847707520f146be85431b0e17e433382b505a235a40298e4c8d5f03ac130805100de1c043d887471592038e6b486af01c53a0623682bd0c7d1abe2b685330d5d2b26289850b0c7b0ae40e0440180861002075c04f1af20984075806f0e021ec43a38ac91b1238d46b480cd0c7a33d271ac1871d0118f6075826100de2b246c487010f621dac38187770fc215b478680e30cd6301c602818b039a1da477682b506be3614174836b0c7a3524163821904e518f6335846d0d7a18f2564c7030eee1e9437d87e70f060984335868d1b0e2b2476c8e349e1b038c075866b0b26165c2c781d91ad2061c02983a91e12098403786fb0e061c043f387770f621e0c3d287470382159c6c4868d1592361a784c2bb05723c346c4493d8b1e24f277ec5a50b7d3ad60b080ac8b3f039409040eb809e167c6b480eb1b12098475a8567030e3bf2726ceb50381167e2cf82618ada09822cfc0d31ade01bc0ec859f1afa15b437d87e70f063b647268d869e0714a400f4eff80a601ba71ec7830fce1bec03744098a92010c1e2840188160e5a075c0eb1ad238f42b58c07180a00840148ec31afa15341e283a9072e11c423a8409080212e271ecd7900a601bc37d87010fce1ec43c187470ed61a24787875b80a6061c2b581c105ce14641458eff0d8f35f4164c54d0fad09860148e3c848711c425c40eb8ad6301c602818b01d6072c0e6859f05920b446be8d4906ee00a4028806f0df61f9c3c18eff1db20e1c0698d87088e35bc2a585f90c5e0cdc12140eb83b2038e0698d6e80e3360407185130a163c0c6c480711af23c0c07580010e021ec43b5875b0ade062c33582611ade1da40ec8245039a0ad436382e884c315bc0c58f07056a09840e74f078cd63bba781c0eb0cd614cc2b5868d1b0e150c0008d7d0e061ddc3d283c512093b56321853081d7144c28580eb1b123b54038cd6900a601c438087b10e8e3bf60e082bb1af13b56299856d01d635e400087010f621d6c3b58d890cf21abc6b78eef056a3874130c23104c103ae285851301d635a402980710df61c043f387b10f061d1c0e082b51e1235e423b8ef31a911abe0ec859a81d7000437d87e70f06062c2998ed50ada301c6028599078a35f401485431b0e17e429885a70b561abc1678e1d1e12199423a80ea859f0b2416783148d5f14cc28886af0c6218bc19984470bae0f841c14ed59b0614fc76a4ef9878a167277bc7770fc11ede3f387b70a353b5e0c581cc8fb71f943ed4ed59c7e35f22cfc56d078a15342cf4e9d9d1a01aa71ac54d1af9229600181208c83006405940e39b02038c6bc86410cd6152400086fb0e061c043f387770f621e0c3d28747114a35a40c380531592361c3468e811b112b262b68905078a35f41bb80291dad24161d489051c692296320856d031622940e6893d8b2e0e9a482c4471da92296320893d0316000438087b10ed619ac2b682b505d222940e5835f0d8f3624603836d1ade3bb46c286c70d7a241249ec18b00021c043d8875b0df61f9c3c1856d1e0a2b2474e46419af219046c480010e021ec43a3893d1ad23a5e0c380531d03159c74b493d80021c043d8875b0c82362433c856d031624f415a8e1d15933bdc0e640738b4e1752000c071000201ca49ec7010f621dac174856d0a92166c452c1d91df119063208d6900a601c437d87010fce1ec43c187470ed635e4787868900a6061c2b6854905ce070414585191dfe35f43ebc3c50b3119066bc8641000201440398d490df611dc16887e70f063c22320c18b0ada152403886fb0e021f9c3d887830ed61a24320879b03b235bc2cc83c51afa0ddc77f828b0d970db4175464180e21c043d8876b0df61f9c3c182b505ce0a2c49e8d7d06ee3bfa305c5a70bdd145e2b485ee81d70d9c36540e39b02360c0758d691af2014c2b680710df61c043f387b10f061f5c3a3876b0d12038c28b82b9057635246c484771e05145e0c381c105ce145c2b38d890d1a361c35582970c163494223844b1afa0f142a68e8081c7190402980710df61f9c3c187010f621d1c344876b01c6352445282bb1b1211dc78448a580a6061c0e088a505ce2b242b3828b078a362477f8d7c81c7) (ReplayFast.packedGroup 6 0x1ddc38146ef8f621bba3d1c7b10f451e3e3ea878e8ebb1f8c3ae476f8fd61dba375c7eb0dd51dc63f8877081d31fc4074475f8fe21d7a3d4c7d30fbd1e5e3ee87968e0b1f9c38246e38fca1b8a28dc7bb0a351e9e3dc851a89371ebc24d47738f56126a3b8c7a709351dbe3d4849a85eb1dcc17a470f8ee20bd2375c76f05e903a638780e880131bac00446e38dc60022377c6ef001135a62b983a29a9306247534c078d4a3a620ccc54103311f1e27b8ea8816b053c05a46b78d421ada3d9c56f1cb103ce0a880f28c031a9430041fd831a07f2362c6a30d891b2635186c88397062c0e5416b829a05aa0dac189036906ce0c481b2835f06240d741b1831206c22d8c6a70b611ad635086b48d671a8435946b18d421ac2144c18f051106b60c481ac82eb053c0ba46b98d421ae2168c05f05a11eb62bb8c068cbf0d8c32f40b18d4602c23d2c0631c391d9626e8df68e9310141cb470186120c0c16a40718e0204fc03841238246007a117c3b50ec907062b181870e360702038c70100e2016c3a4857b1e1908a611482fb045d1e6e1e383a68f07126c17a87b30f591b961da86e48b8315dc1d342db88d60e92038c7011a9235a402c80710ac635e43a483ad0b820b6c38047499a921c040388d790d161e0c6b481870ac60ae475987490eee1e943e38e710b0e35f429983c71d06111c24782db88d611b416d8d888f071c0402e857b074e1e6c3808d79078e35f40388539031615ec380805d03ae072c1238d850abe1a2c2c087830f7d1e6e3cd8d6e8f071f9c3c18e871d9935be69287008f3701c46bc8d6f03161a2c380807f078e1e6c6be82b50a720db41748e450b153a1e01986e49c5300640554df380ba37be2b983a69a4b017471544018aa61002660c35f1bdd1c9639282f50f671ecc3b94a178eee1d221c2c02f012e0e123f0c1870dda08dc74347a1830e08dc744476b8b4e14c23b2c0331ce2380c372473f8cee38d438dce850b0d0b460c582d11c511c561eb83a684c309840904701998201c41e0811e8dcb0ddc29c8eca839f00a4037411f9982013c692813b1af201c43458765198215f46a4871b1b12047c1cf80631ad207ac7848a170ca627e208fc76500e235e43458cc11a921c6c6c48df30aee349408f876b00e23a943f08d7c823f01c46608d490e3636242bb868b0eca11ac3728d6f0f7a1f0c3e287e50fa61ec438a873f0f421c0431e849100de3b246b4850100063b0c15a8755039e047c0b082691d8305b40c14df39af201c42be818b1ad207ac78488630ca62152692cd79198201c434587651a4a3c5438187770f8e050c23b8d890ac216226c1cdf306dd1d963b2813b1b053a960148ec11ce1360e6608f051ad2014c0388563030e15f40f5876500c235e434586e51ade34940128f151d6e1c0c38082310eee1ec43e387471ce2070471a8d7d056a36242bb8ea5003a04e40bc82708ecb33046bc80710d161b946b7857d1a9201447828d6903d60ae431e8ee30e7e360c3f286f90eca01bc1748ec306d60884139471b88da1c6a077c0ef09713a9638187770f8e1f826c3c45b1d491f8603885871dba14dc6c18d871d9e169c3768d848e3719dc15e871b0ac21f8278ec187047e06fa78dc451070f0ddc1c34f17830e070231ec1870ac618f2789c5710c15393e066806c8fc31f1c3f08e4e8e371ddc381871b1d911dae285858a8dcb330478980710782094c2be8d7903de1a2c3b58d4908ee36242b086e50eaa35a40298eba8dcb01c42358d790ed6352423b8d890ac21a2c1e082b50dca3bba3b5c0710782014478b80710782062c3cd876b1e33034c000476b856a01c434587010f621dac7774f15804a01ba789c07119820f046bc868b1e2a35240308f1300c201c47308d890ac2387c75d8d689e2b3c547828d689e2b014403883c11e293c5e6b48f158ac6034c7794edb830e3b6a789c0531c3e35a2788c5631d013c3e29c855f0b093c160318e1e9d433a843814edf8a6a161223ace9100d1090e23a82429d631d2428d87770f7539be2b68f0c9b03034c0344c0780c211dc1d4447180b23ac2038cd810ada01c41d68471180b01741d344719cde35a46bc8071075a360466080531dbe002c0308d49057211c46c4856708da0edc3578eb11afa361c692854d08ba0e62238cedf002e002c7828cc11b0215b403883ad180e30141db8d7d0a9a0e641cb84d71e1e11c423a864509720f6c2984f0f9b0201c41d6875a9e1b0eb41d34f05998201c46c08f050a9a0edc6be4f059b0215b403883ad0b311abe02985670cde1aba76fc071075a1cf46c04e6f9b0215b403883ad00c60e9a3e4c7e70f911db615d8e6f1c691c263f287088e33082c29f83f11df91b1e0e6825e8d8308c412f45c19d623b3228ac7f10eda0bd2038cd8100e2018c6b4818700ba33040308d49009a002c0098d7905723bdc6b786c70e32145428585190ace36243468d8702861b040dd87410e7e1f9c3f287c90f061be403780291d863b7c6be81610156360c2a683c5072e07fc35583e10b811b06030805d00c635a46608d79009a1b1c6a487190ace362415c85651b0a301411885f10c96193436086c302ea1d6c2cb89fd018a26623adc56d07451c6615c81870ada070439f87450fca1f4c37c871900de3b24014846b1afa0f141d146c79ad235e46a482b90d8e))) (q (ReplayFast.packedGroup 6 0x3d262a78f489ebb0f6c2d84f338822036c7994f5b80123374692c023019a01a222cc00919ba3d7c22c8021004e34946c644599eb63d7c7b08ddf0012337422c8dab0aca3d8c37c806f075a15b42ce854f047e36347ae81be9ec7377c2b28f610be63c7222ccdcf1eb63d7c7b0800919ba15bc7b1806f0dfe390c1e484590eaa1ecc2ce866b056a36342a582e7052a37827b1c56f075a16843d9859d0cd63634299854b0eaa378415a829503361d9e3b382e69ec300240278cdc9eaf3d241db8f569ebf377c0ec8dab0aca002466e805303be36347ad8f1d1ebb002466e80270e8e3afc03783ad1c3b0edc6eb80431c393d6e0048cdd1bb60ef46ef8f5b03b236ac0048cdd03be36340138f551bb5391e72381969eb7376c0048cdd01aa24027acc009077a33727abc54d1bad3d562b2805301aa3d4e11f8f5180da3a440df4f4f80120edc66e4f4d876e375a7a5c3eb07053c6e78d8de09e930eb42b6859c9e8b0f141cb4f378af6072a692c21b1a493cd63438ddc9d5300b41038e769d1700cc149819a9cfb016415c8f169cdb097c745858a9c97127423c4e1f8a3a0e9a6bec12701e534962a781b0998300d42a380eb05261e2c378819a83af081c3fb40eb889a0e1a004c13f001236fc6b181d71a3600dc02a805d01d637741e68ea91c9636ac23582351b9e0ae40dd87450566167c7a240eb80ba03ac2ae83a71b9e1a2c1d683c71bae162c3df8e13198103ae02e80eb08d6349470f8daa9a4b11ac69283a481d7358c0758dab0282350c2388dce9a4b0eb46be40eb9ac6015469283ad078e375c1bb853900fe1d5415a80eb1e8938762a6874899831ddc7a247ff850a0b5a3fbc5471cee383c1c341d783ae358c0a08d4301ca00ac6e7807f001236fc067808500aa1fdc1e68ddc8fef1a2c3fd87ff0fee1b8a3ffc3ad1cd90f4e2b7854f04533b5c0e581b3198206c20f1c55b0365075e7a2802b1ac603940048dbf019e021402a8dcf03ae363401d81e300ba02020f1cdcf1ac6074c0f08dab05b2377415c85631c39075e015808d03220614103829304521ffc73e8196801305046a181e31b56016c0eb8009075a0f4c79a80811bae00ec01b8d8d1a3606140428755075204cc6b18dcf00aa0a4c7a443d39bb600240f18dab03ae016c1dd83af1bba0f4c6eb4f35807a0f440404e878ab606c2004c1e31b563a646ef81d700b605046a180091a3600dc04083c7079a375c6ee855f0a721ddc70987bf1e7a1602004c1e31b56075c3aa82b500b605046a1808500563a1c1e583a9010211ac01e803b0266375c6c68d6306ee061402a80e500120482743c1e31b563a646ef81411a86376c20d80d11a4a0f1c1e68dd71bba1ddc1f58e869cd7086c0d841e383c637743b4c05d0ed135f61e38d7c83c7158c0f18f3700ae05046a18f351b1a00ec6e7868b045e375c2ad81b10436346c042802b027e358c0728e6a9e6b14ec7738e731b9d3b9e2b18e371c771efc77341e39e6e05046a181e303ba37746e78d8d0ac639cc71d8f349e8f066c6c64f37875a015c0a08d431e6e37742b183b51bae017401e808103ba373c6c68e730e6617cc0df823f1bde377a79bc3ad00ae061c0a08d4303c63d1c6eb805d0ada02042ce803b006e152c6c68d1b1bc20a640428f371e9300cc1bb80e50fc23bd27a3c1e300ba0f4a7a2c1411a853d0e1f0843687a700f41e980809e831a141174f3f878e020279ec68b1b9d3cee3df8f398d0e161a79bc13f1ac53cd60ee8dcf1b1a1a2c29d85869e670fac47d4d7d9bae015c2b18dcf0d163b2c11782b91a8604f46b144178ac635f2208c4110942105a1c1c03307053cc66c287ea9e5f039408e4f2d8c2614c2387c74f0e1d3cae0fd85309e53380c2c54f27847217920fec45d0735021e2d7808703f9386e29f8085005e082c04e8e1b1cf53c962b485490b353c8e1f48e749d0f3a1c2184383889a0e0a790c4d30d613c7e02c863c9e231dc438e4f09899e11826becd7d1add3b367668d6e9e0b13442064ecd8be639b2765c5390d160702761c5370d02161a3f5c02f0fd53aee2a1838685bb0bdc16e4eb780663b62759c68b0b1535e62268d7894ff2a5c08d8a7e9d53076c02d80809d4f24b408d894a9d4b142c73d4e9983ae016c3f14e89889a24da743c7970f093a160ed859c9cdb1ef42c5c58b0a161622735c187057218f40e087410a221b9a6f4c45d1bd10e9602e83a48fbf19dc3ef4e5980ba392a72bc4ff02e9391627b850887bb0f7404540098566002270ec187100e3c5c37787469bef0fac73d4df58a9216726c4c6e30f01361670187f09afb3a143f84d798fe214e401987bf1c260e1a6b7c0571e212b262b181be8fe314e42c247eb87d639d23f3c6970bf21a523f2c5370d02162a385c0cb0e1606fa3f1c2470aea072a3f0c71300110ea62bd83a88fbf158c75d47dd80a63ada3d0c5630f410e161bb83848fab158c3f0473f8ac61cfa3b6c0530ed91f4e0278f108d5f0aec35747bb80a63a023dcc05915911ec60c28e568f5f1a8473647ab884639aa0adc14702b51ab634c86ac832f06140cb419b830a066a0aec14702b9057e0a3815e82b3051c0ac438186ee0e021c1c37707050e261bb83888eff0b7c6fa4173829205ca0ddc187037506fe0c381be837b061c0de46bf8d361afa3bbc3b51d0d1c9e3bf87268e07) (q (ReplayFast.packedGroup 6 0x36ac3208ddd0ac6002466e8dcf009e1be475f85f30f8a18f46b180cb0ae601847868f388c8319046ed84331b7e350c0048cdd1b9e009448f86fb0df238dc2f9873504621eca48fc00919ba013c7b0806f019a0eb470e8d1a8f67017c6d5800919ba013c3d944339a86002466e8dcf00be36ac012804f01a608d421980691bba1be42f987b383760ae46b183c91eb519060048cdd1a86009402f8dab1b9e013c06a80690df217cc37d8e13019619046ee85690f6636fc11a81bb077a03ac6eb854d078a167449781e505be29740cf89208f67002466e83bd1b9e017c6d5800919ba350c012804f01aa01a437c85f30df638dc3208ddd0e6a08c40dd80cb0ad2384c0758dd70a9a0f142ce892f03be0b7c7a3473584e209bc0ef81ff1cee3632320c00919ba350c012805f1b56373c02780d500d23afc3e286f90be61bec71b85631ce610cc1df8ac91e2e36346df8587046209c413782e105c6067c48f45458ab63df2219c05f1b56002466e8025009e034c23a8d6e87a7141421942cd81d6375a124c545053201a439a819a80bf3e2c6ee8e4f1b7e032c2ba805f1bae373c1248d8d078a1eca124c54d059a0a4c14a8d431bc2117402383c50731017e0048cdd1c9e36fc069804f0052017c6f080690df6384c1db8ed880bf002466e802900be3e2c6ee8e4f1b7e034c0658575009e3d3c03586fb0dfe384c71b8e431b9e0f4c0ea8d8d059a002466e8029009e393c6df80d31f1637747a7806b0df6384c02f8e370dfe390c1e981d51b1a151c73d83e11b9e3aa468d8e7703fe0a4c6a18249007e004c7bf43d3801233740658dcf0aea3d3c2a580291cfe19ac0a18f8f1dde363415a85471dae3aa473d801300163ad468d42499f1637746568ca90492151c7a442498516002466e8029009e393c6df80d31f1637747a7806b0df638dc7098cad19520e1c73d844707c203ac6a1803f07a6363473b81ff02c21904089405f9f1637747278dbf019615d402f8dcf04923b5c0ea8d8d059a0a4c09d8d428faf17ec14442cd8012337401380d3009e01a437d8e371df637842a586ff1c86066c2a38dd7078a166433586ca8493002466e8e4f1b7e3e2c6ee8dcf00be034c0658575009e32b465482b504920b346c6854f07a607540108e7f00d219ac37f8e4305cd0b360048cdd009e009c03486fb0dfe38dc721819b05ce0b1e29985470cd61f5c6eb4249858e0b340658575195a32a4783831504923bb2783c125056a002466e8e4f1b7e3e2c6ee8dcf01a6013c0658f6d1bae00a403486ff1c8604ec6a18297052637846c6854b03aa3c1c73f4f6d85f60a2c7c58ddd1b9e017c0c58cad195215347b68d8d052a0a4c6f08d43008e11740b3801f07ba0e6a0b3c03f02cd3c6e78d8e8b1b193c6e299855b0ab23c6c6eb4f8f808a156415381b29f17002466e8e4f1b7e034c7c54f8d8d0a162a7c5c0cb0aea018c7868dcf1eea3e26004800119b93e1e29d8ea89f0b156c024839a9f071a241754f81840e23ca7bfc16101653dd63458f3d9d7e1f142c54ee58eb2097a10fc53b043d393e06582470aea1e9403180cb0756197c2f84ddf8a56147c31945898046013c72740cb8196002466e804f1eea002466e8ee51a36008c03740cb9d7e1f147ba8ddf019637742af8f3d0b113df602483989ef7008c2af80db043f087c0364f79878237727bac0cb1bba3c9e00483c119b93b960658ddd001233741e0800919ba013c0658ddd1e4e363429d8f751bbe157c0048ee519b93dc61f08e7a9e4f3dd40048cdd009e01bc6ef80cb1bba157c37c8ebf1ee21f443e28dbf0fe216146eb850d0a663c9c7b4841b1bb53dc60048cdd009e01040658ddd1bbe1be475f85f30f8a3dc46d58f77847e2b227bac00919ba009c0148d8d1bae156c7b48ddb1eea251400480d519b93dd60048cdd0052375c0138d8d0ab63da46ed841b1bbd3dce3e28ebf00013da61e18f689ee3377c0658ddd0abe086c0e881b10a6615646e785870d0237827b7c54d079e3da27b6c04907a53dae0238de89ed3010c3a44f678f1e1dca7b1c20704bd3d266c6804107a53cce2a380ea87a707541e94edb8aca3b6a065c0cb1b9d116623583aa870b1be403440cb801233741c28dbf01a6377c0658d1b08b2008401380291b1a375c2a78f330df200041d683bd0e92376a799c00919ba17cc7998dab00c638fa799c5650f753bee14a8f3288b30e146df8ddf0472002466e80d3009e3bec7b040cb801233741c28dbf01a6377c11c804f004602147b086f90e12032c20d8f4908b13d86004806919b911660048cdd070a36fc069804f1bbe1cf403180691b561be42b285f30f750e166ef800919ba3d8422c8d1b00460e140ec8dab0aca033411f8475037d3d6e030873c9eaf0f847a9c5471cf523e62b28023019a3d4a1c2c00919ba116468d83851bb6036c1de8f6711f13cce2a2819a870b002466e8f57070a375c2a6856d1ec50e160048cdd08b2346c0118f611c7a3ccc6c685470012337422c8d1b00463d847ad86fb1c6e39dc1c289009ecf3ccc6c68f49075a002466e84591a36008c7b080db00da1bec7098f65078a375a7b2c5471bed3cce2b6854f0b3a3ccc7a4c3c91bb53cce7a48dd70012337422c8d1b083e3cca7a4cf490a9e116468d800919ba15b47b18ddb01b60f1447c4f63879e16727afc1110559) (ReplayFast.packedGroup 6 0x18ac2984e478a4e14743194e3d87ae15b41d54e1d898237a2177c5571ed60e64052816a842b12bc25484788423085417782109bd30c94049815c9bc3136c30f8ddd867a1ad24d8c4e1136136ae18d82551b55376e2ac81b49baf071c0f24dd586ce373e3258dbf89f61b226d5c1f3042536360e182d89b0313dc6b1c3671c59350e304829c81e711140794d1b8662385266ec4fb1ccd32b62aa81b09957080414d4ca78bfe0b1a52ec64d0d9126c619e8e1487f30f641fc492f8c421ad2495c55100e5247e269833b09ee0d8c70a86c91c5a17143a549058952104a3fdc55307311ee619d87b389a61ad23bac11108c51d9e3b1872c8e9715c4374473982160ab239ac19f055519062bb83a28c7b10fc22f451184ee145222dc321098602640afc0fb02bd115e3c7872288a315dc60244338386092a20cc5471d510fb61e68e5887c7153477c42eb9df60a543b342e98a9615346ea42cd809e36020b4c03f022605340b484b8858f03b414442b78e763afc10c425d8ac614ec2c2423d86d213fc364423b89ee1b2210bc3ad1bdd05860148e3d1db1032e0128f151d1a1b9204dc4511d75017e2b1868b1ce1002611d8dcf02c2002466e804f0196375c014821700da1be42f986fb1c6e017c6d5809b1ac60ae431e87b903763bdc6ee82310e6a36fa04dc13b013508ee1b58dcf02c2002466e804f0196375c014821700da1bfc72186f90be61bec709809b00be36ac09d81811ac60b6415c87b912560ba42448386842f085c0048cdd02c2032c6eb80290136017c6d5804f027605ec0378dcf1ac60b6437c82b90be606ec05f80bb1361085e0048cdd01aa376c04d81610196375c014805f1b56013c03786f90be604ec6e78d630c7a37741e4843a82c3002466e80cb1e99055e08b86e681cf14ec0138563009e1bec37c8e370be61ec40cd87d315923c5c13b8321047608f428a874b0425032e0738d1b001233740658ddd1ede376c06a8f59042d032e06580e71a36026c02f8dab001233741e08157042e034c06a8dbf1bb60584202800d03fe086c6c680271dce1ec210bc0cb1f11055e0738d1b0136011c0048cdd0a6614ec29b8d8d1bc20a9c0da821b1e3236fa065c05f1b56002466e804f0df217cc0658ddd0ac6055a065c6ff1c62039c68d809b008e032c2b4854d1ede376c7ac83c51bd20e646f08447074611ac33d848e81cf026c023805f1b56002466e80e71bba158c10b8de91bc214dc1e0867f0b123a842c3421780be36ac0048cdd01ce37742b183ad0b121be42f9804f02af3c5c0ab8dce835f149c482415780be36ac04d82b90276358a073c54d0136032c2b48047078a0e6422b80e709521cf41d1806108f1039e04d854d008e0f141cc845b1e8a032c2b4808d195a32a42098d87074613d421d40c9804a0edc075409b9a86002466e8dcf00be36ac012804f01920dac04d80e71bb6035403486fb0df2384c2f982171d0206fc6df823104da09746ee81eb035e375c3f581571a3509760048cdd004a013c06a80690dfe390c37d8e37019615a40ef8d8d0526066c16382ea842f002466e804f1a8600940738ddb01aa01a437d8e130a160ef416681af1bba002466e80e71bb6035406483c50302141449c41af801233746a180251b9e013c0738ddb01aa01a437f8e430df638dc04d80c906d639cc6c680491a920a2c34582ea81cf026c0648d43001233746e78025009e10cc6df80e7019a346c10b806f123e3de2073c4331b7e350c04d80c906d6002466e8dcf00be36ac012804f00d21bfc75f8e430f8a09746c680e71bae0adc175828b052e37842ac81af03be37742b183b90a72161a15bc0cb0cd61a1c6ee81df0a9e39fa073c55b0092039c6a4425d8dfe390c37d8e370012337401280cb052639cc0cd82eb1bba151c33585691d5e375a10bc6fb1c6e002466e8025042e36341498e73033637742a38f6f1bad085e37d871100123374012804102ae375c2ad84051a9200341cd828b02aa111c08041578df638dc709800919ba00940ab85330a9e3c6c1dc8ddc82af010437f8e4306d606d4073c1b10516077c79a82ea813703246a18dcf0136376c2198dbf04d624040ff836b0012337401280cd1a36086c6c68293032e1ce439d8e431d7e0bac48f8f34813707fc064836b1a86002466e805f1b56009402780d500d21bf43ac809b1b7e08d412e409b9a86002466e80251b9e017c6d581ff009e035403486fb1c6e065c6c680c9065a32b4654826b04ce085c3fd88f506e208ec11e831504ea026a064cd43001233746e7805f1b56009402786410a1614443d98ddb01aa01a437d86f91c6e17cc74081bf1e2e36fc118823b047a0adc13781ff0136065c6c6409b801233746a1802500be36ac02780d500d21bfc71886f90e121bec3828187194e32ac0ff821b1a36021404e809b0dce0f841f583e307da055c07380f91bae1dd471c849b075a106406484f109d612323d9c6410a22142c6a1800919ba373c02f8dab004a061c02784331b7e1ecc03787dd0df608c43828e3704e209bc0ff81971b1a086c0cf8d1b010a033404d86e701ee24920cbc293032d1ece2198dbf1a861904299800919ba373c01280cb075a3c9c6ee8569123e167437d86f903be38dc2f98d8d0f660a4c1188e468c83350c0048cdd004a013c3208ddd125e0f04037492f80be)))) (q (q (ReplayFast.packedGroup 6 0x12cc06d84031d5e396c2eb861f08c5036e61f80db077a30fc25684a50a0a142449c41999e4e06946238b9507a630ec01e8b6703320eb41e08466833300f45b3804917fe008415b819887a706945ca8c471e4e008429f83d3041a2ffc01d804516ce2ef41db80c90e0b1e2c381821888cf1cf462143d3894a12dc1be8415034a2e5462383f11e4e0bf4187822b07a601145de837d08cd0f4e25284b706fa10540d28b95188e0fc4793802105fa0c3c11583d317fe0fc429f819913be1cec0f787891cde39ea1e9cbff00722ef41e9829318690f4e17e830b147d073606e83eb121506960d282fd061e08ac79381cd18e20f4c5bd803b1e36129425b841517521c140678def0796242c1f58c848e0b069479383d316f600ec6058f1b039a31c45d48c9f14d210621e9c1a505fa0c3c1158f27039a31c40108ba907a6302c022870519220ee45e88757809e032a382ce6f059a1bec7098bd118e2053425284b308c20e0c22683eb190a0f2452d809912f90f4e38283d319211c1620c873b1d7e0ee42c443d388321cec75f8e6f0b1107360108049007a011c78d8c0b16f62f4416686fb1c6e065c62f41a59e4e0bf4187822b096e12940e681a507a6082c3ab803d082a37bc4b283cb0e09259610583f112c928fe1548a468eaf07343ab8dee93430214067809c8eaf3c9c0d282fd061e08ac1e98757096e129451f837d07e210544d04a3f87862dba4d0cf27034a0bf4187822b07a6082c4b2c0cf12151d5e10582fd061e08ac25b84ad094a104c5b983ef0a12141453147059e8e31a406e890a87a7008425b84a516ae00f401d8039082a2e6c78d8b8f17120f4c5d28e331e8e2e245cd8467894a12cc230844d14c10f4e3d8873b0f121b920d2cf27004206941e98ba50a6a119c010815102a639040228b9b17121b943c58703059915063c5870300010f4e0d28f27004205440a98e33173e037c2a08e4117363d1c29f83b31cf61e143cb83d28a8306947938021171e1504233ceef1e3639dc5c741a5839a06942338573074e0eb41e180d9134231b42c48ebf0f8a162c3458c5288cf0694793802108ce0fbc7a38c81009201c47778f86834b3c9c0d285411d521cec75f80d90042013c034446781b2082c17e830f045612dc25284131215069606c820b1e4e008417e830f045612dc0a884a50966054c3828757147e3904022854f034a1054233896507e2314c60b805300d21be42f98e3518fa17e434684610c65259617e84a51c2a05344b28a47094a12cc52480fb08c22982524ca47060a0c2c5e28bc11492299431882e10bf20b545254a498b2e0edc52c4467894a12dc20a82fd029a12cc35c84671492291c4b28a6714c2182407d8bd894930fc46298c79178a0a5c5244a3f80ca07923abc20b05fa0c3c11589e48e0b036410582fd061e08ac47981d501b2082c79380210eae021451f86fb0e0a02741f88c03079e3d0a51fc021059926861f88e1a8eaf0bf4187822b096e1294209807107de242a38cce370ead0ea61d48049007a2d821d4cb6f0076300a0e6c30f060a093c79382fd061e08ac38c8f1b13423ce47a48f0716c203641d481cd17f90ea638c8f391e0e3d245b082fd061e08ac79389a11e3615ec71383a9147e1bf21d4c0210432036401083ad00d201445f0813307513c1e7a482fd061e08ac793871913423c6c7834f499e723c9c38c8f1b16ae2e3c2a080211cee3bbe777873a9e730bf4187822b1e4e1c644d08f1b047201e44ed4f07833229a639b8a3f8eb208e4067825e93433c6c25b84a5175a30344d08a6916fe00f420a8a3f18e929a64d08f49175928fe1f889de93432eb401081990e6e1cec3838ebf134200f41668b7e93432eb401084b7094a053c20a8c7507e228fc4d08a6900f22dfa534c0d90182027238ccf2705fa0c3c11584b702a212940a98e410076105438c8c75175a2dfc1f8820b01b2242a38cc4a5096e054c0a88e41082a3c9c01d802105fa0c3c115871914d22e6c5ab853f1e722e440e5855d0ade3c1c5d24a6984163d3c1f88a3f1eda28fc2568305039615e43668a690bc6297a7a7c20b16de3d2606c88f28e33011401d815302a2390401081a51e92082c38c8b6f01b23d3c60b81cd846e1594029825f039a06fa7a7c15302a239040ea8c6d0abe0f0476f8ea19d42086238cc20b029a0fc429f8719147e259452387cf046e1e2473d838901f62ee45ad81d507722f327a4c03b02a60544720802117362d5c29f8f39172207545d2855f1e0d3ce611b856500a606fc77787469e4f3d247934f1b9ede3c6c5d44f279ec23ce417e830f045605441828153003e062c1268f6d1e4e3dbc7a78ba89edf081c1058c0a9edb08e411a8c269ec33ce417e830f045605441828153188e2e546258bff041a007c0c5824d182208fc7934f59846a305a7a7cb91171e08d41048f269e9305440a98f489e9b3a440364f498312007a7a3cf4707de0fa45cd4f47973e0fc46344f3982a6054400f852d0a520c1475d85ee9e6b0f1c1e281e89e4f05440a98869003d3c6e1048b8e9e0f054c0a88e411736008401d8b570772161477cc7c51ddf3afc16647af89b20cdc3d74eed8132057272cc423097e02640ae84571cb13b9e2a9855108bd1df63b1877c9daf1a9c2d6c5ad09713aee0c6818b04953ad61538dda9cb312fc1fc4e4f8c36) (q (ReplayFast.packedGroup 6 0x2b8c04c82628d8312942568509173e2e641b6850515f1150e25b81d7094a38fc20780db16ae2dcc5b783eb16d60bf4182837506da2b8a233c50906ea060a1c1c5431cde075c1c18b7316ae150c0cc8549096e054425284b302a61d042d386c10312390400f840f16de01142ea83eb08ce2d6a360c1990a861d042d381d70a9212dc18782fd094a0894360840f0ba91d061c18b6303ae2d5c2a180db061e054417e830502a609345bf82370e8239041e2822516c2081c51e474196e62d5c25b84a5081e2dbc1f58a928707036c0eb897f0a8615b40cc8549096e0c3c0a882fd094a054c1c18b9100a627b43a0840f14c22e6c03686fb0df2384c2f98edb175a169c2ea85d1044a062476c801f0a622ec40d086131e4927b61c181d7173e0ecc3a08b9a8707150c737838293b73d8c601447580a611d476d438381b6075c4bf85430ada06642a484b7061e054417e84a502a61d0420783830b4e17542e882250312007c29881a11e4a1eee30986b48707008c0a881530f76062400f80450706014c03686fb0df2384c2f98edb191231d47a58bd487071eec0a981510312007c0228c1b182e2ee41f580010df6384c1c147bb80461eec60d8c1717fa239620c8e0f1ec91eee011805300da1bec37c8e370be63b6c606841918e91d0671f85428d8315b40f283e28a87075c42c80db061e054417e8153174a2ddc6408c1f01b2150c6368e41044a30240f48f808a87014c06c802307d60ecc03686fb0df2384c2f98e7b0a161eea0ebc85901b6150c7198ba5192a2ddc0eb88e5183e014c76d87410e8e38dc75f86c1056e011c0228c6d08323022472c15102a6062c2bd801f008e01146368c0908321cec75f86c19e1a16220ebc8591c662ddc06d8ba50a863254187815105fa0c140a981d7049e08e43608e41044a30241038a3f13b51b0642c8e3316ee150c0eb8ba5192a31b43608e2b183d1b0602783b711f1075e5e684a509660f0c23080db174a0eb41e18c6d089a075c60480d9029a000437d86fd1c261d641c186c101322392360c15302a2062400f8c9501b61b0411c8a41034227b2360c6c101b5075e01181d694c3008c0148b9a94b3246c4988a4b84aa24324b2cb6b05fa0c141ba836d1511248e6f381be8a8738cc0cc89651246216406d8ba516ee31b401180d90a86302420c873b1d7e085c2c4454396ee085c027855500e60f844918c6d00da1bec7098e7b0a8632645248383179929260228eb492cb066418782fd044a169c2aa818912ca15c41d585310caa17aa4b2c5a7095a0c142b9896490b3216410b88590782292406d8b5716fe2d841038a691f0d292642c815102a639041e083b516dd248e2a98922947f38ac0f4497f81be03645cf49658d9217aa42cc0db02a2054c42c896516ae2dbc7208b611f0e38dc3df8f8c92cb1a144bf8965173525fe06d815102a639044b28b8f004e3be42c549659e7a1622491c40300e5216606d86850a7205440a689230b0e08bc3df87c51c2638dc75f885916ae2d6c0178419070e3b645b08447170601144b1c2a70225248e49187bf0b15248e2b1815102a6384c71b87770b161f1475f885916ae2d8c5ad841903162d84022801e90b300a4166476b8b4e3a4a06dc199172a036c6218c3510b22d9c01183c104321bec75f8e131c6e1f143458923187614e476c805f1ce2258c6268c110aba157c62885510bf2062c3b58c4a924705440a98e4112462ffc00f853b0316161c2b18c1090b3036c6218c350d162e540cc830f05fa25944bf8189031608945ff8c1103ce00b429d8563147e21642c3884f0f7e02647098e7b078e30ea4bfc0db188630d40cc896512fe291e0a88153003d25fe01e803b007230ec5ff8cc1177925961da896512fd28fe0a6882a92ff0eb41da83bb187630fc4b6c5530e09259601e8c3a92c7158433a8586924701240238bff1ce62ef248cc15102a63762382c403072d036e0a8815301b6007c0c482fd061e0894296818b01b60adc0cc85490e0a24642ea83c91e6a39e248cc18b182206245ff82fd061e0894296854902a2053418284a50616174c2cc86b50d1a187c3108c3505aa314408982bb177a0a4c447490b8c3e1ad2382cb9503120bf41878225029a213c41586bd81261fe215bc15102a63c0a0d2c5051645036e06d8c3b004206642a4830f05fa06942d382b716ce00ec01c822517fe2ef42ea8547089a0f841c4878b0de23a2c61a42b7834a06642a485a701b638cc0328c3b172a12942598c3f1cf20fac15b85d5177a012c233c4610342113450d43d38e0a0e0a15bc3b7004201145ff87051ec9069606d8c3b034a2d9c1db8c4b004206642a48b95061e0bf40a684ad060a0adc022822517fe151c10c86fb1c2638dc7808e7b070e39dc0cd8c4d07c20264223828b0baa14ac3198e2d0d1a314435e89630b2e25fa15bc0db187606945b383b7189600845ca84a509662ef40258461089a086437d8e1301920e0c28582b703aa304411f87dc856f05344ae809511fd069606d8c3b033215245ca830f05fa1294259803b007208945de8461089a06941ea82b70ade3a1215bcc4b061e05341828c11049a08fc520896d012624620d2c0db187600e401d8b95187e39e41f58bff177a0bf41858c3505520a4c068892281b706645ca830f05fa012411283c50ada00f45b38047094a) (ReplayFast.packedGroup 6 0x12dc0a684a502a602cc743840c85d302745d481530082107c25284b702a20766720840d1d3504e61de8b7a822f014c036409d883e12dc252808d082605440a9808501a2045c5bd81390836327c2b9805d03b20e9c63883cd005e0fac64887eb0f0a1c1c04e81ff05d2204400f42e9829a23820ecc05d007a24cc1e38523072d04e608b8b7b00ba045c5bd80d1083e12dc252808d082604e463883eb127d04e6046830f02a20bf40a681531266390441888ad045a02644354117811a045c09c806300f904e608b804f083e12dc252808d082604e464f841b03b20ba420f84b7094a0234209815102a628641f58c7100c63902174c08d061e0bf40a6822d1432256c04c89e083b307440ec8c0b07a6324209ccc5f022e008c0a8814d077a04e40e881d90b12302c64886fb0a76384c71b819b1eca3bec739828b18e2328c5e8804708ba044a09cc2470831045e1de85891d220214068804f1846045c64f813917ea061c011841f096e12940468413060a0c2c2c486fb0df2384c71b80c7046a311c2b983bf1e2e3af428c8c910dce03945e88c5f05a60ba460581df07c627ec1f58c7085d3107c25b84a5011a104c7b28efb18e20ba40238f44877f0ae462f41399846008c02783bd0b121bec37c8e13077e17cc78b82b502710efe28585630ace324465487ad078a37dc6384139809e05440a78061027211dc0048e3518bd045e11f856508361c2a063c1870e1217cc0df81bb018e146408b86e2843f0efc2b1821e8d8f08d448a46c1987e322476d8c1a8d7b12b41828e2c8833018c79b43d58ef60dba1e9c3bf0a763dea1e8c14d0763053c0c143a9829e23a41878305049e23f406288f4843308dc3638eda83b71f8407f41cd96ce01f40318b63046a01845ae8305061e092c067830b16d60b4c15c8910839715cc30540db8aea182a067c0db034a033c0698b56834b017403e40db80fa2e54066805d16cd01f603e81a501b606640ed807f0399036e0cc81a500fa076c0e682fd061e036c11281a1056e068c0c489190432171c29840db834a05440a986c10332069403e81db039a036c0a8815307620ea43a087fd03950ea61d4802f01b6069403e819903b60ec410c83d107a60f8420c82070e6e1c1c4d043d3876a38cc60443d182a212cc0a9880b121200e43a082071c4a3a245db43b18752033c06d43a98332069403e81db17362e3c1d48b9b02822e646608b8887530ed47198ba4870711e41d242198332069403e81db039a01e40a881530432148c00f421982a2054c00f8199061e0bf40c4852d0705076e2a9803d07a21c120e6c0db061e0bf40e68189044a213c0ed820703162e441828ebb046a21420edc14d1056062435e8b8e839b0bf418781a5148e00ec11281cd01b6076c01c8021029a08645c48bc5040e3e1c1da88f312b21cec04a87891ea5086625984a50072118401d82190e820ed4226807b1425086617e814d0616278c4ac80fb055227720edc039007601940a684a509660ea45c78bb708c211344f1895d012623fa0e6c1a5039a24cc0ed41cd839a2e9406d830f05fa062400882251812081c1e941db839a31b45d280db034a033c25284b3028211845e6844d1291073603e81a501b6066418783050a920f542ce85690ade09347b689f0839701e400f407d843206940c5807d0aea05440a9801f00f60e9a03ec1a50432072c0c5815102a615ec00f807d074d072e0ed84b7094a069410c818b1266103c06d830f02a20bf40a681530f36072c5cf8c811e6e007c118803b044a01c47c3895913be1cdc04a8ee48397069410c830f060a073401d82b70395073606d81a50432076c3cd84b7094a062c499840f061e0bf41128a4700723cdc11883b101ba07346368c0313b61c647c343b1974a2e6c1d888588f371bf43cd818b12661d0443d83b1174a081c604487b831624cc3a0815102a6007c01c8859040e3024606855f1e6121665d28bad1712157c6bc41db834a0864187830503b615bc0e5c24f03951e6e5cf820700e11d0642c8b9a884304cc32982d684330bf41878741044a08640d280db03320c14125890708423db428b879b040e21ec7c3873b0f1225fc3f58f5892ff03743fe893290f708d460f479b846a2ff228bc5a70a2d10864838305061e092c17e8741044a06940a684210a5221a4416809910f61e6c73c44218432036c48380dd060a0c3c12581a502a2054c210801e926705440a9803d003d241e182830f049608640d280db1722035c11a815102a61084400801e884312dc252803d081e245448b88f5084201f448948e59266238c04c890891c301f447088fb013223ca42cc20718051d060d286fd82a2054c360c1890076007a10ccb9f01b6033c10c43d382a2054c427801e870708942ea421998362e7c0d280db061e054417e830502a6092c11a8801003e00ec1128071040e241a0ebc1e50b3906960eb885901b60e0c0d28b7707a632041de8ba502a605447208c09040e062c00f8047179a008410c86fb1c6e065c62d43d381b621640eb81a516ee0e0c636815302a2062c00f8021174a32043608c09008a2f341f583b307a51b061d988e48a87184c30041a59cde0692131c3b7077a31a20d2c0db03ae150c4bf84b7094a38fc20782fd095a0c141ba85090d82098c62b8c5307d60692131c0010dfa1d640a6836d12f6))) (q (q (ReplayFast.packedGroup 6 0x9440f48041007e010c008845d1d7e1f14202809b00a6087a04dcebf0f8a1bec709802d182e0b345dc85a70ae6026c3f88c2b0ac2154461785f90a6110166018bfd0a7209762b1858483d31174128802d076615d41f0840b080a07a412e806d0df61be470985f3096e39d43e98c1684bb05440a9804d00a6007c0c48bfc83d3094422e8575080a0ecc032819103d209743724405805a05340a980df0156101470784b68dcb1b94036425d805a102c1f086fb1d7e384c3e28e7504ba305a372c15102a601343fc801e8aeb3a6c128445d84a20194016814d02a600840148027004a0f8c1d985190aa6102c1cd80b304462edc5fe845d181e19fc7664519980607b40b444b787c2101c2058c3f1cea30ea202c02d03fe088c3d88bfe87c705340a983e287cb101c2058c6887c70084014802718762ffc20583d3844602ca1d4c6e9095a0c14364425f83fe097a1cbc5391cf50e161e1896c85d3159478e425180fa018c03281ed04a10b3660f8c271e1e305a15bc3c3056d0946067825107510ade2018e3884a30c1403e830f00c6092c0e5802c833315cc2f74169808205a201cc049007105c65748b350dae2cc20b7c575048e182a0b4c555044606c20a2c0550b3d04e62038e9a818f29fc4d3409d85fa12942eb85d50aa21ad2048c15102a614b400f40698ae217ba01cc21d195900b6016809d190a031c01c8c7100d2302c01a802d075a013c037804f02722f440348c0b013a321401683c9192200e46388547006a06141bb83ad16aa0c4c25b8151028a053425684b3029e1bec7098e37070e39ec0cd87b1088e130c224828b064205a45d48203012e0f9404c80910dce09e446f816f02762fd20b7c16f02e21e0a09cc09d190a00b41e48c91007231c41d6875680d300e4638802d075a02746428069007601145bd8bd1079232443bb854100d200ec5bd8041019a2ea2034c02d013a321403483c9192101a6016809d190a01a4063c3cb16f501a601c8c710a72062401683ad02a205340a98029003e01340658bd100de1bec70983871e02111c4b18ca28073027464283c3005b00b415b819918e200b4005809d190a01a401c8b7b004e008c6058ba90ab61d22034c19918e200b404e8c8500d204e45d480cd05d101a61c2802d00ea0274642819918e204e45d48085022a0b346118251005a013425684b316f601a437c80c7046208fc64f85730be20e8c23c83c10c963abc6484069805a01340344385805a0ba40cc8c71013a32141c280cd02722ea21c2c2cd005a308c0cc8c71009a02746428139175202141cb80c707090e5e0a788e9018a23f2128c02d00c600b415b8c2300722dec0cc8c71005a013404e8c85029e04e45d48023019a162404286f911d6031a0ccc02d00c609446238c2300722dec0cc830f060a092c11a80d312250946016825105d301745bd425184a2308c166c063005909460168251056f01845fa4251822a066412881b7005a0134182830b18be0b4c15c89f91d96077c6484251833200b46058547005201340058151029a01bc37d8e131c6e0e1c075819b088e2f441458112833300e41db8b7a81cf08d415c82cd1d2206ea01cc05d005b039c648802d18e20ed415b8ba901ce32440168c710332021429c802f06ee129425b8415061e0bf40a6803916f6033447288e3101208b402281a917a2248407d80f7070e013c6c44039833200b463884a5096e0adc20a8ba9061e0bf40a684b3007200ec2308bd1045a11344be8b050132296a0ccc02d18e20adc5d480e719220c3c0a882fd02a606641dc8b7b1bde007c37e822d04a106660168c71056e06645d4815102a6202c0668b7b010207740a08c5f181633045e8402d856e2ea4187815105fa054c720822d005a007c6f782518316308c187814d060a327c128823f100220b40498868805b0adc5d4815302a2390460580e71922053401e804716f62f4417483910782013c0668085005a06142c4880d11c624dc37d80f90dcd0ba601e8b7b061e0adc17e815302a239041168ba901ce32440a680cd0782239215bc0e719220274642813918e237bc64f82b7004200dc01f8b7b17a20ee4372855f013a321409c8d8518e10ade0738c91013a32146f78c9f0abe04e4638853902a205340a980ab0766007c0ff8c230312302c02b823f006a0e5a0ecc78b0de239da09cc043080a3a6a073c09d1c66321204ec2e9013a2ea402180e7078e017415b83a681cf02745d482e9008607646058b55028a2dec01380d5009e0ecc6118c5f027201b437d86f901ce38dc2f98c911df638d41648ca30d1a32a21d9c15102a6062c031801e85d3107c25284b7081a31c40ec8c0b013a2ea41748e9b03fe00dc5bd80d50766013c1dfc547006a3a3c73b4397924639da174c4b7029a12940a9800d0156010c20641d9813a2ea420f84b702a212940a9804103b2013417483d3184602745d48041083e12dc0a684a502a601740308b7b17ea03541cb8c71081a00a4059821b188e08d403686f90be60efc0dd439780c22fd402e8b7b009a0ba41e98c23013a2ea420f830f060a053c1f183970436311c1258235132e27a41cf89ef02363bda1f1c0d517ea0ba41e98c2307c632442b18ef318bd0f8e5fa8c23061e0c1418583c503be311c1258c5f05a608d415c8a7c85d304e402e82e887a7018c17443978082) (ReplayFast.packedGroup 6 0x29fa06dc305061e092c0f2807281972d9c5b18235060a0c3c12581cd08122dbc25284b3007e2d6c230844d152903260118091013a2dcc05381cd005a10245b783af076607a401f8b6116b633045b540a78046024404e8b7316ee0eec5b380d7039a00b40a68153014e0ecc5b18235082e35bc5b7874308161d6412f80b2814f2dcc5bb83bb16ce0734005804316de0f5c20b8e2b16c502760118091039a00b4187814d060a101c064809d0496093c1d984b7004200fc0208b6f042e2d6c5b0800d089a07fc3fb409d804602440e6802d013a032c2b780db014e04e206dcb6716fe08e44b240cb813a008c04881cd005a2ddc0658b7f0abe0ecc25b803f16de3d045ad40cb813a036c016409d8192008c048802d16c6015c5b181cd16ce12dc1668b6f16fe032c5bb83c90139032e29c83b50f4102760a881530a9215b404e801f0312075a064c09100460734016800b027102460d2802d012204e417e814d095a0c14252814f08cd026e09f84788123002c01b807c80e705440a98851003d008e01180c9013601cc016830f060a0ecc048807d019e018412585171eda032c48b80e7023e0ef4644411f860a0c3c12580cf06160b4c488841b17de0ae462b40e79836106c61340cb81360ecc01680730046032c07383b7182d039e03980c90046026c1d98091019e00b4182830f0496145c065821f076e11d463a409180460eb4016840104c600b404d81388047032404d802d00e60c3c182802307660f2412581cb1eda2a3a011c04f060a026c1d9830f049603240a98151023e007c0c48091004601cc01684090ada17bc073411f804601cc016840901360ecc064830f029a0c140a9804d00c2034c12585171eda039c11180b307c2047c014806d0df61be470985f30fa239ec360850b037e309c286841b0bc9047e5f58c1718ea314c2b28ef281cf034c08f80e718d21b040148f4c823f05340a98c0d18ea009c1df806d03fe1bec0598e131ead039e0a6815301ce07fc05983e1023e3b6c3a18797083610c208fcbfd182e009c74e8f5281cf08645fe83bf182d008e04d80c900fa033c011811f009a00b40398549061e0c141d980611e8a092c530806d0df6055c5c88b8d01ce2e620abc30b060a0b4c0a78249182e2f8c1bb83eb010a203c47681571251092612880e704922faa128cc5304930fac3634023809a2e7c1d980610046306c5f780e718ad047e73c807d002e033c064809b005a01cc2a4830f060a09242b683b30496244c7b685a70bda14c408f82c8849339e41e28072843f009c014814d02a6032c5308c03080e0f4a0f4c1d502d1047e25683051cd1032e1e7896c8193026c01680c9077a0edc61f838518750326182809b07660c3c1258c1100a601cc2b6802d01962e5447c80c881970c1404d83b3061e092c608805300e615b401683e300de1be42f982e90193182c625409b801601f4021809b18760edc005807d007e026c5de804117fe010c61d8cc11869029e008854905fa12942d385ed0752174405385d2813701cc0058e330136002c03e8041007e010c06580df0191032e005807d0082026c02180210196000437d86ff1c26390c08f8c531e66300208fc00b00fa010c01f8041019212cc2528461023e300c22682fd095a0c1425283750a120db42828aec823f0a4c1b68f828197026c005807d008200fc5db8043178a151c010814d00021bec7098e371ea639dc1f081ff001903266348bc900e2330462b409d8ada002c03e8041079207946fa409b801639bc039c073078201cc128802d075a10041db8c6c80e701cc0648c1f00a60944621809b18da00a4016814d02a6047c005809d019601b460486fb0df2088c70985f301663a041f08ea4823f01cc128815102a6047c60481890082007a08fc251019201cc60f8c4300a6026c636802901a601b437d8e130a8e032c01f80eb1799032603982511886026c63683b3007e01045e68c090a8e034c00086fb1c260322065c09b18da151c014802d029a054c04e806d077e1bec0ff8e131ee202ca04ec0df0272320204dc02d0086102c74d407384a20194016814d02a6026c03980210052009c1d983e50a3202cc25b8223023d01ce04d8251013a032c22e802d07ca0ecc021803f008230ec5e28c03009e034c03686fb049238dc0398c788197094404e80cb0766010c0208c3b01a61012065c25101360274065802d02a2054c10f8e41096e01c46448c3f183614ec0f4421f982e014c61d80d3043e01b225bc5531ed1087e61d8f6d043d032e01683e500163a6a04ec09d0196117601682cd861e0c1412581ca819702741be809b04a20b346088c3f00a6117401f80cb1779117609c802c859b3db4027821f01a601b210fc6f91d7e17cc3e28ac9059907a602987a0813b094404e83b3007e1d5c0698bbc813b09441d98041007e026c0168f73096e2edc5e48f0f080e2f542d3804f077e07fc04e40738f6215440ff80728137094422e81e9043e026a25bc5410eed1016601853b18ea157c7b98584843f010c06a8041007e00b42028c03178a14ec027806d0df63afc71b87c50336161414c85610abe31e463e821f18e9101606a8041007e150420286fb000110167b98e370a720e1c223802d0fe2162c2b0866b0eee2edc5ee819b0516181c5ec85511d3d087e2d385f90aa23a4a04dc0d50002)) (q (ReplayFast.packedGroup 6 0x133419487ed0395184600d801101591836308850f0c19256e68580cd19a1145e2f3851692b31a14686493f8872340c108c211164524de516893586b238421aac4f306aa05ca1d9c3ad076524ce3b28e6492532e143558b7c92470d0c1b74101820205e438c456f8ade2be2333c52b0a4a199a490c5790ccd24660c6818b0499245e27d86cc922736c46b6820d1a0124462aa85d292130cac71746f18d4a1bc2483c337125d241628c8af88eeb2aa43ba8a8691f337ec47ac4e113621d2c2d380b091e7137435b85c30e9523b608a80e691d70d8c52e48e58552156415646fd8dfa239454348e98cbe2a02398c73105e9239612c825714a91d263a4821291c713f40ba486b90d62be209bc4fd026e05d2470c749041d1fb639387ec91bf0d741ba48ad828e1c9243dc4b109461182435c62d16951f2e0fa8265044d1f063e587c08e9708f43a580b090b30d6413383749063363c11f8db290230ca449a480f8886191430b8738901b0504154480b8666042c32e427f84fe0b4a3f6c7ed0d59202609f81e48203040457c459b8b3639fc2b58e068ff7165c0f547e18ece0b123e9c3ad0b0d04061b5810088030d9c200479b8a321d96326823c8a3314645a441018eca1fec270879b02011d963b287fb02021f84316879b0f5e0734537898b164612ec2d980930fa61fda3f0c1010ff613743cdc337125e18b23b2c7fb066e1e6c3108765039a1ad44c58b230b6612ec18e8095023e1f4e391878f07f22cb23cdc62d02011e56404898a8c5b1b5c5a343b18c4e0444157410182020ec43fd8b4b066e18840e686b5093a13746b1862d0e0b393434b462d8c420cdc35a849d1ac60d9c2f385e90e3607342bac5cb0e6910062f485e70e090ec608083b10ff60efe310831a876304043fd8621066e0ec44c78aab077e29c404981cd0d6a16cc3ab8794877f23243108a2f039a0efc2e585c5050614c42c7869687631fec08081cd0aea060a0d3c625034e0aba080c70b020108462128b2c820304045a58219030504063f0810107622d244c5831d0ade2b4c108834307a908463a6871f066e15bc537898b0fee024c3ca862d022208421d8c7d302021e6c3fd880b145a10045a582ef0b8a172c1b383b10e09202e3f0898b06661fec09c8809863a2b4c59183431b06047a3fdc10116911f4e3e981010e821be45a4898b063a1fec38f877b0fc20dba3fdc7af0fef29bc1248b388f2b137426c879484231ae415785b304211f4e4c5833302022d2409c87d30fc32b4c1718b468fa70c743a086f906de1dec38f87b1823e2c8a3cdc6a30d422d323cbc36f04be0c744b34795863a102408f824914c51cee18e811e8e171c2c59647378b2e1a5a080c73b0d5228b4732851906ce1c6c59680bd13a608f405886490bce1cd42c9873681fb040400180fc8e1705dc3854785893a2412094c6a703f20c52091c12902451976054865c8f0706ac31282ae8eeb1b7455347598352043415747579b561d263a787228e8725bc08f8a908b7f01740a145bb8f2a16fa285c723012a1e3c1fc44c9899216ec285474184b22a92122c51d04891cee55280bf16590c3e18482fb061e1bfa39cc2830c011cde31286968e6b2314298471b8506185c7314719965a1c2e05e89d28e1313fc09481748e0b0ccc6f68dfb0e091c1e27f813b02e91c1614185308cbb137c0b5450d8cba143237fcdfb1e560c5237ec25904b6290a37cc34506862a02378c283062910264c2811f16310ac620482b08dcb1b1c54c80bd13511b1e05d80bf13811b066f1836e8cdb010c1cd4575847a3c4c058456f84b629ba29dc23d00d202c2200c33304a609645168aa5033e100228cc6dd168d145e2f485308a1b195c298450b812e0fe621283f8898707e47ae44b7867202a411544b38bce3d7223ac0411cd5119e08d84f102e51176257840c886704442324431899a37a220bc3a9036200ec1eb4409861208b2108c1910421101632386510a6110060fa822681930f0406443e58ac63b7a1f1c3251cb109462ab825087a7157c76e40918a6e02421e4c25914950cd619a8738877f0ccc39a41978062065a0a5c0531eed03ae01980ea81d3052c07442ef84ca0bba174c32505d1073619b81cc83970ca40e543b3806a3d4a151c3b71e01032e15180ca818f155c06343a980923a1a18dc4e11bb90c2e0248d4885df0d9c2f481c51bfd0ba62658eec859b132c6c18eec8593070c751426389ee0d8c364425f8636096c1b742518726137c1774249898e37a208fc4cb023d087e3138462843304ac07341db810a00ac0ed421786be10ca0fec3d90986126a0f4c49d094e189c3ba41d782560d8416941cd8c421aca0e5c4cd02b906fe1ae8ade834b192c3494157808e361c3fd41398b9e1ada08fc09502b903b63248ed481cf0da472b40db8aa21daa065c0ed0fad032629c8f010cfe3812063c04703f9029e2d3809d8ae617aa048c5610cda161a030c6850e3606fa016c2b90381008e016830f060a008c04881cd16ce02745b980a70ada10245b783af01922d8c1258235018e018454540c78836182c5bf4061804602445b380c916c608d4182830f0496029c01681510616054c0a780cb01b6062400f8061073e2d7416980c681b7008c04880a7005a0c1418780c904962d9c5b182350196053c06d8061073e2d744f589a71bae) (ReplayFast.packedGroup 6 0x9940f84211918a0842148c1c303ad084635485e704ca241407681f18346164c0f7813f01cd04e6249818312ca000c053849302722be419d87410f361be417b84ff0d9218d418b8ad311da071e16f877c82cf155c31941399316124c0c185fb0926029c00181010272059c0e38a7882cf0c740b381f10e861c7c3bd8291063a13bc10884d9154e2a74303808708fe09dc4748aa083e309641a28167063a13bc26c81f10e3e1dec1b782df06a602fc5654353863a0d1412c871f0ef60dbc1728765092d059e18e81670e861c7c3bd877504231d9437c874106a5059e3cd81668273259455280a70bf604e412c86f9063a2b4c28887790ebe084209cc5fb014e000c3b281390a3117ee2498af88bd715542e840878646021c3b3456f8b8a172c28644ef86d21a8c0a78dfb09de3852108c23d0c6a0842288c2df06dd13be2e2874a892f02fc5974493945a029c0018409865a09ac46f4217869614420e3c0bf1569029e5168409014e060a0e2c28705a9029e00180a70676102473241a186ca14a429685eb1231029e053840910d5029e0e384090006262c1b2814f04ca07d473286a1062a37ec0d08df9014e08920d0ce650272047410b8101157607c4391878f0341029e2e585c506ca09940e280a71bfd07160e281d50a62184c24941a1829e0d940fa86a1062a04e404681a10b66125c1448019001e02b224bc6130d6a12ec59683f91645068609c87cb0d6606843eb80190159124e2ff8690842f09940fa82168813071c001832d12690cfe3e586b31c2a068c2fd833e83e30c8c3b38408838f1b94516817910d62a9424981c7000607c419d813902022aec0b3c25902cd124e0bc8af8838f071c5a54441867604e20e3c00303e20cec08e813902f22be4095844108d20a3c0e3893c8883040455d831913162c8c59c8b41028e047c393869b09de10f40fe8b2c853f18143db429d8312062c0f3428f8ca61a520f8c1791cc9047626c890a810f03ec14e400394de28b44c5870f0006021c0f8800d012604720f8c25315f2040455d816795a60b7c3ca40878e1e060c220808700061c3c0b381f109262be4569823d0c6a040455d834305be097c3bc875f042323b43bf41f18ade024c08082b315f207c4058823d0bd2179c321853100360044448889f01560b7c68041f195a62d2c1a1856f06ca040434d8abb051e0a7c0f880b5049e177410844418e1e060c0b383650882124c05885e90e1202d41d544938e1e21aa220c70f02ce021c26e800305661104058823d0bd2179c321873488832d2c1298093064a040455d8af9053e1dec38f81590fee03d430f849708c63794349858f088219a214fc349053d0c9e00d801101550ace26e8326853f1e5c16f8ad284230d243bc877b0fde1c7c6f484930d7e2b4c31d8b40823b15bc49f4003853e0034049870f02ce060c0e182b5046205b410c8211087233f4435812b08d23634676805903761d143a382b31d7e3cbc08e8ce50006050465b8eff075a1902328c61f0d250a7e387818302ce1c3c0438651043221ac3b288c903860a7a328c1670e1e021c35d886b0386231414fc12b03ae363417c865105e506460c8829e8e1f059c0438331126d132e26583f881ef16cc68d40e981ee03a2383c3310d690a3e0498147051d0c9e2e4861d0d610bce26e86b70d6a170c2e48f2c851f0c9c3bd825f05e60a3a37ec35706e9059e0b38aa48d8f15b429841678d8e059c53744978c3e1a5a109c61f0d61059e0bc86fd020209bc0b3821312e625bc4bc849705ca0b7c4c6876512e9125e4bc834503e604044b98321186630dc12f87790a2a09dc10c89748427040455d821315490d4e1b7829185ca0b7c55387651501084e0b3817904de1bf4109428f81260c940a38de902b2125c147421384260d1457c4213847a18d40f98093064a051c1098de902b2125c19387610ef6039c08a812b051e0dbc6f58ac2842707cc1b4871d0e461d3c383820f0ea20a4c1488c370a29059e0808abb02f2059c043413786c204da0b3c98b154a024c0a3826f0dfa07cc1a9874d09ba1c641098167172e0bcc680421386a607cc0498147064237a40ac8497064e1dec109828f85260a3c387820e84270d4c12f8af882cf024c0a3832102021c8c38f874f0ef6084c10785b30d6221ac30f81670ea203ec149825f15d91d466968bbf05e5059e01f8e2902cd1d361a981f30126051c190800d172e34043d882f386420bca1a9c34506a62bea38cc1f301260c8437e84dd0d6e1ad42d982130ea21bdc3fb861f10d50cfe26c8632864f0c940a3871f0e9a1bac0ac8291041d021e38c8b4902f228b44c5890512ca24cc080833f029e39941b480b1047a190c0438ad305be2be2043c6a31bf6021c5528ad314de09dc19484310e421c7c3ae877b0a2e164c4be832715da25b434b43278686097a043c56f046209bc537823101263404043831504ea0c9c569498f8e3a1c8428a875d19550806100851485e71c7439185150e9e0a36179828d041d261630a8c0692ff04cc20c84688efb1df43bf497d81f6350a4b6c6230c2a145a3bec77d06dd22b631186968ecf0c8c26380fb02b5119e1a6846683c701240f1429b8e421d7414d42c3823613c4161876702e50c9e0f9832708620d2c34c88ac92cf152c318429d9c120a724b2c1011575258e31185308fdb))))) (q (q (q (ReplayFast.packedGroup 6 0x1a94351802516f22d945af8b870ac63c7c2bb85f3078e19943de8b710cd639c2012c6a7096a0c4c25584a3031200946108be5186201442bb8211078e156460c8c2d0a7a073a012c053005a15742bb8c9d17f63c7c3a385f31d7e1ef41e08024839f0ee40e7402d80a61a9c35286a303120f1c29885330ab211643c0802d0fb619a2016cbfb19661a0401647db8ac6014c35284ab0d4612c423c86650cd600b42c38bed17f2123e24787be8f0311646378161193514f637d848f9c260a8a22cc3c1076e31ba012c58900de3b0c5da80251966086c5248bde870714d42c141e1837a07b42b68189037a07b42a786a70d4a14c20dec1bd075a114409f81bd075a12ac2588382837b07840e981dd091e31140de85f318ba308422c813f17e5116635386a300b239f415c8edb0aba06ec22c8c96891f06f42f981dd03a614f46b7813f03a62f9460a830d060e0b4c0de87e50f8638c43ed84ab0962123c2bb8c3108f211b415e807f158d123e3c086a70d4a06241e38531183215646168681091e30c415e85f719e9123e35286a30cd211ac24747818d4e1a9435181890aba15841e38531186230642ac86690cca30b4235866b091f112c247463f8aee11dc334453d982617cc61c8f1f027e2f9a0dec1dd03c21ef40de8c451d6630e20dec7bd0f02074c3f281bc878f1a9c35281890ab614c2160c53d08960fa41c041bd83c2074c61081dd0d4e0c4425a831309560c1c25184b103120f1c63781bd193a084429985550ab2117c6498c9b08960e041f48c830796092c11a8a8c837b07840e981dd078e31bc1bb8c2118ba1a9c35283070d460c340c486350ace0aec16a890b0a6214cc2aa85591926326c33785f70582325c0de8459846217d20decc210576159c02e81bd0e8a1ea422c863e858308dc2d282c09217308415d8311060e15cc1268c97046e01fc53e43c7984231743538311096a1a9418984ab060e128c18681890ab60f1c1088531193a0b542b982bb049a325c11b8a7c8fcb1a9c25a83130956128c0c486ed0ab6084448546ed8d4e1a8c3768c551e1e027463146ed8d4e12d435283130956128c0c487e5042214c42ae8573125e31dc63f86770dd924be29c8f0f0b0e19dc658492b99423c3c63947e58aaa156449585630fca30b2495cedf1d86329248cc6a30be1242e7598c670cea162a47ac545086a3e12474c057046a0182163c7910e4e0ba2150c2a1058d223e2b1858680c3158c03044018d46100242ac33709a624ba0cec5470339214e15c888e889f113c4f947d990aa215c16f88528c13086c1d44295806a112c14a87d91df511962c98591142a119434685910a92164c474890b11ea282423e8a2b0c9624aa232c54f0b2611941d88a2488cb164c4fa85910b262854304868d0a9a11942c885490b2623a448588f5141224644998a0105be1aac6e183b70282334a499c59311d2282434685910a92242c49988f49233164c4748a090d1a16442a4890b11ea246416f8933140124662a6868d1231182634685910a9215342c988e9121623d45048a250c1224cc50082df123337141db891892671934495c6d31469246634685910ad6301466a490b84261ac42698a15144a121c51648f98db22b0247ac593146523ce667844b19a90e2626b845e833b06741c448e991d2164c2c88181142a28b42408a2b0c961b4451a47d98fb21832474c5930d1a15244628a32919313447708508918b0cc4359489f899e37920b9c8111e1605ca448c4c111cd1fde1b38e068faf170c7ae47cb8646056a316c33d11e9166e36c862c89670cec2cd42cd83f612ca013c02700e10a0619282cc83530c940ae410d83520432082c10505011eee27484eb11e11ede009800b01551ec62bd85308cdb102c336404980920e523cdc3370d71006618082f70555003e00c800f015d1e560c487948f2f138435c404b8352012a3cac18d044d1df625f84bd15c11dd62aa85d8856316cc0114281888a0a02024c04905611d863b08483091227223b0c9cd08f627423a8c3371c9e1ae23a6c1890e990a061408d7c8e9b062c0f2474b8aa60e4a336c5530cd91d0e4cd899f05c626620e2c3630cae0712086c10d00951d0602e803b01010ac61998043008e0ac2387c70f15ee122457547198aca11c2387c48308f62bc2385c7670e133c2c2334015802a002c08946158c2a258a28cc3690a31084e26c82128df3051c07d898f0ecd03c60a780f102e91b9618d892b1361181e26c84950d690a6e07d829b0ecd021e30380868d8315242a886908cbb156431845fd861606d42aa840c81e303c418a42cb86d20534351833d11f103c616580f0838f0d0c0e345fb825201a22cdc5cb0c3a1aca0f3c1e703ca01fc2cc4575852a0a4c6984519829e1a8c6fd88f28a230d74198859b0a96152435940f181e217fc144449784ee0b0e1a682c282bf0c8c263815e89270ce432e435389fa3b4219fc277010d0bbe198811c80071c2c00142c1830e3ac40de423384660b02108c5770bf907c62c78694800728b42498003030504e619d87ba814f0b7c36040038202000c0538493027208440f880b10bce08f40a782ef06ce07d4351890506760c542ff8575067d07c63518367029e0d4c05885e7047a0bbc32181f10a610d4e6fd833b118d0c5e19d83148423029c11e80b10272000c249821083e3) (q (ReplayFast.packedGroup 6 0x2dd2002cc8d18d6384c641853906ee128c35084b108be3b642258005070228a44f985b5053d0ee602b8c8318d6000435384b50d4a0c4c25584a3031215647c782110a622f2c2ae8c8f18b219dc117404198d6015c641853903a200240c480411746146c643806f1c261efc1dc8c8d0ab209741f28c1c8a371a9c3508774877331ac1f886ab0c0631ac25186a10962117c2258b1e8083074400080410362176c17f830d07722392247c5bb00dd11de61086871829087635386a10aaa08742ec447187d2287a236c5eb190d116635386a10bd510360008ca502d22eca1dcc10b001901be017806e86db00041f483eb066b2f4c0b48b8a856f156415b430b866a0032173c44d17b50ade00086a50d423e3c43d862e843f32bc7c78bd683ab2f4c7c78ca483a3000425a84a3081e05a420640d3894612c410f4009875a0004004874101a500261e08057001231bc255818909461a9c25a83130ab6084464e825d184200040f1828b0e7e31720dec67718a9034e0048057075a00045bc8b7103c6151406985370afe2e143138a3081a706240048b710ab609745b284ab09461a9c25a831304222e1c00081e305160eb402b8b7907762dd406987cd1c862db433b82bb05cd034e1e38573170238e41f08001075207fc15b8efd16f900261da800100ae0edc5bc83ad0e8100060048001075a3b4a000c30b037a00240e881d5031209742ac80d30001014602881ce81a70db40698c4486db00a4069836c872f1a04247858a86db30e4627868106d9000600481d5037a062412e8559061600040148c9b0707150476c400180520004632867f06db3ca476c40019eea0002185c30b037a00240e881d5031231546378c3d04ba156463d86810b161f1475f8f18861700240c4855b04b90b6e20f857b00c61c5216ac0291e45097635386a50f61088e3458c64837b00240e881d5037a1a9c352818916f215ec1e385310ab22db45c286810b161f0c7218b7100c615ec25184b108be112c12e8223170109765b48b6d05fe0c1c6f783750e6e0db4578422396d217741118ef11c4d088e1888307049d078635386a11222174411183e116b200bc1cb41c18d4a1a8c2bc8662812319fc738405f8cfe31ea012c231123231da004c02500ae002434a84ab00be062425186a7096a0c4c108405f8ab21cdc3d6400980ae017c0048091004a1a9c35286a3031207041e38c6f06ee14c429985550ab2068c6498c9b03c211dc33141e19842061c18386a1061a0b5464e856705763a5c33785f7142e2b6c52785b70a3507062bb800900ae30840488307061a0b5464e82bb0ce62b5202bc18900ad017e00481bd03122de402bc54f0d4e1a943634009812200940de800903822d945b88057037a158c35286a300be1ef42f98e351e2e2e1c15a863e83830b6c00481bd0afa07b404880250312078460c805303823a5c2f987bd0782158c76e802d18e5070635286a318fe06d423b85770f5a14cc33483ad056a07020f0c2db0122009429c83b904ba0e0c0f08e130f7e223c7308c3083c30b6c12e83b90a72078475f87c5111e0c2a0f0c2db04ba07841854383877214e42b085870f7e1ef470985f31d2e0c2e1518c2c84bb0ee429c802904ba1584750858684bb15641dc85390d4e12d435283130956128c0c48531042215742c387c51d7e097216dc6870121097661881e180a6073a0dac6a7096a0c4c25584a3042231fa004c55b037a15f404886a7096a0c4c255830709460c340c4800916ca084416a8b870cee0aec1e38573170212ac2ad818909461a9c25a831304222e1c3518adc801306d404881bd0afa07b42ad86a7096a0c4c25584a3031208440168c250012014c1e087de836b02441e385730956156c0c484a30d4e12d418982110a6a15740f08677036a160c3e283c11d7e16240008b931ed2035460e41e18a6a30c46588053078208fc03041b58cee3b1474b4091837a2db460a809118aa0f1c2b98c630ada31740da87bd0be6052a0dac3c70ada31741e08f8c81231a9c3528189012231742a786c6812330540c48025037a2db4029809118ce159c1dc830b0fe1024635384b50d4a0c4c25584a30d461eb423b857704220eb433486630a66164c15a866b03823172012c1bd03c2077c0128b6d182a317402985630122319c12e81b518aa0b6c3f8430b80a60b6e3e28ebf039d09761dc8c55036b15dc1e34091837a00945b68c1500a62fa40f081df18ba3b1c3a385f31d7e1ef40da83c1012231945248f15178506d60f081df004a31740de8b6d043a31841e08535182a2fa476385f30f7a0972037c3f11cf500960f081df004a11641c18c2117e6014c2b38e970e8e3afc1858c6f005201bc1d6873f05160b6c2368ddb036a326c28e86af08d60e8a16dc00b008a2f3c16d84708617077c6108e970e8e3afc236830b05161cfe33c876c88db077c6108053043634945d3438383c2009422c802d0706309429a83c108d90e0e01686770ac211640298e970e8e17cc75f87bd07061db4145873f039e31ca39fc02d0616086c5d583c10b1111b62b086770b0611b4029873e88db1f1475f87bd01c62f9415e846d1d9100b635386a1005914f6353850f8d46027222cc1df037a2de45b28b5f1d8e17cc3de87450f520aec33b85630b06143c67a402d843a2442012c1e103be0c3418382d3037a) (ReplayFast.packedGroup 6 0x13c00282d51c261efc1f2805708ee162a027c057005a001400486a70d4a062402f8c73192600a40278ca10ae614c42ac8ca500c630942b1805301aa01b475f87c51d863182031c05f03121a94353804f194215cc2988559194a00b46398029000a002400080630fc6312406f8382809f017c6398057192600b40c4855f009e309412e855901923292027c05f000a31cc016802900123d52020c02d00ca015c002841f07ae001420f81d100120004508402d80ae001420f81d1005a0104027845916f9013e027805f0d4e143c650405f800a107c0e88458809f001420f81d1001200040c4804f18e605a42aa821d0a362e7412e81b5187a07fc60c81bd01ba08dc736404f8abe001400480010a72013c2c087bf1c261fac3bb805f081a3e3c19a405f8012157c0028539009e16043df8e131d6e112c1c0814106d9013e002841f03a219ac15b867f08b23292020c02d000a107c0e880010d4e0c4435283070312324c63781690aaa08745d3825d0a6231141f58c210ae6037464b824d046e2452016c00500121a9c3528189005a01040278c6f192e15cc298855919360b043c38713027e05045f98bcf18ba0a5c77a404f809e31dc0c486a50d4e15cc298855918f6002400084a30962117c02f8c1918aa3b8c5f6813d18aa0bfc1868bc711ca0a5c227405f83121a9435385730a62156402f80050002106474c8231187a035c61e803b0012000417f830d1cda07fc0d681410559013e002805d083e0744000830709460c34258818907d2013c2bd875504ba156422f806f0fc632bc225867f0756108458e406f8312013c12e8559000a0fa420f81d1094612c422f806f189e035c0a082e7128101be0c4804f04ba156425884a308be00141f4841f03a2112c0008a1a809f00240278c29027e2fdc7718c62809f00141f481890d4a1a9c2b985310ab2001420f81d1000212ac25184b108be142434b8a1b143a1224510404180820012016c005005a01065b883e9083e07440008a1e805b001420f81d100120004016804108e2094c29a85dd06220c1c127841911d23062020c02d0abe00142d28009000201042ac804f00be0f4c3de87d108361794118823f08323062027c00900821564016855f009e1efc0488edc809f0024002804f07d214d401d841f03a2000418687c91c263bf43f581ff17660c2c0d6404f81b20b02020c02d007600142ee841f03a2000418386a3031209740d88041043630f46ff83e9164e2a4c2f18b14808300ec00081b103fe14d40028009031201040da8b9d037a0fbc1e987c11df9010601d8001036207fc255818909461a9c25a83130422157c29a800500120fa477e87cf0f921e243df87eb1dba19d45da402d807600142d28009000231bc29f83e9005a311402081b108ea07fc2478ba68083156464d800518de0fa420f81d109461a84258845f08961aac58f402d98de001420f81d1094612c401685591936117c2258b1a805b0024002841f03a22c1c12985dd00020c1c0c4825d082e30846ff8237152500160028041005a015c04e8b78805b045c020805718de001401680290a7e015c0048001009e30840298eff02c21bec64d8e130ab23e3c03780eb08ea339a027c0570012062412e85591936013c0b0411780ae010429e8c6f005200240008311060e045c1278418822f311464b8c210aca08dc3ee40418082045c29e8c76822f01040028117013a14f45c0406180a6018208bc0410a7a002400086a70d4a062408b85591f1e14c45eb855d1af1045e6318397195d024633f82228083001401685350012157c020809d022e30f45b480290356161470987c51d7e03243bb8eff0122313a08bc005013a157c01681170356384c0ea802d0a6a00240c481e10b0a1ef43e285f31d7e073c63d855904ba06d474b8c18839f013c0e74091800206242ac8f8f012107860008c5518ca1ddc7c78bc283ab0014016855f013a045c0d58e13000207541518c5483ab180c2be86a10d021aac34b8a368357157c29a80091c75045e016853500122db479d8b71005a14d42d980090002384c72f806f16b2086c23a85db0ab20a2c5c2868b089624a430640d99c2619fc3df83d2813b0004028404180021a8c51a86a10002094c17f8307008228ca048c25d177501063698375141100be7468116805b002400086a70d4a062402b804118de324c0b48555005a2e9c12e8531188a00bc610855d0ae6325c11b809100a22de2048c0d900a63d42020c6a70d4602740008041005a31cc650855f00a22df40148c73001200040488ca51f1e0adc5e9866b045d024676c8e03012101461e5874080830104004800106220c1c0c48c7318ee30f42aa825d036a306412681bd046e1f544f4805307962dc2020c00903120104495855504ba1bb2020c7bf1c2600240008041194205a45d7802f0eee3b6410f40418f7e384c29c80090002157c50a83cb0082155422c81e107c200a473d404180022df43bb80c903a9001635386a103a211b402081ff18d6015c641853906ee002400086a7096a0c4c25584a303120ee4646867f000a322c2d2855f07a61efc3de87c90b7a217c3da85f70c0a323c4fa81ab0421001602081890d4a1a9c2b985310356015c64183b9191a19fc63580090002162c3df87c51c263afc75b8bcb000a158c2b08c1d191e0b445f880510282))) (q (ReplayFast.packedGroup 6 0x8e440886d04aa229a00ec18f0312008c17b801d055202cc036802306b2081a036c023003a04f417b818f03120aac154813b0c4201f41ae818b03621a3414e886710ca0604036413d80460d74468852f00460d741ab85290cca01f400e82f70316063c0c482a9040208243a6813d0363082c0da81b11aa106d615f81b51b1d082e6db81b51aa908260c588630c6e36dc0da813b1aa9080601183590402081e428884f04ae1fe2100c74d003a062401182f7031e203203ec07d004502ce0a0874c80fb0d5c450401d803a008c1ae88d1062601f200ec02306b600741ac883b107220f40f9832106ae20fc1a0827706ba212c34d87f5030205f44218829028e1c9470e401d80460d641ae82090292007405981810176207c36a88148167052400e802306ae05f410380b301762012059c023068202ec41087fd05de02cc409401d80460d6400d869b06ae0d04008801d031221a4443887710f22004190827704160bbc0be887d022620b40558249012603ec100420b86b2221436a818110fd082644580bb1049081e05d880284031c7466f820119c102ce13b814906421a6c0f985150e3a02ec3b387f280fb14b429485230a5e1b4439a406d8da22172011c02305fe0dd2011c011031a005c0c7801b00da0cc416d8315004601f42d986b7016501b643682ad065e0cac03683270412081c14e859705a90826291852f031218c41d5820b078608241dc8cf0878716cc0c483b91225082e0c4820d041635b41dcc6ab0cfa23521d5c3ab041a082c6ba43ab99f2082468342078ff205e441b80bb040d0ab60c6818f07560c52036c81b004637ec156806d0e9a213c12b82079d762142036c861055a0cbc008801b01560cac0c5818f03120f0c09f814100da081c67b8cff1a1e33bc1dc8ce8840f062c0c4886d040e024c6b58d7b1a960ae441743c38a5a148c2e942ad8a5a148c2e9832f0022006c055832b1a0a0ab40c4818b03ca36c46c98d71031e050409f806d1a5e354c1dcc29310a50eae008801700360534055807c856306340c7832d0f2a0ac418a43a98b9e0cec3ca439786b60cc46fd438584b621b21c1c81b017622021c0c63b05850db636988d0867f10d4284431382f62114189881a866b004400d80ab08821842189c0bd11650c3603f87fa861704541aa42e7826611a216dc14d0d420cf46fd42d58a52005c1d342d18db21b4c46342b785ee0b4a156c84f012620aa151c2df092d0a7e2868e5484bb196c0ea424f85be0cfa11bc93b045f10bc21389448453093c3b5824a8447180c2d987ec843f10ac4e1421d8d3213143b741fb83f61f5a0e8c21d03a226ca10ec17f15a605f456288a10db21b7c56c862d15ad084632485e90fed078e0ce86c883c3196c32a853083bb024c3a48e1c83b702f456641d589f61b120e8cacd017a24b20e7c4d309ea1424109861f113e18f40238384838b13dc26986c9033a38b20deca09146a1b4c51941b5857a0ae46ca41b19aaa0aec6a641ad8006205203bc07b00ee007a0d5c6b5093a12943648dfb01d9067e19d8139096638542e28530833b15c41fd8e1482d3193413141618b4e15cc298414b9022076c0e54043808619b41cd85570d71045e27d864b0d8901460ee805081ff0d7448b40fd86120bec15440eb88ca167206fc5d70aa6103a06ec1c50a2d036627b86c481a70d8c71640c989fe399a04ec35d1c0d024619d8e1480df0da46e7406d90120b4a000c001045101ae785876680c70d746e74061867a05aa02fc4dd120d015e13b82e10c720b0a029c19f055d013e313843280831c9c0fe403989a63912016c4d3005713d42844029806a0672012c4dd0d69002628e85250ba9001e3a68856800b13dc21d400183120004002855b03c60f1c1458025005200b462c8007088e15ec35384b5062612ac2518c1d1d0608445ba876d191d001e0148025000e015c64140078052009400283c7000e15cc6454007804a00a462c8001005a00140f1828b0012001c620858b0f86390c3654007804a00a400080411f1e2f2c016800503c60a2c1d481ff0012182401c8ba3190e00ac29a83d30f7e1f143e487111d7e3bf407e80ff012a001c072806b17e204fc5ba40418052009462c8005078e15740048c8d1d8600940148005078e00040f1828b005a323429b87bf1cbe183c2fb8577191d00be59f8b3d0da62bba016c025005200141e38c590cf21a2c647856b190500a6000800503c6156c35286a1005a3e3c017866b0c5e013c0148040809f001401783cf008100be00283c3009e00b4000800503c6002435086a30a8a189c017404f8002002400281e3005a3e3c47a8627009e0f0c71c404f886a00a458680418d121a1462e402f96162c4c3688b10805b001401683c30a8900b6000800503c60bfc1868f5e8053034c2d04025883e12ac2518509000228b4511842b120100160128057005a019416d8004804b013c02b802d000a002402080290a6a00bc61e8c1900a601843d08024805f00140278009005a015c020802905aa384c3df86ec805331bc6228c21005214fc1f480df005e39ea020c04f00ae00b40028009008231bc61080290a7e0fa40298e7b0f161c0c036802d01aa0012020c04f005a001400480010d4e1a8c29a805f18320f9403087bd046217cc02083ef173a11d428e814b0bea31da02fc009005a) (q (ReplayFast.packedGroup 6 0xde434d84e90935066602382ef117a02340cc88d2865313ac19a419985e61d9c1ac84c1028e0ddc1bd83790d3613a43b8878d112a073448385b309ba22bc1f9842d1039011e046804706b2066445542c7858e0fca06fce6101cd023604680471152018c46080df0c6a0b440bc884685a30d64272837b06e9037e1ac80471152018c46084e5011a0de411e809d108e177423388b50a0a0d02046c04705e60d64260814706f60de41cd86990d520ca41d4864d11d61d947558ead0952138c2ee877105a21c743c9815d011a22a442388b5018a0dc42118883083e22bc125878501be38021d4c2f3008e0e6c34c83590982051c1bc889900c6227444d84e505a21e4c282841d0bba02c440380bd10810e6e45188cf0cbe0d6446088a905de0e6a143c2870a85011e1ac86d911a6011c6e78367110601bc42380c51169011e023835911820e6e23d88bc808f0d6436c88d306b20bcc023811d04260cec2d9886f0ca20a3407685c3116a0f8c45743978c9e191400d43958b66084a19fc2f3028e0dec1bc833e8727136435a86b105f217242e1818d053e301c105438387061e6439387668723110c39c43858b523852170c27705c2021a1c1c2f306ee0dec07d845285e70bcc41a43758236119c379846e85e705dc17941998db222a2052c1e1027a07541b38198814304c4050813b00c1028605080a500210dce1b988c3091222ea1b9c48308f622fa188c6d51195011e4678311008e1b7c40b40478dbe011a1b8c37909ce10721b6c36901690d66188835886b7096c00b427391521b8446540c790461b4441340478622000a021c33d09c2010c0308047018e0e6c2a9827286b3000c40b43418e5e107219fc811099a3c4219ac17910990cbe27a8ed0820f041c008839108c10c9e1ca83930016387a161c63505850c5e18282fd03890c4e1b381c4862305ec179c2f3108d0c3e269850885ff3d9c1fa42f3903a02f445a42ed89a20cfa16dc32b1d290b5616a80bf0176270a16aca9b017a26aa168c37906f61dba160c5c300350ac64ea8b31017a253a156c4d3055a385435882f7066e155c74f823a855b100c3a5407d86ba0cc426e807c80b70c046fe4007800e016a03ec00700f9033e00380ce827b001c09e4163800e058a14fc007053d01de003807682c3001c0b041e1800e07820cec0070339067e003819e838b001c0e240dd800e0372155c0070ea10aa60038606853b001c30a4299800e15ba091c00702450a4600382f28417001c28b4209800e25b20c6c0070a1903b600380ec8313001c2024107800e041a056c0071c9d01ce003891e8047001c767401f800e125200ec0070dd1006e00385308023007c003c00700220c4c14e4011862601cc43080230022006c00e832d02fa02b41d488df05310076039818d0312144c00e4207866e18ca00bc319002d06b604c875705d101ce00388cd035a01cc10588a6835b1b7c1034073841201cc0c081ac80e701cc003829084130824039c31300e6001c14ec1ad119a1b7c4534299835a0a4646686d111a101ce1b98073095a399c29685290bdd001e003881a80db0d94036428589b6060a02dc33105e500ee02d803b0ab20002079c28501e50a3623288ac84e70cf43cb426b8a9615243584255875e0b02015c4cf0055092e1968858847f133c31e418b8606062a100c1d112ed079e2e384c283c70f2c6f941d7864a1be2024c74b0091071e18c81c6836b0bb4146418f867613ba0c5c311061d058e27d8e5d03f6078209ec4fb03c21b22087c6d51469033e27d833106ba01f2053c2870c0101f60f18e6680e706340c786a306ba0c52036c6a1062d005e1a380a708cd001e18986a10022005c003833b00da37ec0a783d1056209ac039406d80da0dc40eb817d066901b61048007067601b403e836703cd01f6003833b00da0c4c3508011002e0b6c6fd8183066a033c0878073906e099c05d8072800f004400d80070156058c09e802300fa01b40c5407d8022006c00380ab05b601f4104413d8022006c00380ab05b601f413780110036001c05582db00fa0c4c1b3813d0005062e41b80bd10b501f61b8801c800f0c4c0d6886d00fa062c003836505b620ca0c5c007036a14b429485ef016204f203ec07d000e0c4c0da83d10db2062c296852904de17bc01180b110cd062e70e871d0ebe1a840c5818d031e0d941258dfb066e09cc148813d112608f40738635022a1dfc450407d836a229a003c313036a060c030810b0276050416d800300fa08fc0118007027a0d8c0e8400783160ad40d8813d06ce1b0c00387d90402214211fc31300060b6c1378367027906d60eb81b5041709a443041b5836a079a104c207027b04f44534207862606b2101c323023d080612c883083cf0e0c42241d7831a06241988225003906d60a786a1072d06860a387790ef6145438f8203035101b60a7806c82b308fc11c8d90827b1b6446840b381260562036c6a306d237ea011c5290a46062c0c4802303cd0186270806080470a743a6801d028204fc03e802300da192c1f6402380461a3400e806d00fb229c1c2881a80db062c16c81b11141008e00e852d0a52062c297818f03120abc349831300da0c6c0c181d7034219a401185ed08d6224c03e8db51ada0a64696407d8aea062c0c48d651a8a35cc38c8d2080db229c168836d11b5) (ReplayFast.packedGroup 6 0x10e47064225872e1a520fbc3c1076a335a022c04503ee085649881f98dc2253a0fbc04512621b644a9806f1baa079e47781d5923605960628944827b24c4024c6df12a10116024844101460114084c1f9020b1b8436f8b4e814707dc36c86df16a50116280806f009201140c140498092028c08281df03f20cec26c80470d6a17142e58619003e058412e41058146012421f850106f207dc27d806f1baa192c6e7811706020bdc18183050ae62614082801b050a3b5a082c6230d1e164c2a4854f04e2089a051c0490dc21b6436f80a316a22d3c26c8047031e17142e5813d06ce0b52051c6df0db201241bc821516a5012608281d5020a01240fb80a3101e18840b2864f0d25028e082804902121df45778ae315d22acc580897b09ce0f6434d81470146025438e87230ee21e3c0dfc4490f5504260828177015326d404fc0bd15d10126280865f00de373c0c18049013e079c0df409f9b9e0c1417b81170c96375432f84fb073e04240938695013e163405441058dc21b640828b3116a202f41b689d4826f1e3c16886b2820b1b7c36c821507722cd45938b53020a18840e6831b0b662654285873a820b1b6410a8b35020a02f44ec41058db208540bb8105026d08560378dd505a907e657e86db15fd07de58086d115fd079e2438aee83bf2c0436a8afc826f2b0459f899515620c643b38259068a1c7c3bd836f05be04dc56c41d595fa122457741a3866637c20b5c49f08b905961b981cc82af119434b414d89ba0aaa098c20b02c500761c2801c82530d4c327829c821b00540a1410b8a9e1662036c1f500d904161b280b4820710ac1178b088147080c3e580fb15c1012e4a284231285012632584fb06720534407810b020a202c3c1810d026204fc051809f094201241ce801b03f2012c2008e5c809704a4045804b0751012608680490205043608585bf0211040e0828131027e028c04f810d020504a67c283c5025102a635180a90c160c0c115822d02ae1a52081c64b094205941e38131024e040c1d4415783be09c2094c2250f4a07ac13841098c9613ec19c83c708f20854222809f02d60424008810383ee022a054c0a902523ae2054c5270a563ae2022c65f09f60ce40a684df0152124c4058109020604ec0ab83671ac6179c02286c90b9a07820abc65f09f61a8c1c783cf0606068c361839f042a055a0d1c1e703aa09740f08655078608b411581a304e10f3e3648e2d194e17ea173ced305cd028e19c810b020a028a1e3c49f1c950f0e2e685c700350e3e1e1801082af10ec207815708250946215842d1629012619c8251009105d61b281748513110c23c4129851204a214ec43f053a0e5c1c78388878707dc1ee43a982620ea2051c16b013f027c05143b9897a12fc59043ab885610b458b43a9824e00421cdc9510db6253a1c6c9d70db627521c1c9d90da2275a1bdc9530da22542030c27301be0cc442c806112950cfe0bc80de85e326240b7c17d01bd037614f816f01b9003e270800e8493084c32885c30311021e1728249010e1c7c17883d481bf0cfc06f4379867604721bbc4b301d90ca607687f68147028c00840df8652037c1b841958326065418840df92962cac05e89cf0197037c11e4061954602fc595400f82720d9c19e814d0d420efc1bb831b1362184c30e800904161bfc75580cb0512003c0304377867a0c6c15982910c260dda09cc4b3033e04e41bbc20b0c921fda1bac64304150dce2e585c500350dc657a86d916890d662bc866886830a3407642cf859e17fc4904273968609cc19fc94b02f6052a139c2730653000c4a542738dbe09cc4a5817902950c5605e8b2a86230c4419442a18532273a139c27315e501161b386a303ea12dc132849301520ce40a682a1045a1484378804503650a860a683390152124c18a82a10459052e59580bd139d008e011814a866b008c371432980461e9a188c0230ddd0bce01186e685a316cc1fc42c789a210d47224299817602f454b42738dbe2bd2119c267121106b62d981ac838b1cac39686eb0ec608ca0ccc33b038903261c68e3c818f13ec17b82fd1c5a3b5c09e404789f610fc26c86a10d62385431482f705fa04f42d68e2c804709cc0cc802302f2031a011c847018e0d740238023019204f42f388b5018a220a064c8c109060d62023c023018e011c0cc835d0192027409e829f0c6a211c46082d11145011e19480c7008e0664733809d093a13ec3338d1b053216cc2e1835905e622bc45a83e310dd0666469804706220d62011c0c70a3a147c011832906620aa2011c3590046122445e402386b2141428f851d018e011c17984c106ee0de40118331055222fc0cc88c50b66172c2e48871058e22c20ccc2f306b2130430180ad0706225a011c3590a0a140c28f851d018e011c17984c1028e0dec1bc88d703321a64368833f0ee6236407a86f5083a1774733809d094e127427d837308c2008c231432986b209cc36d88ce84e7011c46541999172011c1ac86db116d031e023827306b1023626c801f0d61011e04680470332031c46e869905e60d64260814706f60de4413833510ea10c4194871c866b05e4125884d01762232063c19906b2023402382f30da20cd439380c71c3a21cc0bc824b109202ec444432986521dc20ccc08d03321c9c469833585e60d64260814706f6)))) (q (q (ReplayFast.packedGroup 6 0x8e409281af01b6391c12482d9025e04ec083846108160f720f6c1ed02fa239a0f6c8ef03da0c02184c94905c224b20f6c33103aa24d4184894b0cbe033c26c81ed129d037606e86fc8613120c4a7430187360e34142c0bd050903de07b8483138903de23584830ec2269407b89bc82c709dc1a6816281db1a5434b855901d907e623581f885d311ec54241f9817e07e20e3c8ed038d07f618c8922837f08441d5832882bb0c9425f809902ba1c8c3c78727028e06fa0b0c2e90e461e3c393809915d205841f1839515dd05865808ae90d3606fa08bcdcf06020c2417b864b022e05841e3861d0d6906fe0df81fc84f711ac13e86d904f50ec64ca86d912f507a655986e11579013e1b3804f07621c6c0f4855b07dd09e613c8ab287db268c4e183e313750fae2358acf06c629b41f68b1a8773120456f42d788d60d8a0e4c9ab15060b6c3858a9e838b0b5c16c82f903920a4200bc4670236052418c801705be09dc0e242cf83be2aca0fccae708f62b920efc1f903bd025e04b81de85370c8c14d41c183820b3a17ec1df10d50ade17e82b680db053c03643098c8a0ee2062c28b018907161a581c4810f0c74043401d89420072167c309059d0f6e24189ce87ab0cc400382b30d6e170c2c6822487a7112c1fb433f8dca045a096c47b09062cea089c2770e62119a077c11302a203ba094c33f09ae053c27e812d1da204a435383db04850ef6058853b0b4e084a1d5c18b0b610e4e3488e4d0d890e461df818283a7241c252849d00be073431086a10d261a5c2328e4d1cce00242ea852b0b56074c334436b94a211ec5294363939611ec4e743338c2e0cca1a8c903091223fa07fc5e90cb603fa199c625041602c20d4c71f1122239c0e581a9121d0cae195893483df165c0f740c585b60314199434587c62512062c0c501762512199c2db009223bc188c0bf13850b764da86df13ad087e10f88ee85b70124199406188f6018211cc3630bde381a024c239009205e4544427d83ba037a11cc179009208e2011c27d004508e657480bf126107e605184dd012d077623d8aee820b095c0ee4097920e028a024c09700920d1204bc049012e1b8449380bf1571025e02481f9020a012404b80610f5e1b8423d8b3a812f0964082833700920dac28081770dc206b400683ab04de10e41a980971a0506b628c81de820b0414024c049035a0b6c4928239073d0b6e0d6804905b629ec11c82dc85b70b6c03082390db21ebc13dc47b167d06b613d891b04f60124492817711ce0cdc486839f0a3207340d6894284f7012413d8a7b06d60c4406f87af08f62a7a188c06f05bb1b64558427b809209ec16dc0bf156d09ee0bb86210db2241c0e684dd04f609d44ca427b920e13740e685b30db2188412c81dd14ee09d638280b083bb07cc0ee404980921b7c557404984ea012213cc6df157d09d636f80bf166508e61b481aa818313cc34d835103e60c84174871d0e521fbc28a835504ea09ec13c811505ae18d435f85e10bbe08e4060410789ae041a092c1250ffd0b3617c82dc83ef0b340fb83d2859b0ebc1dd83bd19b10ade25284ad07f61af2124c1c90e01064e17c82b6818307cc19082db07aa16e40c980c301820c420fdc4ed07d5058e08d87e108cd023604683930b86172430c820b053d02361668393011a18a42f4829e829b0acc1244131829a170c2e4813103c2186c1c8414d89ba1e6c166814d0c5617a40b1401f8bce007a00dc3670566100414882f9080a082c0fd801a880b184c73144018a4a17a4194418d8b8617240c643fb833a1b22185c72906160b220b0c3c702c238521f9c60b1d550fc6755864d04121a4a1bbc1cd0c4217141bb869282730d9c09c849d1ac61b242f38376878710fc1e143ef8416358a143c8eb0c9a3aac253849d0bd2179c143801b0c3a1b0435843ed8e120ba21f5c14708b610f402043e5899e118a1c0c27707010f8631d82a287ab026447082e887a737441db8cda86670b5448d4127824e29620d5c3330d4618840e684b30b8a06aa1a9c35315c50f461cf893086e70dcc0378108879f25ec370899087932ba43708b30878b295c3708a7287871364773804681ef136407b83e28773110c2a1435786ae27621d4ca770db2295a1cfc6d912a50e5e4da86d913b10e3e4ea86e113690e1656286e115a9077e28081df0b361b845a843578daa2752181ca6d05c2293216dc2e901321d22128c1470e4a37a204bc097012a25aa11ac4e1019d05660ac8234846f239c174890c846b36ec11a8da6824f09741814103820608da025c2510095028609380a083a70d5c16d403b83a600ea084c10912090dce0518e6480c3011403042878c8e0a1a0d0c3250341077619281dc852b1a0c14a43538dc22c921a2c6e115590ce61ca83e286072a2412b8a5684bb0f2412d8a44808b0114196885904b90a7614e891c85a325fc3d242ab92a61b544a7429d928e0314478425d808a09740bc81e6850b2ccc36d8b3080530fc4014410f821e28c2138c0bb155901a62f880691b7d07b650082e11449029e22180a682173b4c08541e59da6114416c413588a20f1a079c13501e5042e085856d03d9029e32c80a6821707b408581e484bb01141968859008a08be0bc82d4845b2ccc3688b34845723cc115844b019a3442115c0cd1a11068e1e181a2844f) (q (ReplayFast.packedGroup 6 0x18c139807d0086013c0744043808601f606d80cb00c60754027807d04e5036e142839a8197032c0038179135d032e0048007016b02f455b4043800e02ec16d4009924a001e003800900860ea402283710146140417e837908f60492021c009000e010c1cb80db025e032c004800700860e5c190850105fa028c0a384c11c3a1c843ae814b0d361b642748113158a09dc1a7825103e62a240ac800700122b1413b850105fa04a409280fb090e2b7c39b860303220024280800705fa04a4092848715be165c34a87e701460acc05a85c3061a08941ac41298012140400382fd0146187c0948737077102d61b280090a02001c17e80a30426049423d80b501bd044e0a584e90db2051c0978009000e010c1cb850105fa028c0958361022605660b08ae28297032c70e871f0ef604bc004800700860e5c28082fd01462c0412d806915b204ac1b08113164e238c1b88b35067209ea089c0090a02001c17e80a3029a0714092865308f60dc206dc1770761010e0048501000e0bf40518113067a0c6c4d8811d0aa2049409780db0db2052c021848702b22b7a0a5c0090a02001c17e80a3023a170c148858f03ba052a06dc0090a02001c17e812f0146044c19e811d024a032c58080db0086121c587815980fe089a06dc9b10636154419e85c30522163c06d81d106b6052e11280de825f00240038a350db22822092c00700122bbc36c8b3e822705b428080070305032e003800907a1001e089800701960cc449a81790237267408bc0bd1445044e1178006820f0c444d5406182f20d5a003c17d0196002415582ef129205e43dd833111ce01841258935121a001c4a1800d0132140402584391742057447e400780120aac06582ef1292001c23d894b0c9e040e2b6869480c3002406582ab11ce0bbc4a4810300c22432081c00901960aac0bc82ef12921eec081829d12861a6c0ae89448207032c00482ab000e0bbc081894908f6252c32781f08207032c00482ab0be207fc177850104da041c4a583d505a210ec081815913e1041e23d88fe81b7163c00740cb801202761bd8179070602f4116406985be07f2007c1890d29002606d80690012027400780cb1ca103c64a2890d11ce250c1f185b308f6084c4a4409d8012045c058823d0c6a1d9406d836909fe044c08386a3051614ec2d780f104ba071c04e411785aa044e06d80690012079c03780df077a01f2083c0db00d2002408380a100de037c1de811281e30cec078411383f20ba2050ce511bc209f408b804501420cfa083c0691261036e065806905ba04f406d80f78dbe037605e8b3281b701a457482dd017a04f205cc28d04f901a60bc8068813b2a0c05f8acc80d305f4034832d11be099c06d40698012027419882ef00d2018c05c8287003624d41b1895f062a11ec1f540b98012027419888df04da02e4004809d05de01a403180dd01ee262206ec2ef00c6052c0e480bb05ad0276004806304e601a406d80dd0226041c4aa89a3138611ec218809313961c8c240878f02de26e4264809d1cce26ec1468643094e12a41c581bf04460e22083c11b020e049407b411b84220d740b7809d0c6a0a34321818b025e049408d8200825f29340b181b7025e27920b7c5e704120d04349411b88ce1cb43b1811b069a09dc1ae809d0c6a0b140db895f025f09a4126412588621c74394846703b5044e1f880e905ad041e23d8a6c81ef11ec4c340e988f602f459440dd94ea275c4c98e1d0e3a11ec3948b3d08ce0fc456b40db85aa01a205cc8eb0c9a127468d81f107e501a60348409120101a60be800900c6252c05c88e71122079c486832111de0024031894b09ca254434c847b1292036c4968ea704ee0d34233806902e61cac3f481a9040a1ab4301829705861a4a06dc3f1001102e6177807d88f62522034c1490225002603e800900d20db406f406980d20024280810900fa0da411e84ff0d460a2c05c833b03ea03c205cc009042a01f411e8635078a120c57e825b038e02e2034c0090a02042403e8069031e1364096406980121404084807d05960f3c05885dd042a0f142418aad00d202e610c838480fb002410a807d071d02de10a807d817a0f22034c34b04ee0c8c0a38e1d012607cc12b871d0e46085c3a9874f09321a7434f8241041e02dc05c81870372039c0ca811501d100260bc800904960b540f640098012388418081ed001201a403e80db0662037206dc20100ae036c067c0bd130501f60048e2100d200240f6830100fa080402b80cf01b708d40b740cf817625c2034c00900d201f60be899080d3197c004848305e100261808069001226cc4ea807d09b2033c1ed406980d207b4180800901b602f459840db82aa0cc42808483062a033c26c84dd060600340258439012624d434285111a2d002603483010662036c00480dd926a28c2004c65f001204b42448b368013197c1ae82b706621a8c26c87071a3618a430c80090dfe082c04e81c100b5036e19886b70b92170c06e407d85c2272a034c07d03da0c04198828b00d20a8406d89a301ee1adc24185b3020a26b2034c35d019e337426c80691bbe169c46240db81b62cc405f8aac81b7015c05d8a8280fb0c0419886fd04da197c0f6828b00fa036c07b82a081b7197c1388483053101f6198835d00fa137435b85c90b8606342538707053e) (ReplayFast.packedGroup 6 0x113405a40c18b920b0205bc03d1dd50266599808d8da62cd2039c6a300c1012e02589d680af2754029c6dd13ad010e0e1835f018e0d52011c0b702f626ec0748017802e23bc0bd8042802f010c0c08931002e254c01186d7129d008e02989510092239c00b89530d3624c41a380230086015c49682df0702252c0e78949049e180c02d87b91219016e16f82770536131c0eb81a100d1015e02989510092239c00b89530046052440c8057129204741bc814d05f20bdc4868943046e030438e89010616246a02bc04300a62544269804911ce005c4a980230ece1c743948355022a24040b2891b1b1a070c02d82c880a7005c4a986d31261005e00b894b01b6005c4a589310046010c02488e70dba254432f80470611005e02184f71262008c02488e7002e253c36e82e500ae11fc4a8892d1292134c039826301a6195c48681d5011a082c4a1800d04d602644ac40178092239c02184f7004605a449682a30e1618d44a486c901420bdc48d811d002e1a644a840238046032c49840238046254c07b80628047008c4a78043030224c4029804300c60cdc18981d480a71b744a8402380c60524021885512a2032c498831f02fe239c26686d312a605a449680f10e561c7c0e580cf129613c407d86930d2e192401180ad01d5008e0218063019605fc42a895111ce0524498831f099a1b4c4a98169125a03c4395871f0396033c4a584f101f6056c07a83470d3220640d3809d1236014c39b890d127607cc23e86eb0186008a07dc7e9008621544a886030c4e1ab44a4843d043a0f9c4a182c708fa24ea067c04310aa254406589310da6033c4a940f780861b4c36b895110aa253a078c0cb1262119c4a586dd01b7253c067cdd503a9032e0c08042817302e4065817b1345032e07f890c818f04546c682d300b70be40ce805a818b18940ab86928053083401440b5876a1ddc705800680c702d403189ae808f10fc26986a109ea0c5c02383c3097216a406381e1055215cc06c40b5816a2492003c007091902ee00384908173001c53740b7800e2c8a059c007127101f619280b280c7001c0bd8aba80c301f403180608163170423c40ad9dd2165c2c8809d13e202fc511409d813a0282051c4d3033d02861b3823a813b0dd46c0409787461904081405f80be2bf2045cdaf1b5a0ed40038daf1b5a34b43bb844d1c3101f65a78afd0da62d42036c06d0d9e1b5c506406d94761b7450740638dba1b3c580406196a61b5c57f405f84b629ca027c0070201012e36989d8809305fc022c0430007001c0014043800e253200dc25b14ed002612d89a2800f140400380430036028c17e8009077e23e45594009800e010c00d850105fa028c00486d9073e23e41d881df039a130418e8b270b66047c04a87230f1e0fe459a4009800e0024021801b072e01241b280a30a020bf455980970c42073424e84a1008a12cc03681f50eb20a0c0ba82290246088404540458086006c4bd8007059e2b8c051850105fa2acc0e685b307520f8c574401b8012001c00d804500960b2c1df89ae8097006c004804302ee0b7200dc01b0096013c02f81cd0c420ddc13a804b0036013c31081a50f5e00241b1404f8096006c0048007135e012411e80b10c86082c232861d0d2d012e00d80090086001c13c82dd009208f405883330c86055c105401b8036002402180070a02085408481e9071e0f3c19b8049016206b4260831d0792179c2f48353023e02b404a81370e45006e00d8009008605dc4da40458012010c280810905960e3a00dc04300360114025804f0f5e01846ea813906d50186025801b0086001c02480a0808b010c4bd804b0036013c483849d039a16cc0ff805f0c4201140218007020a0b6c1b38dd51ac60e4c38d80b90415013e02180071565012e00d80090086001c2808279136a01241b9804a808b010c498401b8012010c0038501021207a41c783cf066e1ebc02480b10a32179c2f48353015a1acc2d9801b07c6011200dc04315d1002602180070a0205b400480a305fa006c1c888f88037001c00480431566140417e80a3077e3b02004c06102da010c280801b0722013c36f80dd0011013e00d80610086013c062401b800e02d4004c01b00c2010c09e8009077e18841bb81a501e2037a00dc0610086006c02f813d01ee006c021806100be04f400380bb05b6013e6ea804b809e09f200dc06102da010c003827900360b540044045809601143874061808602da025c3c50087010c065804b02f21ebc030804506c5018602180cb00c2017c0258179039a16cc1df83ed12a90186025806300c1012e02180cb013a017c0258043019602740e6805f01b601f41198621077e16cc3d780cf001a140421c80e912d2346407d80ff817a29aa07dce1d07c61c8c594878f07a503a605e8b1481b7032c04e807d00860efc473823300be07344a185b3068a243204ec0630556032c00380bb05b60cac08740638196010c0bc8063013a1ebc280807d043e03a43b0406386ba06ac03181d2813b010c0658501013a01f406d83150262012c074c32b0a22337407f81310bce02b421c8dcb1461036e06580430f5e04b204ec04301961ebc03e832b06a1010e021809c80fb03140654043808605e41c6806304e601f4065817901b6013c16b40db82f2041a03ec04302f223ba021c0cb01b6))) (q (q (ReplayFast.packedGroup 6 0xd40ec402b99c6034400b402580020f346e083cb005a370c29a81411a6604fc6ab80e5002211ac02a8685017604bc3d182b50f8a1d543e985631b2d00061e6813f028211ac00080250056357407280311b3e0ae402c8689025d00c62358141027e0f340008025002204ac0158d5d01ca0e743aa82b501e601dc041814500aa1c5c09786831ba600ec6bf818500620bca012c0251a750006000802b88d60096345811d0175006e055800d011205da000c46b027e00441e6807b079600b400381411a7a34fc1f480011a4e0ecc3c38e31004900060a0846b027e00441e6807b079600b40038d3d1a7e006c6a083e91a3e04ac02e85590001006e12a868301b9000669f853f073a11ac0008d2b0572016400d80258d1202ea00dc79f0f3a384c07188a50245001e22680b50066001c3cf8e130e22049429985470a7e35846c58ef5051606ca008c07500f201fc015809b02f6004409a814102f2013400c813f009203ac3b48451074e3b4c34a85270a3a01840788441080e009431981e301b21da434a80170272014400d805f03622b5200dcdbd02b6060436b801a8303295c049897a827303f41ee4025804a0bec1ee406183c6114406c87690d2a0182015c07f00ea01e409f8451074e04e4015416b820602ba04dc02d026a01fc0b5809a82fb12bc04d417b888a026a0adc68912b104d609a807f086d04d603f813481bb382c05d402d802e03ac0168ae9017a037204fc023002e1094574402d81ba027c00b802d017a2cc436e8b3281bb005c0bd80dd029203ac2d9804902fa26dc4ab89bf138e056c39d417d813e0524075803900af015c4da417b820605ea04dc10308a2026a06ec14901d6040c0b186bb004d027e0a480eb0206058c03780270206058c00b80dd002e03ac0be81810da6027a0c0c17d002e01bc0bfc0bd166905f6037810302c60524075802682f310fc0bc4135827e040c09a80ae82f7013405740459c2e01120bccf09008905de782804482eb0f94022416d85da01120b4c1cf008900b60168044808f011c0224163861e011204ec09d0089028e051804481430284022415d8332011206cc0d90089053e1568044827b3c84022413384760112088cd810089043e0b48044807300e4022410b8f8e0112081c4f50089039e27b8044819f13e402240cd886a0112057c5090089029e283804480db1354022406789a60112026c4d10089012e0818113199500ae28e8398804f012c4da40058b4200142cc4019804e10ec015818100320b9c0998ed30cbe0e9c33082cd0f660182015c65f004e006405382e703020e8421b815d00c1009e075804509ea058c284401d8b4200142d14019808a197c173813309ea006400e84cf00563b440c086590cc23b4c0a181110326009c32e896703d601b2013ce15018210da00ec0190cbe0b9c099814302fe06047b5802701aa3b4c28382d90cc20e9c00a82a5054e09fc0f58305060e090c00e806c804f152c2b68598803304cc0f2401391f6032c47f400b92d2297c0498980800b16540228ed30a92152c2c98f2101ce16540878005002e15242a5854f00e2153428e8013180a13dc2a4854b0a9e043c00280710a9a16542c9851d0a66009c3ad83a71eb608fc28484d5028600541458019033638b439982450be6002a009cd991b4a36740a78da8801708c4602875b074e3d6c085823f0026002c0268265119202bc0dd80cf05721a246ad81771675001600b854f0a9a15242a58595087610dc268800502da3b4c3ad8f5b0a3e019c6628cc91986331c0a78cbe80cf019c066800319f6365c60b8da11ace30646a7813d0d12090c17582bd1b45053e3558294800b164c2ca8005087615242a58f2101cf060403040058b2a152c2a685930a3e14740b681750746001433d8cd500063712002c43b047e001421b84d102f604f40bc86a3029e08f423980e682f708ac59d4179966202f44ea417582da1654351854b0a9a164c28f875b1eb6197c21d823f086e13443448b3b15aa0ae40bb82bb17d605d46af813d048505de2258003197905d665d80cd19d505b62ca851d1809043e02285490a9616542c9816d0302043c0b9cb310dba2ba20b6c0451e42043c599416781322ba20b2cd690c821b32013c071004e00d466b41638cbe058c02284d300c1058e3298133078d05862fc816682bb0304790415b88ae031a0acc5b3018d055e00181031a29054e50280bd133505460a4811a8297344c0898d16827b022409e414982f6011209ec3ff07bd04e61978044826f00ac022412f84c202ea08ec7a30f8a0472096c425002d043e08780168257054c0a88076825326543698992800f0eb400340bb875a02ea092c3ad070d048e1d68e7a823b0eb42c54003876e000a089c3b50005019e0338002821f10a400141098916000a083c4850005041623e800282070f0400141018776000a07fc305056d013e42a804e8193002c064408784b6021a07dc3af000501be0378dd501ef0b5400b40f19c2a081c35840d781ae005a075c181008902b6056804481d3191414440db899e0112067c0cf12b503560fb83d70005034e2cb80ed03dd01b60368a3914161b4c51b40cf81aa034465a404f809e005a065c37f0005031e04a84ca8007031c0bd8002818f2c244dc80b3817a005a001c0030165030e1ec842507e901ce3508072816b) (ReplayFast.packedGroup 6 0x5453581491386021c07b8acd0092260c03f871d00961ca4021402f8032008a013c01900460124012804f00c60c6400c800700d210dc01480150292009c017800f00be16cc00b8201132a0f844aa402f813602e434d80b312aa07ec4e540278292009402780630632084c2d98017013100960758029004d001e033802901d6036c01780190046001c25d806d004a005421e816709da00ec065837d0062165c0de403b87b201dc0a382ff01121a6c34c879116061c9c03f4031814e005423580d50d2a01747114029805202b401881110bce03b40248031022205bc01e80eb005200c40888247061a027406280190046052412980a1000e00ec032808f00ea257a01dc01508d600ea01ec03d006204442f38041005100c60a480f6805300542358096803300542358061012d005604880eb01be01bc049804f02d2012400c8aef0292000400a8143022a018c580897b136a01ac1aa40158092024403e8061012603ac06f8169009e1a8403380148033012404a809100fa0184049844101d6037c0b4804f00de052400c8028802b005409d808d006212bc04280b7007e016c060873d1ca500a6031809b0d3600a404cc0b312a900a605989cb134600a44d94095812601f4220809100c203ac06f8169009e01bc0318983166a2ca4535869b00520064566407d813e012404a80990122024c004843701d6037c0b4804f00de018c4c18b35165229ac34d8029144601f4566409f8132025402480910126002421b80eb01be05a4027806f00c6052404d869b0166272c4aa89a30052267403e89b2813702cc4ec409981d62ba405981491369025604880eb01be024c0048437073a028a049c09101d6037c03780278292009c02380b3013102460a482b080eb01dc03f870d00e9022e39e80d480fb165c147401780fa115c04540098012058a005c00b002d023e0a98016811b0024074408b818e005a044c0c3002d021e1ad8016810b00240774083817e005a040c087002d01fe39d801680fb047c00b407b8126005a03cc25b002d01de04a801680eb038400b407184b2005a034c009015d012e08b8016808f012c00b400f814612cc02f85c5001d00e61d280688043002402680ff0072011c20183fd0041011e0388047074901c602380698eb60024001836702c90186004816c80bf019c048405b809a1052021c0670085010603f80d280530d0c02d400981d6033c073805f00a2017c081804901be033c0738027009e005c4ec89b512aa018c34d8349028e0c7402080230882268c004809300521c8c38f86f70e9e1dec12f8069133a06d44d982f5029a07cc4e589ab038601840824029819e017c07380270082008c22089a3009e018c0248955002e129c3b3807d139603d40144041819e017c07389d90d36009c0278063020601244aa89b51386005c06f84e3012a1cec020872313961e3c0ac82128083051c21e804102bd017e06780f7002e039c02f817e80c301fc08184a9093a033406485fd0619017e00b81030092037c05e805f13062ba43698b33009e018c1f08acd00c21d9c1018b29029a008a030c0bd00be040c06f8ae90da62ccc027806307c22b34067849d0e3a1ca4021811a801f1634007405f81ce05c202cc2431c45015659a86d715d101464ea89b50dae2762025c0eb015100f60a88016807739840868e22806b04f40228160804b04a44bd401d803a009406c40058ada0012015c06700563852019c14b020203ec68a4031820602c2015c2f70265001e003812d0045001e20f800701d6027c03381490072012401180171386260c59a873b0e3a1ca407b816b01be119c56680430055001e01180eb025a027c5998007159a00c4087808c806304b4016c1731665001e00b8049025a260c39d871d0e522ccc36e80070292270c23386d304e601bc59a402b804604b451140298c3e05d2001c26f024e000a012c5690009008635084550d61004e0338e148007012c6dc80031999004607580de800f005c0118425166100060088001007a017479f4001802204fc0a0846b000200643aa8007002634cc6ab8d9700420afc2288dc6804301643a08d77030a039402e8081006e342401080290b3d004e003805d002200040408037004200643aa8741028204fc0a4846b002600946b38d4719e6061c02c80e505720484014c717010a0bca012c0eb029201240a0813f002205e400080190e821d5402e8081006e001c0098021052600a43a18025021225844fb8903140603e415780fd00560ae415d8ceb1abe024c04a85770bf2279c0d18a20805706146a78cfb0232023c04983350e66065a014c755002601bc14981bd009e018a009cd1d1a520ae44cc88f7017a27f2003c05d00220004040803700321d543a0813f0282012408980070ed2004c053817d00522f345e78d1f1a56090c15c86891c9100a6000814100220064003876902f203ac226802508a21a52012ca0713fe0b8c5134013822603ec00c8179005a10440388d3d01f61134149801319fa00a46d240138026286c4ff895d012a0ae467640078ed2000408980fb002200643aa814102f204fc6e48d9b18b6317469b8d59014e05f422682430d2a373433882bf15a10006008813f0282012423583cd00f60f2c0168001004a001c69a8d390056006c01880d7011500c60ff8d370a720fa410d8d230766)) (q (ReplayFast.packedGroup 4 0x5c2d9805f008a00ac09e80131346018c0858083010215c44d5801f1395000e07580108003000406680088003001400a800701d6003c0068053003a1104010800b1346272c01c80810002000a007c01501d6003a004c0eb000a00540048056801b001c00c8137001900660038005029204244e54011802a001402b400f800a0142001c0030262018a006c1070021002e00a84410019001605980050092260a002c0eb000a018457480070d1200941a38a6b004601e41404005804a05540138005086e002c3db83ff000e005421b804d00e6015400c80ff00b200aa005c005004e0094005807b14d5002e0038015086e002c02a800f00310036010814e8017001c00a80010016015400c86850056008465c803502ad002e00a8007003a0152002c027004a0554014800508221edc00d803701150016006800b002a0014019402980d2013406d8326804f0094003802700d210dc20180190b86172402a80a50071009e02680670bad00960758ae901d60d1c18e802500fe1c7c3bd80070d12015400c836f02ba01c41b38a9a804b008c22080eb003300b400ac66b000f001c048400f8042053c01c40078292011c0138029166a009c00381491385001e0138025005e013c0318019000e01a421b801507c2003c566402f804a013c031802f004e) (ReplayFast.packedGroup 1 0x292001407589b5000a000402489548003001c002800f0006000418e89c30046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25802 : (runProg 6 (evenMask 217) (s25802,get4 s25802 0) p25802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h7 h20 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s25802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3994 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1096,Z1096⟩,⟨Z1957,(R Z6358 u92 92),Z1957,Z1957⟩,Z2942⟩,⟨⟨(R Z190 u72 72),(R (R Z4406 u56 56) u120 120),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),Z5527,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2247 44),Z6606,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3067⟩,⟨⟨(R Z485 u12 12),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1489 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6971 u92 92),Z2435,Z2435⟩,Z3357⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5157 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1733,Z6016,Z1733,Z1733⟩,⟨(R Z2649 u56 56),Z7540,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3632⟩⟩,⟨⟨⟨Z35,(R Z4042 u72 72),Z35,Z35⟩,⟨Z1137,(R Z5387 u20 20),Z1137,Z1137⟩,⟨Z2031,Z6428,Z2031,Z2031⟩,Z2985⟩,⟨⟨Z282,(R (R Z4498 u56 56) u120 120),Z282,Z282⟩,⟨Z1341,Z5572,Z1341,Z1341⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z536 u12 12),(R Z4828 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z7203,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3454⟩,⟨⟨Z921,Z5213,Z921,Z921⟩,⟨(R u99 Z1811 99),Z6071,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2679 u120 120),Z7594,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1170,Z5424,Z1170,Z1170⟩,⟨(R u109 Z2115 109),Z6464,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3024⟩,⟨⟨(R u7 Z314 7),(R (R Z4679 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1381,(R (R Z5649 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u45 Z2333 45),Z6798,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3254⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4869 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1553,(R (R Z5853 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z7280,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3500⟩,⟨⟨(R Z960 u20 20),(R Z5287 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1838 44),(R Z6190 u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2759,(R Z7691 u92 92),Z2759,Z2759⟩,Z3795⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5474,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R Z2184 u108 108),(R Z6516 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3045⟩,⟨⟨(R Z379 u16 16),(R (R Z4752 u20 20) u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1417,Z5718,Z1417,Z1417⟩,⟨(R u109 Z2365 109),Z6905,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 Z708 80),(R Z5085 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z5974,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),Z7383,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3574⟩,⟨⟨Z1031,(R (R Z5319 u20 20) u103 103),Z1031,Z1031⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨Z2805,Z7846,Z2805,Z2805⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4009 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1968,Z6378,Z1968,Z1968⟩,Z2965⟩,⟨⟨(R u65 Z227 65),Z4415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R (R Z5538 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2254 44),Z6614,(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u64 (R u44 Z3071 44) 64)⟩,⟨⟨(R u76 Z496 76),(R Z4803 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1493 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6982 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5179 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨(R (R Z2653 u20 20) u56 56),Z7544,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1144,(R Z5401 u20 20),Z1144,Z1144⟩,⟨Z2037,Z6436,Z2037,Z2037⟩,Z2989⟩,⟨⟨Z293,(R (R Z4539 u56 56) u120 120),Z293,Z293⟩,⟨(R Z1354 u92 92),Z5579,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z6682,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3158⟩,⟨⟨(R u76 Z543 76),(R Z4840 u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2514 113),Z7217,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3460⟩,⟨⟨Z926,Z5230,Z926,Z926⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6082,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2713 113),Z7609,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R (R Z5439 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u44 Z2138 44),Z6476,(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3030⟩,⟨⟨(R u7 Z322 7),Z4706,(R u7 Z322 7),(R u7 Z322 7)⟩,⟨Z1401,Z5669,Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z6815,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4885 u56 56) u72 72) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z5864 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z7312,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨Z971,Z5292,Z971,Z971⟩,⟨(R u99 Z1850 99),Z6202,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2777,(R Z7706 u92 92),Z2777,Z2777⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4314,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1232,Z5480,Z1232,Z1232⟩,⟨(R Z2188 u108 108),Z6538,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3051⟩,⟨⟨Z429,(R (R Z4768 u20 20) u72 72),Z429,Z429⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z5728 u56 56) u103 103) u120 120),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2385 45),Z6912,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨Z715,(R (R Z5098 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1595 93),Z5984,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2602 113),Z7493,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3585⟩,⟨⟨Z1038,(R Z5330 u20 20),Z1038,Z1038⟩,⟨Z1936,(R Z6252 u92 92),Z1936,Z1936⟩,Z2831,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4014 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R Z5373 u20 20),Z1118,Z1118⟩,⟨Z1973,Z6402,Z1973,Z1973⟩,Z2972⟩,⟨⟨Z257,Z4450,Z257,Z257⟩,⟨Z1315,Z5554,Z1315,Z1315⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6654,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u76 Z501 76),(R Z4814 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1497 93),Z5786,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),(R Z6989 u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3413⟩,⟨⟨Z883,(R (R Z5187 u56 56) u120 120),Z883,Z883⟩,⟨Z1756,Z6050,Z1756,Z1756⟩,⟨Z2668,Z7570,Z2668,Z2668⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4158 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1148,Z1148⟩,⟨(R Z2053 u56 56),Z6444,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z2994⟩,⟨⟨(R Z297 u72 72),Z4611,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,(R (R Z5583 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z547 76),(R (R (R Z4855 u56 56) u72 72) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),(R (R (R Z5832 u56 56) u103 103) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7235,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3465⟩,⟨⟨Z932,(R Z5250 u103 103),Z932,Z932⟩,⟨Z1830,Z6090,Z1830,Z1830⟩,⟨Z2731,(R Z7638 u92 92),Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4258 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1200 u71 71),Z5457,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2156,Z6486,Z2156,Z2156⟩,Z3034⟩,⟨⟨(R u7 Z357 7),(R (R Z4718 u56 56) u120 120),(R u7 Z357 7),(R u7 Z357 7)⟩,⟨Z1406,Z5690,Z1406,Z1406⟩,⟨(R u109 Z2357 109),(R Z6831 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4899 u56 56) u72 72) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5870 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),(R Z7332 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3533⟩,⟨⟨Z1016,Z5300,Z1016,Z1016⟩,⟨Z1857,Z6214,Z1857,Z1857⟩,⟨(R Z2781 u120 120),Z7742,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3818⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4359,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5502,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u99 Z2229 99),Z6550,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u64 (R u44 Z3058 44) 64)⟩,⟨⟨(R u65 Z446 65),(R Z4783 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5735,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2395 45),(R Z6948 u92 92),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3328⟩,⟨⟨(R u7 Z742 7),(R (R Z5111 u56 56) u120 120),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u80 Z1640 80),Z5992,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2612 113),Z7507,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3594⟩,⟨⟨Z1042,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1943,Z6264,Z1943,Z1943⟩,(R (R Z2837 u103 103) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4033 u56 56) u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R (R Z5382 u20 20) u103 103),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z6412,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2978⟩,⟨⟨Z267,Z4471,Z267,Z267⟩,⟨Z1327,(R Z5561 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2307 45),Z6662,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z529,(R Z4819 u72 72),Z529,Z529⟩,⟨(R u29 Z1501 29),Z5797,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),Z7013,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3427⟩,⟨⟨(R Z906 u20 20),(R Z5196 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1762 u97 97),(R Z6058 u92 92),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2675 u120 120),(R Z7580 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4194,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1158 7),(R Z5416 u20 20),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6452 u92 92),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3009⟩,⟨⟨(R u7 Z306 7),(R Z4643 u103 103),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1368,(R Z5629 u103 103),Z1368,Z1368⟩,⟨(R u109 Z2328 109),Z6725,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨Z564,(R Z4863 u72 72),Z564,Z564⟩,⟨(R u93 Z1534 93),(R (R Z5843 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R Z7243 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3493⟩,⟨⟨Z954,(R (R Z5273 u56 56) u120 120),Z954,Z954⟩,⟨Z1834,Z6182,Z1834,Z1834⟩,⟨Z2753,Z7646,Z2753,Z2753⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4274 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1209,Z5464,Z1209,Z1209⟩,⟨Z2179,(R Z6504 u92 92),Z2179,Z2179⟩,Z3041⟩,⟨⟨Z365,Z4727,Z365,Z365⟩,⟨(R Z1410 u92 92),(R (R Z5704 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2361 109),Z6842,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z692 u16 16),(R Z5073 u20 20),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z5956,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z7347 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3547⟩,⟨⟨Z1022,(R (R Z5309 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u45 Z1873 45),Z6222,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,Z7805,Z2785,Z2785⟩,Z3847⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4374,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1260 29),Z5516,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2238 u108 108),Z6558,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u44 Z3062 44)⟩,⟨⟨Z466,(R (R Z4789 u20 20) u72 72),Z466,Z466⟩,⟨(R u93 Z1485 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6956,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3351⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5143,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6008,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7514 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3614⟩,⟨⟨(R u93 Z1077 93),(R Z5353 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,(R u113 Z2921 113),(R (R Z3986 u20 20) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1101,(R Z5360 u20 20),Z1101,Z1101⟩,⟨Z1962,Z6362,Z1962,Z1962⟩,Z2946⟩,⟨⟨Z194,(R (R Z4407 u56 56) u120 120),Z194,Z194⟩,⟨(R u93 Z1287 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2248 44),Z6608,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u76 Z486 76),(R (R Z4796 u20 20) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1490 93),Z5752,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6974,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,Z3359⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1734,Z6018,Z1734,Z1734⟩,⟨(R (R Z2650 u20 20) u56 56),Z7541,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4043 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),Z1140,Z1140⟩,⟨Z2032,Z6430,Z2032,Z2032⟩,Z2986⟩,⟨⟨Z290,(R (R Z4499 u56 56) u120 120),Z290,Z290⟩,⟨Z1343,(R (R Z5573 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2316 109),Z6678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z539 76),(R Z4829 u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1506 29),(R (R Z5807 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2510 113),(R Z7204 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩,⟨⟨Z922,(R (R Z5218 u56 56) u120 120),Z922,Z922⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z6072,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R Z2680 u120 120),Z7595,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4234,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,Z5426,Z1175,Z1175⟩,⟨(R u109 Z2121 109),Z6470,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3026⟩,⟨⟨(R u7 Z317 7),Z4683,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1383,Z5658,Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z6807 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3255⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z4872 u56 56) u72 72) u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1554 29),(R (R Z5858 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z7285,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3501⟩,⟨⟨Z967,(R (R (R Z5288 u56 56) u103 103) u120 120),Z967,Z967⟩,⟨(R u99 Z1845 99),(R Z6192 u92 92),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2768,(R Z7692 u92 92),Z2768,Z2768⟩,Z3797⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4302 u20 20),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5476,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),(R Z6520 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3046⟩,⟨⟨Z406,(R Z4758 u72 72),Z406,Z406⟩,⟨Z1420,(R (R Z5721 u56 56) u120 120),Z1420,Z1420⟩,⟨Z2382,(R Z6906 u92 92),Z2382,Z2382⟩,Z3317⟩,⟨⟨(R u80 Z711 80),(R Z5087 u20 20),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1592 93),Z5978,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z7390,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨Z1034,(R Z5320 u20 20),Z1034,Z1034⟩,⟨Z1928,Z6242,Z1928,Z1928⟩,Z2807,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z5370 u20 20),Z1111,Z1111⟩,⟨Z1969,Z6382,Z1969,Z1969⟩,Z2967⟩,⟨⟨(R Z244 u71 71),Z4418,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1307,(R Z5543 u103 103),Z1307,Z1307⟩,⟨(R u44 Z2256 44),Z6616,(R u44 Z2256 44),(R u44 Z2256 44)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u76 Z497 76),(R Z4804 u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1494 93),Z5780,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z6984 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3385⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5183 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z6036,Z1749,Z1749⟩,⟨(R (R Z2654 u20 20) u56 56),Z7552,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4126 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1145,Z1145⟩,⟨Z2039,Z6438,Z2039,Z2039⟩,Z2990⟩,⟨⟨(R Z294 u72 72),Z4551,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1355 u92 92),Z5580,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),Z6683,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u76 Z544 76),(R Z4844 u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1527 93),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z7221,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩,⟨⟨Z927,(R (R Z5231 u56 56) u120 120),Z927,Z927⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6084,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 Z2714 113),Z7625,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3738⟩⟩,⟨⟨⟨Z87,Z4250,Z87,Z87⟩,⟨(R Z1195 u71 71),Z5445,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u44 Z2150 44),Z6478,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3031⟩,⟨⟨(R u7 Z323 7),(R (R Z4711 u56 56) u120 120),(R u7 Z323 7),(R u7 Z323 7)⟩,⟨Z1402,(R Z5682 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2338 45),Z6819,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4890 u56 56) u72 72) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),(R (R Z5865 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z7315,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩,⟨⟨Z985,(R (R Z5294 u56 56) u120 120),Z985,Z985⟩,⟨(R u99 Z1851 99),Z6204,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2778,(R Z7709 u92 92),Z2778,Z2778⟩,Z3813⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4338 u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1238,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1238,Z1238⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,Z3052⟩,⟨⟨(R u65 Z434 65),(R Z4774 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5732,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2386 45),Z6922,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3323⟩,⟨⟨Z722,Z5099,Z722,Z722⟩,⟨Z1606,(R Z5986 u92 92),Z1606,Z1606⟩,⟨(R u113 Z2603 113),Z7496,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3586⟩,⟨⟨(R Z1039 u92 92),(R (R Z5332 u20 20) u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1937,Z6254,Z1937,Z1937⟩,(R (R Z2834 u103 103) u120 120),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4022 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,(R Z5375 u20 20),Z1119,Z1119⟩,⟨Z1974,Z6404,Z1974,Z1974⟩,Z2973⟩,⟨⟨Z261,(R (R Z4454 u56 56) u120 120),Z261,Z261⟩,⟨Z1321,(R (R Z5555 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z6656,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z510,(R Z4816 u72 72),Z510,Z510⟩,⟨(R u93 Z1498 93),Z5787,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2494 49),Z6993,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3417⟩,⟨⟨Z900,(R (R Z5188 u56 56) u120 120),Z900,Z900⟩,⟨(R Z1759 u97 97),Z6052,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2669,Z7573,Z2669,Z2669⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4174 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,(R (R (R Z5413 u20 20) u56 56) u120 120),Z1149,Z1149⟩,⟨(R Z2056 u56 56),(R Z6449 u92 92),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z2996⟩,⟨⟨Z298,(R (R (R Z4634 u56 56) u103 103) u120 120),Z298,Z298⟩,⟨(R Z1359 u92 92),(R (R Z5604 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z6704,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z548 76),(R Z4859 u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R Z7238 u92 92),Z2522,Z2522⟩,Z3488⟩,⟨⟨Z933,(R (R Z5254 u56 56) u120 120),Z933,Z933⟩,⟨Z1831,Z6092,Z1831,Z1831⟩,⟨Z2734,(R Z7639 u92 92),Z2734,Z2734⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4262 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z5458,Z1201,Z1201⟩,⟨Z2161,(R Z6494 u92 92),Z2161,Z2161⟩,Z3035⟩,⟨⟨(R u7 Z359 7),(R (R Z4719 u56 56) u120 120),(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R Z1407 u92 92),(R (R Z5698 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2358 109),(R Z6834 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4900 u56 56) u72 72) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5871 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z7338,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨Z1018,(R (R Z5303 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1860,Z6216,Z1860,Z1860⟩,⟨(R Z2782 u120 120),Z7756,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4363,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5503 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2231,Z6552,Z2231,Z2231⟩,(R u64 Z3059 64)⟩,⟨⟨Z455,(R (R Z4784 u20 20) u72 72),Z455,Z455⟩,⟨(R u29 Z1477 29),Z5738,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2398 45),Z6949,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩,⟨⟨(R Z747 u16 16),Z5122,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1646 80),Z5998,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7508,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3595⟩,⟨⟨(R u29 Z1044 29),(R Z5345 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1945,Z6272,Z1945,Z1945⟩,(R (R Z2838 u103 103) u120 120),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,(R Z5383 u20 20),Z1133,Z1133⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2979⟩,⟨⟨Z268,(R Z4483 u103 103),Z268,Z268⟩,⟨Z1328,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1328,Z1328⟩,⟨(R u45 Z2312 45),Z6664,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z531,(R (R (R Z4822 u56 56) u72 72) u120 120),Z531,Z531⟩,⟨(R u29 Z1502 29),(R (R Z5798 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z7029,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3430⟩,⟨⟨(R Z907 u20 20),(R Z5197 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1763 u97 97),Z6062,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2676 u120 120),(R Z7582 u92 92),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1160 7),(R Z5417 u20 20),(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6454,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3018⟩,⟨⟨(R u7 Z308 7),Z4651,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1369,(R (R Z5643 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2329,Z6769,Z2329,Z2329⟩,Z3211⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4864 u56 56) u72 72) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5847 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z7251,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3495⟩,⟨⟨(R Z957 u20 20),(R (R Z5281 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1835 44),Z6184,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2754,Z7663,Z2754,Z2754⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4282 u20 20) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1215,Z5466,Z1215,Z1215⟩,⟨Z2180,(R Z6510 u92 92),Z2180,Z2180⟩,Z3042⟩,⟨⟨Z366,Z4730,Z366,Z366⟩,⟨(R Z1411 u92 92),Z5705,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2362 109),Z6857,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z5080 u20 20) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5962,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),Z7354,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3550⟩,⟨⟨Z1025,(R Z5313 u20 20),Z1025,Z1025⟩,⟨(R u109 Z1905 109),Z6224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z7810,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4386,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1261 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2243 44),Z6560,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u64 (R u44 Z3064 44) 64)⟩,⟨⟨Z478,(R (R Z4790 u20 20) u72 72),Z478,Z478⟩,⟨(R u93 Z1486 93),Z5746,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),Z6961,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5144 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6010,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7517 u92 92),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3615⟩,⟨⟨(R u93 Z1083 93),(R Z5354 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6288,Z1950,Z1950⟩,(R u113 Z2928 113),(R (R Z3987 u20 20) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4002 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R (R Z5365 u20 20) u103 103),Z1105,Z1105⟩,⟨Z1963,Z6370,Z1963,Z1963⟩,Z2953⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4410,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1292 93),Z5535,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2250 44),Z6610,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u64 (R u44 Z3069 44) 64)⟩,⟨⟨(R u76 Z488 76),(R (R Z4798 u20 20) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1491 93),Z5754,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6977,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5173,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6020,Z1735,Z1735⟩,⟨(R (R Z2651 u20 20) u56 56),Z7542,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4046 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1142,Z1142⟩,⟨Z2034,Z6432,Z2034,Z2034⟩,Z2987⟩,⟨⟨Z291,Z4503,Z291,Z291⟩,⟨Z1352,(R (R Z5577 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u109 Z2317 109),Z6680,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4834 u56 56) u72 72) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1508 29),(R (R Z5811 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z7207,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3456⟩,⟨⟨Z923,Z5219,Z923,Z923⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6078,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u49 Z2682 49),Z7607,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4238 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1179,(R (R Z5427 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u109 Z2122 109),Z6472,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3028⟩,⟨⟨(R u7 Z320 7),(R (R Z4694 u56 56) u120 120),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1386,(R (R Z5659 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u45 Z2335 45),Z6808,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z618,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z618,Z618⟩,⟨(R u29 Z1555 29),(R (R Z5859 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z7308,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3503⟩,⟨⟨Z969,(R Z5289 u103 103),Z969,Z969⟩,⟨(R u99 Z1847 99),Z6194,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2769,(R Z7694 u92 92),Z2769,Z2769⟩,Z3799⟩⟩,⟨⟨⟨Z141,(R Z4306 u20 20),Z141,Z141⟩,⟨Z1228,Z5478,Z1228,Z1228⟩,⟨(R Z2186 u108 108),(R Z6524 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3047⟩,⟨⟨(R u1 Z408 1),(R Z4761 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1426,(R Z5725 u103 103),Z1426,Z1426⟩,⟨(R u45 Z2383 45),Z6909,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3318⟩,⟨⟨(R u80 Z712 80),Z5093,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1593 93),Z5980,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7489,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3581⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1931,Z6244,Z1931,Z1931⟩,(R Z2810 u56 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4011 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z5371 u20 20),Z1114,Z1114⟩,⟨Z1971,Z6386,Z1971,Z1971⟩,Z2969⟩,⟨⟨Z247,Z4419,Z247,Z247⟩,⟨Z1309,Z5544,Z1309,Z1309⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6620,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3080⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1495 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R Z6986 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5184,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z6038,Z1751,Z1751⟩,⟨Z2662,Z7559,Z2662,Z2662⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1146,Z1146⟩,⟨Z2045,Z6440,Z2045,Z2045⟩,Z2991⟩,⟨⟨(R Z295 u72 72),(R Z4590 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1356 u92 92),(R (R Z5581 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3183⟩,⟨⟨(R u76 Z545 76),(R (R (R Z4845 u56 56) u72 72) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1528 93),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z7227 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩,⟨⟨Z930,Z5232,Z930,Z930⟩,⟨Z1818,Z6086,Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z7633 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3739⟩⟩,⟨⟨⟨Z88,Z4251,Z88,Z88⟩,⟨Z1196,(R (R Z5450 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u44 Z2151 44),Z6482,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3032⟩,⟨⟨(R u7 Z354 7),(R (R Z4714 u56 56) u120 120),(R u7 Z354 7),(R u7 Z354 7)⟩,⟨Z1403,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z6823,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4894 u56 56) u72 72) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5868,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z7320,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩,⟨⟨Z986,Z5295,Z986,Z986⟩,⟨(R u99 Z1854 99),Z6210,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2779,(R Z7721 u92 92),Z2779,Z2779⟩,Z3814⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4354 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z5490 u56 56) u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2199 44),Z6546,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3054⟩,⟨⟨(R u65 Z440 65),(R Z4775 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5733,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2393 45),Z6924,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3324⟩,⟨⟨Z724,Z5108,Z724,Z724⟩,⟨(R u64 Z1624 64),(R Z5988 u92 92),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R Z7501 u92 92),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3589⟩,⟨⟨(R Z1040 u92 92),(R Z5333 u20 20),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1939,Z6256,Z1939,Z1939⟩,(R Z2835 u120 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1121,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1121,Z1121⟩,⟨Z1975,(R Z6408 u92 92),Z1975,Z1975⟩,Z2975⟩,⟨⟨Z262,(R (R Z4455 u56 56) u120 120),Z262,Z262⟩,⟨Z1322,(R Z5559 u103 103),Z1322,Z1322⟩,⟨(R u45 Z2299 45),Z6658,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨Z512,(R Z4817 u72 72),Z512,Z512⟩,⟨(R u93 Z1499 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z6995,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3422⟩,⟨⟨Z901,(R (R Z5189 u56 56) u120 120),Z901,Z901⟩,⟨(R Z1760 u97 97),Z6054,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2670,Z7576,Z2670,Z2670⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4175 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1154 7),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2067,(R Z6450 u92 92),Z2067,Z2067⟩,Z2999⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R Z5627 u103 103),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R Z6720 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z554,(R (R Z4860 u72 72) u103 103),Z554,Z554⟩,⟨(R u93 Z1532 93),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),(R Z7240 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3489⟩,⟨⟨Z934,(R (R Z5264 u56 56) u120 120),Z934,Z934⟩,⟨(R u44 Z1832 44),Z6096,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2742,(R Z7640 u92 92),Z2742,Z2742⟩,Z3765⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4266 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5459,Z1203,Z1203⟩,⟨Z2170,(R Z6496 u92 92),Z2170,Z2170⟩,Z3037⟩,⟨⟨(R u7 Z360 7),Z4722,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨(R Z1408 u92 92),(R (R Z5702 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2359 109),(R Z6836 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3270 64)⟩,⟨⟨Z671,(R (R Z5069 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1569 29),Z5935,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z7341,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3545⟩,⟨⟨Z1019,(R (R Z5307 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1863,Z6218,Z1863,Z1863⟩,⟨(R Z2783 u120 120),Z7760,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4367,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1254,(R (R Z5504 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u99 Z2232 99),Z6554,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u44 Z3060 44)⟩,⟨⟨Z459,(R (R Z4785 u20 20) u72 72),Z459,Z459⟩,⟨(R u29 Z1483 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6951,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩,⟨⟨(R Z776 u71 71),Z5133,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1654 u92 92) u128 128),Z6000,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2614 113),Z7509,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3596⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,Z6274,Z1946,Z1946⟩,(R Z2839 u103 103),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z5385 u20 20),Z1134,Z1134⟩,⟨(R Z1998 u35 35),Z6420,(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2983⟩,⟨⟨Z270,Z4491,Z270,Z270⟩,⟨Z1330,Z5567,Z1330,Z1330⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z533 u12 12),(R Z4825 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1503 29),Z5799,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z7178,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3451⟩,⟨⟨Z908,(R (R (R Z5204 u20 20) u56 56) u120 120),Z908,Z908⟩,⟨(R u99 Z1799 99),Z6064,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2677 u120 120),Z7589,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1165 7),Z5421,(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨(R u45 Z2084 45),Z6456,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3022⟩,⟨⟨(R u7 Z309 7),(R (R Z4659 u56 56) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1370,(R (R Z5647 u56 56) u120 120),Z1370,Z1370⟩,⟨(R u45 Z2330 45),Z6776,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u76 Z593 76),(R Z4865 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1536 93),(R (R Z5848 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2527 49),Z7266,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩,⟨⟨(R Z958 u20 20),Z5282,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1836 44),Z6186,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2756 u56 56),Z7676,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3793⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4294 u20 20),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1222 u20 20),(R (R Z5469 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2182,(R Z6512 u92 92),Z2182,Z2182⟩,Z3043⟩,⟨⟨Z369,Z4731,Z369,Z369⟩,⟨Z1412,Z5706,Z1412,Z1412⟩,⟨(R u109 Z2363 109),Z6876,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R Z695 u16 16),(R Z5081 u20 20),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5966,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z7356,Z2575,Z2575⟩,Z3566⟩,⟨⟨Z1027,(R Z5314 u20 20),Z1027,Z1027⟩,⟨(R u109 Z1906 109),Z6226,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z7835,Z2787,Z2787⟩,Z3854⟩⟩,⟨⟨⟨Z183,Z4394,Z183,Z183⟩,⟨(R u29 Z1266 29),Z5522,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2244 44),Z6562,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z482 u12 12),(R (R (R Z4791 u20 20) u72 72) u103 103),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),Z6963,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3353⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5150,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨Z2628,Z7523,Z2628,Z2628⟩,Z3616⟩,⟨⟨Z1091,(R (R Z5355 u20 20) u103 103),Z1091,Z1091⟩,⟨Z1951,Z6350,Z1951,Z1951⟩,(R u113 Z2933 113),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4003 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1107,(R Z5366 u20 20),Z1107,Z1107⟩,⟨Z1966,Z6372,Z1966,Z1966⟩,Z2962⟩,⟨⟨(R u65 Z226 65),Z4414,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),Z5537,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2253 44),Z6612,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u76 Z489 76),(R Z4799 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u80 Z2476 80),Z6979,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5174 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z6024,Z1736,Z1736⟩,⟨(R Z2652 u20 20),Z7543,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1143,(R Z5400 u20 20),Z1143,Z1143⟩,⟨Z2035,Z6434,Z2035,Z2035⟩,Z2988⟩,⟨⟨Z292,(R (R Z4538 u56 56) u120 120),Z292,Z292⟩,⟨Z1353,Z5578,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6681,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z542 76),(R Z4835 u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1509 29),(R (R Z5813 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z7209,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3458⟩,⟨⟨Z924,(R Z5227 u103 103),Z924,Z924⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6080,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 Z2708 113),Z7608,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4239 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,Z5434,Z1181,Z1181⟩,⟨Z2136,Z6474,Z2136,Z2136⟩,Z3029⟩,⟨⟨(R u7 Z321 7),Z4702,(R u7 Z321 7),(R u7 Z321 7)⟩,⟨Z1400,Z5666,Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z6813,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4882 u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5863 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z7310,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩,⟨⟨Z970,(R Z5291 u103 103),Z970,Z970⟩,⟨(R u99 Z1848 99),Z6196,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2770,(R Z7695 u92 92),Z2770,Z2770⟩,Z3800⟩⟩,⟨⟨⟨Z154,(R Z4310 u20 20),Z154,Z154⟩,⟨Z1229,Z5479,Z1229,Z1229⟩,⟨Z2187,(R Z6528 u92 92),Z2187,Z2187⟩,Z3049⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4764 u56 56) u72 72) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5726 u103 103),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2384 45),Z6911,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3319⟩,⟨⟨Z714,Z5097,Z714,Z714⟩,⟨(R u93 Z1594 93),Z5982,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2590 49),Z7491,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3582⟩,⟨⟨(R Z1037 u92 92),(R Z5324 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1934,Z6248,Z1934,Z1934⟩,Z2828,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4013 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,(R Z5372 u20 20),Z1116,Z1116⟩,⟨Z1972,Z6390,Z1972,Z1972⟩,Z2970⟩,⟨⟨Z249,Z4422,Z249,Z249⟩,⟨Z1310,(R (R Z5547 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6624,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨(R u76 Z500 76),(R Z4811 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1496 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R Z6987 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3401⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5186,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨Z2663,(R Z7567 u92 92),Z2663,Z2663⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4142,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,(R Z5411 u20 20),Z1147,Z1147⟩,⟨Z2048,Z6442,Z2048,Z2048⟩,Z2993⟩,⟨⟨(R Z296 u72 72),(R (R Z4607 u56 56) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1357 u92 92),(R (R Z5582 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3202⟩,⟨⟨(R u76 Z546 76),(R Z4849 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1529 93),(R Z5829 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),Z7233,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3464⟩,⟨⟨Z931,(R (R Z5243 u56 56) u120 120),Z931,Z931⟩,⟨(R u44 Z1829 44),Z6088,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2720 113),(R Z7637 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4254 u20 20),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1198 u71 71),Z5451,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u44 Z2152 44),Z6484,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3033⟩,⟨⟨(R u7 Z356 7),(R (R Z4715 u56 56) u120 120),(R u7 Z356 7),(R u7 Z356 7)⟩,⟨Z1404,(R (R Z5689 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2356 109),(R Z6829 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4898 u56 56) u72 72) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5869 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z7322,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩,⟨⟨Z988,(R (R Z5299 u56 56) u120 120),Z988,Z988⟩,⟨Z1856,Z6212,Z1856,Z1856⟩,⟨Z2780,(R Z7725 u92 92),Z2780,Z2780⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4355 u56 56) u120 120),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5499 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2215 u35 35),Z6548,(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3056⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4780 u56 56) u72 72) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),(R (R Z5734 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),Z6927,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩,⟨⟨(R u7 Z741 7),Z5110,(R u7 Z741 7),(R u7 Z741 7)⟩,⟨(R Z1627 u16 16),Z5990,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2605 113),Z7504,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3591⟩,⟨⟨(R Z1041 u92 92),(R Z5334 u20 20),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1940,Z6262,Z1940,Z1940⟩,(R (R Z2836 u103 103) u120 120),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1122,(R Z5379 u20 20),Z1122,Z1122⟩,⟨Z1976,Z6410,Z1976,Z1976⟩,Z2976⟩,⟨⟨Z263,Z4459,Z263,Z263⟩,⟨Z1323,(R Z5560 u103 103),Z1323,Z1323⟩,⟨(R u45 Z2300 45),Z6660,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z524,(R (R Z4818 u72 72) u103 103),Z524,Z524⟩,⟨Z1500,(R Z5793 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2496 49),Z7010,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3424⟩,⟨⟨(R Z904 u20 20),(R Z5194 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1761 u97 97),Z6055,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2674,(R Z7578 u92 92),Z2674,Z2674⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4190 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1155,(R Z5415 u20 20),Z1155,Z1155⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z6451 u92 92),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3006⟩,⟨⟨(R u7 Z303 7),(R Z4639 u103 103),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1362,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6723,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z557,(R Z4861 u72 72),Z557,Z557⟩,⟨(R u93 Z1533 93),(R (R Z5839 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),(R Z7242 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3491⟩,⟨⟨Z936,Z5267,Z936,Z936⟩,⟨(R u44 Z1833 44),Z6178,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2743,(R Z7641 u92 92),Z2743,Z2743⟩,Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4270 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1204,(R (R Z5460 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2171,(R Z6502 u92 92),Z2171,Z2171⟩,Z3038⟩,⟨⟨(R u7 Z363 7),Z4723,(R u7 Z363 7),(R u7 Z363 7)⟩,⟨(R Z1409 u92 92),(R (R Z5703 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2360 109),Z6840,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3271 64)⟩,⟨⟨Z688,Z5072,Z688,Z688⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),(R Z7343 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3546⟩,⟨⟨Z1021,(R (R Z5308 u56 56) u120 120),Z1021,Z1021⟩,⟨(R Z1870 u108 108),Z6220,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2784 u120 120),Z7761,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3843⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4370,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u29 Z1255 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2235 99),Z6556,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3061⟩,⟨⟨Z465,(R (R Z4787 u20 20) u72 72),Z465,Z465⟩,⟨(R u93 Z1484 93),Z5740,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6954,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z5134 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6006,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7512 u92 92),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3613⟩,⟨⟨(R u93 Z1076 93),(R Z5349 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,Z6280,Z1947,Z1947⟩,(R u49 Z2895 49),(R (R Z3985 u20 20) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4038 u72 72),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1135,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,Z2984⟩,⟨⟨Z281,Z4494,Z281,Z281⟩,⟨Z1332,(R (R Z5568 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z534 u12 12),(R Z4827 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1504 29),Z5800,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z7182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3452⟩,⟨⟨Z920,(R Z5205 u20 20),Z920,Z920⟩,⟨(R u99 Z1800 99),Z6070,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2678,Z7591,Z2678,Z2678⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1167 7),Z5422,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u109 Z2110 109),Z6462,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3023⟩,⟨⟨(R u7 Z310 7),Z4663,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1380,(R (R Z5648 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2331 45),Z6793,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3237⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4868 u72 72) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1552,(R (R Z5849 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u49 Z2528 49),Z7278,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨(R Z959 u20 20),Z5284,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,Z6187,Z1837,Z1837⟩,⟨(R Z2757 u56 56),Z7680,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4297 u20 20) u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5473 u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2183 u108 108),(R Z6514 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3044⟩,⟨⟨Z372,(R Z4751 u72 72),Z372,Z372⟩,⟨Z1414,(R (R Z5713 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2364 109),Z6903,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3280 64)⟩,⟨⟨Z696,(R (R (R Z5084 u20 20) u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1590 93),Z5968,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z7360,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨Z1028,(R Z5318 u20 20),Z1028,Z1028⟩,⟨(R (R Z1920 u97 97) u103 103),Z6228,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2802,Z7844,Z2802,Z2802⟩,Z3855⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4402,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1281 93),(R Z5524 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2245 44),Z6564,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z483 u12 12),(R (R Z4792 u20 20) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R (R Z5748 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z6966,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3355⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5156,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1723,Z6014,Z1723,Z1723⟩,⟨Z2642,Z7525,Z2642,Z2642⟩,Z3620⟩,⟨⟨Z1095,(R Z5356 u20 20),Z1095,Z1095⟩,⟨Z1954,Z6354,Z1954,Z1954⟩,(R u113 Z2934 113),(R Z3991 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25802 ok25802)
