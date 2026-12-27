import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s14392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130494776001740822) (lf 57349) (lf 57349)) (lf 103915996881045) (lf 7047258149) (lf 123158389719136)) (node (node (lf 95117487743115) (lf 140754334302278) (lf 95117487743115) (lf 95117487743115)) (lf 4228243487) (lf 17114718439) (lf 1008906381753581622)) (node (node (lf 12282224791) (lf 81370840498196) (lf 12282224791) (lf 12282224791)) (lf 48933166948361) (lf 2089211) (lf 7527091322972686172188)) (node (lf 8486322024707295297670) (lf 134154714497220) (lf 3326247) (lf 9298059832039456702516))) (node (node (node (lf 2483200005) (lf 137999715860516) (lf 2483200005) (lf 2483200005)) (lf 100617327796375) (lf 7047274567) (lf 963886881576763476)) (node (node (lf 7527046286980976582788) (lf 17181925480) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 581699) (lf 7986913395) (lf 963882480107700300)) (node (node (lf 1269899) (lf 891803991590617126) (lf 1269899) (lf 1269899)) (lf 13758980235) (lf 9445881521099733975230) (lf 9298077833243826683932)) (node (lf 1417261) (lf 1108007568553951382) (lf 3178821) (lf 9298167925027583557696))) (node (node (node (lf 4764917767) (lf 138001997414456) (lf 4764917767) (lf 4764917767)) (lf 1564851) (lf 197919140266056) (lf 774706006990356510)) (node (node (lf 936828446616682632) (lf 74773770731528) (lf 936828446616682632) (lf 936828446616682632)) (lf 7822338331541218279556) (lf 16980549813) (lf 6346391615862070296604)) (node (node (lf 1843393) (lf 1153030369411907652) (lf 1843393) (lf 1843393)) (lf 1062963875027697804) (lf 2105569) (lf 7084360466799689891884)) (node (lf 7449468967) (lf 1126021966727823514) (lf 3342691) (lf 137997836550152))) (node (node (node (lf 1122439) (lf 1130533261996294212) (lf 1122439) (lf 1122439)) (lf 12953559221) (lf 15906676941) (lf 1135001673762045996)) (node (node (lf 12147925125) (lf 891789697939456012) (lf 12147925125) (lf 12147925125)) (lf 1035945575395639430) (lf 17114783927) (lf 9371720694350722990108)) (node (node (lf 15369347237) (lf 1071965570348023878) (lf 15369347237) (lf 15369347237)) (lf 15101206673) (lf 3277079) (lf 8264952088618760306734)) (node (lf 7717969971) (lf 1843297) (lf 3277175) (lf 137998105247756)))) (node (node (node (node (lf 1204357) (lf 1130517865746268182) (lf 1204357) (lf 1204357)) (lf 1098981675319574692) (lf 7852564549) (lf 918820090991370268)) (node (node (lf 86321394720901) (lf 1130537660848177232) (lf 86321394720901) (lf 86321394720901)) (lf 12953575599) (lf 140203773452463) (lf 105562780581952)) (node (node (lf 14429905047) (lf 891795196571336726) (lf 14429905047) (lf 14429905047)) (lf 57729796874249) (lf 1711436585663037500) (lf 7527136358968959959068)) (node (lf 11141415048) (lf 1761367) (lf 3359031) (lf 8265006136212335362102))) (node (node (node (lf 11074084997) (lf 1130537657895387172) (lf 11074084997) (lf 11074084997)) (lf 1107989974220161190) (lf 7986798663) (lf 1008923977362178134)) (node (node (lf 96216999387271) (lf 1152998479547695112) (lf 96216999387271) (lf 96216999387271)) (lf 1728707) (lf 16577880275) (lf 117657408553038)) (node (node (lf 157234323775510) (lf 891820483057057848) (lf 157234323775510) (lf 157234323775510)) (lf 59928820162629) (lf 17249067261) (lf 9298113862040845713436)) (node (lf 7315234829) (lf 48934106603593) (lf 3162439) (lf 9298167929425630068808))) (node (node (node (lf 13355786375) (lf 138004682096696) (lf 13355786375) (lf 13355786375)) (lf 2056371) (lf 15906726091) (lf 954849992085504030)) (node (node (lf 14161207443) (lf 7305550241306580729868) (lf 14161207443) (lf 14161207443)) (lf 1630279) (lf 139104664461525) (lf 7526983236581629083676)) (node (node (lf 1351843) (lf 107759119564868) (lf 1351843) (lf 1351843)) (lf 44535523106831) (lf 3260675) (lf 7379517379178834346028)) (node (lf 131403384971431) (lf 794653) (lf 3260777) (lf 1130517864806744072))) (node (node (node (lf 1187977) (lf 140754334285892) (lf 1187977) (lf 1187977)) (lf 12685058205) (lf 15906480301) (lf 918829991159496750)) (node (node (lf 117110136348821) (lf 76972793987084) (lf 117110136348821) (lf 117110136348821)) (lf 57729259987013) (lf 140204310421719) (lf 7379481341585722294300)) (node (node (lf 8412526040113556504708) (lf 1098987168515031110) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14295916691) (lf 3490079) (lf 8264961095818015064110)) (node (lf 12282388627) (lf 17248821471) (lf 3391869) (lf 137998239596558)))) (node (node (node (node (lf 1597575) (lf 1130534358420930582) (lf 1597575) (lf 1597575)) (lf 31339772698647) (lf 15906676933) (lf 1134992876326379548)) (node (node (lf 95118293049477) (lf 138005084799064) (lf 95118293049477) (lf 95118293049477)) (lf 17114325175) (lf 17248936145) (lf 1135012668878323776)) (node (node (lf 1237141) (lf 882795692824231972) (lf 1237141) (lf 1237141)) (lf 114912455614601) (lf 1153060609606975676) (lf 9371810766343270563868)) (node (lf 3020251147) (lf 65426780905495) (lf 3359035) (lf 918839882334961728))) (node (node (node (lf 11074183301) (lf 1130511269750145062) (lf 11074183301) (lf 11074183301)) (lf 35737953558581) (lf 16040911047) (lf 900805697045331996)) (node (node (lf 783705509597364358) (lf 882780300735184904) (lf 783705509597364358) (lf 783705509597364358)) (lf 97926681115943860034904130) (lf 2007157) (lf 1008922874427998292)) (node (node (lf 1302685) (lf 108858631045176) (lf 1302685) (lf 1302685)) (lf 130305886871749) (lf 17249067233) (lf 9372080982320913285148)) (node (lf 846771849111306380) (lf 1549287205854937160) (lf 3211609) (lf 9371954907919625748556))) (node (node (node (lf 11208417415) (lf 891820488761327684) (lf 11208417415) (lf 11208417415)) (lf 4362575925) (lf 68726792478765) (lf 783720902826508332)) (node (node (lf 10537312403) (lf 1153011673955860492) (lf 10537312403) (lf 10537312403)) (lf 98531217785703672605851654) (lf 69826975260727) (lf 6641602571436743295004)) (node (node (lf 1351717) (lf 1062957271447568452) (lf 1351717) (lf 1351717)) (lf 53331750412361) (lf 3350935) (lf 7527172396562072010796)) (node (lf 855780147877691534) (lf 1024077) (lf 3244397) (lf 137997836943368))) (node (node (node (lf 9597722763) (lf 138001997561926) (lf 9597722763) (lf 9597722763)) (lf 16980091037) (lf 139104127393965) (lf 1144009972528431150)) (node (node (lf 30238650327059) (lf 882783598196326414) (lf 30238650327059) (lf 30238650327059)) (lf 44535120453641) (lf 17249001717) (lf 9297942725255005323292)) (node (node (lf 10847144907794593103878) (lf 129749620686936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1744981) (lf 3260709) (lf 8265096203806836424750)) (node (lf 1482805) (lf 106994141370981130044981282) (lf 3441023) (lf 1130512368053829652)))) (node (node (node (node (lf 2483101701) (lf 137999715598372) (lf 2483101701) (lf 2483101701)) (lf 93694038668630720082395158) (lf 15369543845) (lf 1008916280780783688)) (node (node (lf 7526974222789667537028) (lf 138004547862632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 9371810785588483047582) (lf 15973843152) (lf 1008916277358231624)) (node (node (lf 10067542152) (lf 90166933520420) (lf 10067542152) (lf 10067542152)) (lf 110514207752328) (lf 210015244632126) (lf 9371846795140289593372)) (node (lf 15772000427) (lf 122609976533143) (lf 3375425) (lf 9371864829330008408128))) (node (node (node (lf 1543626759) (lf 1130537658029604902) (lf 1543626759) (lf 1543626759)) (lf 1548467) (lf 15503777959) (lf 963856091828633628)) (node (node (lf 79724190736521) (lf 891787499989942280) (lf 79724190736521) (lf 79724190736521)) (lf 117111747322053) (lf 139104664576213) (lf 1144031962760986710)) (node (node (lf 1581213) (lf 891820484265033796) (lf 1581213) (lf 1581213)) (lf 130306155323533) (lf 17249050849) (lf 7527136360068471586846)) (node (lf 1062952877763625100) (lf 2056415) (lf 3514795) (lf 1130481580922486792))) (node (node (node (lf 1188989884648439812) (lf 107762542116932) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4094074925) (lf 15906726093) (lf 94567664304172)) (node (node (lf 117110136283283) (lf 7305793435686459179020) (lf 117110136283283) (lf 117110136283283)) (lf 1035945575462789314) (lf 16577880279) (lf 774704903049543708)) (node (node (lf 10773348923200854310916) (lf 936857581124190278) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14027432081) (lf 3293449) (lf 8265096202707324796972)) (node (lf 1071961176664227982) (lf 17114603743) (lf 3285391) (lf 1130538755527983112))) (node (node (node (lf 7453250302387237781643) (lf 1130534361642156102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8523358271) (lf 69826438094895) (lf 1135006071808557108)) (node (node (lf 10671546515) (lf 882786897804951572) (lf 10671546515) (lf 10671546515)) (lf 48933703852101) (lf 2015476) (lf 7896017197248293535772)) (node (lf 15503581351) (lf 64327135043605) (lf 3211559) (lf 7379517383576880857140)) (node (lf 64324987297813) (lf 1876069) (lf 109964250185800) (lf 1130537656821645332))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 137998776074262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134702859460773) (lf 7852630117) (lf 138548129792035)) (node (node (lf 112709673787531) (lf 114359611883600) (lf 112709673787531) (lf 112709673787531)) (lf 8523341871) (lf 16040911023) (lf 1135007171320184886)) (node (node (lf 14429708439) (lf 7305793441184017317910) (lf 14429708439) (lf 14429708439)) (lf 57729259970569) (lf 2056435) (lf 7822239228152575868956)) (node (lf 11208532105) (lf 117112082825364) (lf 3211569) (lf 9371846808334429126708))) (node (node (node (lf 4630683653) (lf 137999715991588) (lf 4630683653) (lf 4630683653)) (lf 105015642742935) (lf 7047274535) (lf 1008922871206674499)) (node (node (lf 1171471) (lf 1130537662727225452) (lf 1171471) (lf 1171471)) (lf 1614019) (lf 16577896691) (lf 1008918476381487180)) (node (node (lf 846763051944411276) (lf 891803992664358950) (lf 846763051944411276) (lf 846763051944411276)) (lf 15772246155) (lf 9445881521099197104318) (lf 9371864809538799108124)) (node (lf 59926403964965) (lf 1108003719927611542) (lf 3195205) (lf 9371954901322555981888))) (node (node (node (lf 4765048839) (lf 16845045816) (lf 4765048839) (lf 4765048839)) (lf 1564843) (lf 197919140249672) (lf 783713206245113886)) (node (node (lf 1543675923) (lf 140746615881736) (lf 1543675923) (lf 1543675923)) (lf 8412634141899923931268) (lf 16443547861) (lf 6420178592157042720796)) (node (node (lf 1008911880251736208) (lf 936856480538820676) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1062962225558880396) (lf 2105537) (lf 7379508371979579588652)) (node (lf 7449468943) (lf 794709) (lf 3178857) (lf 882790748243132424))) (node (node (node (lf 13490004103) (lf 1130534361507938372) (lf 13490004103) (lf 13490004103)) (lf 12953559213) (lf 15906676909) (lf 1144008873016803372)) (node (node (lf 14295408773) (lf 891789699013197836) (lf 14295408773) (lf 14295408773)) (lf 1646665) (lf 16577781975) (lf 6641611578635998052380)) (node (node (lf 12148056197) (lf 140750776631366) (lf 12148056197) (lf 12148056197)) (lf 1008921229187940496) (lf 3359007) (lf 7379517380278345973806)) (node (lf 12282405043) (lf 193520556769360) (lf 3449251) (lf 85221547245580)))) (node (node (node (node (lf 1597573) (lf 137998776336406) (lf 1597573) (lf 1597573)) (lf 1098981675319574676) (lf 7852564517) (lf 954848888547205148)) (node (node (lf 95117487743109) (lf 10402725976) (lf 95117487743109) (lf 95117487743109)) (lf 17114341567) (lf 1144045712696983726) (lf 954868683783176256)) (node (node (lf 118209782145171) (lf 82470352125974) (lf 118209782145171) (lf 118209782145171)) (lf 57730333745161) (lf 139104664527037) (lf 864776895597117468)) (node (lf 1360008) (lf 65426915254343) (lf 3408183) (lf 7896107283534492270646))) (node (node (node (lf 13221568645) (lf 1130538757407031332) (lf 13221568645) (lf 13221568645)) (lf 1107989974220161174) (lf 7986798631) (lf 1135030259721961539)) (node (node (lf 96217938911371) (lf 7305793433487435923464) (lf 96217938911371) (lf 96217938911371)) (lf 1613893) (lf 16577880243) (lf 123154966773838)) (node (node (lf 157234323775502) (lf 107758045659192) (lf 157234323775502) (lf 157234323775502)) (lf 44535388872717) (lf 141304359002305) (lf 9371900838335818137628)) (node (lf 103915460010125) (lf 53332287348809) (lf 3260743) (lf 8265096220299510841420))) (node (node (node (lf 10134610055) (lf 138005084799032) (lf 10134610055) (lf 10134610055)) (lf 2056363) (lf 16040943819) (lf 963857191340261406)) (node (node (lf 14161436819) (lf 639588118806249484) (lf 14161436819) (lf 14161436819)) (lf 47834058006599) (lf 139104664330421) (lf 7822131141761518780444)) (node (node (lf 1368227) (lf 1062957271447437380) (lf 1368227) (lf 1368227)) (lf 61028331806735) (lf 3285391) (lf 8264961094718503436332)) (node (lf 105015105872015) (lf 696397) (lf 3309929) (lf 85221278679048))) (node (node (node (lf 13490069641) (lf 936857584546742342) (lf 13490069641) (lf 13490069641)) (lf 16980091061) (lf 139104127590605) (lf 963865987433283630)) (node (node (lf 117110136283269) (lf 140746884317196) (lf 117110136283269) (lf 117110136283269)) (lf 40136939708425) (lf 135805995245751) (lf 7527055294175667142684)) (node (node (lf 1368103) (lf 140750776762438) (lf 1368103) (lf 1368103)) (lf 16309215443) (lf 3178789) (lf 8265006131814288850990)) (node (lf 16308953267) (lf 17248821457) (lf 3416479) (lf 1130493676355878932)))) (node (node (node (node (lf 1204363) (lf 1130537656955863062) (lf 1204363) (lf 1204363)) (lf 65424767508519) (lf 15906676901) (lf 1135014318951071772)) (node (node (lf 112710479093893) (lf 138005219033176) (lf 112710479093893) (lf 112710479093893)) (lf 12819226783) (lf 17248919761) (lf 1144019868133081152)) (node (node (lf 10134659209) (lf 882795693897973796) (lf 10134659209) (lf 10134659209)) (lf 114912455598217) (lf 1153060609606910140) (lf 7527172387765978988572)) (node (lf 7181017131) (lf 135804116164807) (lf 3391803) (lf 7896125303430559924288))) (node (node (node (lf 13221666949) (lf 1130512369261789222) (lf 13221666949) (lf 13221666949)) (lf 171527639580724) (lf 16040911015) (lf 918820095554846748)) (node (node (lf 783713206245908618) (lf 1153029265873731592) (lf 783713206245908618) (lf 783713206245908618)) (lf 97926681079912863791333380) (lf 16980549875) (lf 1135023663994601556)) (node (node (lf 1302673) (lf 6980042808) (lf 1302673) (lf 1302673)) (lf 112713566560397) (lf 17249067201) (lf 8264916051025648255006)) (node (lf 1062952877763674276) (lf 1549291054346960968) (lf 3277145) (lf 9298167937122211463254))) (node (node (node (lf 13355901063) (lf 1130512371275055172) (lf 13355901063) (lf 13355901063)) (lf 4362575917) (lf 68726792233005) (lf 810742500590780460)) (node (node (lf 12147925139) (lf 7305658327697637818380) (lf 12147925139) (lf 12147925139)) (lf 98531217821732469624815622) (lf 69826975031351) (lf 6715389547731715719196)) (node (node (lf 29140078338053) (lf 1071964470836527172) (lf 29140078338053) (lf 29140078338053)) (lf 123709085556937) (lf 3547567) (lf 7896125292435443646508)) (node (lf 1071961176664260774) (lf 630813) (lf 3309933) (lf 1130533257969762312))) (node (node (node (lf 13624254603) (lf 108862053875782) (lf 13624254603) (lf 13624254603)) (lf 9298023808193998979228) (lf 9298226494919463764140) (lf 954862086713409588)) (node (node (lf 30238650327047) (lf 78072305614862) (lf 30238650327047) (lf 30238650327047)) (lf 57730333745223) (lf 17181884660) (lf 7379508363183486566428)) (node (node (lf 10847144912192639614982) (lf 130849266532440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 64327403610181) (lf 3309861) (lf 8265105211006091182126)) (node (lf 31339638464533) (lf 1892581) (lf 3506559) (lf 137998642118676)))) (node (node (node (node (lf 4630585349) (lf 1130511269615927332) (lf 4630585349) (lf 4630585349)) (lf 93696104730989123407855654) (lf 1892455) (lf 1135017070347386952)) (node (node (lf 7527046280383705464964) (lf 138004682096744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1441187619047702584) (lf 140753462198480) (lf 1135017066924834888)) (node (node (lf 1286299) (lf 7305793449980110340134) (lf 1286299) (lf 1286299)) (lf 114362699792520) (lf 1720444884563640382) (lf 918820091125661724)) (node (lf 11745452171) (lf 135804116066455) (lf 3408193) (lf 8265096213702441074752))) (node (node (node (lf 2617368583) (lf 1130538757541249062) (lf 2617368583) (lf 2617368583)) (lf 1548459) (lf 197919140266084) (lf 1008892088102420508)) (node (node (lf 9731956877) (lf 1153030365385375752) (lf 9731956877) (lf 9731956877)) (lf 125908377247941) (lf 134706483601589) (lf 1135030261064368224)) (node (node (lf 1843357) (lf 891820485338775620) (lf 1843357) (lf 1843357)) (lf 130305886822541) (lf 17249050817) (lf 8265006123018195828766)) (node (lf 1433647) (lf 1728715) (lf 3539297) (lf 1130484879457419272))) (node (node (node (lf 1188989884648439812) (lf 138001863344196) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 4094074909) (lf 15906726061) (lf 954857688666898476)) (node (node (lf 10537312389) (lf 882782498684698636) (lf 10537312389) (lf 10537312389)) (lf 963880284776317062) (lf 16577880247) (lf 7822194192156302082076)) (node (node (lf 10773348927598900822020) (lf 1153035867104346182) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 15101206729) (lf 3326217) (lf 8265105209906579554348)) (node (lf 4362461229) (lf 17114587351) (lf 3342703) (lf 140754333794312))) (node (node (node (lf 1155085) (lf 1130537660177088582) (lf 1155085) (lf 1155085)) (lf 4228309039) (lf 13503516619794991923246) (lf 918834389206007862)) (node (node (lf 12282159251) (lf 891794095985967124) (lf 12282159251) (lf 12282159251)) (lf 57729796874309) (lf 2097398) (lf 9297969746852769595420)) (node (lf 15503646887) (lf 134704470319301) (lf 3227943) (lf 8265006135112823734324)) (node (lf 93091568025198314593337380) (lf 7315726437) (lf 112159850332227) (lf 1130538756333289492))))) (node (node (node (node (node (lf 1106053) (lf 1130511268676403222) (lf 1106053) (lf 1106053)) (lf 134702322458773) (lf 7315693637) (lf 138548129792067)) (node (node (lf 95118293049483) (lf 138002668650576) (lf 95118293049483) (lf 95118293049483)) (lf 8523341855) (lf 17114718383) (lf 900825488254632000)) (node (node (lf 12282159239) (lf 882787997316579350) (lf 12282159239) (lf 12282159239)) (lf 57730333810761) (lf 2056427) (lf 9297978754052024352796)) (node (lf 11141415048) (lf 134154714497172) (lf 3375413) (lf 8265060178308352278580))) (node (node (node (lf 4630814725) (lf 1130533259848810532) (lf 4630814725) (lf 4630814725)) (lf 135801968320663) (lf 7449927751) (lf 1008922877850550356)) (node (node (lf 43433863667727) (lf 140754334613612) (lf 43433863667727) (lf 43433863667727)) (lf 1630403) (lf 16443662547) (lf 1135019265948090444)) (node (node (lf 1302559) (lf 91266445148198) (lf 1302559) (lf 1302559)) (lf 1053954476615417994) (lf 9408965512754617893054) (lf 954848888547295260)) (node (lf 3020201997) (lf 1108007568553853078) (lf 3293509) (lf 9298122893429356281928))) (node (node (node (lf 9597689991) (lf 16845176888) (lf 9597689991) (lf 9597689991)) (lf 2056383) (lf 7449976939) (lf 864777999537930270)) (node (node (lf 10134659219) (lf 140746616012808) (lf 10134659219) (lf 10134659219)) (lf 8412670170696942895236) (lf 16443547829) (lf 6641539521041959993372)) (node (node (lf 303139) (lf 936856481612562500) (lf 303139) (lf 303139)) (lf 1062963875027648652) (lf 3162371) (lf 8264952087519248678956)) (node (lf 61026049777679) (lf 794701) (lf 3211625) (lf 1130511267736879112))) (node (node (node (lf 1122437) (lf 1130537660042870852) (lf 1122437) (lf 1122437)) (lf 16980123837) (lf 16980484301) (lf 810743600102408238)) (node (node (lf 14295670933) (lf 8707754992490189996044) (lf 14295670933) (lf 14295670933)) (lf 44535120453701) (lf 16577781943) (lf 6715398554930970476572)) (node (node (lf 15369412773) (lf 1062958370959196230) (lf 15369412773) (lf 15369412773)) (lf 14430150867) (lf 3408159) (lf 819750794927980590)) (node (lf 12148170899) (lf 141302345490641) (lf 3187075) (lf 137998105378828)))) (node (node (node (node (lf 1138823) (lf 137998776467478) (lf 1138823) (lf 1138823)) (lf 1098977826827436180) (lf 6778560549) (lf 1008892084880957468)) (node (node (lf 112709673787525) (lf 16845176920) (lf 112709673787525) (lf 112709673787525)) (lf 12819292335) (lf 17248936173) (lf 963875883037933632)) (node (node (lf 118209782145159) (lf 140747555405846) (lf 118209782145159) (lf 118209782145159)) (lf 114912455614661) (lf 1153060609606975724) (lf 7822284264148849655836)) (node (lf 1343624) (lf 48934106488855) (lf 3424567) (lf 8265060179407863906358))) (node (node (node (lf 11074117765) (lf 140754334023716) (lf 11074117765) (lf 11074117765)) (lf 1107986125593821334) (lf 6912794663) (lf 711654512695427100)) (node (node (lf 96217938911367) (lf 7674728314962298044424) (lf 96217938911367) (lf 96217938911367)) (lf 46734412161093) (lf 16309182643) (lf 138548129792078)) (node (node (lf 10671546511) (lf 107759119401016) (lf 10671546511) (lf 10671546511)) (lf 7315497029) (lf 2105599) (lf 9298122869240100470812)) (node (lf 130304812884133) (lf 53332287332425) (lf 3293511) (lf 8265105227498765598796))) (node (node (node (lf 11208351879) (lf 138005219033144) (lf 11208351879) (lf 11208351879)) (lf 2056347) (lf 9224444023324234301610) (lf 1008893187614048286)) (node (node (lf 7748434236364146507923) (lf 8707502790911056789516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 43435608825863) (lf 9298262528114529304756) (lf 9297870667660967264284)) (node (node (lf 1400995) (lf 1071964470836396100) (lf 1400995) (lf 1400995)) (lf 61028197523471) (lf 3293443) (lf 7379562415175108132908)) (node (lf 131404458746023) (lf 1024085) (lf 3342697) (lf 137997836812296))) (node (node (node (lf 1646729) (lf 1130517868967493702) (lf 1646729) (lf 1646729)) (lf 12684992669) (lf 139104127590573) (lf 1008901983707070510)) (node (node (lf 7822230220957683957892) (lf 140746884448268) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 48933703852103) (lf 140204310323415) (lf 7822203199355556839452)) (node (node (lf 10846928735012479320070) (lf 114356189331536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14430134419) (lf 3195173) (lf 7822320302841473335342)) (node (lf 16308920467) (lf 140752589668560) (lf 3359103) (lf 137998641856532)))) (node (node (node (node (lf 1597579) (lf 1130538756467507222) (lf 1597579) (lf 1597579)) (lf 65424767508503) (lf 16443547845) (lf 900818886352863267)) (node (node (lf 112711552966797) (lf 17181139032) (lf 112711552966797) (lf 112711552966797)) (lf 17114325167) (lf 140753462198480) (lf 918844284810657864)) (node (node (lf 1237129) (lf 891802892078989348) (lf 1237129) (lf 1237129)) (lf 114362699792580) (lf 1139548161054703804) (lf 8265042150715703230492)) (node (lf 11745468587) (lf 118211661586583) (lf 3522875) (lf 8265060184905422045248))) (node (node (node (lf 13221798021) (lf 137999850078246) (lf 13221798021) (lf 13221798021)) (lf 1414164371881738282) (lf 16577781959) (lf 85771571281948)) (node (node (lf 783713206245908614) (lf 7674737322161552801800) (lf 783713206245908614) (lf 783713206245908614)) (lf 97926681115941660810297348) (lf 16443662549) (lf 1008923973939626070)) (node (node (lf 1843359) (lf 17180590136) (lf 1843359) (lf 1843359)) (lf 130305886871693) (lf 141304358772929) (lf 8264925058224903012382)) (node (lf 1062944631225090188) (lf 1827027) (lf 3318163) (lf 9372081019704308629600))) (node (node (node (lf 13356032135) (lf 936856485035114564) (lf 13356032135) (lf 13356032135)) (lf 4362575901) (lf 13429720636300764741676) (lf 900814493138354220)) (node (node (lf 14295408787) (lf 8707610877302113878028) (lf 14295408787) (lf 14295408787)) (lf 118210990497927) (lf 13798700558169410289718) (lf 7379472334386467536924)) (node (node (lf 55528894341157) (lf 140750642544708) (lf 55528894341157) (lf 55528894341157)) (lf 14027432137) (lf 3178761) (lf 8265060173910305767468)) (node (lf 1071952929991475342) (lf 1024029) (lf 3211631) (lf 1130534357481406472))) (node (node (node (lf 13624270987) (lf 138001997692998) (lf 13624270987) (lf 13624270987)) (lf 4362592311) (lf 1957999) (lf 963869285968166964)) (node (node (lf 47832447049751) (lf 7305793440084505690132) (lf 47832447049751) (lf 47832447049751)) (lf 48933166964745) (lf 17181884660) (lf 7527082315773431414812)) (node (node (lf 12282355879) (lf 17180721240) (lf 12282355879) (lf 12282355879)) (lf 48933972254741) (lf 3326245) (lf 9298167915131978907694)) (node (lf 64325255864357) (lf 1990885) (lf 3539327) (lf 137998642249748)))) (node (node (node (node (lf 2483134469) (lf 891802896575283236) (lf 2483134469) (lf 2483134469)) (lf 93696104730989123407855638) (lf 7449944167) (lf 954875284275494988)) (node (node (lf 7527046286980976582794) (lf 138005084799080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 140750441922748) (lf 17181819088) (lf 112159850348620)) (node (node (lf 1302683) (lf 882796792335859750) (lf 1302683) (lf 1302683)) (lf 114362699776136) (lf 9445881521099734106334) (lf 7822338307344378200092)) (node (lf 15772016811) (lf 1108007568553951430) (lf 3522881) (lf 9298113881832055013440))) (node (node (node (lf 4764852231) (lf 140754334040102) (lf 4764852231) (lf 4764852231)) (lf 1548443) (lf 1621353597059760200) (lf 1134992877669023772)) (node (node (lf 114908697059465) (lf 936823495189987336) (lf 114908697059465) (lf 114908697059465)) (lf 117111747289221) (lf 16980549861) (lf 1144037460319125600)) (node (node (lf 1581201) (lf 8707755023276515573828) (lf 1581201) (lf 1581201)) (lf 1062963875027697860) (lf 17249050849) (lf 8265060166213724373022)) (node (lf 3154468903) (lf 2056403) (lf 3162467) (lf 1130485978969063432))) (node (node (node (lf 145140366778374) (lf 107762542248004) (lf 145140366778374) (lf 145140366778374)) (lf 8389107765) (lf 130307900154029) (lf 963864887921655852)) (node (node (lf 12147990677) (lf 882782499758440460) (lf 12147990677) (lf 12147990677)) (lf 1035937878814244998) (lf 17114783975) (lf 8264916049926136627228)) (node (node (lf 12148121765) (lf 108858631192646) (lf 12148121765) (lf 12148121765)) (lf 123709085524113) (lf 3277077) (lf 9298167914032467279916)) (node (lf 167130062766124) (lf 14967038111) (lf 3162487) (lf 1130512367516958732))) (node (node (node (lf 42334217805837) (lf 1130538759688732742) (lf 42334217805837) (lf 42334217805837)) (lf 4228309023) (lf 17114718443) (lf 954863186225037366)) (node (node (lf 14429642899) (lf 891794097059708948) (lf 14429642899) (lf 14429642899)) (lf 44535120437257) (lf 2097396) (lf 9371756723147742019612)) (node (lf 100617059360903) (lf 117112149942421) (lf 3260711) (lf 9298023803242437673012)) (node (lf 99517816152213) (lf 7852597349) (lf 116557896908867) (lf 140754333892628))))) (node (node (node (node (node (lf 1138821) (lf 1130512368188047382) (lf 1138821) (lf 1138821)) (lf 846776247694688404) (lf 7315693605) (lf 900827138327379996)) (node (node (lf 112710479093899) (lf 138002668781648) (lf 112710479093899) (lf 112710479093899)) (lf 12953575607) (lf 140203773485231) (lf 918839886764146752)) (node (node (lf 14429642887) (lf 891795195497594902) (lf 14429642887) (lf 14429642887)) (lf 48933703852041) (lf 2072701) (lf 9371765730346996776988)) (node (lf 1360036) (lf 134154714382484) (lf 3391797) (lf 9298167918430513791028))) (node (node (node (lf 9463472261) (lf 1130534359360454692) (lf 9463472261) (lf 9463472261)) (lf 855784546461073558) (lf 7449927719) (lf 1135023667417153620)) (node (node (lf 96216999387275) (lf 1130537662861443182) (lf 96216999387275) (lf 96216999387275)) (lf 1663171) (lf 16443662515) (lf 1144026465202847820)) (node (node (lf 1288063580368977934) (lf 140748629147686) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1679437) (lf 17249067261) (lf 1134992876326469660)) (node (lf 7315234853) (lf 53332287348821) (lf 3342661) (lf 9371909869724328706120))) (node (node (node (lf 11208302727) (lf 138004547862584) (lf 11208302727) (lf 11208302727)) (lf 1466539) (lf 16040960235) (lf 918821195066474526)) (node (node (lf 12013707411) (lf 5534662810227242549260) (lf 12013707411) (lf 12013707411)) (lf 8412670172895966150788) (lf 16443416757) (lf 7084261378811794538524)) (node (node (lf 319523) (lf 1153035866970128452) (lf 319523) (lf 319523)) (lf 61028331806791) (lf 3187075) (lf 9297969755648862617644)) (node (lf 96218744414351) (lf 1024097) (lf 3228009) (lf 1130512367248523272))) (node (node (node (lf 13490004101) (lf 140750642962500) (lf 13490004101) (lf 13490004101)) (lf 12685058221) (lf 16980484269) (lf 864786795630952494)) (node (node (lf 99516339626117) (lf 1153030365653811212) (lf 99516339626117) (lf 99516339626117)) (lf 48933166964805) (lf 16577650871) (lf 7084333436405832597532)) (node (node (lf 15369281669) (lf 1071965570348154950) (lf 15369281669) (lf 15369281669)) (lf 16309199059) (lf 3440927) (lf 7896026214343152943150)) (node (lf 16308936883) (lf 15101321425) (lf 3219847) (lf 1130485979371716622)))) (node (node (node (node (lf 1204359) (lf 1130533258909286422) (lf 1204359) (lf 1204359)) (lf 1098981675319459988) (lf 16443613413) (lf 1008913529384468508)) (node (node (lf 112711552868493) (lf 138004547862616) (lf 112711552868493) (lf 112711552868493)) (lf 12819292319) (lf 16040960209) (lf 1008911879311720512)) (node (node (lf 7896026205551422750854) (lf 7305793448880598712356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 110514274869385) (lf 9445872513900345131196) (lf 9298023790048298139676)) (node (lf 3154485291) (lf 65426915254295) (lf 3178809) (lf 9298167919530025418806))) (node (node (node (lf 13221601413) (lf 137999849816102) (lf 13221601413) (lf 13221601413)) (lf 1107989974220062870) (lf 16577847527) (lf 783712106733486108)) (node (node (lf 711647915559436422) (lf 882780299661443080) (lf 711647915559436422) (lf 711647915559436422)) (lf 42336097181701) (lf 9224480056519836713138) (lf 963886878154211412)) (node (node (lf 8191210140077751713934) (lf 108857557303352) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 59928551661581) (lf 17249067201) (lf 9298167905236374257692)) (node (lf 130303739076749) (lf 12691792317210438565960) (lf 3342663) (lf 9298167931624653324364))) (node (node (node (lf 13355835527) (lf 17181925432) (lf 13355835527) (lf 13355835527)) (lf 9224227824150015983770) (lf 1941613) (lf 1134993977180651550)) (node (node (lf 10182981059645083369476) (lf 8707601870102859120652) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 98531217821735768226848834) (lf 2023543) (lf 6420241642551826022428)) (node (node (lf 1466531) (lf 140750642413636) (lf 1466531) (lf 1466531)) (lf 1712209) (lf 3318163) (lf 8265006130714777223212)) (node (lf 131403384938639) (lf 696349) (lf 3195245) (lf 85221278810120))) (node (node (node (lf 1138699) (lf 108862053744710) (lf 1138699) (lf 1138699)) (lf 16980091053) (lf 130307497500845) (lf 1135002773273673774)) (node (node (lf 1237015) (lf 1153051256375050252) (lf 1237015) (lf 1237015)) (lf 57729796874311) (lf 9372058511608756486326) (lf 8264925057125391384604)) (node (node (lf 10847144912193109418018) (lf 140751447720016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16309182611) (lf 3227941) (lf 7896107279136445759534)) (node (lf 8929043885775664726162) (lf 843877) (lf 3383707) (lf 1130511268542185492)))) (node (node (node (node (lf 7158066364012550996100) (lf 140754333909014) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 65424633159703) (lf 16443547813) (lf 954873085252239432)) (node (node (lf 6346382602072256233604) (lf 17181925464) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 17114325151) (lf 17181819116) (lf 954873081829687368)) (node (node (lf 1220745) (lf 891802893152731172) (lf 1220745) (lf 1220745)) (lf 936859236700815496) (lf 210015244697662) (lf 9298059818845317169180)) (node (lf 11611234443) (lf 135804653068487) (lf 3350935) (lf 9298077853035035983936))) (node (node (node (lf 4764803079) (lf 137999850209318) (lf 4764803079) (lf 4764803079)) (lf 1564861) (lf 16577781927) (lf 954848892573876252)) (node (node (lf 783713206178758790) (lf 891787498916200456) (lf 783713206178758790) (lf 783713206178758790)) (lf 97926681115943859833552900) (lf 16443662517) (lf 1135024763506229334)) (node (node (lf 1286289) (lf 7674737355146901635140) (lf 1286289) (lf 1286289)) (lf 130306155323589) (lf 2105597) (lf 9371765731446508404766)) (node (lf 1062952877763674252) (lf 1827019) (lf 3375457) (lf 1130480481410842632))) (node (node (node (lf 7305658333200028598407) (lf 1130517868833275972) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8389140541) (lf 16980484331) (lf 918828891647868972)) (node (node (lf 99516339626131) (lf 1153012773467504652) (lf 99516339626131) (lf 99516339626131)) (lf 127008023044231) (lf 17114783987) (lf 7527046286976412385308)) (node (node (lf 10773348927599370608674) (lf 936857580050448454) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 15101206733) (lf 3211529) (lf 1008900880974069804)) (node (lf 1071961176664260750) (lf 15101321431) (lf 3244399) (lf 1130537656016338952))) (node (node (node (lf 13624500363) (lf 1130533262130511942) (lf 13624500363) (lf 13624500363)) (lf 4362592287) (lf 69826438291535) (lf 1008905282241953844)) (node (node (lf 10256777044238822162438) (lf 882786896731209748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 57729259986953) (lf 17181884660) (lf 810733700068573212)) (node (lf 11745419399) (lf 64327403610133) (lf 3162407) (lf 9371954891426951331886)) (node (lf 64325255864341) (lf 8929278100447367282850) (lf 85771571191836) (lf 1130533258775068692)))) (node (node (node (node (lf 4630618117) (lf 1130512369127571492) (lf 4630618117) (lf 4630618117)) (lf 93696104730988573316399126) (lf 7986815079) (lf 1008918473160097859)) (node (node (lf 7527046286980775231620) (lf 138005219033192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 565315) (lf 17181802704) (lf 954875280852942924)) (node (node (lf 1269907) (lf 882796793409601574) (lf 1269907) (lf 1269907)) (lf 15772262603) (lf 9445881521099734106302) (lf 8265060165114212745244)) (node (lf 15771984011) (lf 999917328870719638) (lf 3547567) (lf 8265105220901695832128))) (node (node (node (lf 2617434119) (lf 138001863180344) (lf 2617434119) (lf 2617434119)) (lf 2056381) (lf 1621353597059760200) (lf 1144000076923781148)) (node (node (lf 14026940553) (lf 936823496263729160) (lf 14026940553) (lf 14026940553)) (lf 8412670172896167502018) (lf 16980549845) (lf 1144052853481914492)) (node (node (lf 1843345) (lf 8781541999571487998020) (lf 1843345) (lf 1843345)) (lf 936861435992506508) (lf 17249050817) (lf 9298167906335885885470)) (node (lf 3154436111) (lf 2056395) (lf 3309923) (lf 1130493675550572552))) (node (node (node (lf 145140366778372) (lf 138001863475268) (lf 145140366778372) (lf 145140366778372)) (lf 8389107757) (lf 16980484325) (lf 1008900884195442732)) (node (node (lf 14295474325) (lf 8707745985290935238668) (lf 14295474325) (lf 14295474325)) (lf 8486466154191170060422) (lf 17114783959) (lf 9297933718055750565916)) (node (node (lf 11611185285) (lf 1062958370959065158) (lf 11611185285) (lf 11611185285)) (lf 14027399313) (lf 3293461) (lf 9371954890327439704108)) (node (lf 3691421747) (lf 17114587295) (lf 3252619) (lf 85221547114508))) (node (node (node (lf 86321394720907) (lf 140750777180230) (lf 86321394720907) (lf 86321394720907)) (lf 8523341879) (lf 16040943791) (lf 963870385479794742)) (node (node (lf 10671546503) (lf 1153030366190682132) (lf 10671546503) (lf 10671546503)) (lf 57730333745221) (lf 2072827) (lf 7379517370382741323804)) (node (lf 127005875364007) (lf 134704470204565) (lf 3309863) (lf 7896107282434980642868)) (node (lf 134702322573477) (lf 7047258181) (lf 123154966773827) (lf 1130493676490096662))))))
set_option maxRecDepth 524288 in
private def p14392 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x27ee1bf82c68b5716cc2d545b1886226422c7c03f0b610ece1d9858e93c7036406649cf87fa10fa195c01f0655102620482b493870e3407b409980e602624d8c38307760cfa221c42d01ed110622183ef088126ae1bf82dc934b012416d4987864201e240ec81d103e0f022f2c9870bc917be21082d08bd700ec4fd45e587fe10f2195c32b1365178627e84a309f516062c089c28b5f1044161407f80fe005a2c0c5af0b0205c2001c98f000517660a489ce838b10940e2459d854616721c8c2a1072116fe02189e28b6b05144d245ad89fe26c2289c5131355055e0a2815682b705140ad42b1853e0ac215bc29f056d05b60a3816c85a70a841694171828e05c20b7c14702dd163e17f858e8a9b16d42a645938b6a16b211ac5eb046916262f785888a9317642f045458bca15121f8c5bf07e108d62c982348007152400145458a8a000a2a6c54d0005282621882d893e300f44f8422d854a08b24e2c2f51389083e152820e93ab05244ea49c98a0627224e1c0431385028608e80a0934f0a9c4d340cd823e0332257c503095d1476280851c8a43140429045238a02148a192c2a70649048e08d812282d305240b442c185460b02163c2a3058d1136282844c8a2313fc288450f89fe143a286c4ff0a1907be0a781ee825f0474097451589fe1452161c2a305850afe15182be813b140404e455d80aa15722d2c2a30b49281e1238243045103e607c8016837310dc0dc457785fe15da0dcc4a309dd06d60da823b037128161878994940701244ca458f8046163a500c0490b4710c44ca45978822168a2c0c5970b0114961ed85248aef008c2bb89870b1d26f64de843e93ff0c744ca458f853e0ffc2c749fd824a050a4eec2a113f90ad614f82b482e7051c0b945b1828e108c2d841c5828e27c40e289dc830301440a582250301156e2cb855b00b927f61c682d28be3051c2f849fb8846277a4fcc04f132127de1ff841d087927ae20f843c8b5316a42f2855500b9179e1cb89ea8b8316041f885970b8103de01f80f68bbf111423d45cf8bce173a2ebc5df0bad06a60d48405065e27ba4fac013016d176e23d85810b2e176a2c8c5ef0b2208d24f9c0c306ea008c06749df828e277a4f8c425069a0b424f1c21113c527b627380b88853010c21449db89ce0e8a162c2a3058916c610881728b470a8c01789ec885310a44ed805f828e017a1d9c5a306ea179c2d883b293df111422a49db93b616b24f6c33b05850cce19983c093d70e4c1e049e989ae0fda4e2c037085117762f285dc80bf10ac4e2405d80ba000402f49e7833a093a4f2c01b0749278e0a3842d02e527860588133016d277e0df817093bb16b44ed817088530a84214838b05a515662ac858093b716d42bf49d987f610fa3bec43f05a226d42e145f1838205c21d2c29f08120dcc15a43a387460ed41d244a780aa129a2e6c36507411676251841507ed163e1ba82b485bb0a8c2ce4217842e0b722acc5970b9a10ea1c8c42907220b4a16fc5cb00b608be2da8558845b10d402482de817308b4120822e804f009c05c85f08ac305142c742dd828e108c01f817285b30a9416c40f7828e030c108817301ee15f42ec8560841f013c16e40eb82c603ac106c20f047208323a3c5b902511d0606f838484bf1d1c3be825f0e811d1e12b825104a61d1a2afc4e10abd275e210843e93ab10640b449d386fa0f024e8c071012d273e151841902d2035c0748017010e0b1a4e6c28d044d272e074820a8be301c404d459f8296060621b81808b2b17d411a859f0b29178e2f8858d8bc616324e4c367095d271e03880ae832f05340cb8016938b084c0b949c3885a0b4615082d093830a8402182d2937f052c21983f6937b02d42e149bb909607cc3fc49b987ee140c25483c0936f095414d42b3853e0aca167c2a1059d26d62f285a882b305140ac44a58a0612924d9c29f07fe0bec15944a5894a0f022c7c1f3080200840ad457787fe0bfc21f4233828e00fc1088171046615dc2f2858e9363132c28840a182060f74097409d87be0a5c2914007813a001c05042818502029409549af86aa127a29ac4c909720fda289c50105160f6429a8521085e09942898447135126ae1ec89aa935b13fc25f85149357140429a828b0a4526a627f85110a26128c20783f6934f112c19242e180a60b821cdc50109ae14841da84ae85c30a941cd843505c1149614a8524934b10040ac455f8522147a2a7c54f0abd0dee1bd83c093470f840a149a1854a042417045258a0214924cfc43f133b15b42e245a5883200d416145758b6a16922b6c5e70ad915462a8857480f3048403c45b38bb216ca4cdc075015d0b6e15282da932b0a9416e44a7854a26520ffc1ff082e129c26649998026043a4cbc47503ad265621c82dc9327052c0c040e381aa038c00b4991854a0b822aec14b087206022a5c54b0aba033a4c7c5d90ab917462ef85d0931b13fc289498b8bce168a4c4c5a50b6a15ca28fc5010a3d261e2d185e70b8926160ca81d2930705340a7824e930306540db497f82ba099c0d845878bd6161a2dec2a705520f022cec415058902d62f28576816702cc00680b48aa7154c2ce45478a8e16f41f8497d86ca0e122f4c5eb0bd125ee2cc85638bde158a2dcc5f30ad316e42b445ed8bde17b24bcc5ed0bde16624bbc2770251) (q (ReplayFast.packedGroup 6 0x2afe1aa8abe95cb00a408c4ae3898613f2556c2750535265e1428996949709f4556421d81ea0874525812885130a2414e4ad789860fda244cad70b31121e243848895c3130427e4adf84d6132c28a4add850a04aa284c19b010e261a0d1c1a30a112b6e23a80a303a9154e1b282b9070514662a98518829b05340a581d282ff078c26284b702fd279e28289e68203078c0804a8b84d6130454540e784d2039a52ec36d0781272e26389ca94570a142b185ed14550a461488a5c95b3081c20b820a8a3717cc28d4ad78bda145a561c0e115852b461458ad0947b120428f4085810a28f400b45c78ba2171a231c10508c52b5629f829c957b0dac26c84b715792b4e0a18aa184ce2a823a3c285145e03d43a341fd83fa093a568c533053916ae02385aa959f1304566c53714d92b2e29b84fc9593131c072820c958f14dc2338a9a852f13140b2820c836b11a40da409d813a11f414b4ac582621cfa561c163041904060ba81008beb11944c645538aa617d2515c517145604a2560c3bb06852aee0968118829f053c55d49978956265c0954aa181ba29ca0ccc5050332093a07fcaa10aa503e607f80f894e7025409147418a5a157a056c3650e8102ae05680aa81cf039c53940d781ae039c00b4abf85720d124e5c269139502ae0558016957b079c257452589be149255dc1e5002d282e4c8831a9307260c505824e824f03d40934ab98ba215ba55bc02f058d2ad615c833c81d303a4091448989120fda559c06d03152ac60cc8a148aa7154c14d41b784da02540db4aaf890a125a54cc15d1532081a556c0f502512aae23f849695530ae41c3417f87ee136c0bf822889b7136c27283f6954f03741348122942706540d9447f88fe120c1fb437780420dda02cc2f500b11df6177877c941b103450645d98842284a195c2fb06550ece17f83b2806700cc2ec4a75882a29d24efc03b13bd28be13f8a2e953709ac54d4a19804a2862512c0431449279618089e486f3008c1bc43918862288a020c0410721177e1a684250386177a016c413005926f620a89bc816f0a9405b49d5806a2752552c295091205e44c24517850a145a4e6c17513992a8e1ab83ec94eb29d415f4aa18ac617b409482150a2d2a7e07484c707092a76242852d013929363f087df078128a61468a28851f131c526410182020a3c1134a9b8982143a54cc247047205740d94a3f83a6075c0388a3e952f137c27b4a9588e226324f4c295090a147a1efc4dd13d10a5e14b83df013a148424089e8805b00b40d7816895270cc41e049fb881e169a16fc01b05bd0dde1bb81f9019d26f601989fa90df0ae418e486b937a05c2288c4bf0a212146549886f10d60be44284a9395262164176885495270b9c1728882952304541d041c580860712547c025081a0562507c40d141d27de50e89f6951b0ffc15940b7823e04840a58055002d013602680b692f725ec14d48738742269219bc873066e0ba417f886e90e7214442e82f310b10cde5468872862710440158313066d2a36173888a9517149c28846558d2a18c403e8654951312cc2574a878ada171421d465180fa19422e9c03705a5169e22389be866f0cdc161455b8ab6169a2bac5d30aea0aca542c27705350b7e181803708420b7a02cc03700b1267e4cf85b48b5b09ac2d64a8382ea062a230c0e50231116622c846107ed2a06208840f070129fe29b8a5a94fb14dc1388a6d131a12cc53b4a7b8a0a112e22583c094f3066c0eb4a7788be115c1fb4a75882a26ac1628a738126048a538c3bb076e0e82537c449064929b6138851094d701a40c64a45847608dc0bb8a448487105c0b441d989be13ea0eac1d904860752534c4650679299e2988589890a1622532c0df0705298e0ba8a61940e074a2c4c2950a4516162c4858494bf0db406644ab850a1462063c4ab018d265e051899694bb13842904a5b84e2263252cc52d14af12142af45398a721304288446382fa273222dc46308b60fda52ac2790a2d290e0ae81e5040d022e1378a428103022c040801694a7078c1054a51876e0d02527c3bb0681178e2f18516949b03941c24a4b8b1a159a524c4150585291e1b480cc948b02a40e84a438a7a28ea520c365073d28fe0268016947b01840c64a3b88ce263251cc469146f023c0db459589a6077c2ca4a35850a145c2dc812a946710d416c4a3188f214622cac5950a3528be2698516945b10d450145af870a0e0401985ae945703bc267822a945305d40e84a27804a102c4c483a4944b10b40b840c7818e07ba4fac2f71439012e096804b13ea043a05dc071017602c2204c04f0b450de61bc8408943f106450f4a2387322642508c4011421288620c8035058d017602e822f0b96110250fc035058928762e5822f00b90b7e1ff82df08791df620e83470ef926ae01989aa8be3109c2f84a1b87122642205c1f50815286620682b28817102c0ad4a1781ca082a50ac31f0899284e177843c942300740d28158941f008c0f9815a82e700fc1088172941b0094174815b133a275a4c9c3f31329154607e80cc86eb0094206837503e6169c2a8815a86eb0dd415a400380460a7c061800313e517962c5821c8b0310b402181c1068e16022d5c43313250cae2f2832a86df13bc1b784ab01990b3e2d582ce93bb01044ee4a0b833a0fda246c48d07d9) (ReplayFast.packedGroup 6 0x20d210ac115030620044178249048a089c00f84410b9216cc2ee83b9077a0a7c21a883b106a0e841c7821500da1e2a14fc30f054a14142818149028e0fdc418841710720a7c41d8215094213541c78834853f140c280829f09dd0c3e15285050a0614040a4841b083e051c1fb883b1062105c2778839053f0e2441a837307610716218848a803f170c2d081830882211441b801f10ea0714214888c838b060c2e18441106e168400f8875085a010c44f829f02e215fc2c98575071207142178147061e217a0e2c837085a010c0b8857f0b2615d4125824503a6226c0e285810fd2221c05e80b3025a20341c6888c861f168428182450a0209242778227114213c444e837902261fd214fc89f030620dc28285010376070444d8229885e122a0a3c5050a060524151841907ed009e201837306520ac200fc183106e141412583bf049a0ee412283bd02920a94187885f028e227c4dc83f90826105c0b0888d0702226444e8373074a0ac400f832706521f944438027062207443f481bf0ed9051e0c1830f10be0a7c1528837108a141428182450a0209240a484cf0856084c114875107ee0fe42098417113222742508147113615242bec1bb0915152641b8213085601240b7857d0a92286c26a4147838211140a34751906e084c12582450862074c44d81c100da1d8a187c2a5106e2114282824b077e140c12683b9048a09240a48419061e26e41fb889f045210c410981d3113607043b1453993b2273c451443d8842108c419403d90ee0c4c436403b911e0c4c442400d86ae0d84248800711da00341b08357000e00ec24888a880770d841ab8007091e12441ad8a010fbe00ec01e85390ea2239446a88df08420ffc21e4751800e14e41fd88e711ae108421ec43d0b8602d451281bb138114e601e85388d2b069c0ac403d8b4a061a01dc7df06b628041b08357000e123c248803d007514e629c82e905e6236a29cc8d905fe238201eca010d2900ee1b08357000e0d6c01e84010ea200ec29c88cc8ea3235429cc1a70ea100f61ab835b007a235446688cf007616941ff88de807b0fec01e88d3119200ee01d8538807b0fec210803d087a170c4da811511962774463403d87f600f446b8539837e14e23efc35b14020d841ab8007091e12440c1869511a2001c3a881a711dd1d463a883d30da91a5647582f311cd00361b08357000e0d6c006869505ee21aa006c36106ae001c1ad8b0b161a10c42d182d9001a00141eb89a70fbe1f943f188e906022c6c46e47df86060c2c1eb88db0fc21f7c58dc2c10586274c58cc41512f92c36471830b11c12c2e1b0835706b61a5634a83d30c6121ae17a88e88513150c14442d185ca0ca420282d100020aca29cc42310d5146e141828108f215a428d426b84d614e2175c2eb161a22ea4adcb0b12b6250417c8962961b2504180896285d72c3446182eb129d2c3617382f511652c2e585894f05ca25ba585c2c905da2c2a4e0c135016515d621689c0865f0cbc00f857503512c2e4a382e712b529060d38156947f069c54742b7804a0ada4c4c3d714810ade4c482b69463150c27e4515898214522e0c3c916162c341e186370a7f119402c426584ca14fc2fa453b8a761702236c2950a3d016629b85168033006402c427d84de11b2093c27d024d0e461418a3080a7014c1c8414d829a28fa2cac27f0b2907b608f81ec915f22bc17d88c0962f26ac10349db8212276a58ac00d000a027a310c3ab075a18822a8c0d30aa126de13b89b6962710e41fb464586761912588c19f08992c3e3ce8b09915e2c24460451584d61452586c3c7079218f238bc3c707921c5a074c26901d1278e1b489e296170f241e2863295bf0c0c4a142c588ce2b7a017c02f05891e763ce894905d62572584c2e9116d1e7617b83031271189e1e383c30c4d0d1650f83448aa30db42a8471d878a0f0c34f46938cae1a1a2f1c3c707861e7210fc5e3043d19c6331867103b61a4a30ec3c9078a0f0c38e414f878a0f0c30e40d784d2053c10582090292035a046c08d002d278e0f289e28aa307942a84b07878e0f241e28720939309044e44b05878e0f143524b03950211ca394c3c707920f0c3944ab792ae25b417b88bc8c8b104455b425784aa094c12b86de8c87190c322466983ca034c06646578cd2076c32b4797878e0f143cb46438c82076c3214b0184ea086a56bc97b025503b6007800501d905f625a8ad6820b077c57b40b9820a05f405c4a0782ea281c5144aff882605a22e3c5c70f0d11b623684bd0a1d2bf60b1806503092bee0ef821d84fa0872574c40f09992b5607d8ae8942f131c50b4a7384da29ca4cbc28d132d0a1e132828715a917061328510828f051c2e0816e8433136410c4af989b2138c22d421989c611620dec1bd043126e621a89b895ef063c12c8234836f11a40db4a9584de2a522e6c4df0b992bd6131829c95e707ac11441fb83be07ea28cc2790a3107b628181ed049d2bc626783a28b8f08c43c744558b8e1152577c1490296061a115c1e904552b9e0c38ae703152bb60518a3488d711ac575c4bd0a192986143829c939b12fc27e4517897e1432142c28d02ea0a142b485f30a2e12ac267847514c10a161428add0252028c0778a29048e2732574c1e913992b9e0148242945712d44e449978ac617b45158247132d))) (q (ReplayFast.packedGroup 6 0x16d434a88e10342026a067c2a5038a0a8c49c82b1124224bc0c1891512ba15c44c7856f0ba20bec4ab840d004a258c2488493022a045c4b0895f120e23ec0d389ef03e6030c15680ce8137026c19c895e85630a941518939038a257421183ff125e045448385590b1d0aae48c81a712e1089e155822712850aae17782e51291071615182a5038a0a263ce82f506160c0449d41c585120a9415181c5053f0b9c17988b082df12fc0b7429b84c22b42144c2a505462c22109c6210c520ea431241c5915605b617f88b882930a9c15483e5078100c60a482a5054600c40e28851069e0fac10982e710fd00c60a482a5054600c41a783eb02da0b9c44041c5854a0a9c15182a9038a256c1f383c082930a9415382a3055205241a7895b07d200c442883c08383010c0e085db0be1093615282a3126e0bfc4ac4229957227ba113c2e912d9085e130828884230844300421391060fac44a416d82da225a108c211054a0a8c05f831484230a94151835f062d052610883eb02910846151894710ae21540e2420f84f20a6a0e2c3e90b7906fe09f85f882df0a8c154838082930a8c4338869028f0f9c2de40c592ba07cc010896b022a2424062854f0ae6056c203849312c90316061802113e60ddc067893b12d20dc401582dc80bb009415a405193ba200a025c1170fe1010625381c4806f045c3fa4031806200dc43882e5110900de17c82e710d900c6429885705da216a00fc44508aa017a00dc16f00360b8c253801b0062007c3e38875061621c200dc04b0062006c43a804110da00dc02889f710f101462488880803705bc01b814900b6105c025805d00362274446855b0749012e028804b006d014601b803102de052420c8050808300dc018816f0292010420b805180b6017443a404182de007c0208439028e0d3c21c805513fd0106028844f008200dc01881bf10e901460208037006205bc0a48051018a106402d821310f503160288041006e031420981bf943a14e2062c051008200dc018816f0a0a13fc0a4805b10f6214c4e7801b065617143ee898b13660c9c107887680b7141428182a516250146018816f0a0a140c0a4887511320a9421c805a808300dc01885050a06052420d81470082014443a8899054a016e20983f680a3017401b40418082012e02e885e80830fbc00d83290ab60aca01bc03102de007c282850302921f443e382a50872051c1fb83f90826105c3e987d7088217144c587c50f9a0dcc19682b0806305bc00f85050a060ee41de82c9006e1f4421080410f9a11042e189b513ba1ef401887c5054610640a389bf02f205ec21b87d5073a27c402587b88063007c01b816f0fa210843e685770f7600c402d87c9008211042e189b513ba1ef402881490fb6124c3e987cd0fa2108422085c3136a27743de85770f7603143e482c905560c641ff84ff09221f544f8832f0f721edc03880170c3615041e3861880b705bc00f80370fa20ffc02084210bb20cac2e285c30f6e262c4da81bf0faa0844168805b08261f4a108c4330a0a14041a4848b039e1ee202dc4210a0a13fc2f782d100021f4c02d8a8c837f007c01b87d107fe17642e189b50b8a262c210832b0f6e010428284ff068e1df416880010fa60844546405b835e089a020c01f006e1f4417987cc806f085c0df85a9042e05bc01b8147086e227c2828503054610644df889b02f605e420d85d313e201041c487e90096203201bc037042e217c00d805b0aaa26d42ab898b111a27944e2889d113e13c44504227864e11ca10bc2f713ea110210ac5030a0210dc11284ee842728744e74211864e104c107c1af08e50716282824b048a1404218840903a2122a0dfc2f5111905be00f818a82db0fac442405f87f610ea013c88d05ee1f3200fc183003e0b8c013811500be28b41248245044e0b8c014824b0a060ee428083bd087a0e7c05a84ef08320b0c21781d302e605b4419880710f221c410881c1060a1d9c436835707561da20b6c2f305de20d401d816d02dd05ce42182f3108105be02185bf0be2204202fc115004e007c0c1816f087a0b8c05a805f10e2287c4208833100e21f41c780f70fe20dfc27c416f822a007c17183b9077a21ca02fc2f305de20d442188930076010c02f816d87f6156205ac0b505d20bcc42d40b590e20bfc42940458626228a013c115030620dc422880d004e21d42168117111a270c3fa4027830620dc00f82e3022a009c0e081bf113610243f44027906e211440682e3004e102444d8427022e22343fa80f707120e3c116889e804f20dc422880d04220924122822705c6092c0e880451136009c08b87f5016a109c07b8389045902d644683b9077a22841f5876907420eac3b340458a0a14040e24027910e1fa444d834b0ec9007e0c18027003e02d44228837008a045440640458a0a140401f8173042217c420d816d0afa226a013c01f016a060c28282450a02092422085c5131604541138215084617ac10b8503077214041de88030fce202c022816f102a009c403839f008613bc2f8842f1021009e28283bf049a0ee40a482a5086a26e40a38413082e20144078813004e2024188820e82df202c1dc83bd099e084c21483a102de201c0e085b11021085e01f8173042e05c42f88849109a06ec11442158306045400f89b51002085421e883313ba) (q (ReplayFast.packedGroup 6 0xc012885b094e006c41084010a0613fc4388a0d13ae07c403885c5131615b402e8a8f06e21334207803b834e223a012c0270006022401e80410802009441f88530842275c2e285c30b9615b44da822f0ac2277400c87ef100a044c3e24025804a2104210840105be275c2bb87c10b861fb408989b500a100962008a270076011416f887b00960094200850309fe262c2b6805d151e056c1b881f1099a103c0d38876808b100428183b909fe0ef43e387d7141a275c0f885c5131615b402e8a19151e0dc4266840f09e21f4c1ce87d908a60e2c3d2403b80760112025c5c513d613c443e404586ea012a01dc375144e100428184ff141a275c0f885c5131601741b881170ff213c4266840f0075010600d83bf07720ef440d881d0842006c16f85770f7e045c3f5403d894e023201dc7f70ff6107c0a74027811a000c0fb80890006023401e84b100360ff4020882100e2129c4388421150e21c417780270036208401d8156808300f4258801b07fa0c2c1798305094e207c05787c710da0c4c43b849110f2107402f85c50ada290201ec14b007a210c0b9884b05fe016c20a883e807b03140d2814b03660bcc18282ff008207e4022821100b600f405a4211882a103c430404591120114432404185fe0bcc0a5821100b6084c20a8041114d084e02088628423002c2828503016a21ec43c8415137d07e60d982f30036107425380b510f6207c4d587f100be26742b041b3912206cc0fbc4a7016906ce005801b104210040a585050a0610544d583f70fe6106c5438560818b052c18582f70606224443880c510b506960a587cd0fae0bcc17f87c7018a1f120b7c231155902be03882f3008d01c642181f51121011e43d81f5108100e600d8039103220a40fb87ea807326ec0fa81f90fd900de00d882b03e61fea001c01b047e09240578aef030e011c01b81b3040e002c00d8823049608fc12483bd022a01a4032880d019a005c00187e503620694329400380de22343fa801b1046051403887e90072000c42f816f0b2e22640d386528367045c0574037815e006c411884503e600da01dc01b1042069c01d80b482df006c125823f0362165c0e0414f880a00940d3899e818b105402d4089811202be00d818c811302bc41e84a70016052c44b801b105a213c11f8245053a1414125850307720ef44408089018a053c1ce8437044a0fdc27e840f082a228445281b310d2069c506874904621d320a7c89711020224062821509f503164408897109e006c416823f077209241de8817073e0e3408b87fd040e07cc3bf40af82d6023600d818681130bcc450407f848e08ec10340438016020c04640318016022403f401f872216e4140400b803e02bc1e4800b003e02bc021814f0c4e0d54018404380860a8c1548a6502dd002e005801f015e031400f83c9015d031630380c50786185a0b7c16f0c25026e2b185ed12ee026c52a420f84aa083a0e2c54309f50706125801b036503de14a80f6837f16dc1f140c581be03120d4c46714fd05c62328a7e82b309bc233850e829309bc51d414781be29ca07bc48503ad033e2608a6c818b0a8c1548382817b09c409140b184c2294a057c00b0422186204dc0ef15e1010e1e383d5003e183c09b860080630a9c1518a68803f007c00581be803f0a94151835b0629005626684fc80230f5c1cf400b8016010c008800b01360bcc0218031038a0a9415182b3066e217c0a48015092612444a88953084a045400f8117120a23e406180f7123e060c48981a7080e07cc01081590c0215c41d6854a81370a8c02182a512520a8c02182a51276026c01881c50926124449e893f07f6107421d85c5015e045c2b6891b11ea060c2b0890e815f0a8c02182a51276108c0e28115003e240c07b811711e9026e02180110015010e00582e705f20934018800b05fe0b9c0e282e3054a045400f8043022e242447e80c5122e060c49180f7084e12444b34043802a002a018c00b054a0a8c018894105fe25aa018c2a305ce0bcc4aa401f80160e240e282a3055200c4109811707050056151801505ce0bcc4964015854a0a8c49882ff1251004615282a3002224ec182893680230bcc176894480170a8c04d82270562026c0e282a3001600444a488f312e2101400a849112e61094222834d0386177c0a381c10baa2494157856d03061a5448c401592ea004600582b101360a8c17488f112960044151809b05d2071400588f10562252c00a8911125615bc2b0811711ed00562108183123a277c2bd80118bae177c057894c801700440e280bd0562026c1518015019e0c9c058800b08420ba44a583fb015e253402181831222069c00f404387f610840dd891d008615640b840af8922253a005c0150022071405e80b10136002c212842d12e6073c492400b8562005400881c5017a033c05880af001612444ba400b854625244b8840503760a4c193800b038a026c4b981c1059a08a40c18925130a05c42bc81310b9e27440d488e8845325c42028919055608a454741c192e211140a3847b124a17540c185cf055627ba0a3c4250381033e06782e3038a02f415182a5066e051c1b142b3817e0712158c49312ea0a8c04d82e9129d033e15282a3016a223204dc2a5054624e40e282b11242257417d89570306245420680250016005405f80cf1422) (ReplayFast.packedGroup 6 0xa1401385c10d690a0614086b6850b1ae4142866b003e1aa2142c6b9053e0a8433a82a30cba096414881390d1a0a1433f823102fe05e402242a383520a42150cacf05210a7e35b8291053b04ec1e386b4852318e414086b707a61a841e7853f0d5d0a061ea863884ff04d432542618a86298212ac043057a26c2126c15d14d508f603480c084470f6c1b284ff0a1a26342648237047a07d42258522805f00bc1e48222806f00dc28640b1898e02c20f5c4e105220ed40f5855f090211f40208aeb004107ae0f58a8884972af454d84c10082138c27b4249841e117c22b824589c61364010402f844600bc122861f079e0f54311853f0c5509161e98222847f11f40a6423980ca2b540308016818b13ec06289ae83b314b40ec4093810e024c00b406386aa018a117c537008a089e27184fa844b120400e4223844600bc30683c30c160f1430483c70a7e1842111c02f026e17fc1118137078a17ea111c13702e2088c1e38604844717fc017c13f005d060624d817389660142017c2250a82089c1ab8181076e088c232853f08d600bc0b9422384460f543024227844e17ea017c02f067908a616082bf000a264a112c2250a7a089c114835306ba17ea114c13f044a0fb41db82270bf617d42328271156a17dc1e785fc844f0f4c1114225844a04fc302422587aa088e09f813b0bed0886035811882c305840c6412f813a04ba10fc28d14c5018e15c80df14ca26c41b4808700c60c720abcaef02ad07d657781f484132bbc104406395de018a07ccaef01f1052e577814a804b2bbc012403195de00c2021caef008503be57780ee81c72bbc07140c595de031205acaef016902be57780ae81572bbc055408595de021204ecaef01390226577808880e32bbc038405b95de016a028caef00a1012e577804a80932bbc024404795de011a022caef008901065778040807b2bbc01e403b95de00ea01bcaef006d009e577802680432bbc010401795de005a10cc3d7132108561eb818084271274223849e8053062c01481868423088c110824e841f12fc29b84f2841314b43a084e108fa120407784f682af149c0ab80f9897e03e2103c28d048e07ac02f417b8a8205ea0b9c53d02e507e617a829e829b14a40a6400b8012002a039c33500e507de22e8ab081230c44500408581220212057c28d015d0226296808883eb0f6c0a5852083e70d441f141e183d612ba0e0c5270a2106de25f8acc817b12fc13880df135a2aa41c38597017906d60ca81b6836709bc2388a36834f023c0da417f82fe2a120d2c52908ce296a0cbc3d914cd05fe2cc85630bda05fa0c0c541154505fe56e8adb095505f6244820e82f70d6c24e417395460d5c2328a5082bf04244f6415b87b617320abc4dd09ae010402c414f84622bea0a6c457029a148c1db898d047611320a6c237131904a6032815f0309017e0eb805f03a1004e14f88aa801f25ec094400b8026003c005414b89da13a4010406787b61472031c06700c6005a089c4cb12f90096217898d088e0092027c04f05b503e62888059047208dc1cd851f0902010206bc4e109f501ce22480730649002e00580d681df002c0be40e3801603e2062c00b043102d60058af8815f002c0bf40ab8016121a042c00b0109027600580aa811b002c4c1408980160272040c00b029901c600583de80bf002c2d3405d801627ea02dc00b08b50146005847e8097002c55540498016136a023c00b01c501160058a7c8083002c53b403d8016116201dc00b010100e60058196806f002c29a40278016144a012c00b1351008600583f6802f002c00b401d87b6137c28e401980922812001c02b0581000604684a7001600740128027011a052c001801b0a0a0efc28183b9077a000440e8421003200840f88037086e0fdc2ce83f90072275c2e189b513ba174c3ff81130f7d00de00583bd077e006c1dc881d0032052c282850309fe14041ce87a709f210544df83f7099a209c0bc83710ede0ec423c82ce8043023400e8001077a0efc00d83b9103a00640128027047e092401084cf073a1dfc58b84f88043002c046801d00020ef41df801b0772207400c800308420a840128027029605ac2828503047e13fc2808249105610dc1fb859d07f2104410489d7104a18543c087830efe170c1cf84e701de06043bc8a1304fe1d0c10f845103c2151a00cc01b07120e2c1c6882b042a1ffa000c00b0006023401280270296006c2828503047e0ee42808249077a1004000841513560fdc103841b086e10fc1ce85c50ada00643c1877f02b605ec010877909a61fea00cc00b0006100404680270a0614140a58025000210541fb841b087e17242d984ff0036092411f89ab040e13341b883bd077210dc1ce801d003200dc1c587a5078e0eba01bc84103e61fc200cc03710990006005808d004a052c2828503000210441fb843709f100060018401011a00740138019108e21dc451842113ae07d42e285c30ada26d427c815b13ba000440782d30712085200cc00308020074013803b008e00e421089d70b86172c4da822f13ba00640888802803307d400c881302261f5a01dc01b049208fc1048027034e07043a1401d804a009c001801b077e0ee41de88211086100401e887113ae17142b685610fe626ac44880710816055c00e8a4d0b2e00ea012c027011a)))) (q (q (ReplayFast.packedGroup 6 0x9fc0eb83c5003a092c0938b0685571c6c00f8722824f04dc0938656803b00741554127826e0ae2043c087004e049c09b823484fb01ac18d84fb05c20462073c6ad003e1afa043c087024e0a8c394408781ce09a42a880dd0246021c049827d00c20462166c3c907861cac00f8724803b14b400e42cb878e0f2436642c987920f0c3654235878e08d213fc22504fe0f24371427f844a04dc3324225844a09fc1ea8139027a18ba13fc13d0cde130451842738aba0ad2112c3c704e609fc09b82cd07921bc200ec225152e007423e825e84ff098c09b827383ae0f84168814284c70f241e186ec83df12b40f742598596255a014c18700522bfa0ebc13303ad069e37c83ab0de503660478469068a069a064c9e301b203241c2422b83b61b62111c3c70cf104961ac8124843f077c13d8af70bc9068e0ef82590b36068c2c381fa843b14b4242849c83eb0d7c18e41a38b32166c2c885e9034507a607d822a82af057c0ab40098012001408741c384e6093a0afc1c302be07520e1c2f9060a0c1c458418f917e2adc17988b482af22bc45e414f885e0082020c0670081049e232851480830104082c53715c1010629b821d027a04143a780410ea9041629b8105043a04f43bd80410f09041609981f5041e133c29f815703d214dc1648249027a053c39d879f0f12041413f876a820b09640c781050b2a15940e18126829f010439e87ad029e1e320fac53703ea08762328359093d07d609e81f500821eac09b8041079e1c7a103c53708ca143425985f5046e11ac11f8071147a008202ec53700b907d63cd83cb0f2907a609e87a300821ec201bc4650a5208fc01b84810929079e0538a78830307a406a8a46829714dc232835908d6060428641498a6e0a3402c851108ae117c103823b009228ac02f40678a6e0522025c241048e079c02f404180ce14dc0348a6b031605e427e85e1082e010402540e38336038a07cc0691505019e03380f903ea14dc0a58ae10ec1052e10e8249029508763b4823103be1ddc3b984d3043a098a0fac5370592052e1e5877081f3019c0ed875f043e007c3ab406780ce04dc1e986ee80cf07ac0ed874b026e1b7403381330e65019e0338a8b0e89019e07c875b00ce0f3c3ac4067847e14a403340f9829e0f3c26780f90eb1019e111806703ea052c25c89c8856b01a40c5426382661cd210fc13303b61cca0c2c23103f504a60ba8ad502520ad2055c4e1017201a4503817515aa0614131821f014e02ac00b41298152029c094801681a7034c070801684470d94111404f809e0b6216dc4d3029d07564a2896d060222fa027c04f03a9004e58782890025075621884a703a90b5e37581db0dad017624e849f0426117c02484f50966017457342c98592145a16ac467093d0b4e23a821e82cf0f4c31b40ab82ce02aa168cacf0cdd0b3e123823b04150b3629b85ac8593083c22f84570091088e540822280fb18b403e86408507029c0548016820b0a0c08242c58ca218ba100c63f00fa198a033c52900cd07f610081fc84c70a3413142bd84ce290a125c537049503e629380f8823f09dc08f42a584de0a920a6c52702990ae601c8026844b14b411241eb8a5207aa15ac1951451003e13b800e85670b1437a42ab8e721e6400f879085331b940b786e28493092402c425f957a1314010425786462c420b0c25702c2097a13ac62f003e18d201cc03902721702136c15d00fe25fa12dc4eb004107861b584eb03c107de2ae859f074500562f08014833307b41584067847e052c010848100cd058612e825b0e1d057e18582ff1159056e1338a98823f09e413a8736807300e42e0410d878e0f24387410786ca0f6c26f815b0a5a041c033410b87920f0c3864107873a041c2d140ff8a6e2a52076c99501da046206dc11f14b900e60ec803881a304340858016807306a401c40c7878e1afa04ac9db094e057a02bc2790b6e03fc2dd4039960a0aac539809504da051c06d81170222034401c805705ae0b5423480c714e20d0c53a84f8818f046c1cb839309b207dc0b04057812a0aac539813101b6034401c8111022e0e8c02b843713b6136415880c704da2602063c43709b22a8453980c7022e09b408d8299033205860b08020856311bc22e8020807300e400b42af878e0f0c35942ab826206d405941fd803607f2154c07914e20c8c122412f852604ba153c36b074107de53d81f6807300e44c3416f84a205ba13ec10704f90a96233898085470d9414742a1890a149213ec0fd002d098e0ba8af28103014404041598a6e119c0ac827d0966012a0a6c485029a27a426e84d702aa0104575415580e211b20a9c15302aa098a14acaa5090a0a542968aaf0a3e135c02d427f8bc213f413f84fa853f10dc277429182ee01840c5426384c60a4214ec541093d00be2b5802f0a890a4601783f084c700bc2a6426184c60982142c3eb129d0a062348abe84ff2b9c21b817509dd08d61e4872c837b15942b382350b1a06f2013c2810d6a009c13f4281804e192c0ebc1310b81065e02881d6824b11a424f4027804e0a1414f81a5004e0a7c04589fd004e0a1414f852b05162bd2013c027032e1adc32e81250d1a0a142948a5b08be115c14081db0cd50a0603889e8832f0a7401341258272009e013868d0cba0a1409281db0cd6065c0a140278502) (q (ReplayFast.packedGroup 6 0x28e204dc10f012f003c137846701fe26b430e404f82661b1402786fc811309440c2406386b2036202fc0cb03dd017613d81bc801f0f241e3800f00be017409c853b0c79017e00781390e52003c1e1805d04ca04ba02ec13d001d00de1178026803b09c40e0400f806e01740078b05036e007202ec03700b9011629b804509ca13ea02ec00f0e3900be1e1868a801f003c01b801d02e20f1c348400f801e00dc00e802f078e02f4330402f801e00dc1e1865a8047008c0a2802f141d003e02e8001006e017c00783c70cf2018c01382a103b619ba031c253055e08240288682801f017c02e8037003a0004031802701120abc06f8553015a025425883c704ee094c35686030cf21a0c0b781df046216642cd8591001e14642f685870322064c07880f308ee29540fd84d102a5022601b805f018d018e02f805d006e007400080c7055e018c0ed8089078e09d2044c3c70cf20324337869b132e0eac0df405f82e2007202ec01d006e05c40eb80e0806f04dc00ec3c9003a075c4d1401d806e026c01b801d0e22081c086401d83ae00dc363801d01462b742b485f30e160e44373814b021900de1e4803680af14dc24f404781f6060201bc1d707c2050c01b801d008e017c05182770256158c2cc8057078a000437a816f01561c0202bc277025615a42f985630b3200041e286f50e4605bc51a84ab0e02133c169404783ae040c01bc1d7134600740518001006e09dc09585630b320d6402380a101d605bc02b81db0da6017404b405782de0a6405c8209079a1bb2023c359014609dc09585630b32011c02b86e10d9e007c36c40578002076c14c805d0235011e05180a7015209dc09585630b32000402b816f06b2052c0698a35099e038c02380e7051a07a412a808881cf0f1c38240e381f21c141e6870281a703e4383405782960f1c37d403783ae1b040858056803b075c1f08143079200dc00e809b878a1c2201bc01d01d214fc086401d879200dc00e805f878a0b5a02cc2ab0dd5013e13f801f0ded00de074803701ee067424280e30a5a0ed40aa8a81092d00de01b806b0002034a01bc0e9003a2c1c107853700b212fc0a4824901ce144411b823b00be0d9c2d7401d81d20d6400e809b009e00da075c00101d61b4201bc359006e0f2409181070a5a04741d58234823b25bc1e3871706a21c9a04dc359043a00761e4809b003a03a429f811c82471b540ed86e8823b043c08d801f0455046e1e386f0821f0f1c398409b803a0f240eb86c100af076c361401d879203a41ac801d009f01ac437401d81d2000408583590a7e0584027801d00ae02541e387310df61c140b782310b32026c0bf4057878e1cb200ec00107120eac0d38719003a03e437f404f809e0f1c11a87310e4e0254382805703e61c5a027c389009e0f1c38b872706a20962085c1d702960b2a082c3c902070f1436440e981d2042a080c0d704e503a61e480e90c390146118805081d7076c13f40e981d20f0c36d40e987861ca40ed814b0dd9034e0fa89d514d502e6103852d0de2295c382408981720a340f4801681030204044852d15c50326348801d0d0502c610086a6810304c41e483c3026618da00eca2f12f205ba005c009162a266404f4001878e00040eb8105059604dc327400180020894082801d078e04e4005401d820a07c40008225003a0f1c1e48729012e039426384fd0102076c08640818a5e02c40808730801704dc33081db0d21000600080d3098e0a8c005808d010203a4064810e81d3039426382cf015205dc52281d10482285a046c06908c102060f1817515aa118c57e8017014e066c514400b81a603942638ac901d60b3c0b2808d01d22a7c4e5800b06ce090404041018e8e1c12066c0dd05220332070c3c70c9d034e069813701c1038e296858881c3034c56782ae819b09a406689c7024502be06e82690236078c14680af14a5034e0828728819b14b407b89e9048e08ec0ce8ad900e102861ac821c8137129c04d409d86be09f2046c2170119025e1e383c90dbd023600089a280a303d4007400182662a740988101000204145834001820a0a4c00081031586014408a8117041a060c27c82cf03a60744241836f013901460818293023a062c14884f9031a0a7c254805103fa066c0694051870a1ca2000c105098e0284013800107560e9c34b806d01c1000626384b7098a0414071811500c201b408b806500020b74046807f030e0144093408d898e1314149811d037607c410181ff011a060c127841b0336025c00b80cd07762b0419f8493126a2434119892681c7131c08280e181c20634149811d0036080c0ff8205049e038c08c40e1896e131414980e102c62aec03f8196825f059c34f410387ba040c2a8812f01c22b9410640a185260f7408180a10aa204bc07080651575020e0cd80a70642020c03c4013961e004c14481f902d905e60bc818a85030bc44ae408d896e080c04640af93ce02ba046c1ff0119049e0bc803d024d09d613a86ac8497066c4c340e787ea0fcc2774087811e0a0200ec087003a04f40134087878a007409e827f010e007414d80e70d4e007c34e40e784ca04e412583d501cd09d61a8869a849709d431f4087803a075c0434127942a0082043c13905460b2200ec3c504fe021c00e8127004e076c1268752824f0f143c9401d810e) (ReplayFast.packedGroup 6 0x9602c831d0001007e18d80b50001004e0098000803b0ab4000400f80d6009404d80c7003e00bc00e8051001e15441e880a9154e024c0ed829101710096063801f003a014406e8a7300cd003e028800f004d007600e805080030004012813b010a002404b4025827e0006022800100fe04dc1ea80848013141c01c804f0a6e04fc09a808b04d600942f084fd09f612f40388029022a0024013824508ae125a004c389053e002405140298a6e141c01c804f09f613f425e8071139a015c1f3813b01161784135802500920a7c0148496809301242838039009e14dc1358025048a138c22b898d047611341dd839f140603b2038c23f00e101f603e864680af14dc012849c8093141c01c804f004a05ea01cc03908ae117c29b80488073009429b8496804b00e429b84fd0a16009427d403980ae123c53f85070072013c1ab836101160d6c00686550a6e145c56584bd057e027454d80a1094e168c04880050147090c0c440a1802616ac5734039959612f404e848f14fe14dc28b828703d602841ab836101160d6c00682bf09f6133c2738027026a02cc32186930ce200e416281db0a361962050c001091e29fc028409d897a05ca04bc3d50d35021e02f81c2810b021c09f863081071914039837b12f902061618b190581018e09c806280d704e40284063827a0146052801f07aa021200ec1390039013e02780c70192028400f80a70a5a01ac535805102c604dc05581330102025c3a382910146154400b808307a602b2028c0c7003e29ac0a8804f0a5a01ac06480a1014e014409b809d014202ac066817d136e133c2cd84f90b0e12c4044404f818e032400f8063015e01a414882b514d605e40b180cb06be013c0628a0a819701fc25384fd0026131c16e40af8142025e05781db049a025a031c0c70192007c053809d014201440ef82b514d613f40b5815109f612c4267806301110326063813d003d031e063800102720214000826507a602a2063c0010a6e031c052c0a50109031e067801c814b000429b83cf139a029205ac0b50192031c06588b6819b04cc04040cb81920bbc46040c9816a031c18282ed1171031e1848307050102d60c78ab706160bd44ac4041816a0a9c02d40018002010205ec001076502e6000866c815f00043ba40ad80021eba055c0010e5d02a600086a2814f00043c740a580021ac2051c0010f65028600087a0813b00043c3409b8002197a04bc0010eb9021e0008714810b000431d408180021cfa03fc0010f5101ae00087b4808b000434c40378a061414010401d800204ec0988045006e1a3c326800104ee1aec026865f0cee003c013801d01be02b42a984b1012a1a0411881a302dd01160008045006f003c01b40638b0a2c0202cc15702be01640ea82fd129101661848ade809b06a402640518002171a026c13b009a051c00e404d8002011609d80630d750076000804d0d75003e0988001003a003c057813b0c9a1a0402c801d019a003a00ec13b000219dc09c8045005e0074000868104ba04c4028864c808b003c03581b5008901ae00e80678002018e1e886a2808b0a4456a81751506024c0c380290472275428480750685007600086bb00c6007402281310002193416d868080c704c400080630f121cec3a3801c80c7000402287a0803b0004007801d00c61ed4562800104a22964028878e80c7003c000814d0d79007600087a1029a1e8a007c13b000219b409c8001001e0074031865f0002076c347406381ba09a40ae82bd00fe02140d840598e8e1af200fc0010d7500760008676801f04c4007813b00021932007c13b000219b400e800f0276000402c86bd003e1aaa02cc00104120164340401d803a04ec000804d879a1ac201cc6670d0a1a24343868b07520ab405288f0805f0004347401d8002007409d866c803b04ec00086bb0002003c326801d0d7a2b3453f8537035212f422b865f00921a0407a84d30462087a00ec001034a076c32f400f8272000409d868e8003075c02685c1001e0074000814716090076157800187c20004132814302e2000600e800f007200041f0853700c6050a00ec1a9001d00060eb801d000201ac1f0804d15a60074000804d158e2c1200ec04d001e00740338222803b02040268097009a04c4007801d005e051c1e28646803b00bc0a3801d04120ae41288051078a19ea017c039003a14b401380d7078619241e1825100a219f200ec04d005e00740358087001d00be035802e812f01ac4d140398072003a043c7970bc6051c086406b8a660a2c57a800e80c7098416a8363038a28c40dc8ab28093012427d405d8676261a02cca4b01ea094411881df00b9013e27e806b03ea26f404e404d879204dc026800f052a0134027835f00d614b4080831a809f0134007852d00d20ad45358125094e169417580a6809b04f4026809702190136099800f009a02a40278195017a06cc0438728809f0f1402c8087059a098a026c09b078e0f14007804d015611a4047835900c60d041dd804f032a0a94050404d84f202e41e3800f04a201340ca80bd011e0d640d9823d02521c14051823115ad02f60ac8b06809b02e41e28133001e0164234808f06b20d0411e8321009a0ad205cc133012e0b2a027c28f009d02ae1e28b0705661872054c105010e0b22053c3c50e25028637d872104ce))) (q (ReplayFast.packedGroup 6 0x1c03b8019003601e2001c077003200440018039003201dc11480118032001c0388010803701c427d82e1002616940c64019800e0154005c00b0049005e038802b002e0b7427e4017802e0aec038804c802f00ac00182c3098601c427e4001802e0064445800110b90066013804910b1005e3e787cb008e1f0a00aca0909390046029806712ea01244a7400f8052003c0108042801f003c018801b1275003e03f8944801b00d403a88ff12d602f44b1400780ee01b404a806100ca045408b804500d6018c028808100b6015c27d800f002e28b400884fd09f6138c12f819f099e01cc01a8015001a0104003804f005a017200ac29703b201ec13682a900fa2bb4058400d84ae056c006401189f628b400883bd0012048403784cf09fa12c4039801903b200cc1c4801515d20fe420b803b004605ac0fb84970376066c0e68087034200d400e803d03ba160c2b68a8f0096011c0178914807b00fc08f803c807f00fc339401d80be007431b403d807a00fe00e805e807b19f40ef82310436162c2c383d300b20222007c115001d008e01a803d005a011c498890911fa248c48b80c3007e008a01ec03d1266242c480895d0886249201ec02f12c5003e1b6803d001d01d6017802d12e900d64a08075006a255202dc07300e2016a03fc02d12b1010e0148035008e24da01ec073145a2a42019c3650705002e00f800b031500a60148943127200cc4a440298052255c017896c805300a4021895c801f00f400740799312003a008c011001d01de10a800e80eb0a14007400d801a003a039c3d7001d01c62a0800e80d704d4007406986ae003a02dc3ed001d015e1f5800e80270c6400940398072003e007805180d2015c028403d86da004201bc365007a016c5408b03006e11242f3400b80160632033c02700022552029c0531185018e0a08062809f013c474405f80be003c09d83d50c65017e00486a4809b084c026405d809e238a02bc0bf00ae0d6402a8a6b0b4a004a02bc0bf00aa129c0c5403b80ba00ec02b8035127901764a58971005e257a02cc2b7147d015e01d895080a30ad4535801f0016009201dc047005a259201cc01f07d6014402b8039007625d202bc8bb12d6009c4b1405586be0d6c0074053918a011c45940519186231401a88ba809f013c46d802f11c1013e01a804711b1013627e84fb093a128c0a7404b9232245c016891280030c04000404986060002023c2ff0001010e17d800080770bdc000403985ea000201ac2f3000100ce177800080630bb4000402f85d20002016c2e7000100a61728000804f0c2c0004021860a000200dc2f90001006626c82a6801700d420c80550872129c00c830d0052002c2ae80210182006c1638027008e00ea013c00b0aba275420c803500360b1c21c802100aa2684046401b803600d405b84a7061a00a421c80190042030402a808f00860cec4ea8499004e0db44c840278666014c33440218872106401a80b70036129c186802d09320154014800f004e002c2ae8031058e00bc224802113220c940f084eb00ee12ec538803902d100be01783c0806326440188021063e036c00b819f00ba095a018c1e109d61294538832101a100b621c8031001e009c253830d07da002c0164031801e129c1868447053900be1b28990805b14c4245400b8052006c01a84a7061a10e400c8175005e012401884470016003c013848c8017106401a82c70266030401681af008a023407284730226002a018c419006a006c253830d005200bc02482c70872006401980c1005a06bc0258031008a0c3421c8019018204cc163817500161182018c30d018202dc02a80730062027c0f38237009a274c1bd820a809b0e6423040318062278c1cc80da8067006c01a80b7094e0c34014802f009210e402a800f004e01340d780070066020c4c8404d806a006c253830d005200bc024843900aa01344c8819b00f211241dd803508320b1c02781110551013e0778384809b003c0138419006a006c05b84a7061a00a40178049058e015400b836914de0f02024c4390032015419d83310182092c007804f002d011609b813b001d00be20c8035094e00a401781cd039210e402a804500a205a409b804c808b011420c84a7005200bc0e681c9087201540248051832e2af44c84049839a07240ba8029003600d405b8055083205a40d5824f00be0124007803b03da065a024c0b7004e04fc1998099078101162538029061a10e400c80c1053a003a017c30d093100a6253830d0092073c24c843913f200a45108049038e072c00d8035016e106421c8019005e01441da804500ae05a40d6819880af07940fe8a5e80a30cc400d83c106d60ac44ea81fd0231013e4c8802701b501260278029144201242348a2113aa10e455e803c809f10e44fc40498832129c0148a2100920c3421c89f90aba10e402a80bb149e29441a083a1063e096a024c55d087201544d0402f872a0e64549402980520df400d8035005e0354022c0b700aa005c1418075001e009c1e0402f80aa006c01a80b700520dfc4f0843900aa264403a85e709f100a621c80190232006c01a80b7087201540968045005e00a2022c035094e10e402a80450aba0a0c07e8990808b088408489f8807306b41084029870a288c014402f86ca27e2014c99b06f5009e21c80550431) (q (ReplayFast.packedGroup 2 0xe2001c071000601a427e800500562922002c0030002269403881170019000e00080710006005c007822d09f5000e0388001002a007a000c01900e601c4004800306ca001c00283810026000425a84c309f609142718a7b006e125a002c01900e201dc00180050022089c4ca4005800a2b8c16140118006) (ReplayFast.packedGroup 0 0x100aa01b40054001800201c400184fb1466)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14392 : (runProg 6 (evenMask 217) (s14392,get4 s14392 0) p14392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u92 := (R u124 (R u84 (R u76 Z1459 76) 84) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s14392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6244,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1350,(R u49 Z2526 49),(R Z4032 u8 8)⟩,⟨⟨Z276,(R Z6600 u64 64),Z276,Z276⟩,(R u29 Z1567 29),(R u120 Z2818 120),(R Z4844 u8 8)⟩,⟨⟨(R u76 Z544 76),(R (R Z7272 u108 108) u116 116),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1833,(R u109 (R u93 Z3147 93) 109),Z5129⟩,⟨Z988,(R (R Z2183 u108 108) u110 110),Z3506,Z5615⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6376 u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1400,(R u49 Z2578 49),Z4652⟩,⟨⟨Z299,(R (R Z6672 u64 64) u116 116),Z299,Z299⟩,(R u49 (R u1 Z1675 1) 49),(R u49 Z2895 49),(R Z4870 u8 8)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z7598 u108 108),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u109 Z1906 109),Z3260,Z5163⟩,⟨Z1095,(R Z2238 u108 108),Z3632,Z5745⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6500 u92 92),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1489 93),(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4769 u8 8)⟩,⟨⟨(R Z402 u88 88),(R (R Z6863 u108 108) u116 116),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1760,(R u124 Z2985 124),Z5058⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z7740 u64 64),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R Z1974 u110 110),(R u124 (R u120 Z3307 120) 124),Z5432⟩,⟨(R u24 Z1155 24),(R (R u109 Z2328 109) u110 110),Z3774,(R Z5988 u92 92)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z6552,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,(R u93 Z1527 93),(R u120 Z2772 120),(R Z4811 u8 8)⟩,⟨⟨(R u76 Z499 76),(R Z7002 u108 108),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1817 u103 103),(R u124 Z3032 124),Z5101⟩,⟨⟨(R u84 Z922 84),(R Z7778 u108 108),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u120 Z2076 120),Z3427,Z5516⟩,⟨(R u29 Z1267 29),Z2435,Z3855,(R Z6076 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6264,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1355 u92 92),(R u49 Z2530 49),Z4155⟩,⟨⟨Z284,Z6620,Z284,Z284⟩,(R u93 Z1581 93),Z2831,(R (R Z4851 u8 8) u103 103)⟩,⟨⟨(R u76 Z548 76),(R Z7364 u116 116),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1837,(R (R Z3180 u61 61) u64 64),Z5139⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z2189,Z3572,Z5658⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6392,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1408 u92 92),(R u49 Z2589 49),Z4676⟩,⟨⟨Z332,(R Z6730 u64 64),Z332,Z332⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2933 113),(R (R Z4877 u8 8) u103 103)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z7688 u92 92),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,Z1936,(R u120 Z3292 120),Z5176⟩,⟨(R u24 Z1111 24),Z2244,Z3642,Z5781⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6520 u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1495 93),(R u113 Z2713 113),(R Z4777 u8 8)⟩,⟨⟨(R u65 Z447 65),Z6892,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1765,Z2989,Z5064⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7748 u108 108) u116 116),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1984,Z3323,Z5444⟩,⟨Z1187,(R u46 (R u45 Z2333 45) 46),Z3797,Z6000⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z6568 u64 64),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,(R u93 Z1532 93),(R u120 Z2776 120),(R Z4817 u8 8)⟩,⟨⟨Z504,(R (R Z7016 u108 108) u116 116),Z504,Z504⟩,Z1821,Z3037,Z5105⟩,⟨⟨Z934,(R Z7784 u116 116),Z934,Z934⟩,(R u109 Z2116 109),Z3465,Z5527⟩,⟨(R u93 Z1292 93),(R u80 Z2471 80),Z3874,(R Z6148 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6280,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1368,(R u113 Z2554 113),Z4183⟩,⟨⟨Z290,(R Z6644 u108 108),Z290,Z290⟩,(R u93 Z1592 93),(R u120 Z2874 120),(R Z4857 u8 8)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z7524 u108 108),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,Z1851,(R Z3207 u110 110),Z5147⟩,⟨(R u29 Z1050 29),Z2209,Z3589,(R Z5717 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6412,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1414,(R u113 Z2613 113),(R Z4758 u8 8)⟩,⟨⟨(R Z349 u103 103),(R Z6842 u116 116),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1733,Z2946,(R Z4884 u8 8)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z7699 u92 92) u116 116),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,Z1956,(R u120 Z3298 120),Z5192⟩,⟨(R Z1142 u88 88),(R (R Z2266 u12 12) u60 60),Z3726,Z5810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6534,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1501 29),Z2743,(R Z4799 u8 8)⟩,⟨⟨(R u76 Z486 76),(R Z6958 u64 64),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1788,Z3012,Z5089⟩,⟨⟨Z883,(R Z7754 u116 116),Z883,Z883⟩,Z2035,Z3328,Z5464⟩,⟨(R Z1195 u88 88),(R u46 (R u45 Z2337 45) 46),Z3813,(R Z6008 u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6576 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1536 93),Z2780,(R Z4825 u8 8)⟩,⟨⟨Z524,(R Z7130 u108 108),Z524,Z524⟩,Z1825,(R u124 Z3079 124),Z5113⟩,⟨⟨(R Z959 u20 20),(R (R Z7818 u108 108) u116 116),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2136,Z3493,Z5567⟩,⟨Z1307,(R u49 Z2505 49),Z3883,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6360 u92 92),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1381,(R u113 Z2558 113),Z4572⟩,⟨⟨Z295,(R Z6656 u116 116),Z295,Z295⟩,Z1604,(R u120 (R (R Z2889 u88 88) u116 116) 120),(R Z4863 u8 8)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z7546 u108 108) u116 116),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R (R Z1868 u108 108) u116 116),(R (R (R Z3235 u47 47) u61 61) u64 64),Z5156⟩,⟨(R u93 Z1077 93),Z2233,Z3614,Z5724⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6440,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u93 Z1485 93),(R u113 Z2617 113),(R Z4762 u8 8)⟩,⟨⟨Z380,(R Z6850 u116 116),Z380,Z380⟩,Z1749,Z2978,(R Z4893 u8 8)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z7734 u108 108),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,Z1966,(R u124 Z3302 124),Z5259⟩,⟨(R Z1147 u88 88),(R u109 Z2320 109),Z3763,Z5960⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z6542 u108 108),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R u29 Z1505 29),(R u120 Z2763 120),(R (R Z4805 u8 8) u103 103)⟩,⟨⟨Z495,Z6992,Z495,Z495⟩,(R Z1812 u103 103),(R u124 Z3028 124),(R Z5094 u103 103)⟩,⟨⟨(R Z906 u20 20),(R Z7770 u116 116),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u120 Z2072 120),Z3357,Z5489⟩,⟨(R Z1199 u88 88),(R u109 Z2411 109),Z3823,Z6024⟩⟩,⟨⟨⟨Z244,Z6588,Z244,Z244⟩,(R u29 Z1557 29),Z2807,(R Z4836 u8 8)⟩,⟨⟨(R u76 Z539 76),(R Z7251 u116 116),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1829,(R u124 (R (R (R Z3102 u92 92) u108 108) u116 116) 124),Z5121⟩,⟨(R u84 Z969 84),Z2156,Z3500,Z5588⟩,⟨Z1327,Z2522,(R Z4012 u8 8),Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6252 u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1351,(R u49 Z2527 49),(R Z4041 u8 8)⟩,⟨⟨Z277,(R Z6602 u108 108),Z277,Z277⟩,(R u29 Z1568 29),(R u120 Z2820 120),(R Z4847 u8 8)⟩,⟨⟨(R u76 Z545 76),Z7353,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1834,(R u109 (R u93 Z3150 93) 109),Z5131⟩,⟨(R u84 Z1018 84),(R (R Z2184 u108 108) u110 110),Z3546,Z5616⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6380 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1403,(R u49 Z2579 49),Z4655⟩,⟨⟨Z300,Z6680,Z300,Z300⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2921 113),(R Z4871 u8 8)⟩,⟨⟨(R Z722 u110 110),(R Z7599 u116 116),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u109 Z1917 109),Z3261,Z5164⟩,⟨Z1102,(R Z2239 u108 108),Z3633,Z5746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6508 u92 92) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1490 93),(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4770 u8 8)⟩,⟨⟨(R u1 Z408 1),(R (R Z6868 u64 64) u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1761,(R u124 Z2986 124),Z5059⟩,⟨⟨(R u80 Z827 80),(R Z7741 u108 108),(R u80 Z827 80),(R u80 Z827 80)⟩,(R Z1975 u110 110),(R u124 (R u120 Z3308 120) 124),Z5433⟩,⟨(R u24 Z1158 24),(R u46 (R u45 Z2330 45) 46),Z3793,Z5990⟩⟩,⟨⟨⟨(R u76 Z176 76),Z6556,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1528 93),(R u120 Z2773 120),(R Z4812 u8 8)⟩,⟨⟨(R u76 Z500 76),(R Z7003 u116 116),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1818,(R u124 Z3033 124),Z5102⟩,⟨⟨(R u84 Z923 84),(R (R Z7781 u64 64) u108 108),(R u84 Z923 84),(R u84 Z923 84)⟩,(R Z2078 u103 103),Z3460,Z5522⟩,⟨(R u93 Z1281 93),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3861,(R Z6078 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6268 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1356 u92 92),(R u49 Z2531 49),Z4163⟩,⟨⟨Z285,(R (R Z6630 u108 108) u116 116),Z285,Z285⟩,(R u93 Z1583 93),(R Z2839 u103 103),(R Z4852 u8 8)⟩,⟨⟨Z554,(R (R Z7377 u108 108) u116 116),Z554,Z554⟩,Z1838,Z3202,(R Z5140 u103 103)⟩,⟨(R (R (R (R u84 Z1040 84) u88 88) u92 92) u116 116),Z2197,Z3574,Z5666⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6396,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1409 u92 92),(R u49 Z2590 49),Z4703⟩,⟨⟨Z340,Z6839,Z340,Z340⟩,Z1712,(R u113 Z2934 113),(R (R Z4878 u8 8) u103 103)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z7690 u92 92) u108 108),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,Z1937,Z3294,Z5177⟩,⟨Z1138,Z2247,Z3647,Z5797⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6524 u92 92),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1497 93),(R u113 Z2719 113),(R Z4778 u8 8)⟩,⟨⟨(R u65 Z452 65),(R Z6894 u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1770,Z2991,Z5066⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7749 u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1987,Z3324,Z5449⟩,⟨Z1191,(R u46 (R u45 Z2334 45) 46),Z3799,(R Z6002 u108 108)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6570,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u93 Z1533 93),Z2777,(R Z4820 u8 8)⟩,⟨⟨Z505,(R (R Z7021 u64 64) u108 108),Z505,Z505⟩,Z1822,Z3041,Z5106⟩,⟨⟨Z936,(R (R Z7786 u64 64) u116 116),Z936,Z936⟩,(R u109 Z2121 109),Z3488,Z5537⟩,⟨(R u93 Z1293 93),(R u80 Z2481 80),Z3875,Z6180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6284,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1369,(R u113 Z2555 113),Z4184⟩,⟨⟨Z291,(R Z6648 u108 108),Z291,Z291⟩,(R u93 Z1593 93),(R u120 Z2880 120),(R Z4858 u8 8)⟩,⟨⟨(R u76 Z593 76),(R Z7525 u116 116),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1857,(R Z3208 u110 110),Z5148⟩,⟨(R u29 Z1051 29),Z2229,Z3591,Z5719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6416,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1437 u12 12) u20 20) u60 60),(R u113 Z2614 113),(R Z4759 u8 8)⟩,⟨⟨(R Z350 u103 103),(R Z6847 u64 64),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1735,(R u124 Z2973 124),(R Z4887 u8 8)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z7712 u92 92) u108 108) u116 116),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1957,(R u120 Z3299 120),Z5217⟩,⟨(R Z1143 u88 88),(R (R Z2268 u12 12) u60 60),Z3729,Z5855⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6536,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1502 29),Z2754,(R Z4800 u8 8)⟩,⟨⟨(R u76 Z488 76),Z6962,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1789,Z3018,Z5090⟩,⟨⟨Z900,(R Z7755 u116 116),Z900,Z900⟩,Z2067,Z3339,Z5475⟩,⟨(R Z1196 u88 88),(R u46 (R u45 Z2338 45) 46),Z3816,Z6012⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6578 u116 116),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1552,Z2785,(R Z4831 u8 8)⟩,⟨⟨Z529,(R (R Z7152 u108 108) u116 116),Z529,Z529⟩,Z1826,(R u124 (R (R Z3099 u108 108) u116 116) 124),Z5117⟩,⟨⟨(R Z960 u20 20),(R (R Z7819 u108 108) u116 116),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2150,Z3495,Z5572⟩,⟨Z1321,(R u113 Z2506 113),Z3885,(R Z6208 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6364,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1382,Z2575,Z4584⟩,⟨⟨Z296,(R Z6660 u116 116),Z296,Z296⟩,(R (R Z1629 u16 16) u64 64),(R u120 (R Z2890 u88 88) 120),(R Z4866 u8 8)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z7588,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R (R Z1869 u108 108) u116 116),(R (R Z3237 u47 47) u61 61),(R Z5157 u103 103)⟩,⟨(R u93 Z1082 93),Z2235,Z3615,Z5733⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6444,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u93 Z1486 93),(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4763 u8 8)⟩,⟨⟨(R u80 Z381 80),(R Z6855 u64 64),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1755,Z2982,(R Z4896 u8 8)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z7735 u116 116),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,Z1969,(R u124 Z3303 124),Z5263⟩,⟨Z1148,(R u109 Z2322 109),Z3764,Z5964⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z6544 u108 108),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u29 Z1506 29),(R u120 Z2764 120),(R Z4806 u8 8)⟩,⟨⟨(R u76 Z496 76),(R Z6994 u108 108),(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1813 u103 103),(R u124 Z3029 124),Z5095⟩,⟨⟨(R Z907 u20 20),(R Z7775 u64 64),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u120 Z2073 120),Z3359,Z5494⟩,⟨(R u24 Z1203 24),(R u109 Z2420 109),Z3825,(R Z6028 u64 64)⟩⟩,⟨⟨⟨Z247,Z6592,Z247,Z247⟩,(R u29 Z1564 29),(R Z2810 u56 56),(R Z4840 u8 8)⟩,⟨⟨(R u76 Z541 76),(R Z7258 u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1830,(R u124 (R (R (R Z3103 u92 92) u108 108) u116 116) 124),Z5125⟩,⟨(R u84 Z971 84),Z2170,Z3501,Z5603⟩,⟨Z1329,(R u49 Z2523 49),(R Z4015 u8 8),Z6228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6256,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1353,(R u49 Z2528 49),(R Z4043 u8 8)⟩,⟨⟨Z281,(R Z6604 u108 108),Z281,Z281⟩,(R u29 Z1569 29),(R u120 Z2822 120),(R Z4849 u8 8)⟩,⟨⟨(R u76 Z546 76),(R Z7356 u116 116),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1835,(R u109 (R u93 Z3151 93) 109),Z5136⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z2185 u108 108) u110 110),Z3563,Z5620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6384,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1406,(R u49 Z2587 49),Z4656⟩,⟨⟨Z320,(R Z6688 u64 64),Z320,Z320⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2927 113),(R Z4874 u8 8)⟩,⟨⟨Z724,(R (R Z7612 u108 108) u116 116),Z724,Z724⟩,(R Z1920 u103 103),Z3263,(R Z5165 u103 103)⟩,⟨(R u24 Z1107 24),(R Z2240 u108 108),Z3639,Z5777⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6512 u92 92) u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1492 93),(R u49 Z2682 49),(R Z4773 u8 8)⟩,⟨⟨(R u65 Z434 65),(R (R Z6873 u64 64) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1762,(R u124 Z2987 124),Z5060⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7742 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1976 u110 110),Z3317,Z5438⟩,⟨Z1167,(R u46 (R u45 Z2331 45) 46),Z3794,Z5992⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z6560,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u93 Z1530 93),(R u120 Z2774 120),(R Z4813 u8 8)⟩,⟨⟨(R u76 Z501 76),Z7004,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1819,(R u124 Z3034 124),Z5103⟩,⟨⟨(R u84 Z924 84),(R Z7782 u116 116),(R u84 Z924 84),(R u84 Z924 84)⟩,(R u109 Z2110 109),Z3462,(R Z5524 u103 103)⟩,⟨(R u93 Z1286 93),Z2469,Z3866,(R Z6080 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6272 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1357 u92 92),(R u49 Z2532 49),Z4171⟩,⟨⟨Z286,(R (R Z6632 u108 108) u116 116),Z286,Z286⟩,(R u93 Z1590 93),(R u120 Z2868 120),(R Z4853 u8 8)⟩,⟨⟨Z558,(R (R Z7382 u64 64) u108 108),Z558,Z558⟩,Z1845,(R Z3205 u110 110),Z5141⟩,⟨(R (R (R (R u84 Z1041 84) u88 88) u92 92) u116 116),Z2198,Z3575,Z5675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6400 u64 64),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1410 u92 92),(R u49 Z2591 49),(R Z4751 u8 8)⟩,⟨⟨Z343,Z6840,Z343,Z343⟩,Z1723,(R u113 Z2939 113),(R (R Z4881 u8 8) u103 103)⟩,⟨⟨(R u80 Z755 80),(R (R Z7691 u92 92) u116 116),(R u80 Z755 80),(R u80 Z755 80)⟩,(R u46 Z1941 46),(R u124 (R u120 Z3295 120) 124),Z5181⟩,⟨Z1139,Z2253,Z3649,Z5802⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6528 u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1498 93),Z2731,(R Z4779 u8 8)⟩,⟨⟨Z455,Z6896,Z455,Z455⟩,Z1772,Z2997,Z5071⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7750 u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1996,Z3325,Z5454⟩,⟨Z1192,(R u46 (R u45 Z2335 45) 46),Z3800,(R Z6004 u108 108)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z6572,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u93 Z1534 93),Z2778,(R Z4821 u8 8)⟩,⟨⟨Z510,(R (R Z7026 u64 64) u116 116),Z510,Z510⟩,Z1823,Z3042,Z5108⟩,⟨⟨(R Z957 u20 20),(R (R Z7797 u108 108) u116 116),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u109 Z2122 109),Z3489,Z5544⟩,⟨(R u93 Z1299 93),(R (R Z2482 u108 108) u110 110),Z3880,(R Z6192 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6288,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1370,(R u113 Z2556 113),Z4429⟩,⟨⟨Z293,(R (R Z6650 u64 64) u108 108),Z293,Z293⟩,(R u93 Z1594 93),(R u120 (R Z2887 u116 116) 120),(R Z4859 u8 8)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z7532 u108 108),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,(R (R Z1865 u108 108) u116 116),(R Z3209 u110 110),Z5152⟩,⟨(R u93 Z1070 93),Z2230,Z3596,Z5720⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6424 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2615 113),(R (R Z4760 u8 8) u103 103)⟩,⟨⟨(R Z351 u103 103),Z6848,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1736,(R u124 Z2975 124),(R Z4889 u8 8)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1960,Z3300,Z5230⟩,⟨(R Z1144 u88 88),(R u109 Z2318 109),Z3756,Z5868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6538,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1503 29),(R Z2757 u56 56),(R Z4803 u8 8)⟩,⟨⟨(R u76 Z489 76),Z6966,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1800,(R Z3023 u60 60),Z5092⟩,⟨⟨Z901,(R (R Z7758 u64 64) u116 116),Z901,Z901⟩,(R u120 Z2068 120),Z3351,Z5476⟩,⟨(R Z1197 u88 88),(R u46 (R u45 Z2339 45) 46),Z3820,Z6016⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6580 u116 116),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1554 29),Z2787,(R Z4832 u8 8)⟩,⟨⟨Z531,Z7248,Z531,Z531⟩,Z1827,(R u124 (R (R Z3100 u92 92) u116 116) 124),Z5118⟩,⟨⟨(R u84 Z967 84),(R (R (R Z7822 u64 64) u108 108) u116 116),(R u84 Z967 84),(R u84 Z967 84)⟩,Z2151,Z3496,Z5579⟩,⟨Z1322,(R u113 Z2508 113),Z3886,(R Z6212 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6366,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1383,(R u49 Z2576 49),Z4596⟩,⟨⟨Z297,(R Z6664 u116 116),Z297,Z297⟩,(R (R Z1654 u88 88) u92 92),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z4868 u8 8) u103 103)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z7590 u108 108),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1870 u108 108) u116 116),Z3258,Z5158⟩,⟨(R u93 Z1083 93),(R Z2236 u108 108),Z3619,Z5736⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6448 u64 64),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u93 Z1487 93),(R (R Z2651 u20 20) u56 56),(R Z4766 u8 8)⟩,⟨⟨Z386,(R Z6856 u108 108),Z386,Z386⟩,Z1756,(R u124 Z2983 124),(R Z4897 u8 8)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z7736,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,(R Z1971 u110 110),(R u120 Z3304 120),Z5280⟩,⟨(R u24 Z1149 24),(R u109 Z2323 109),Z3765,Z5968⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z6546 u116 116),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R u29 Z1507 29),Z2770,(R Z4807 u8 8)⟩,⟨⟨(R u76 Z497 76),(R Z6995 u116 116),(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1814 u103 103),(R u124 Z3030 124),Z5097⟩,⟨⟨(R u84 Z920 84),(R (R Z7776 u108 108) u116 116),(R u84 Z920 84),(R u84 Z920 84)⟩,Z2074,Z3417,Z5501⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R u109 Z2421 109),Z3850,Z6068⟩⟩,⟨⟨⟨Z267,Z6596,Z267,Z267⟩,(R u29 Z1565 29),(R u120 Z2815 120),(R Z4842 u8 8)⟩,⟨⟨(R u76 Z542 76),(R Z7259 u116 116),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1831,(R u124 (R (R (R Z3104 u92 92) u108 108) u116 116) 124),Z5126⟩,⟨Z979,Z2171,Z3503,Z5606⟩,⟨Z1341,(R u49 Z2524 49),(R Z4023 u8 8),(R Z6232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6260,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1354 u92 92),(R u49 Z2529 49),Z4152⟩,⟨⟨Z282,(R Z6608 u116 116),Z282,Z282⟩,(R u93 Z1580 93),Z2828,(R Z4850 u8 8)⟩,⟨⟨(R u76 Z547 76),(R Z7363 u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,Z1836,Z3158,Z5137⟩,⟨(R (R (R (R u84 Z1037 84) u88 88) u92 92) u116 116),(R (R Z2188 u108 108) u110 110),Z3564,Z5645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6388,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1407 u92 92),(R u49 Z2588 49),Z4668⟩,⟨⟨Z329,Z6692,Z329,Z329⟩,(R u113 (R u65 Z1704 65) 113),(R u113 Z2928 113),(R Z4875 u8 8)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z7617 u64 64) u108 108),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1924,(R u124 Z3291 124),(R Z5170 u103 103)⟩,⟨(R u24 Z1108 24),Z2243,Z3641,Z5778⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6516 u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1493 93),(R u113 Z2708 113),(R Z4775 u8 8)⟩,⟨⟨(R u65 Z440 65),Z6885,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1763,(R u124 Z2988 124),Z5062⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7747 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1983,Z3318,Z5441⟩,⟨Z1186,(R u46 (R u45 Z2332 45) 46),Z3795,Z5996⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6566 u64 64),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u93 Z1531 93),(R u120 Z2775 120),(R Z4815 u8 8)⟩,⟨⟨Z502,(R Z7008 u64 64),Z502,Z502⟩,Z1820,(R u124 Z3035 124),Z5104⟩,⟨⟨(R u84 Z925 84),(R Z7783 u116 116),(R u84 Z925 84),(R u84 Z925 84)⟩,(R u109 Z2115 109),Z3463,Z5526⟩,⟨(R u93 Z1287 93),(R u80 Z2470 80),Z3868,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6276,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1359 u92 92),(R u113 Z2553 113),Z4172⟩,⟨⟨Z289,(R Z6636 u108 108),Z289,Z289⟩,(R u93 Z1591 93),(R u120 Z2869 120),(R Z4854 u8 8)⟩,⟨⟨Z564,Z7522,Z564,Z564⟩,Z1848,Z3206,Z5146⟩,⟨(R u29 Z1044 29),Z2199,Z3581,Z5700⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6408 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1411 u92 92),(R u113 Z2612 113),(R Z4754 u8 8)⟩,⟨⟨(R Z348 u103 103),(R Z6841 u108 108),(R Z348 u103 103),(R Z348 u103 103)⟩,Z1725,Z2942,(R Z4883 u8 8)⟩,⟨⟨Z776,(R (R Z7698 u92 92) u108 108),Z776,Z776⟩,Z1943,(R u124 Z3297 124),Z5185⟩,⟨Z1140,(R Z2263 u60 60),Z3651,Z5809⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6532 u64 64) u92 92),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1499 93),Z2734,(R Z4782 u8 8)⟩,⟨⟨(R Z483 u12 12),Z6954,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1786,Z2999,Z5088⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7753 u64 64) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2030,Z3326,Z5459⟩,⟨Z1193,(R u46 (R u45 Z2336 45) 46),Z3811,(R Z6006 u116 116)⟩⟩,⟨⟨⟨Z194,(R Z6574 u108 108),Z194,Z194⟩,(R u93 Z1535 93),Z2779,(R Z4824 u8 8)⟩,⟨⟨Z512,(R Z7030 u64 64),Z512,Z512⟩,Z1824,Z3051,Z5110⟩,⟨⟨(R Z958 u20 20),(R (R Z7802 u64 64) u108 108),(R Z958 u20 20),(R Z958 u20 20)⟩,(R u109 Z2128 109),Z3491,Z5545⟩,⟨Z1304,(R u49 Z2490 49),Z3881,Z6196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6292 u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1380,(R u113 Z2557 113),Z4564⟩,⟨⟨Z294,(R (R Z6652 u64 64) u108 108),Z294,Z294⟩,(R u93 Z1595 93),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R Z4861 u8 8)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z7533 u116 116),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,(R Z1866 u108 108),(R (R (R Z3234 u47 47) u61 61) u64 64),Z5155⟩,⟨(R u93 Z1076 93),Z2232,Z3613,Z5723⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6428 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u93 Z1484 93),(R u113 Z2616 113),(R Z4761 u8 8)⟩,⟨⟨(R Z352 u103 103),(R Z6849 u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,Z1737,(R u124 Z2976 124),(R Z4892 u8 8)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z7733,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,Z1962,(R u124 (R u120 Z3301 120) 124),Z5257⟩,⟨(R Z1145 u88 88),(R u109 Z2319 109),Z3758,Z5956⟩⟩,⟨⟨⟨Z139,Z6540,Z139,Z139⟩,(R u29 Z1504 29),(R u120 Z2762 120),(R Z4804 u8 8)⟩,⟨⟨Z491,(R Z6970 u64 64),Z491,Z491⟩,Z1811,(R u124 Z3026 124),Z5093⟩,⟨⟨(R Z905 u20 20),(R Z7769 u108 108),(R Z905 u20 20),(R Z905 u20 20)⟩,(R u120 Z2070 120),Z3352,(R Z5483 u103 103)⟩,⟨(R Z1198 u88 88),(R u109 Z2409 109),Z3821,Z6020⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6584,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1556 29),Z2804,(R Z4833 u8 8)⟩,⟨⟨(R Z536 u12 12),(R Z7250 u108 108),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1828,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z5119 u103 103)⟩,⟨(R u84 Z968 84),Z2152,Z3498,Z5580⟩,⟨Z1323,(R u113 Z2521 113),(R Z3979 u8 8),Z6216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6368,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1386,(R u49 Z2577 49),Z4603⟩,⟨⟨Z298,(R Z6668 u116 116),Z298,Z298⟩,(R u49 (R u1 Z1669 1) 49),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R Z4869 u8 8)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z7591 u116 116),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u109 Z1905 109),Z3259,Z5160⟩,⟨(R u93 Z1088 93),(R Z2237 u108 108),Z3620,Z5738⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6496 u92 92),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u93 Z1488 93),(R (R Z2652 u20 20) u60 60),(R Z4767 u8 8)⟩,⟨⟨(R u80 Z397 80),(R Z6857 u116 116),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1759,(R u124 Z2984 124),(R Z4903 u8 8)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z7737,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,(R Z1972 u110 110),(R u120 Z3305 120),Z5305⟩,⟨(R u24 Z1154 24),(R u109 Z2325 109),Z3773,Z5976⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R Z6548 u116 116),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R u29 Z1509 29),(R u120 Z2771 120),(R Z4808 u8 8)⟩,⟨⟨(R u76 Z498 76),Z6996,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1815,(R u124 Z3031 124),Z5100⟩,⟨⟨(R u84 Z921 84),(R Z7777 u108 108),(R u84 Z921 84),(R u84 Z921 84)⟩,(R u120 Z2075 120),Z3418,Z5502⟩,⟨(R u29 Z1255 29),(R u109 Z2424 109),Z3854,(R Z6074 u108 108)⟩⟩,⟨⟨⟨Z275,(R Z6598 u64 64),Z275,Z275⟩,(R u29 Z1566 29),(R u120 Z2817 120),(R Z4843 u8 8)⟩,⟨⟨(R u76 Z543 76),(R Z7264 u64 64),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1832,(R u109 (R u93 Z3141 93) 109),Z5128⟩,⟨Z980,Z2182,Z3505,Z5611⟩,⟨Z1342,(R u49 Z2525 49),(R Z4031 u8 8),Z6240⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14392 ok14392)
