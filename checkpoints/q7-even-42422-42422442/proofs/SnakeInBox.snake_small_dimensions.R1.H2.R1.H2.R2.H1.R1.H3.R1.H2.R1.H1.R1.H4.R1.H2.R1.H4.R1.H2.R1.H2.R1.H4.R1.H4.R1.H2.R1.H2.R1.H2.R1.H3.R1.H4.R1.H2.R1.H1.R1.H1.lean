import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s41504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662549) (lf 9445615746041636225032) (lf 57349)) (node (lf 352291) (lf 10201096216) (lf 9003056050843736145988) (lf 352291)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 135254830145686) (lf 738675560972320788) (lf 135254830145686) (lf 135254830145686))) (node (node (lf 9740205143286557491204) (lf 9445881521099197104318) (lf 1044913185855422478) (lf 9740205143286557491204)) (node (lf 7181033515) (lf 878297595318222876) (lf 7181033515) (lf 7181033515)) (node (lf 1153027620231151800) (lf 7527172387765978988572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827031) (lf 90170356072484) (lf 1827031) (lf 1827031))) (node (node (lf 29139004497941) (lf 3162411) (lf 792723699068698660) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 131953475477556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 8265006136212335362102) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 101165472350264) (lf 16443547845) (lf 16443547845))) (node (node (lf 3825410071) (lf 3178841) (lf 9445831935316424818726) (lf 3825410071)) (node (lf 30239992635415) (lf 86871619387416) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513262256791060552) (lf 1044920334828765192) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8855504637150434525356) (lf 138004682096728) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1597575) (lf 17114783975) (lf 1107960283043397640) (lf 1597575)) (node (lf 15369281669) (lf 12215148598) (lf 1099005860212703302) (lf 15369281669)) (node (lf 532541) (lf 123158187999296) (lf 532541) (lf 532541)) (node (lf 761931) (lf 137998642118676) (lf 761931) (lf 761931))) (node (node (lf 11476770955) (lf 141303419248833) (lf 882786895523250196) (lf 11476770955)) (node (lf 33538393350157) (lf 819741998096760862) (lf 33538393350157) (lf 33538393350157)) (node (lf 97926681115943860034904130) (lf 6641611587432091074604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345490641) (lf 1130504672680280102) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 99516071190661) (lf 3424567) (lf 936838887815823396) (lf 99516071190661)) (node (lf 16174686381) (lf 954868679756505152) (lf 16174686381) (lf 16174686381)) (node (lf 44535388921925) (lf 1080980471687053376) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 107762542116932) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462613) (lf 3162467) (lf 1153018270220599344) (lf 101715094462613)) (node (lf 105015642742935) (lf 98966515908636) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167571) (lf 698140415009931276) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 1130534364192292972) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630683653) (lf 16577798329) (lf 9076536751577721241612) (lf 4630683653)) (node (lf 100617059360903) (lf 14362001475) (lf 9445795929609149972560) (lf 100617059360903)) (node (lf 4362592303) (lf 16107864148) (lf 4362592303) (lf 4362592303)) (node (lf 1728715) (lf 792718756635082774) (lf 1728715) (lf 1728715))) (node (node (lf 112710479093893) (lf 3260681) (lf 7674584207470803320854) (lf 112710479093893)) (node (lf 6936768500368374268044) (lf 810742495423397932) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8412670170696942895236) (lf 7527172396562072010796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1107976778201088038) (lf 1925349) (lf 1925349))) (node (node (lf 47832447000599) (lf 3547567) (lf 1062939679261392932) (lf 47832447000599)) (node (lf 29140480991253) (lf 131954818441288) (lf 29140480991253) (lf 29140480991253)) (node (lf 130305886871749) (lf 1144046260438679628) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 138002668585030) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946329101) (lf 3244399) (lf 8560172056890246201400) (lf 1946329101)) (node (lf 1405158271937314840) (lf 112160789856286) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074417) (lf 9445372551661757775880) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 4764803079) (lf 1711438234930479196) (lf 9445831921022773657612) (lf 4764803079)) (node (lf 12416491657) (lf 819738699561877528) (lf 12416491657) (lf 12416491657)) (node (lf 12819226783) (lf 7822230218754297856024) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045))) (node (node (lf 10671480967) (lf 3522845) (lf 9445669796933746163734) (lf 10671480967)) (node (lf 91276186993368266130636814) (lf 1144021519279570988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 7379517383576880857140) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 1130533260654116912) (lf 7852597349) (lf 7852597349))) (node (node (lf 118208171532435) (lf 3391821) (lf 7674728331454972461094) (lf 118208171532435)) (node (lf 134702591025301) (lf 131955624009812) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898083468) (lf 1130493675550572552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 138002668650576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 999903581552459926) (lf 3416479) (lf 936856480001867844) (lf 999903581552459926)) (node (lf 12416622745) (lf 139649520484396) (lf 12416622745) (lf 12416622745)) (node (lf 1098999269653250196) (lf 747682759824424974) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445818464107209818288) (lf 9445480638052814864392) (lf 9445818464107209818288) (lf 9445818464107209818288))))) (node (node (node (node (lf 155655) (lf 16443416757) (lf 1062924286098456584) (lf 155655)) (node (lf 1466531) (lf 13087506460) (lf 114355115524166) (lf 1466531)) (node (lf 2056383) (lf 105565330604086) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 792714901499109396) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1188989885655097348) (lf 8658083905) (lf 1152999578523074574) (lf 1188989885655097348)) (node (lf 15772000427) (lf 878307490923020316) (lf 15772000427) (lf 15772000427)) (node (lf 1597507) (lf 1080959578684112926) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 1062939682415673380) (lf 1826975) (lf 1826975))) (node (node (lf 83418980840616371656237074) (lf 3359023) (lf 8707655926492527198244) (lf 83418980840616371656237074)) (node (lf 1369129474381430828) (lf 864791188510081078) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1044949476249731208) (lf 1080973873946099766) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1892455) (lf 1130533261190987832) (lf 1892455) (lf 1892455))) (node (node (lf 48932092846103) (lf 3342681) (lf 8707691961886615994416) (lf 48932092846103)) (node (lf 93694038668630720082395158) (lf 100065759117336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027432137) (lf 1071941932593037320) (lf 14027432137) (lf 14027432137)) (node (lf 1957999) (lf 140747891277912) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335443) (lf 16577781943) (lf 9445831918823750402056) (lf 1335443)) (node (lf 1368103) (lf 12885450816) (lf 1153052355081388102) (lf 1368103)) (node (lf 4094009373) (lf 116561655005256) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 936830091722801172) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 918821190502998046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97926681115943859833552900) (lf 7084360466799689891884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589668572) (lf 137999849930790) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 117108525670533) (lf 3211577) (lf 1071946878650204196) (lf 117108525670533)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 1144046259633373248) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 1062957274601717828) (lf 16577781927) (lf 16577781927))) (node (node (lf 84122707067016) (lf 3342691) (lf 1044931877553242160) (lf 84122707067016)) (node (lf 9076653869361651925158) (lf 112160655638556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 1130494775330652172) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 1108015261108060268) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 11074084997) (lf 17248886969) (lf 9445525676248111906828) (lf 11074084997)) (node (lf 12416508069) (lf 15033172035) (lf 1153049056546455640) (lf 12416508069)) (node (lf 4228309023) (lf 139652339056726) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 882790749182656534) (lf 1663131) (lf 1663131))) (node (node (lf 918820095354028164) (lf 3244301) (lf 9445471638550141501462) (lf 918820095354028164)) (node (lf 8707709974640019669132) (lf 900814494413422636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12027736550504451858498) (lf 7822338316140471222316) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925351) (lf 1130504673351368752) (lf 1925351) (lf 1925351))) (node (node (lf 84023517546404981246148614) (lf 3293509) (lf 1153011673150980132) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 1144024269602144328) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724033677) (lf 138004682096667) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 127553751547974) (lf 15638241481) (lf 15638241481))) (node (node (lf 121506572181645) (lf 3195253) (lf 1044936275599605816) (lf 121506572181645)) (node (lf 12416639157) (lf 16107421726) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726246480931749908) (lf 1071941932861472780) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347177) (lf 6124994647185017716744) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617434119) (lf 1711431637323710524) (lf 6493992582353198022670) (lf 2617434119)) (node (lf 15637881009) (lf 954852741401444376) (lf 15637881009) (lf 15637881009)) (node (lf 1581121) (lf 7527136356769936703512) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 747687708499165220) (lf 14832803997) (lf 14832803997))) (node (node (lf 1204243) (lf 3178789) (lf 9076861016248450646038) (lf 1204243)) (node (lf 131403519221927) (lf 900827139535339566) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933703852101) (lf 7527172400960118521908) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 1130537658700693552) (lf 7315693637) (lf 7315693637))) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 91265371258918) (lf 6715326495144419672198)) (node (lf 9002857885867424759972) (lf 1008923977362178134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966988943) (lf 1130500272620437512) (lf 14966988943) (lf 14966988943)) (node (lf 7315693645) (lf 1130533262801600592) (lf 7315693645) (lf 7315693645))) (node (node (lf 4362330141) (lf 3539325) (lf 936856480538820676) (lf 4362330141)) (node (lf 1515673) (lf 109962840309806) (lf 1515673) (lf 1515673)) (node (lf 65426915254295) (lf 1130511268139532302) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1106053) (lf 69826975260727) (lf 1152996279988043784) (lf 1106053)) (node (lf 10773348927599370608674) (lf 11544059948) (lf 1153035862406725702) (lf 10773348927599370608674)) (node (lf 1400987) (lf 117659958689846) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 882786895388696596) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10268778629) (lf 17249067233) (lf 6789140490831622602772) (lf 10268778629)) (node (lf 1417261) (lf 131954482839580) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 7822284265248361283614) (lf 680003) (lf 680003)) (node (lf 6510338129) (lf 1098968479434702884) (lf 6510338129) (lf 6510338129))) (node (node (lf 99516071190675) (lf 3244337) (lf 828752497295687716) (lf 99516071190675)) (node (lf 167130062790700) (lf 1008906378532118582) (lf 167130062790700) (lf 167130062790700)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759285257) (lf 3473755) (lf 882802289893998640) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 116558433779736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16174948553) (lf 1107970729612066824) (lf 16174948553) (lf 16174948553)) (node (lf 13503584176538450182190) (lf 1071984265065775208) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 872488965) (lf 140204310323415) (lf 7231862344203410636812) (lf 872488965)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 1071971067906162768) (lf 10847144907794593103878)) (node (lf 12953559213) (lf 139651399532616) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643))) (node (node (lf 42333143932933) (lf 3293443) (lf 9445669795834234535956) (lf 42333143932933)) (node (lf 97318390292621) (lf 963877533244899358) (lf 97318390292621) (lf 97318390292621)) (node (lf 125908377215173) (lf 1080962878158569516) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 137999850078246) (lf 843877) (lf 843877))) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 936838888352776228) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 1144021520621748288) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 8265096218100487585864) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621353597059760200) (lf 1098986071620747332) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1269787) (lf 3260777) (lf 1153018270220746800) (lf 1269787)) (node (lf 1515577) (lf 16107405340) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 1130504670935449612) (lf 1744981) (lf 1744981)) (node (lf 17114718383) (lf 1153059509289091182) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 13221601413) (lf 135256306679992) (lf 76971720097804) (lf 13221601413)) (node (lf 11879637129) (lf 1966275) (lf 1108016358136594520) (lf 11879637129)) (node (lf 8523341855) (lf 1080949682676662296) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 936833944711200790) (lf 6510321741) (lf 6510321741))) (node (node (lf 918828892453707908) (lf 3293455) (lf 7231952421693516349462) (lf 918828892453707908)) (node (lf 34637904994343) (lf 954857684640227372) (lf 34637904994343) (lf 34637904994343)) (node (lf 12027736550504384708614) (lf 7822239238048180518958) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925315) (lf 138000521019440) (lf 1925315) (lf 1925315))) (node (node (lf 118207768879251) (lf 3227975) (lf 9445795905419894161444) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 1008918479804039244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130306960629957) (lf 1130480481410842632) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908937) (lf 130852286480454) (lf 1908937) (lf 1908937))) (node (node (lf 990895282651873420) (lf 3277175) (lf 1044936275599753272) (lf 990895282651873420)) (node (lf 12416639129) (lf 100067101294636) (lf 12416639129) (lf 12416639129)) (node (lf 134705007206597) (lf 1107970729880502284) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057660081) (lf 7231862342004387381256) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10134560903) (lf 14093889002893308969022) (lf 738668410120208398) (lf 10134560903)) (node (lf 1044936280432230564) (lf 131951596429336) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8657575993) (lf 9371810764144247308312) (lf 8657575993) (lf 8657575993)) (node (lf 6510338079) (lf 828752501791981604) (lf 6510338079) (lf 6510338079))) (node (node (lf 14161191059) (lf 3309861) (lf 7674593222366639472676) (lf 14161191059)) (node (lf 131403384971407) (lf 1144021519413788718) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933166948361) (lf 1080973873811882036) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1153059505128341552) (lf 6778560549) (lf 6778560549))) (node (node (lf 7896026205551489900678) (lf 3391829) (lf 8707800042780114944038) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 1144031966183538774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130856783577290) (lf 1130511267736879112) (lf 130856783577290) (lf 130856783577290)) (node (lf 132507057873101) (lf 1107999867945271376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 6510092319) (lf 3441023) (lf 9076734940747651481668) (lf 6510092319)) (node (lf 516147) (lf 123156980039726) (lf 516147) (lf 516147)) (node (lf 103366625961301253300994070) (lf 137998239465486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880275) (lf 882780298453483528) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1597573) (lf 13798700558169410289718) (lf 1044909887320686600) (lf 1597573)) (node (lf 11611185285) (lf 13087653934) (lf 134148203937862) (lf 11611185285)) (node (lf 1548349) (lf 109964048269376) (lf 1548349) (lf 1548349)) (node (lf 12691792317210438565912) (lf 137998641971220) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 900803497552822404) (lf 141304358772929) (lf 9445471637450629873684) (lf 900803497552822404)) (node (lf 59926403964965) (lf 878296495940796446) (lf 59926403964965) (lf 59926403964965)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 1153059504323035172) (lf 6510288977) (lf 6510288977))) (node (node (lf 117110136283283) (lf 3424565) (lf 882795691616272420) (lf 117110136283283)) (node (lf 12953460911) (lf 900825483422752832) (lf 12953460911) (lf 12953460911)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 107762541969476) (lf 7986798663) (lf 7986798663))) (node (node (lf 5972893705) (lf 3375457) (lf 9445615768031868780592) (lf 5972893705)) (node (lf 135802102669463) (lf 139648178307096) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353741) (lf 1153059502443986952) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 1108013062084804712) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1409392645) (lf 16577896681) (lf 8560027917512914272268) (lf 1409392645)) (node (lf 15503581351) (lf 14228414548) (lf 8707908152260916215888) (lf 15503581351)) (node (lf 12684992669) (lf 16107798604) (lf 12684992669) (lf 12684992669)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027))) (node (node (lf 9887797121270128132100) (lf 3547567) (lf 9076861015148939018260) (lf 9887797121270128132100)) (node (lf 130304007577765) (lf 131954482855966) (lf 130304007577765) (lf 130304007577765)) (node (lf 117111747289221) (lf 1080963977670213676) (lf 117111747289221) (lf 117111747289221)) (node (lf 942183) (lf 1130533259983028262) (lf 942183) (lf 942183))) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 9002947946860493013028) (lf 7822230220957885309060)) (node (lf 8929043885775664726162) (lf 954873085252239432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939107644646129676) (lf 1144046260170244168) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145191) (lf 1153029265336860699) (lf 16175145191) (lf 16175145191))) (node (node (lf 1302683) (lf 3244397) (lf 9445831940813982957616) (lf 1302683)) (node (lf 35737953542169) (lf 98966650126366) (lf 35737953542169) (lf 35737953542169)) (node (lf 64327403610181) (lf 137998105100300) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107217) (lf 1153059509825962102) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1105927) (lf 2056435) (lf 1044912086343942156) (lf 1105927)) (node (lf 15637733513) (lf 878287699444989976) (lf 9076870070726705397868) (lf 15637733513)) (node (lf 17114341567) (lf 7527046284777389129752) (lf 17114341567) (lf 17114341567)) (node (lf 761941) (lf 1130531059885998102) (lf 761941) (lf 761941))) (node (node (lf 96217938911371) (lf 3326231) (lf 936831191234428950) (lf 96217938911371)) (node (lf 25841409253391) (lf 131952939393068) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 7379562416274619760686) (lf 57729259987013) (lf 57729259987013)) (node (lf 1597603) (lf 138000521166896) (lf 1597603) (lf 1597603))) (node (node (lf 100615582834823) (lf 3244363) (lf 9445525690541763067942) (lf 100615582834823)) (node (lf 134702322573477) (lf 963886881576763476) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117504253868195217548) (lf 1130484879457419272) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960523) (lf 138005219033158) (lf 7449960523) (lf 7449960523))) (node (node (lf 86441664369572064459407374) (lf 3187075) (lf 9076861034940148318264) (lf 86441664369572064459407374)) (node (lf 106115288703129) (lf 116559775957036) (lf 106115288703129) (lf 106115288703129)) (node (lf 990909030104334484) (lf 1130484879860072462) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419117745) (lf 9445471630853560107016) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 11208417415) (lf 141304358953199) (lf 828740402667782158) (lf 11208417415)) (node (lf 1044936280432214152) (lf 711654507528044572) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 141300197728433) (lf 1080950782456741916) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321431) (lf 90170355925028) (lf 15101321431) (lf 15101321431))) (node (node (lf 1220629) (lf 3227943) (lf 9076545771971115532324) (lf 1220629)) (node (lf 7010555477762724118670) (lf 900818892459933748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 57729796874249) (lf 7379562420672666271798) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 138001057890360) (lf 15638241445) (lf 15638241445))) (node (node (lf 13745439023113) (lf 3408215) (lf 1098969576328855590) (lf 13745439023113)) (node (lf 65424767508531) (lf 1144037459110920259) (lf 65424767508531) (lf 65424767508531)) (node (lf 130856783577230) (lf 1130517864806744072) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507057823917) (lf 127553751547992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6510092313) (lf 107212852977692) (lf 1071964470836396100) (lf 6510092313)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 135254830145746) (lf 1071941932995690510) (lf 135254830145746) (lf 135254830145746)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157)))))) (node (node (node (node (node (lf 155653) (lf 16443662517) (lf 936823494653034504) (lf 155653)) (node (lf 1351843) (lf 13087473688) (lf 9445777908613570691140) (lf 1351843)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951382) (lf 1130493676355878932) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 1188989884648439812) (lf 9408965512754617893054) (lf 1152999578522927118) (lf 1188989884648439812)) (node (lf 90068884478223274941366282) (lf 810733699330375708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1153027620231151792) (lf 8265042150715703230492) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17114587351) (lf 137999715860516) (lf 17114587351) (lf 17114587351))) (node (node (lf 46731190542357) (lf 3375405) (lf 7674638258362913259556) (lf 46731190542357)) (node (lf 8781505959233624260750) (lf 131954483036212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035209) (lf 7822320307239519846454) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 138001058037816) (lf 16443547813) (lf 16443547813))) (node (node (lf 5972893719) (lf 3211609) (lf 7231952435987167510576) (lf 5972893719)) (node (lf 65424633258023) (lf 94568200896536) (lf 65424633258023) (lf 65424633258023)) (node (lf 1513262256791060552) (lf 1130531058946473992) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1080994218401956012) (lf 134150821412952) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1204363) (lf 17114783959) (lf 1152996279988191240) (lf 1204363)) (node (lf 99517413499013) (lf 12214362166) (lf 1153049056546455622) (lf 99517413499013)) (node (lf 4094074925) (lf 16107700288) (lf 4094074925) (lf 4094074925)) (node (lf 761883) (lf 1044920335634071572) (lf 761883) (lf 761883))) (node (node (lf 13624254603) (lf 1157564758318907584) (lf 882786896731209748) (lf 13624254603)) (node (lf 59926672416781) (lf 864777994370547742) (lf 59926672416781) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 7084333445201925619756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474257) (lf 882796796832153638) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 117108257235077) (lf 3506487) (lf 90165859631140) (lf 117108257235077)) (node (lf 132504104607917) (lf 954870336271843392) (lf 132504104607917) (lf 132504104607917)) (node (lf 44535388921869) (lf 9371909865326282195008) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 138001863344196) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 3195235) (lf 936845485422542896) (lf 101715094462601)) (node (lf 135802505322663) (lf 100066027552796) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704933395) (lf 738675560435449868) (lf 5704933395) (lf 5704933395)) (node (lf 16175194287) (lf 1099008061853302892) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630814725) (lf 17248985321) (lf 9445471633052583362572) (lf 4630814725)) (node (lf 127005875364007) (lf 14362894422) (lf 9445831958406169002064) (lf 127005875364007)) (node (lf 4362592287) (lf 139652204838996) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 3293449) (lf 738672808166719510) (lf 112711552835717)) (node (lf 8707709976289488486564) (lf 878300894926897196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8412670172895966150788) (lf 7822320301741961707564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1130538757541249062) (lf 1990885) (lf 1990885))) (node (node (lf 47832447049751) (lf 3178821) (lf 1071946878650351652) (lf 47832447049751)) (node (lf 64324987412517) (lf 131954817695811) (lf 64324987412517) (lf 64324987412517)) (node (lf 112713566560397) (lf 1144046260975550548) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 5906153499) (lf 16175145189) (lf 16175145189))) (node (node (lf 33537050976269) (lf 3285391) (lf 9445615772429915291704) (lf 33537050976269)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762974726248130400632900) (lf 1130531059214909452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363537) (lf 6789068426640514777096) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 1543626759) (lf 1711438234930479164) (lf 6051198666989325418510) (lf 1543626759)) (node (lf 15637880997) (lf 864774695835664408) (lf 15637880997) (lf 15637880997)) (node (lf 17114325167) (lf 7084369463003828371480) (lf 17114325167) (lf 17114325167)) (node (lf 15101305037) (lf 1107970730551590934) (lf 15101305037) (lf 15101305037))) (node (node (lf 11745222791) (lf 3359007) (lf 1044917583902081046) (lf 11745222791)) (node (lf 91277957943850287122169894) (lf 878301994572759086) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1071953478740197424) (lf 7047258181) (lf 7047258181))) (node (node (lf 100615985488007) (lf 3440973) (lf 882796792335859750) (lf 100615985488007)) (node (lf 103915996881045) (lf 1144030862041055299) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730827) (lf 747682759421771784) (lf 16040730827) (lf 16040730827)) (node (lf 1941613) (lf 1044949473161969744) (lf 1941613) (lf 1941613))) (node (node (lf 999903581552459918) (lf 3441021) (lf 107758045675588) (lf 999903581552459918)) (node (lf 12953526425) (lf 98967723868206) (lf 12953526425) (lf 12953526425)) (node (lf 1761367) (lf 1130494775464869902) (lf 1761367) (lf 1761367)) (node (lf 9445818464106941382832) (lf 7231916385199915925512) (lf 9445818464106941382832) (lf 9445818464106941382832))))) (node (node (node (node (lf 548871) (lf 1103514964915290292) (lf 1071931485487415304) (lf 548871)) (node (lf 1351717) (lf 10940039198) (lf 1044949469739221062) (lf 1351717)) (node (lf 1466539) (lf 109963377180726) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 792718756500865044) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 10268778631) (lf 70927023611969) (lf 9076861011850404134926) (lf 10268778631)) (node (lf 11745452171) (lf 900827138327379996) (lf 11745452171) (lf 11745452171)) (node (lf 565315) (lf 7084360459103108497438) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1130533259848810532) (lf 17114587295) (lf 17114587295))) (node (node (lf 83418980840614172431630340) (lf 3457327) (lf 9445525689442251440164) (lf 83418980840614172431630340)) (node (lf 1369129474381430828) (lf 900819991971561526) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 127556839309448) (lf 1080976072969388086) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449944167) (lf 1130534360702631992) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677893641) (lf 3359067) (lf 9445561724836340236336) (lf 1677893641)) (node (lf 93696104730989123407855654) (lf 105563317338136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206733) (lf 1130534357481406472) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 140754333728856) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1597587) (lf 16577650871) (lf 7231790286609372577804) (lf 1597587)) (node (lf 30239724199943) (lf 13087801408) (lf 1153055653616320582) (lf 30239724199943)) (node (lf 499757) (lf 117661166649416) (lf 499757) (lf 499757)) (node (lf 679963) (lf 1071941933398343700) (lf 679963) (lf 679963))) (node (node (lf 1155085) (lf 3219847) (lf 81369766608916) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 918841536971112478) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117111747322053) (lf 7379508371979579588652) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942032) (lf 936839992360697894) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117110136348821) (lf 3277113) (lf 1098968476817080356) (lf 117110136348821)) (node (lf 3691421747) (lf 131954280783936) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 7822338331533634011208) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365787996326) (lf 1130533261996294212) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 101165338640532) (lf 3178857) (lf 1062946276331159600) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 116558702215196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309215443) (lf 792718755963994124) (lf 16309215443) (lf 16309215443)) (node (lf 17114718439) (lf 1130538762238869612) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 13221568645) (lf 140753999134952) (lf 9445561705045130936332) (lf 13221568645)) (node (lf 11208532105) (lf 15033983072) (lf 1099008059235991640) (lf 11208532105)) (node (lf 8523341879) (lf 16107962464) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956932425629850) (lf 1130511268676403222) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891447050372) (lf 3260685) (lf 747680006213517334) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 900827139401121836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027664485213765386246) (lf 1144046258291195948) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892547) (lf 882802294390292528) (lf 1892547) (lf 1892547))) (node (node (lf 84023517546408279848181766) (lf 3342661) (lf 8781695104366632828964) (lf 84023517546408279848181766)) (node (lf 64324987297813) (lf 954875276826345539) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960662733) (lf 138005084799003) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 138004279394374) (lf 16175145161) (lf 16175145161))) (node (node (lf 846763051944411276) (lf 3277173) (lf 1153022668267110456) (lf 846763051944411276)) (node (lf 12953526455) (lf 139648580960286) (lf 12953526455) (lf 12953526455)) (node (lf 102762974726248130400518164) (lf 1130534357749841932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856721) (lf 7231799291609604079624) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4764917767) (lf 2089087) (lf 6789140487533087719438) (lf 4764917767)) (node (lf 15637815433) (lf 954846689523949592) (lf 15637815433) (lf 15637815433)) (node (lf 35738222010417) (lf 7822284261949826400280) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832738461) (lf 1130494776941264932) (lf 14832738461) (lf 14832738461))) (node (node (lf 1543675923) (lf 3195173) (lf 6789149506826970382372) (lf 1543675923)) (node (lf 131403519221903) (lf 918829992434565166) (lf 131403519221903) (lf 131403519221903)) (node (lf 57729796874309) (lf 7822320306140008218676) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1107982275759226928) (lf 7315693605) (lf 7315693605))) (node (node (lf 7895918115861830975622) (lf 3244369) (lf 1044926379994955814) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 131955757334595) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040730767) (lf 828747552714588168) (lf 16040730767) (lf 16040730767)) (node (lf 7315693613) (lf 1130534362313244752) (lf 7315693613) (lf 7315693613))) (node (node (lf 6509813789) (lf 3359103) (lf 8560226106682844512324) (lf 6509813789)) (node (lf 516157) (lf 112161863598126) (lf 516157) (lf 516157)) (node (lf 65427317907527) (lf 85221681184782) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896691) (lf 828737102924939272) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138821) (lf 69826975162423) (lf 936823495189987336) (lf 1138821)) (node (lf 10773348923200854310916) (lf 11543273516) (lf 127550328864838) (lf 10773348923200854310916)) (node (lf 2056363) (lf 123157516910646) (lf 2056363) (lf 2056363)) (node (lf 53332287332377) (lf 882790749048438804) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110511187370117) (lf 17249067201) (lf 738671707447132180) (lf 110511187370117)) (node (lf 26941055131685) (lf 1144000075715338268) (lf 26941055131685) (lf 26941055131685)) (node (lf 1614019) (lf 7896071241543333707806) (lf 1614019) (lf 1614019)) (node (lf 8657838175) (lf 1130537657895387172) (lf 8657838175) (lf 8657838175))) (node (node (lf 117108257235091) (lf 3309873) (lf 8560118002699601379364) (lf 117108257235091)) (node (lf 11879702701) (lf 1008913531129298998) (lf 11879702701) (lf 11879702701)) (node (lf 12175328511995280900106) (lf 7822320312737077985344) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986864231) (lf 1153022668266995739) (lf 7986864231) (lf 7986864231))) (node (node (lf 48929945329673) (lf 3490139) (lf 8560172052492199690288) (lf 48929945329673)) (node (lf 93696104730988573316399126) (lf 117657945423896) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16175079633) (lf 1130538755527983112) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735787) (lf 1130534363923857512) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1409359877) (lf 140204310192311) (lf 738667309400621068) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 13691543628) (lf 1098992666073038928) (lf 10847144912192639614982)) (node (lf 12953559197) (lf 116561923440716) (lf 12953559197) (lf 12953559197)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635))) (node (node (lf 42334217805837) (lf 3350935) (lf 1044916484390453268) (lf 42334217805837)) (node (lf 95119232770189) (lf 1008893184392585246) (lf 95119232770189) (lf 95119232770189)) (node (lf 117111478853765) (lf 9371756731943835041836) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181))) (node (node (lf 7822230220957885309074) (lf 3473723) (lf 8560226089090658467876) (lf 7822230220957885309074)) (node (lf 16308936883) (lf 918844280247222307) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 1080980472223924296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 1130537660042870852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 237595) (lf 3309929) (lf 9003074054247129382960) (lf 237595)) (node (lf 35737953558581) (lf 139648446742556) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972369477) (lf 882790748511567884) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372026984762366017710) (lf 1130538762775740532) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 11074183301) (lf 140753999036600) (lf 1044912086343794700) (lf 11074183301)) (node (lf 15637815463) (lf 17046986878) (lf 1153052355081388120) (lf 15637815463)) (node (lf 12953575607) (lf 6641539518842936737816) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 85222218203158) (lf 794717) (lf 794717))) (node (node (lf 1171471) (lf 3277077) (lf 882787995034877974) (lf 1171471)) (node (lf 26941189316623) (lf 963864884029186092) (lf 26941189316623) (lf 26941189316623)) (node (lf 1646665) (lf 7896026214343152943150) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 936845489918836784) (lf 1925283) (lf 1925283))) (node (node (lf 87421443301511) (lf 3260743) (lf 9445831934216913190948) (lf 87421443301511)) (node (lf 93091568025198314593222676) (lf 131955087138892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121509793800333) (lf 698136016694919176) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 138004682096710) (lf 1925227) (lf 1925227))) (node (node (lf 8117414155484147122316) (lf 3309943) (lf 1062950674377670712) (lf 8117414155484147122316)) (node (lf 1515703) (lf 105564659515436) (lf 1515703) (lf 1515703)) (node (lf 121510330671253) (lf 1153006726154289164) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419314385) (lf 738665110377365512) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11208302727) (lf 14093889002893308837950) (lf 8560027918612425900046) (lf 11208302727)) (node (lf 1044931881714614408) (lf 131954482806808) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8657575985) (lf 7896107267041817853976) (lf 8657575985) (lf 8657575985)) (node (lf 8523604055) (lf 1130504672546062372) (lf 8523604055) (lf 8523604055))) (node (node (lf 12013723795) (lf 3326245) (lf 747687704002871332) (lf 12013723795)) (node (lf 105015105872015) (lf 819754099167117364) (lf 105015105872015) (lf 105015105872015)) (node (lf 57729259970569) (lf 9371846808334429126708) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 882806692436803640) (lf 15906709733) (lf 15906709733))) (node (node (lf 7896026205551422750854) (lf 3424597) (lf 9445669805729839185958) (lf 7896026205551422750854)) (node (lf 1499191) (lf 131956429054048) (lf 1499191) (lf 1499191)) (node (lf 122059750981774) (lf 85221278531592) (lf 122059750981774) (lf 122059750981774)) (node (lf 132507057873069) (lf 1130538760359821392) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 4362313753) (lf 3473791) (lf 9445669822222513602628) (lf 4362313753)) (node (lf 516123) (lf 16107552814) (lf 516123) (lf 516123)) (node (lf 103367511432038939215151126) (lf 1044920335231418382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 17114783987) (lf 1062924286098604040) (lf 1138823)) (node (lf 15369347237) (lf 12080930868) (lf 135247849783366) (lf 15369347237)) (node (lf 4362575925) (lf 112163071557696) (lf 4362575925) (lf 4362575925)) (node (lf 12691760790363645214744) (lf 936833944576983060) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1006739467) (lf 17248952545) (lf 792714904183635988) (lf 1006739467)) (node (lf 33538393350181) (lf 783713201077731358) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734412161093) (lf 7896107270340352737310) (lf 46734412161093) (lf 46734412161093)) (node (lf 8657838169) (lf 792724804284579878) (lf 8657838169) (lf 8657838169))) (node (node (lf 86321931657349) (lf 3506485) (lf 7674728330355460833316) (lf 86321931657349)) (node (lf 16174686383) (lf 900827140743299136) (lf 16174686383) (lf 16174686383)) (node (lf 1925323) (lf 8265060184905422045248) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 138001863196740) (lf 7986798631) (lf 7986798631))) (node (node (lf 5973155865) (lf 3408225) (lf 936845484885590064) (lf 5973155865)) (node (lf 100617327796375) (lf 86871887822876) (lf 100617327796375) (lf 100617327796375)) (node (lf 132506252353737) (lf 698136016963354636) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194343) (lf 1130538761970434152) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483134469) (lf 16577896633) (lf 8707601870102859120652) (lf 2483134469)) (node (lf 12282290311) (lf 14227767363) (lf 9445777915210640457808) (lf 12282290311)) (node (lf 864795044384964764) (lf 139651667968076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827019) (lf 1130493676490096662) (lf 1827019) (lf 1827019))) (node (node (lf 95118293049483) (lf 3178761) (lf 9445831925420820168724) (lf 95118293049483)) (node (lf 103915728511117) (lf 1144001175226966046) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172896167502018) (lf 7379562415175108132908) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942187) (lf 1071947981182058534) (lf 942187) (lf 942187))) (node (node (lf 1237015) (lf 3375425) (lf 9076734923155465437220) (lf 1237015)) (node (lf 1482805) (lf 963880284506996808) (lf 1482805) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 1080980472492359756) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 1153029267149291588) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1269907) (lf 3309933) (lf 882806686732550200) (lf 1269907)) (node (lf 1405158271937331252) (lf 100066161770526) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 48933972254741) (lf 936833944040112140) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107185) (lf 7231754255613330292744) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1006706695) (lf 2056427) (lf 1152998479011446796) (lf 1006706695)) (node (lf 12416589989) (lf 711652308504789016) (lf 9076897092324469669996) (lf 12416589989)) (node (lf 12819292335) (lf 7084333434206809341976) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1062934734277804054) (lf 6241820701) (lf 6241820701))) (node (node (lf 10671480971) (lf 3375389) (lf 82469278236694) (lf 10671480971)) (node (lf 61026049810471) (lf 131952938606636) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 1080969475362652206) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 1044931880975925296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 118207768879239) (lf 3293515) (lf 828753596807315494) (lf 118207768879239)) (node (lf 103916265447573) (lf 1008922871206674499) (lf 103916265447573) (lf 103916265447573)) (node (lf 8707800064226900869260) (lf 698140414741495816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 140747891277894) (lf 16040960235) (lf 16040960235))) (node (node (lf 122606218043535) (lf 3219847) (lf 9445795916415010439224) (lf 122606218043535)) (node (lf 12953526453) (lf 117659287601196) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364884) (lf 698140415144149006) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445818464107210014928) (lf 7231871349203642138632) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 747680011046158471) (lf 9445881521099734106334) (lf 9445561706144642564110) (lf 747680011046158471)) (node (lf 1400875) (lf 878288799225069596) (lf 1400875) (lf 1400875)) (node (lf 141300197695665) (lf 6641602571436743295004) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843423) (lf 137999715713060) (lf 1843423) (lf 1843423))) (node (node (lf 15944596496403) (lf 3260711) (lf 9445480653445977653284) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 900827139937992756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 57730333745161) (lf 7527136373262611120182) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 936849887965347896) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759301653) (lf 3424599) (lf 1153012772662607910) (lf 31337759301653)) (node (lf 31339772698647) (lf 1144037463741677664) (lf 31339772698647) (lf 31339772698647)) (node (lf 130856783528078) (lf 74772696489992) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507057627309) (lf 138004279394392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1297071879068287000) (lf 107214463729699) (lf 1098986069003272260) (lf 1297071879068287000)) (node (lf 1548467) (lf 109963242962996) (lf 1548467) (lf 1548467)) (node (lf 122060220809366) (lf 1130534357884059662) (lf 122060220809366) (lf 122060220809366)) (node (lf 7852679253) (lf 8781532959386884407304) (lf 7852679253) (lf 7852679253)))))) (node (node (node (node (node (lf 548869) (lf 16443547861) (lf 74772696842248) (lf 548869)) (node (lf 1368227) (lf 10940022812) (lf 9076861041537218084932) (lf 1368227)) (node (lf 1564843) (lf 16107601972) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 747682760227078164) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9740205143286557491204) (lf 2105473) (lf 1044913185855569934) (lf 9740205143286557491204)) (node (lf 11745468587) (lf 819740898585133084) (lf 11745468587) (lf 11745468587)) (node (lf 1153027620231119024) (lf 1080981568782778396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 1044925283906158628) (lf 14967038111) (lf 14967038111))) (node (node (lf 46732801155093) (lf 3391789) (lf 792723700276658212) (lf 46732801155093)) (node (lf 1450033) (lf 1144013269854871604) (lf 1450033) (lf 1450033)) (node (lf 127557309112516) (lf 7896107283534492270646) (lf 127557309112516) (lf 127557309112516)) (node (lf 15369543845) (lf 1130531062167699512) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 3277145) (lf 828759093157494832) (lf 31337759301641)) (node (lf 65425170161703) (lf 95667712540696) (lf 65425170161703) (lf 65425170161703)) (node (lf 184723389907016) (lf 1062934733338279944) (lf 184723389907016) (lf 184723389907016)) (node (lf 1067481769849749676) (lf 138005084799064) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 1335435) (lf 17114783927) (lf 9076861008551869251592) (lf 1335435)) (node (lf 125906229502117) (lf 13087719478) (lf 1108015258624950342) (lf 125906229502117)) (node (lf 4094074909) (lf 139650862661696) (lf 4094074909) (lf 4094074909)) (node (lf 778315) (lf 1130531059751780372) (lf 778315) (lf 778315))) (node (node (lf 11476787339) (lf 3162371) (lf 8560172037099036901396) (lf 11476787339)) (node (lf 59926403915789) (lf 878307491057238046) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 7379481350381815316524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 1130511269750145062) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117110136316053) (lf 3522871) (lf 1044925280483328036) (lf 117110136316053)) (node (lf 16174817457) (lf 963875879145463872) (lf 16174817457) (lf 16174817457)) (node (lf 59928551710789) (lf 1080987068756918336) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1044942876092203076) (lf 16577847527) (lf 16577847527))) (node (node (lf 101715094446217) (lf 3228003) (lf 8707800048277673082928) (lf 101715094446217)) (node (lf 135801968320663) (lf 105563585773596) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430150867) (lf 1130493675819008012) (lf 14430150867) (lf 14430150867)) (node (lf 17114718443) (lf 1130537662727225452) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 9463472261) (lf 17248985273) (lf 7674638245168773726220) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 15033172003) (lf 1062977062656868440) (lf 8486322024707295297670)) (node (lf 8523358271) (lf 123159664394326) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 828747553654112278) (lf 1728667) (lf 1728667))) (node (node (lf 112711552966797) (lf 3326217) (lf 8560027923010472411158) (lf 112711552966797)) (node (lf 8707655931444491223180) (lf 864785690951942188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 56630687899719) (lf 1080973873275011116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876163) (lf 1153059504457252902) (lf 1876163) (lf 1876163))) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 1098968476817227812) (lf 84023517438318590189256710)) (node (lf 31339638464533) (lf 131954818703432) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301381) (lf 138000520839195) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 10402594886) (lf 15638241481) (lf 15638241481))) (node (node (lf 85837127663780156267462668) (lf 3342703) (lf 936849882932101176) (lf 85837127663780156267462668)) (node (lf 12416639157) (lf 117658348077086) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 1062934733606715404) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 666607517547266056) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 2617368583) (lf 1711438234930348092) (lf 6051207674188580175886) (lf 2617368583)) (node (lf 15637717129) (lf 878307490654584856) (lf 15637717129) (lf 15637717129)) (node (lf 17114325151) (lf 7896026202248525037592) (lf 17114325151) (lf 17114325151)) (node (lf 15101304989) (lf 1130538756467507222) (lf 15101304989) (lf 15101304989))) (node (node (lf 11745353871) (lf 3490079) (lf 1098960780235833366) (lf 11745353871)) (node (lf 91277957943850287122169870) (lf 878307492130979886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166964745) (lf 7822284277342989189172) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149))) (node (node (lf 118208171532423) (lf 3457357) (lf 9445615762534310641702) (lf 118208171532423)) (node (lf 134702322458773) (lf 1144030866671910996) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027415695) (lf 1130494775062216712) (lf 14027415695) (lf 14027415695)) (node (lf 7315742797) (lf 1130531063778312272) (lf 7315742797) (lf 7315742797))) (node (node (lf 8191210140077751713934) (lf 3473789) (lf 1044942872669372484) (lf 8191210140077751713934)) (node (lf 1581241) (lf 100067235512366) (lf 1581241) (lf 1581241)) (node (lf 65426915254343) (lf 792718756098211854) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818463007429755056) (lf 792708307113869320) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 155659) (lf 2023543) (lf 1098953083654291464) (lf 155659)) (node (lf 55528894341157) (lf 10603749406) (lf 1062963868517138502) (lf 55528894341157)) (node (lf 1466523) (lf 112162400469046) (lf 1466523) (lf 1466523)) (node (lf 53332287348761) (lf 1130500273425743892) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 110511187370119) (lf 8657838145) (lf 6125057704176870785044) (lf 110511187370119)) (node (lf 15772016811) (lf 918841536836894748) (lf 15772016811) (lf 15772016811)) (node (lf 581699) (lf 7084369466302363254814) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1071946881670430756) (lf 1843297) (lf 1843297))) (node (node (lf 83418980840616371656237060) (lf 3178801) (lf 828752496087728164) (lf 83418980840616371656237060)) (node (lf 167129056133164) (lf 900819985864613942) (lf 167129056133164) (lf 167129056133164)) (node (lf 127557309112456) (lf 1080980471015964726) (lf 127557309112456) (lf 127557309112456)) (node (lf 7986815079) (lf 1130537659237564472) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410069) (lf 3391835) (lf 882802288686039088) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 109961363914776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 1098963530357309448) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 1062977065811017832) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421719) (lf 6125057699778824273932) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 13423108168) (lf 1044949469739286608) (lf 56628540203047)) (node (lf 499741) (lf 123158724870216) (lf 499741) (lf 499741)) (node (lf 12765570287955020955674) (lf 1130534358286712852) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 24740957888523) (lf 3227907) (lf 1044916484390305812) (lf 24740957888523)) (node (lf 90673421238057828838834188) (lf 954849988058832926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125907840344261) (lf 7527082324569524437036) (lf 125907840344261) (lf 125907840344261)) (node (lf 140752589668560) (lf 1130517866820010022) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 117110136283269) (lf 3326265) (lf 1107975676206039076) (lf 117110136283269)) (node (lf 3691405331) (lf 131954483134528) (lf 3691405331) (lf 3691405331)) (node (lf 51132727140365) (lf 1080976074177347656) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 1071964473856475204) (lf 1908841) (lf 1908841))) (node (node (lf 101165338640520) (lf 3211625) (lf 1098975073886994480) (lf 101165338640520)) (node (lf 9076626847213796245654) (lf 117658213859356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 1130500272888872972) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1153059509154873452) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 10000375941) (lf 1153056760913526968) (lf 882782497476739084) (lf 10000375941)) (node (lf 15637733541) (lf 1966243) (lf 1108015258624950360) (lf 15637733541)) (node (lf 4228243487) (lf 139653010145376) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 85222218055702) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707914) (lf 3162383) (lf 8707655918795945803798) (lf 918828892453707914)) (node (lf 1433647) (lf 918828892922937388) (lf 1433647) (lf 1433647)) (node (lf 12027736542807803314182) (lf 7822230230848925761582) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892515) (lf 1130511270421233712) (lf 1892515) (lf 1892515))) (node (node (lf 87421443301523) (lf 3162439) (lf 9076843009546522525732) (lf 87421443301523)) (node (lf 93091568025198314593337380) (lf 963882476215304259) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510062301325) (lf 138005219033115) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974505) (lf 129752774836294) (lf 1974505) (lf 1974505))) (node (node (lf 990878240020267148) (lf 3162487) (lf 936849883469054008) (lf 990878240020267148)) (node (lf 106115288719513) (lf 95669054717996) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 1098963530625744908) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347153) (lf 675614715594063880) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4765048839) (lf 70927023792239) (lf 738668408912248846) (lf 4765048839)) (node (lf 15637880969) (lf 954870333587488792) (lf 15637880969) (lf 15637880969)) (node (lf 4362543153) (lf 7896071238244798824472) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 792723704772952100) (lf 6510338135) (lf 6510338135))) (node (node (lf 5570207763) (lf 3227941) (lf 7231871364596804927524) (lf 5570207763)) (node (lf 96218744414351) (lf 918841538044854318) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535120437257) (lf 7896107282434980642868) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 1130538758212337712) (lf 7852564549) (lf 7852564549))) (node (node (lf 7896026205551489900690) (lf 3293521) (lf 1153012772662460454) (lf 7896026205551489900690)) (node (lf 9002839869819446395028) (lf 131955758227542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040681615) (lf 1130504670667014152) (lf 16040681615) (lf 16040681615)) (node (lf 7315497005) (lf 1098992668690514000) (lf 7315497005) (lf 7315497005))) (node (node (lf 4362330137) (lf 3383707) (lf 8707800059272789360708) (lf 4362330137)) (node (lf 499763) (lf 116559910174766) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 137998239318030) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 828737104132898824) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1204357) (lf 69826975031351) (lf 8707800026287440527368) (lf 1204357)) (node (lf 10773348927598900822020) (lf 13087637548) (lf 129749620555846) (lf 10773348927598900822020)) (node (lf 2056347) (lf 16107618358) (lf 2056347) (lf 2056347)) (node (lf 53332287234073) (lf 1130511268542185492) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13490004101) (lf 141304358904033) (lf 7674584206371291693076) (lf 13490004101)) (node (lf 26941055131661) (lf 1144021518205829148) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 8657838173) (lf 1130538757407031332) (lf 8657838173) (lf 8657838173))) (node (node (lf 99516339626131) (lf 3375413) (lf 8707691955289546227748) (lf 99516339626131)) (node (lf 106114751783085) (lf 131953610481718) (lf 106114751783085) (lf 106114751783085)) (node (lf 1679563) (lf 7896107289032050409536) (lf 1679563) (lf 1679563)) (node (lf 7449927751) (lf 1153022670079524920) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846101) (lf 3539291) (lf 9002893910262034235440) (lf 48932092846101)) (node (lf 101717107859607) (lf 123155503644696) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709085556937) (lf 1152996279987691528) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 1099005862830047336) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483101701) (lf 9372058511608756486326) (lf 7674584201973245181964) (lf 2483101701)) (node (lf 12282355879) (lf 13690830915) (lf 1107999865461997648) (lf 12282355879)) (node (lf 12685058221) (lf 117661435084876) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1153006726691160084) (lf 2056413) (lf 2056413))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 1098959680724205588) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 1008913529518686238) (lf 103915728511141) (lf 103915728511141)) (node (lf 125907571875973) (lf 7084369473998944649260) (lf 125907571875973) (lf 125907571875973)) (node (lf 827459) (lf 1130531060959739942) (lf 827459) (lf 827459))) (node (node (lf 7822230218758660702340) (lf 3506491) (lf 8707800041680603316260) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 918844286085726280) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 9371900862525073948744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 197919140266056) (lf 1107993270875504708) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 253979) (lf 3342697) (lf 9076861030542101807152) (lf 253979)) (node (lf 31339772813337) (lf 94568603549726) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135158341) (lf 1130511268005314572) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 1153055653616320539) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221666949) (lf 140753864818872) (lf 1152998479011299340) (lf 13221666949)) (node (lf 12416508041) (lf 17046683715) (lf 1153055653616320600) (lf 12416508041)) (node (lf 12953575599) (lf 7895918115857467949080) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 137998776336406) (lf 6510321693) (lf 6510321693))) (node (node (lf 1215988393071165446) (lf 3162391) (lf 882787996242837526) (lf 1215988393071165446)) (node (lf 61026184060967) (lf 1008900880973979692) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453701) (lf 8264961095818015064110) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 1130517867491098672) (lf 1990851) (lf 1990851))) (node (node (lf 100615985504407) (lf 3293511) (lf 7231916401692590342182) (lf 100615985504407)) (node (lf 101716973740181) (lf 1144026463994478659) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886822541) (lf 1130481580922486792) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 134150821412934) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302559) (lf 3342711) (lf 1071957873766629432) (lf 1302559)) (node (lf 12416639129) (lf 109962706092076) (lf 12416639129) (lf 12416639129)) (node (lf 134704470204565) (lf 1153059502712422412) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419314353) (lf 7674584199774221926408) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 10134610055) (lf 14093889002892771967038) (lf 9445471634152094990350) (lf 10134610055)) (node (lf 1044936279761125512) (lf 1143997876692082712) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 96718788228421268288241712) (lf 8265042148516679974936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6376054815) (lf 882795697320525860) (lf 6376054815) (lf 6376054815))) (node (node (lf 14161207443) (lf 3162407) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 131404458746023) (lf 864790088998453300) (lf 131404458746023) (lf 131404458746023)) (node (lf 57730333810761) (lf 9371864822732938641460) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 1130511270958104632) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253401) (lf 3490133) (lf 1044926379995103270) (lf 1253401)) (node (lf 31339772796967) (lf 131956428505155) (lf 31339772796967) (lf 31339772796967)) (node (lf 130855844003982) (lf 137997836664840) (lf 130855844003982) (lf 130855844003982)) (node (lf 130307900154029) (lf 1153035864219058256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6509797401) (lf 3506559) (lf 1044942872669519940) (lf 6509797401)) (node (lf 417835) (lf 139649654702126) (lf 417835) (lf 417835)) (node (lf 103367511432038389123694614) (lf 1130531059349127182) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16309182643) (lf 882780299661443080) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204359) (lf 16577880279) (lf 1071931485487562760) (lf 1204359)) (node (lf 12148056197) (lf 12080144436) (lf 140746079010886) (lf 12148056197)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438467608) (lf 1130517865612050452) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 5033271307) (lf 17248952513) (lf 8707655917696434176020) (lf 5033271307)) (node (lf 26941055082509) (lf 878297595452440606) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336097181701) (lf 9371864810638310735902) (lf 42336097181701) (lf 42336097181701)) (node (lf 8657838161) (lf 1130500274633703462) (lf 8657838161) (lf 8657838161))) (node (node (lf 99516339658901) (lf 3359031) (lf 882795692824231972) (lf 99516339658901)) (node (lf 132504104607919) (lf 918839882200670272) (lf 132504104607919) (lf 132504104607919)) (node (lf 1663115) (lf 9371864829330008408128) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 936856485035114564) (lf 6912794663) (lf 6912794663))) (node (node (lf 48932092846089) (lf 3490145) (lf 96762929397808) (lf 48932092846089)) (node (lf 135801968418983) (lf 94568469331996) (lf 135801968418983) (lf 135801968418983)) (node (lf 1080987069898653896) (lf 698139315498287116) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192058031) (lf 1153059508886437992) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630618117) (lf 17249001705) (lf 8781388846397831544844) (lf 4630618117)) (node (lf 15503646887) (lf 14228676692) (lf 8781713142954398154832) (lf 15503646887)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 747682760361295894) (lf 2056415) (lf 2056415))) (node (node (lf 112710479093899) (lf 3211529) (lf 6125057705276382412822) (lf 112710479093899)) (node (lf 130304007577741) (lf 783720904101576748) (lf 130304007577741) (lf 130304007577741)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 30238650343447) (lf 3408193) (lf 9445669804630327558180) (lf 30238650343447)) (node (lf 31339638579237) (lf 1008916278633300040) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724082885) (lf 9371900864724097204300) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257865) (lf 1153059506470518852) (lf 15638257865) (lf 15638257865))) (node (node (lf 1269899) (lf 3162479) (lf 7674728341350577111096) (lf 1269899)) (node (lf 1405154423445291032) (lf 105563719991326) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 64327403610133) (lf 85221547114508) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419363561) (lf 630578720528236552) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1543577607) (lf 8658002029) (lf 9076861010750892507148) (lf 1543577607)) (node (lf 11879620745) (lf 878288798956634136) (lf 9445831973799331790956) (lf 11879620745)) (node (lf 12819292319) (lf 6715425574329711493144) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 1130533258909286422) (lf 761933) (lf 761933))) (node (node (lf 11745222795) (lf 3391773) (lf 1044917583901933590) (lf 11745222795)) (node (lf 34637770711055) (lf 131954482970668) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933703852103) (lf 8265042160611307880494) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 1130531061630828592) (lf 1876069) (lf 1876069))) (node (node (lf 118209782161559) (lf 3342667) (lf 9445561719338782097446) (lf 118209782161559)) (node (lf 101716973625493) (lf 1008922877850550356) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132620) (lf 1130485978969063432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 140754333728838) (lf 16040943819) (lf 16040943819))) (node (node (lf 855771350710796430) (lf 3375485) (lf 9445804923614265196600) (lf 855771350710796430)) (node (lf 12416622745) (lf 123156845821996) (lf 12416622745) (lf 12416622745)) (node (lf 1098995421161226388) (lf 738675560569667598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818464107210014896) (lf 747672309632122888) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1122313) (lf 9445881521099734106302) (lf 882783598196326414) (lf 1122313)) (node (lf 3154485291) (lf 878296495806578716) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 7379472334386467536924) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114603743) (lf 936838892849070116) (lf 17114603743) (lf 17114603743))) (node (node (lf 29139004465171) (lf 3309863) (lf 6789194542823244169252) (lf 29139004465171)) (node (lf 8781442908838841073806) (lf 963869282075697204) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035269) (lf 7822284278442500816950) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 1130517868027969592) (lf 15906676933) (lf 15906676933))) (node (node (lf 48929945346069) (lf 3490135) (lf 9076861025044543668262) (lf 48929945346069)) (node (lf 65424767508519) (lf 139654084452478) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 85221278679048) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152652) (lf 129752774836312) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 303139) (lf 10200834072) (lf 1107993268392230980) (lf 303139)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 1153059502846640142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852433461) (lf 9002893888271801679880) (lf 7852433461) (lf 7852433461)))))) (node (node (node (node (node (lf 90119) (lf 16443547829) (lf 1044909887320539144) (lf 90119)) (node (lf 1400995) (lf 10469531676) (lf 9445831951809099235396) (lf 1400995)) (node (lf 1564827) (lf 139650057355316) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 1130494775867523092) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1188989885655097350) (lf 8658083937) (lf 1107963581578280974) (lf 1188989885655097350)) (node (lf 11611234443) (lf 864776894858919964) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620096901296) (lf 7822194193255813709854) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2089183) (lf 1130531060825522212) (lf 2089183) (lf 2089183))) (node (node (lf 46732801187861) (lf 3457325) (lf 8560081973902582349860) (lf 46732801187861)) (node (lf 35737416622125) (lf 1144021519816441908) (lf 35737416622125) (lf 35737416622125)) (node (lf 114362699776136) (lf 8265042165009354391606) (lf 114362699776136) (lf 114362699776136)) (node (lf 9003074085041038983332) (lf 1062950677531951160) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346057) (lf 3293529) (lf 828759094365454384) (lf 48929945346057)) (node (lf 65424633159703) (lf 98966247473176) (lf 65424633159703) (lf 65424633159703)) (node (lf 184724396580936) (lf 1130533257969762312) (lf 184724396580936) (lf 184724396580936)) (node (lf 1080994217999302828) (lf 138005219033176) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 1597579) (lf 16577781975) (lf 9445795890026731372552) (lf 1597579)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 1153051255569743942) (lf 8412526040113556504708)) (node (lf 499765) (lf 112163608428616) (lf 499765) (lf 499765)) (node (lf 778267) (lf 1062934734143586324) (lf 778267) (lf 778267))) (node (node (lf 13624270987) (lf 3187075) (lf 9445615752638705991700) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 900806791725080606) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 7527055302971760164908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095056) (lf 91269867552806) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 99516339626117) (lf 3178809) (lf 1062939679261245476) (lf 99516339626117)) (node (lf 1080969475564880044) (lf 963877535526600768) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 59928551710733) (lf 9371954901322555981888) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 1130531062973005892) (lf 16040911015) (lf 16040911015))) (node (node (lf 828746454143238280) (lf 3309923) (lf 9445669811227397324848) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 109961632350236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309199059) (lf 747682759690207244) (lf 16309199059) (lf 16309199059)) (node (lf 140203773485231) (lf 1108015258624950299) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 10000343173) (lf 16443580601) (lf 792710506137124876) (lf 10000343173)) (node (lf 11879637157) (lf 15033720928) (lf 1071984262045827160) (lf 11879637157)) (node (lf 4228309039) (lf 16107880534) (lf 4228309039) (lf 4228309039)) (node (lf 2056395) (lf 1130504671606538262) (lf 2056395) (lf 2056395))) (node (node (lf 774704907278172292) (lf 3195149) (lf 9076536757075279380502) (lf 774704907278172292)) (node (lf 8707709976289488486540) (lf 878307491996762156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 47833655336967) (lf 9371846803936382615596) (lf 47833655336967) (lf 47833655336967)) (node (lf 1876131) (lf 828759098861748272) (lf 1876131) (lf 1876131))) (node (node (lf 84023517546408279848181778) (lf 3227973) (lf 1107975676206186532) (lf 84023517546408279848181778)) (node (lf 64325255864357) (lf 1144024264971190339) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323589) (lf 138004279394331) (lf 130306155323589) (lf 130306155323589)) (node (lf 1908965) (lf 16845045830) (lf 1908965) (lf 1908965))) (node (node (lf 103914386137229) (lf 3482023) (lf 101160975908920) (lf 103914386137229)) (node (lf 101717107974297) (lf 123155906297886) (lf 101717107974297) (lf 101717107974297)) (node (lf 102762974726248130400632852) (lf 1130533258238197772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 9445399573259522048008) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 4764852231) (lf 1711438234393477180) (lf 6125057700878335901710) (lf 4764852231)) (node (lf 12416589961) (lf 918841536568459288) (lf 12416589961) (lf 12416589961)) (node (lf 9371810785588483047582) (lf 7379562404179991855128) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 1153059503383511062) (lf 14832804045) (lf 14832804045))) (node (node (lf 783713206178758790) (lf 3244321) (lf 1153003976569585686) (lf 783713206178758790)) (node (lf 97318524477583) (lf 900815593925050414) (lf 97318524477583) (lf 97318524477583)) (node (lf 57729259986953) (lf 8265006135112823734324) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1098975076504469552) (lf 7852630117) (lf 7852630117))) (node (node (lf 118209782210711) (lf 3490125) (lf 936839987327451174) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 1008923970718318659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040845521) (lf 792718755695558664) (lf 16040845521) (lf 16040845521)) (node (lf 7315742765) (lf 1062963871671484496) (lf 7315742765) (lf 7315742765))) (node (node (lf 2080612377) (lf 3506557) (lf 1153029265336877124) (lf 2080612377)) (node (lf 12953526425) (lf 105564793733166) (lf 12953526425) (lf 12953526425)) (node (lf 48934106488855) (lf 882790748645785614) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 9445525674049088651272) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975260759) (lf 1107960283043250184) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 13087522846) (lf 1098992666072973382) (lf 10773132750418740527108)) (node (lf 2056371) (lf 116560447045686) (lf 2056371) (lf 2056371)) (node (lf 48934106505241) (lf 1130504671472320532) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 13490004103) (lf 17249067249) (lf 6493992585651732906004) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 1008913529384468508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 1130534359360454692) (lf 6510338137) (lf 6510338137))) (node (node (lf 86321931657363) (lf 3211569) (lf 7674674287159932289060) (lf 86321931657363)) (node (lf 167130062790702) (lf 900827140072210486) (lf 167130062790702) (lf 167130062790702)) (node (lf 1044949476249731208) (lf 1080981570527608886) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274567) (lf 1107986673805738040) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893717) (lf 3440987) (lf 7674728336952530599984) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 112160387203096) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101206729) (lf 1130537656016338952) (lf 15101206729) (lf 15101206729)) (node (lf 1648378493627318318) (lf 1130533264412213352) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1089541) (lf 140204310421687) (lf 6789140486433576091660) (lf 1089541)) (node (lf 10847144912193109418018) (lf 13422362691) (lf 1062963868517204048) (lf 10847144912193109418018)) (node (lf 12953559221) (lf 16107765832) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1098963531162615828) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932939) (lf 3285391) (lf 1153002877057810452) (lf 42333143932939)) (node (lf 97318390292645) (lf 963857187447791646) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713432342661) (lf 7822230229749414133804) (lf 112713432342661) (lf 112713432342661)) (node (lf 140752589652176) (lf 91269867700262) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 1153011673150832676) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 1144019866924638272) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 7896161336625625464904) (lf 59928820162573) (lf 59928820162573)) (node (lf 197919140266084) (lf 1130534361507938372) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 101165338624136) (lf 3228009) (lf 1107982273275953200) (lf 101165338624136)) (node (lf 9076653869361651826838) (lf 123155772080156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929188018558074372242) (lf 828747552983023628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 1130537662861443182) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 11074117765) (lf 140753999134904) (lf 882782498684698636) (lf 11074117765)) (node (lf 12416589991) (lf 1966147) (lf 1153051255569743960) (lf 12416589991)) (node (lf 8523341871) (lf 17047617662) (lf 8523341871) (lf 8523341871)) (node (lf 6510321749) (lf 137998776188950) (lf 6510321749) (lf 6510321749))) (node (node (lf 7527046286980775231620) (lf 3244303) (lf 9445525681745670045718) (lf 7527046286980775231620)) (node (lf 26941189349415) (lf 918841537910636588) (lf 26941189349415) (lf 26941189349415)) (node (lf 98531217821732469624815622) (lf 7084369475098456277038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 96767425691696) (lf 1990891) (lf 1990891))) (node (node (lf 100615582834835) (lf 3211591) (lf 9076861023945032040484) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 1008918473160097859) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323533) (lf 698134917183275016) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 138004547862598) (lf 16175145161) (lf 16175145161))) (node (node (lf 990895282651873428) (lf 3252619) (lf 9445669815625443835960) (lf 990895282651873428)) (node (lf 12953526455) (lf 98967589650476) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 1130537656284774412) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347121) (lf 9445408580458776805384) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 9597689991) (lf 14093889002893308969054) (lf 7674584203072756809742) (lf 9597689991)) (node (lf 828759099600830600) (lf 963853888912908312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 70922862534705) (lf 1080969473886257176) (lf 70922862534705) (lf 70922862534705)) (node (lf 8523620447) (lf 1130500274499485732) (lf 8523620447) (lf 8523620447))) (node (node (lf 10134659219) (lf 3260709) (lf 747687702794911780) (lf 10134659219)) (node (lf 131403384971431) (lf 131954482987054) (lf 131403384971431) (lf 131403384971431)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 1153018272033013808) (lf 7852564517) (lf 7852564517))) (node (node (lf 7896026202252887867526) (lf 3375445) (lf 936839987864404006) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 1144031961552699459) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040845455) (lf 882790748243132424) (lf 16040845455) (lf 16040845455)) (node (lf 13429720636300764741676) (lf 1130537660848177232) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6509813785) (lf 3408255) (lf 9002947964452679057476) (lf 6509813785)) (node (lf 499739) (lf 117659421818926) (lf 499739) (lf 499739)) (node (lf 103367511432038939215151174) (lf 936833944174329870) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 9445561702846107680776) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335429) (lf 13798732086116386390070) (lf 9445669789237164769288) (lf 1335429)) (node (lf 12148121765) (lf 11678277678) (lf 130849266401350) (lf 12148121765)) (node (lf 9224227824150015983770) (lf 139650191573046) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 103971162662587912732344344) (lf 85222083837972) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 13490135177) (lf 141304358904001) (lf 8707601874500905631764) (lf 13490135177)) (node (lf 24741897609229) (lf 774706001822973982) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 1080969474288910366) (lf 1728707) (lf 1728707)) (node (lf 70925010280529) (lf 1153011674963247140) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 117108525670547) (lf 3391797) (lf 9445561718239270469668) (lf 117108525670547)) (node (lf 132503030849709) (lf 131954483052598) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772262603) (lf 8265042170506912530496) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1153059505665212472) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825410057) (lf 3318163) (lf 9076680886557006659632) (lf 3825410057)) (node (lf 135802102669479) (lf 16107372568) (lf 135802102669479) (lf 135802102669479)) (node (lf 132505178579145) (lf 1153006725885853704) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 1130537662458789992) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630585349) (lf 17249001717) (lf 738667310608580620) (lf 4630585349)) (node (lf 11745419399) (lf 13691805772) (lf 1153035862406791248) (lf 11745419399)) (node (lf 12685058205) (lf 123158993305676) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 1153059503249293332) (lf 1810587) (lf 1810587))) (node (node (lf 9887797112474035109892) (lf 3514795) (lf 1153002877057957908) (lf 9887797112474035109892)) (node (lf 97318390243469) (lf 131951999082526) (lf 97318390243469) (lf 97318390243469)) (node (lf 125908377247941) (lf 7379517379178834346028) (lf 125908377247941) (lf 125908377247941)) (node (lf 827427) (lf 1062940781927301158) (lf 827427) (lf 827427))) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 8781587017975575740452) (lf 7822230220957683957892)) (node (lf 16308953267) (lf 918844288233209928) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 8265105225299742343240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 197919140249672) (lf 1130538759554515012) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 1286299) (lf 3195245) (lf 9445795912016963928112) (lf 1286299)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133264076869) (lf 85221546967052) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419363565) (lf 1153059509691744372) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 15637880999) (lf 17047249022) (lf 9076861061328427384936) (lf 15637880999)) (node (lf 12953575583) (lf 7084324427007554584600) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 1044920335768289302) (lf 6241820749) (lf 6241820749))) (node (node (lf 1215997189164187654) (lf 3277079) (lf 9445615753738217619478) (lf 1215997189164187654)) (node (lf 61026184060943) (lf 1008913530458210348) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964805) (lf 1080963977804431406) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990819) (lf 96767425839152) (lf 1990819) (lf 1990819))) (node (node (lf 118208171548823) (lf 3342663) (lf 792724799788285990) (lf 118208171548823)) (node (lf 99517816152213) (lf 963886874261880899) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898132676) (lf 698139315229851656) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742795) (lf 138005084799046) (lf 7315742795) (lf 7315742795))) (node (node (lf 2080563215) (lf 3449251) (lf 1153022668267257912) (lf 2080563215)) (node (lf 12953526453) (lf 112161729380396) (lf 12953526453) (lf 12953526453)) (node (lf 1098999269653364932) (lf 698139315632504846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132506789224625) (lf 738665111585325064) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11208351879) (lf 14093884494345342271550) (lf 8707655914397899292686) (lf 11208351879)) (node (lf 1044936280432230536) (lf 1144021517937393688) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 141300197744817) (lf 9371864807339775852568) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523603999) (lf 1130511269615927332) (lf 8523603999) (lf 8523603999))) (node (node (lf 7748434236364146507923) (lf 3211559) (lf 9002758795676143108132) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 878307492533633076) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933703852041) (lf 1080987067951611956) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241477) (lf 101165472202808) (lf 15638241477) (lf 15638241477))) (node (node (lf 1677910037) (lf 3359063) (lf 1062940778773020710) (lf 1677910037)) (node (lf 31339772796951) (lf 131956429316192) (lf 31339772796951) (lf 31339772796951)) (node (lf 1071978771065159822) (lf 936833943771676680) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057823949) (lf 1153059507275825232) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 6510092317) (lf 3539327) (lf 1062957271447437380) (lf 6510092317)) (node (lf 11584834534455200006170) (lf 100067638165556) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 135804653068439) (lf 1062934733740933134) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1335431) (lf 16577880247) (lf 1098953083654438920) (lf 1335431)) (node (lf 15369412773) (lf 13087703092) (lf 1062977062656868422) (lf 15369412773)) (node (lf 4362575901) (lf 117660629778496) (lf 4362575901) (lf 4362575901)) (node (lf 12691792317210304249880) (lf 85222083985428) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 9597722763) (lf 17248821441) (lf 828743701202665492) (lf 9597722763)) (node (lf 59926672416805) (lf 810734798842003486) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734143692805) (lf 9371909846634584522782) (lf 46734143692805) (lf 46734143692805)) (node (lf 106390194929471084095537232) (lf 828753601303609382) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 117108525703317) (lf 3408183) (lf 9445615761434799013924) (lf 117108525703317)) (node (lf 12953460909) (lf 918841539252813888) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1130517868833275972) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122774184073) (lf 3514795) (lf 1044931877553094704) (lf 84122774184073)) (node (lf 135801968418967) (lf 95667980976156) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (node (lf 17114734831) (lf 1071986464089030764) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 2483200005) (lf 17249001657) (lf 9002749775282748817420) (lf 2483200005)) (node (lf 15503515783) (lf 14362632278) (lf 9076861048134287851600) (lf 15503515783)) (node (lf 4362592311) (lf 123159530176596) (lf 4362592311) (lf 4362592311)) (node (lf 1826971) (lf 1130494776001740822) (lf 1826971) (lf 1826971))) (node (node (lf 95118293049477) (lf 3227913) (lf 738672806958759958) (lf 95118293049477)) (node (lf 130303739076749) (lf 878297596391964716) (lf 130303739076749) (lf 130303739076749)) (node (lf 8412634141899923931268) (lf 1080969475228434476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581))) (node (node (lf 47830836387863) (lf 3522881) (lf 1044925280483475492) (lf 47830836387863)) (node (lf 64325255864371) (lf 131954817695779) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724082829) (lf 9371909871923351961676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908967) (lf 114359611818054) (lf 1908967) (lf 1908967))) (node (node (lf 1286173) (lf 3211631) (lf 882806687940509752) (lf 1286173)) (node (lf 1405158271937331224) (lf 109961766567966) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 64327672045637) (lf 137998105247756) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074449) (lf 9445363544462503018504) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 2617319431) (lf 7852630077) (lf 9445795892225754628108) (lf 2617319431)) (node (lf 15637815461) (lf 878300893584719896) (lf 9445840980998586548332) (lf 15637815461)) (node (lf 17114325175) (lf 7379508360984463310872) (lf 17114325175) (lf 17114325175)) (node (lf 761885) (lf 1130534358420930582) (lf 761885) (lf 761885))) (node (node (lf 96217938911367) (lf 3490077) (lf 1153003976569438230) (lf 96217938911367)) (node (lf 61026049777679) (lf 1144008871808360492) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729796874311) (lf 9371900848231422787630) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 1062946279485440048) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615985488019) (lf 3375437) (lf 882796791127900198) (lf 100615985488019)) (node (lf 134702591025317) (lf 131955623100483) (lf 134702591025317) (lf 134702591025317)) (node (lf 8707854107422429315212) (lf 738675560167014408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 114359611883600) (lf 16040943787) (lf 16040943787))) (node (node (lf 999886538786652302) (lf 3391869) (lf 9445831945212029468728) (lf 999886538786652302)) (node (lf 1515701) (lf 16107536428) (lf 1515701) (lf 1515701)) (node (lf 9003002017000365523092) (lf 1130493675953225742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 747672310840082440) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1188963496369373188) (lf 9445881521099733975230) (lf 9445615749340171108366) (lf 1188963496369373188)) (node (lf 7181017131) (lf 783715955829489692) (lf 7181017131) (lf 7181017131)) (node (lf 9445602264933595545776) (lf 7527046286976412385308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321375) (lf 1130517866685792292) (lf 15101321375) (lf 15101321375))) (node (node (lf 46731190509587) (lf 3326247) (lf 7231916400593078714404) (lf 46731190509587)) (node (lf 8781505959783715651726) (lf 1008905279020490804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 7896071254737473241142) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 101160975794203) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910025) (lf 3539287) (lf 9445795906519405789222) (lf 1677910025)) (node (lf 65424767508503) (lf 85772107743256) (lf 65424767508503) (lf 65424767508503)) (node (lf 53331750395977) (lf 137997836812296) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152620) (lf 138004547862616) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 319523) (lf 10939990040) (lf 1153029265337024580) (lf 319523)) (node (lf 1548443) (lf 116560312827956) (lf 1548443) (lf 1548443)) (node (lf 135254360342678) (lf 1130485979774369812) (lf 135254360342678) (lf 135254360342678)) (node (lf 13724904574675183108148) (lf 9076680864566774104072) (lf 13724904574675183108148) (lf 13724904574675183108148)))))))
set_option maxRecDepth 524288 in
private def p41504 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fde47d83719386235a1b6c37107f60db29fac6810bf14fce0ab86850bf94fc608f86690bb54fbe2c993ed8cf61aaa969c6870f3e21ea654c46325a505c6210842b195105b60b8801d02d94c564129314a7d714542b953e981de04ba2cdc59b11361ab23c3c6610d4d1e0e01180bd25191b063c386c10f054f9e15593e593ca241e4e38906a7c70734077928ca7c315e42b880a701cd4f7e3878732a7bb20dc89e53db84fa0b929ecc705044d4f5e1528caea7ab173c32553d3813e031a0f1c3ff07f219fc0f153d181b600b29d7c09f275e032a9e7c7890ae14f3622e846104894ca61a39328a797116c1d346d78dae00b29e4c0ef02d54f1e35f86c10f654f1644f86aca4f749ec1725301a6020f029e1c93913694f0638893bf80da4ef639993bb914e26aa109c1fd00760a9410941e18372115c1eb81e1277303bc09a48f38e1e1ccc0fe82a5007623ca9dbc09f01cd4ed6340864aa743027c065529d83724a743254117822e4e829d9c20527631ca412253af8cc64cba9d6c62f0c6615c29d5c3e509091abe34481e08d5b1abc31786aca753199499753a793ee24de1fb8941126d4e961c693a393e224864eb8920a74319a4933539f85860b2c14380c8a73b226c44887b325ab118496a4c618b7a31829b5d36b13554e6e2f2848d0e1a1ccc4d589d9129a13420e8c1b703a14e661f2847ca72f19fc35353958aaa1df29c9c09f01914e460de81b7019127264ed89c8a71f081c143802ca71b2e045bf81eb17294e2e9be9359010d4e26030935ca70f0df4119538580c200d49ae53839176229e4539381929a4df29bfc71d26fb1234266537b891a01b426749cb9386272a9bcc32f082d4dde1ff841105814dd610287270db54dce1199371a50222ea9b7c56f0c954db60379322a6d7229c4a684cca6d3020c475c8eb26cf276c45e5365935e24464e78910a6c71cc41189361a50226aa4b6c99712d94d7e4ec890c92d34d044b4535d891a13349adc08326b325344ec88baa6af13e49aac4df1ae94d4e14282f8a6a33c341a28e30a69f170c9a6c9e312e7275c4b9534b98462ec40f48bc8a6930fdc49d89ed125d4d1e2208474a68b108443144a589161292815c03b008640aa9a1c48d09914d064ec894ca67f001c05c533d83fa084a99dc07101314ce60378572a66f2e4c5c4814317014cd603b85728fdb21643f6533389161b8c27584a4a66314542ac532f8cf61a9a3f6c7ed0c954cb61a286e5007e0852995c6e309de1cca994c1ff00d20dec1189327877a4c9647a89d9124d4c8e14280a501cd0346345846511010336066801301a14a1e22e9286a643199c25585588c4310ac3b688668a7706e40f045378a6e188429d44878c9e184434f413988b22202099c133002a04e2242c48707f2121298fc055097922ae2d685fa9153003c45588a88a7f028c29f80caa63b27ac4cc52af862a4aba98dc46311054c6637b84baa62f1b94109531588be21f22e8c5cd0ba2192a4e6c70b0e690bb605282ed01cd22be493892b114e22bc4e689b110321acc39952eb801600049755313866e105a988c80910a14c3e19783a8a61b015409a530ba5de24a2984c9d913554c1e45789850c354c161488326a5cf06dc973530381de05ba441c85711054c064d892ff938624aa97ec4930406015c01652fb8b62186a97cc6fd0aa2130a97bc6670c954bd69798732937b27644de4df99bf637e432552f3a5de26b2978c70500ae12fa4a4c99712914bbe4ed88eaa5db03bc0298365026923ce4da8213116722cc47940a9837a02a2975c6e30e664af425352e993862612973c64b0802074a972c857048a1c9c3948882a5c7081412252e181de05a2934c66524d14b7e142831305fd4b7621c81cea5b704a408b802ca5b3044c091802c839f19a40e752d78cce176296ac689037203940f152c7836e4b1a969c8570d0e1ec444052d1928e23264e788c8a59f19a408f85e0a58b06dc96248d39386234a4dcc9cf13714b364ed894492ef27b44bb52cb91ba266a482c9e1120925f64cf897c916b22d44bd52c992fa267c49152c78cd64b1621981d0a58725244cb88f0a4d719ac93552c187d206ba43ec85710f94afe39992bd928a276c4d652bb8eb61dfa95cc31925594ade48c89d713c54ad614282faa56704b425c85e0a56327ac4ee52af886211f2956c3e308f94aae1ec92708607102c18152a981820742953c2070412105a952c285058d4a2e21f928a91bb278446e52a3a52611d2480c435050a0c4c10b92a10a9e0b0a141c8a712020a0a950c217086a0b0294fc0df03c54a7607a81e0922f278448b529b892a125c3255299946228b401652978b4217ca94ac285086a105a949c9df12794a4621b811d24cd4a3e5c681f3174d4a360e881cd086e04d2945c32b07194a2632f8864a50f06e40aa81e0a50b1c04260528391d24a064ec88f4927f27dc23a88b9917224fa4d0c8a713421af293dd27b10e949fe045927d82b206b293dc9f31217271c485490993da242293cc0ef005949de0dc81e2a4eb16942ed5273843a09d24efc9e113bd238e4f688e291cb267c47249eb93da27aa1ebc3d724e310bc23e526f886a0b0a936c6bd135627644d0526b836e0314934c43903a122de45b88de839f06dc08f81cea4cf06dc0e75265812e06ba931c7610822192a930c51b0ae1) (ReplayFast.packedGroup 6 0x529e3d8931aa8bf0514273945ea94b03ac0be8148935323fc35e89391351528e0cf8098a94344c40cd910ea93f01a40bd549b8cce176aa4ad325077d51962ea84c0a267015426084bf0ba652724eac8f513b222ec03f498780be261a2bcc46f077d05168999121091a275402c81451faa01c403990c121e21c742bc910f1082211c898913b2272179c1c394948af305147ea9133226251942bc54958fd22064a4a89d0828b44840a284e5226151964ea807321e201c486094652241339e0c88349292d26de4ed89b693ab44840a2913313aa44c4272826d1fa927568908145226644c42728fd504d6440c0a2913109ae446c24991330dee134c2728fd500961304887825921e201b438e8ce7227617941be938711fe23d449c89d913aa249c40c87e92272210c2ea913d212a11bc0ca83be99cf443c89981452262135c88d86f709a6124c2728fd5009612fc260910304b243c4a3290c10cce20f441c8ce70b9e13947ea819f01de440c89e846f1cfe39f4a4d837302de17dca4ec5150c95526e036944311ea2764493949983360efa673d103221e44f42379139226242542ed836d069218e435284850d36339a2bcc26b220515d62ba863b0af1525e1be9327270d52564e1895309a123364ec88cc9383273c4e0549385461ba42989470a91b4d7c186542f8e3a01b40ff82d5285d51f60ff947ca8cb01b41bd818928ae23d44ec8927289950be3aa8231138b1e3c47f8939138924be4f6892f07ed0d6e47a89d91176021a122c7470db505161228059226644840a2942f00e201cc86090f10e3a21044239131227644e42f394350fd20e1c1ad543f88b2225c241542fa26609140a291211faa21244209131227a44ec1d185e5129a27644c09464a83307fca1f49898282133a0a2d121091a0164887814500e201cc03790c121e241bc1bd871d226206242f384cf12a6270c46b81d702950516887912100b244c40a290f111b243049c5913091b3179ca174145a21e016403c8077218241bc89091310bce3f540ce9419227620f489e89890006051434d88d9291a18724c4c5e7033a020446289391312518aa47c6f328db1d6c3da878089971234265542f891a50baa09c5ed06fe504aa0cc37f283150be38e942f28af0deca214945891606544a254398ea20262a00c06d2872510a4e9d40101ad261e38d93870fd22064a2b88fe8bc320ac1d64245848a3f54899826d0ea251b22eec5dd0c6217824c1d095221e44e41b68349170d25162dd80410c36260c4c389db132e25144e984a70d662062a36d12128da0964878910f291e44c41359477227620f40cd9103221e44f4237848518cd51de0369476a87350e447f548fa21e05d40cf9131212a0964878948f227620f441c913d0d5a44e41b6869b0692300aa47c71d00da17941be948f2869524689c836d06922feaa47c955129a265c4ec89d313022064a3187e92272210c89e548d92722622a36d0c122420964878910f06f61c74035848d2262179ca3684cea91720f42425489831e4252a43c493098150bea1784cea90b035c4678950a90719a40e654818c8218ec2fc547f974e306421981caa8fb08c4187935fa6be23d246ac9d911a91ade35b86b128f70dec11954798aaa130aa35c49300a251aaa2ac6b50d661ac42f6940f06fe0d6e4aa945510310d561ad8355082d51dea1a942f270d51d6030943da87a0212a39c5150aed4e1e0ff9386a8e31d543b746af8d5e4eda366c6cb0d9a00b2a37c48d070e503ca36d443285f50bc4aa546b8aaa12faa34c5530a86192aa33c71526f951960cc94638d361872a30c15d0359517e9ac8086a8bb01849be545b90361b6a1d1c06128690e761ce83a3082d51663589388a833061c38c9418a8af24e44ea49a393b6268c35e5455932e274aa0cc061091a179c267894d12a627644e188bb11ae5062a29c023019d51460ff805f270f1c6c9c340898eb61e02043c08700020222a27c1a12605513623683bea8971c749c45449851a105a9b3d3671289511e0e38136a88b00dca114245848a44caa21c1ff0e3a08ca9b9c1ff030a0dec9b98086a87f0b4c1184245a24244c412290f100c20664a1f544192aa50bc118543f810e50f646294399272255c9bf424584ae1c8c102913122420184887819d010e23144618939132e255c4899435227650e486083a5048a094c1669103287711b41875439a24244c4a1bc48d0bce132aa1ac48d0e321794267543388ca1a2c29d54318fd22062a0ad41511fd501e993940685630aec15884168c03180447f542f932e23f2a16c8a712850af615e8555019550ae36f8732a71701e487891210e3a01c47ea84e500b206649c554298e66509e9a089aaa84b0b54118542389161bb42dc84a68c0324e44ab937c8bff17fc31c8600a84316942fe541f8fd61c0436d541d8b76129aa09d40f28260522942c4932509506e02e94198292000c0425417870e501aa0ac939136a1cbaa09c37112a550460c385e718e5503e38c85ed099d50369ef80611366502e04283af932e230a1d6c3ad08060ebaa04c0452741051603181d702894cb60fe932ca80f07fc9fc540582de005404c540383fe0df411993610e69500647c88cf939e233a9ffc015002205a29fec01102d54fee0ff823126e202129fcc71100d208ca0bdc1ff01d605ec1bd82330292)) (q (ReplayFast.packedGroup 6 0x52224c4c04b0a0926162668989218205140bd81751cfa011c07789850dba1b8436f86e3227244d488d85d5092604c426192f90aaa4a324c2c989218203bc2668071028a448489884e3130a05ec0ba9034a61318bc89ec6330ae540d638793b126124f7a4c4c145224244c4271898502f6062447a946f29a6443a49ac6fd28d523d60ff870f091a4f7c4d589d911ea25344c4823291bf237c1fb899f126926168789035294205ea4c0c0ef130923fe19d8134915f24e447f417b82f60514890870f091a133489884e326c606940cf910f2182179c2678955132e23f4457947b21e122be266817b26c644c4890819f2182179c0a284e30e1e1234267894d13b2260430e869b227a25544cb89b3034a443c9ee88af22054f7612884cc915f0514271846d295e22bc89c883722754d8e0a291212262138c387848d26c643042f384cf12aa265c4d994cea6c74484898814509c64d8c266817b0e1e01c407793b113b226ac39a53b183fe123447a894d276208ca9ddc30504e14ec6267938186e6178c0b75363899a43c412a9121226205ec887936321820514387848d09c6179c2678955132e26cc1029381139a4cac9ef802b226e446ca2a8727299a44ea9b1d131224203bc9b18955132e26cc9c0c14509c61c3c99593df295e50ac4e6911b0dba44e489a9137092617543ad930d10064dd29b1c4cd00e60514271870f091a133ca1a85e3227626161d2816e816f070405b417ba24244c40bd909526c644ec41f883b227a44e42de814509c61c3c39a89b11386261434d861ea6c7051427185e5286a25344ec89810c3616f489c884528c644f298dc5150ab94c0e0ff82d526c518063878600a06b095426648d78d064c6a0bdd12111ae05ec8784c8388d20f020bdc17b028a443c89884e328ee44ec84a9265292213340a2870f212a44c427194c32236012c24987010982320ca359135260650aa641d131212a39f481a9483038220dc89e86ad0d36320a981c14509c64bee38793ba91af44840bd81452262138c84a870f091a133446b90c10bce133c4a689d91302186c2d885bd0b7644e488d87010926012c04b84c091af448426681450e1e425489884e3221e530c88d804b092605ec102848d1cfe0944932910308da519446b913b0e5253141d29303135626c44ec89c3129a24ac26783c10bc60d2489c8701283e532c25f946b0a2e0a343b048d7828a138c2f2943512aa25344cb89d91366260497d947882f744c48879095028a1c3c46b90f1270243042f3817aa70344c40a2870f212a138c88788d721e2530c88d947722764e044ec8981135652bc89c93e30b62187c34d93dca70305143879380a6d71d6c36d48d7828a443c27190950e1e1234266820500e6504c89d872926d643042f384cf12aa25344a9899713b2270c4d9898111ae186ca5285bb06e6446c9d8849326054dae84a910f282644ec3948205028a138c387848d298a530c88d849326d64c0aa65c4930fd6507c3d38834a987010499592bd1369504e0a284e30bca50d44aa894d132e27644d989810c3616ec88d94c3218203aca0954c38b624f8e266804b092605143878e7d28f250ac81a913503824be49f18b7ea6034c0439754bda70e4d869b08732a8271234a0948af8e1e0dfc2f688af077d51fe371870f27794f56102823d046a4f52a32d0951cfa40d40e0947ea83b1a247eac5150ae11e0e3358782899b3f540a284cd09f644c24b8c9e112e14e2e0cc8086936b122c371941c899b13342f191311faa051439691210a1a12343878061099e25544a6899713b226cc45d94af297244e484a93df26561b7488d849300aa5192461c20504e913362668145136a44ec38688c3298644c47ea872d2242143403094350bca255459d899707a626cca27932b0e6652bc008911b0dba519489c44cda98613348818fd5049e43c402f81451faa44c484a89b522761c34a5e94b8936b230ca619131073226d484a938b289d26d6a619131099a440c7ea81451076093c89c90f10dc21c4402f8733295252e2461d0c11faa44c40c394c3299643c404381450e2223144618939132e26d447e8733282e534e370913b107644e2a65d4cb298552ee24694baa9a326cc4cb88c3010d533e39a8144a97b231449c94bca7ab4edc9e686ae8ba7174c9ea54cd828a1ccca1586e1226a44e4a0f875b139a44daa61d1311faa443c0ce912100c2530c04344a78916129aa65c4cd049e440aa64c1ff046551ee0ff871128f551e60289478a88307fca3382df2881531e3879382a98b01e410283a5276151e624981450e1e4f7ca1586dd28f244d2a61c8c51272255c0a2945f8e1e4df2266cfd5226213342f1945f2241530602a802ca97f24e44628086a97b26d439a5303828a4cac981911aa8bf051427d848d0e1e0184267819928bd52e601981930109504606e802ca60705144e68733226e1b843d4941f227113360a28fd522620c1439691210a1a52e41398061028a1c3c24684fb260642540c984cca607051427d94bd2822430403c8395260552f603081450e1e123427d81750342517c86094bb8bce133aa5cc1450e5a0c1413c542583fe50924bdc62d12f6275c4c754b78e225062a5ac0a30c9552ce37194b18e161cc2a57c6e127bd1336a2f84cca95b4af49ef54ab8eb61df29e1c8c527861cc2a54d3c31189) (q (ReplayFast.packedGroup 6 0x4aa40778145211a133412a911108f24242846c145224611e484944cd828a4a7c266908d08f31a640c78478a83f068ca0f542988ee44f40a2929f04ce507e9599110a82714ac999540f90aa1fac429540da246065484944cd899a41c4882937f21e55016033937ea8074c6487853fb80ce0b2e38782caa7f303bc95453f78c7219042b953d98a3a00b2847c89f09094236266908f20c64dfc84653cd914212129cbc67f24ed4abe33281cca53f4a7c957537fa1e21c7498fc2d32633255c4578230a62f4c5c89184d522394c5e27484dd223111de038847701310b2e165937ca607227424252f18dbe1cba972c68908ca49da957d13f09be448a954c16b02de1174344927688f3051489e929f18e911de1d88071028a067c23b8479255241c4882846d255e096489f85752246137c033870f185e4df460c9341090a26ac3db92d3a8564502957d2af22094aa60a286992552051434c83b1227a291c5258c45185a00b430384dd0a3a30fc880857308da18e43178c210bb6210c242447988ee01c40a2826b04a211e4838913f21e6019438892d329920dcc0b98689224615cc26f851d25314b4e388806511fa255489184df26f911e60a28699255111de0cf8071028a00a407a814f08ee11e4882846d25a6096489f857522461c9c26f8c2f0f464b8a969d10520e24abe87982d300ca448c38e947c88f3051434c847904b24aa689e8c2d253f13d426e912488f3051434c83b104e215d489e8c45185a181c27484dd187e446423c87470bb6199c25f4479a0da440487782d318262fc41be929f225911de128826b029e053407981bb028a4aa42668575255e44f4969913f21e63a0c38784df06fa43c48a38957177e30b439288af03e21a741188c1922920b34192847908ee21e420b875f0f654b4e26e92b38d3230b2957c145255e44fc26f8c0aa55f137460552a9a24a448c0a2869909ea30b489ed32f0cf644f2899c49322654a7e39294caa51b1c44a01528b80be4fea944c4e7281949a60db928ca4c71c44981513b8e221cd2673c711297927b638a944093c3017ca4b48d980da23624edc20525c9276642d92628983124c26049d789c652ba4e8c05b296d261e1be8986939f017c67349c780be506235bc0690d6d270e249941e934f01b4a3749a5891a503a4cfc06d28ad26760fe9316932f199c95949958cd64aa2108c1fd0421083e0fe820e842b07f410a41c583660712250c48b0941128e24584a28953122c254499387664a2a0ecc1b503b1133e24684ce846307fc118422f83fe08ba4c2c461253d134624684d0928313bc4c2492592822492470c94111c1256e4cf895a92eb267c4ce4967933e25d249cc99f12cd24b649c892c918b24e44624931932e24c2458c997116125564cb895491a3265c4684965938e259248cc9d7123125664f08958915b2784456496193c225824aec9ed12b924764f6891c9323270c4e84933939e24ca4b5c9cf12d5239e4e788e6918f276c46348a593b2229235ec9a70d79263e4d286bc8c5b2654316498d931e18b24c5c9910c5925764c5862c92b7264c3164959931a18b2289c95d0a2524ce4ac85129263256c28943f792660fda456c93107ed003e456800e914b229400748b19162003a367c6cf0efd44e60db9482a26f019ca3351318cca4e5a890c06d28850e8e27283a2a23708149e6510f84064f62109c6eb0425440e42b92d2a1e301b49bf502b807e40aa860c493263d425622a92ae8273215c09c506f89264c62176c07705d9260e0db926881ef06ec07b47f790b21fda147c207051d21ee42b887a90ff215c43f488190ae22020e5c1b7039507360db81cc83a706dc0e942278406089a25ec4930979130e24984c28ec3216c3b0433984120ce22d7c4970b5d077e0dc81de83cb06e40f241dd837207724c0c42d251112fe24984be8977124c25d494d8d0e529a068c85701a1173624992f0899b019c0369066899307fc4e982308983152425f417b881610141d441458982134c890848d028a1c3c0bd85e309920b2e4aa899713661cd20bdd131224205ec03690f10596133412a910f04a2440c2e68071033611b45c98b8b0bca121489d8981106e260a260c94d0d0213048984e7f8e1e1234a1484c88983178c26682cb224205ec033906f00da43c40a2870f091a138c2648955132e26cc9ef932b139a1b7488d91370926012c17b84c1298a39f62d285f8929b173426682cb00e2501489882cb224205ec03690f1074a44ec1ca910f0b9a051427185e5033631ca495c14d005917362668097099a0514890817b00da43c416581a3221e067c84a91310e1e138ca61911b0096124c0ba8e7d1cfe0944881846d2182270c49583c1069244e438084bf0982145433385cd0c961a044a650c1a24205ec03690f10596051489884e300ce41bc387848d12a626c426489cd0bca44dc89d82f72989253626682cb0346443c236912102f601b487881452262138c0cf909502ea019c837870f091a1a1c2b79137139a26ac4d889d91386253449584c9077e0f042f28373069244ec89c872921814f8e19d93e8a7bb13bca6150c18fd620d2119c71103fe4d8411942cba18205ec0359120858b0b141fe82caa76318cc2bb53638f461f7a97cc0f9035544d603481ff294a4fdc9fc49b58136035a4c2c041136905ee0bd9131130a) (ReplayFast.packedGroup 6 0x452e1bd94d485770aec91f825104ba45f48a7914b09ea49328a5c6e50e221cc44d5913d857a489281bc11d086e19ac93342bb813e01bc2b592590e16011481b825d229e44f49028493098215243639409272612f401682bb022d44f6895913589b24892895c0430dca1cc44d692cd25de129499e851f0522502281bc4d309fe48949029037057a44a6128917ca06f1b8c81b512784ba453c87ec6e50e6523fe02184a7042a16c447f50c7923e0e322b0c05f2971156e2ad86330ac125162f3871906fe2512862c71d00da0b54a01504180824102861d3310a2a18bc2b850738e1e137c9be8951268225ac4d594b6a0db0bdc39392e2a0d7430c2f390c6a0d300b40af80e6a0cb43f4a09506388ba0eaa819c189077d161e819934288ef01aca5d40298b0e00a423b906d20c6419403584d304b20b2c83950638b0e4314014807308ee134c12c825504a241cc835906908da1cd44d789b112224bfc18782cd0aea1c9c9718373077e06349fc9062a22b0f3423e51138a3e1df2886c45308fd441e033913705ae521281fc5e7207d44061978366a1f30a3436d50f781ee00b287ac63f0c9215ca877c5d50985161e877858700ce00a423b84d304b20b2c89f50ef805211dc877814504b2095404b91130d32066c89e8b94a1df161c033847709a60b2a2c3c587224543b63af80a1051d161e014858704b24492875c51f0d81161e0a2847709a6161a862c09708ed42fe22b8482899b1a6426650bd8dd2026c01e82a301724b4425250978cd6519a849d441227a2f1a833c529266541062dd84a2a07f06245c9503d88be105a819d2e912a540c6a1a85e5294d40be034947a919f0d842eb4479870e17a489a402988ee1d4423b802908f2134c83990f5220e50148924479805211dc269847920ce1cdc8364479a05e11e439b91008b0f1cd44d7896b0d32161a23cc479212100a623b84d304ce00a446790f52226529489248cf8052099c23b88cf20ce41ac034871128f623f44aa84d320e252ec83648cf805211dc467806309a60b2c87748cf84ce134c46787372219233e031847928f500a623b802920ce41cc83684d30e6d1d764d582bda68243c2014c47709a600a486290bd217e43c49a089ab09a61cd2014c4770052141207ac68b24ed00a6014826708ee023c04b809509a60af47438e85224a43d4889913f00ce51dc87889ed297a50048a6895722960dcc39288af02de05b4118802301e603d416693090d124fac32580cb0eba0c8415884650f650af6133808f012e025426988cf221a43ac38790f128024d041b989ab02de008c15e942b2229233e26988cf205f4fec87748cf811e025c04a84d3297a233c89190f128024d041b989ab02de008c15e92d2919f023c04b809509a6233c1b9816f004603bc81782bd281a065484b90f1284e50aa467c065119d40be04b809509a6008c15e902f06e640c40b64737a1e24d0439b50318e6e01940a29281268208c487882df22522e5c19087c5018e44bc8988697172940be032823329921b7c47e912712aa43c2816c9ad0e6927f6974861e928f251c4b58584919f532423cd2810e6d00a61338477011e025c269814508f240bc014902d119e43bca1690ec919f07fc46789fd09164462816d033205a40c481dd0f10dc640e69a0903793564f7a4fec09b00ca52f44679119007a534a014c4d3012e11e4047809513fa066c014502fa21a43ac467902e93fb448c87988cf206d11e689290f5119e40e2014c479206640b403394770e1e43c44f6940120824d0481e83730e4a26ac0b789d7285600a481f903b12db1d6c4e1447994022e4c4fe896d00ca52f4467847901de05bc1b9823329921b8447d912b25fe175447f83bc92db43bc03385e50e1e4df44b690f9268243ec4d5883713ae43da23cc09b00ca233c849803908f20dcc0b780e91162535e4d9873488f300e4a5e80650136532447b88a901d205ac0ea8478919f019404d90f1280225441b988cf02da075406a54d58dc608caa69d41312864a0445294c901d20dcc0b7496d8d2e161c4b68734a99f1b843995413807a504aa66c6ed094d52de2c287310a3e52daa65cc2b0282302aa61c04b0dee12faa5ec7110e3a4492a3ccb89027e3042264c2d30991519e2199266a53f115c0ee4477a8ce41b423b906520e2179c94f9478a96f1b7425f50c78bda451a861d0c30bca431aa53c95325d21872a33d29f08ee519c0a254a586f65002a50cc0b028630aaa32c33101ed4a7e0a2929f28c9518e60a8143188d4a7e23b814528c6075c0a2929f08ee51043a68bc8a92f0cd407b54918cd60732a44c6b10949520e46680d4a85b1c3c033803d285a504a896c5e70bd244b2a3cc1450d3244f469b5467a27a519aa37c4bf097a1c042ed473793561cd639b86b10e6951ae33f81dea8cf30b4a339441177d519e0eb869921854a162ea9284a8cb41b426e9070a8c7430c26e90bea8af146405454559cf239ec32554438baa2142a20c68903bd50a61bd837d218d507e29584a488ef01c423b801501224aa287ed2bd12d111e603280d5119e23e4a6491210e22449223bc47908ee0514135825904da43ac83590fd221a01949bf84dd2221424603294b6a11b1c4411844cd899a43c24b6c96d136525a6371873088f311dca148478899b25a42c34479a27a051494f8071283e)))) (q (q (ReplayFast.packedGroup 6 0x1cc295fd2bf094951e603293b4a85b00ec14e933ca81b01041a28214a7f7178c26853f980d20deca6453b5813613229d7c06d0e221b8c26c93bca74f11bc1dd5381a5e61cd2894c04309b244a410a5365861a4d9439a53338c5e17f2969c15101ed44a697789ad27bd31962d293b48577010c37893d5068a252c4598214801f493415d91b5244a4b4c8a7800f005e012c0238045240a42e482e84d70b760a74968400fa49a003c91292d318ca495c8a78071057646d489484d309ba135c04c923f240a067c37b94872172130482e82c522720a7498fc1c1173944a6926800f244a4b4c6329257229e0aec8da91290dba1bc4377920524b61404999928504b242e48be803f263e4e04107531fa49a0a4414e905d098248fca02869921164ebc616512998ca495c8a793a727f24c7c90280ef008642e49ea894b116608541a29128a74f319492b914f057646d419d93a702ea067c0d190b923b200fc23680e904294f562dd84a6a74f01c404c82590a0245f49028043042a4e0615e88e8a63f01c49ea88f7129e4fe49028043274e252c4598215263e09648be806d0e3a44849c084cea63f067c0d1931ea7f314049998bfaa7ab01c496692ef274e48142809333013208540cf803f21714e9e02184a70b6216ec85c819f02694cce0388501013209b40cf931fa3b20d1485c4c65a29e1c3c27186e518ca4c7c8ec8733135a26ac96692ef26824cb485c819f01de23fc902933306760d1c09a85d524b54cce10a800126f9319615d91b5005e012c0238045240a42e482e85bb053a319298fc2550e6e45f2969d225249a099492b8737049645f239bc4e30e6d40e616b830c98cb13bc9684149868a4cb4074d30b0781018e97f83c0801f489487480e92116018c007905d249a179c0a48c6522fa096492b824b0e1e138c8a784cf0dca40e2632c5e700c6011415d91b505a61c746329257263e179c26783ad09ae424e91f92050dee1302632c71d09c64c64267414989a643a42f3908b00c6052492b870f099e25544d98c65247e13fc995920498cb43a4849908a829343a48458503212648fa074c00f20ba43a492680e9229e05242698c6522fa096492b86e5244a01ac2f3870f2072133a632c09709a6489411480e9229e1c7463282bd04da26ac87e925682934934874800f20ba05248ec826d24ae48942ff84e32077179c61543ad8bce1374267414980de011404c90e901d2453c0a4892725fe4a044d8903b075a495c12c917d224248921d6c3b1229e01bc15d8fa90e5a1b9413893d520da0eb492c503b80de0dcc1bd917d04b241b492b92590dca0eb6385872e829305241b983ad06f6495c12c917c875b0ec40ba914f00de011415d91b50e5a1b94138906d24b21c2c39789ad25de4cb485c846d07820d1c92d9285240a40ec895414985764e9c8da40e9813e01bc130824b04ca47648be9257031201a4388947b06f623ec940837113564cac90292fd01d24b4c0a4400fa1d2493415d91b5001e422c1d6933304c2092c13291d922fa495c034947b06f623ec97f93a788da40ca999c06f01560aec8da914f058a00ec14e8bd520764814025809926660fa48ec533382ea012c8a782bb236a4ccc942925b08da0d1c1e0930b041d4cce1d8914f217203ac1a28bcf041e0db4477870111a6521c2d8810aa5a31bc499e92c3094d0eb6926809709a643a415d91b525a245f41d691d904c209b48a7925700760a743728711260f4bd44ce43ad876206241bd83ad17114b4605582bb236a095412591d9229e0b140c4829d17050a8638e9224801f003c04b90e9249a48942ff85e703062e4a007c0d30156493400782a10bfe43a495592d117264b4e2f39224a5a3062430791d9178a0f4c09e9478a55730ac5c6813f177d0a86874924d0bfe0a845c6818929960f4c8ec42a1857646d415081dca25309b48ec42a187f210142308457058e0a843078bdb183e0c1c5f742a1970a2e2c14ac3071705003e15d91b501a602ac874924d001e42e402381a523b211b40eb92d3177e2ef42428885052a10c423e8405058d0a5615d91b521d2075c2368bbd25a2453c0698fa722520a8414a93072556443c132920509de495a983c43d08aa114c22c8bb717762f2c16b837725f34e9c43852d383ba077ca3584570d0a3064610860b183d4b4606980ab04160a74162912997a64a7c5da400f857646d404d90e900c602ac075803925f20704130914f058a07f414e8a13016a232400742bb857644a24a9d30712a5453637292f485770aec85c826b04ce097492b91d9229e1c443729135a65a315697789ad0e5d0aee92680470576422c62a90e900e2067c077922500ce0264269826b04a2097492b917d229e1b9481a4c9b84a6495a632c13b0bfe179c8be91d9075a06241bd8c6498ab4b4491285e7027617fc15d908b03ae060c2718c9b2882025c62a4c9ba882326a849c6990afa075c09d9092a24f1a2429d503b89ae489215dc26b24ae0aec9029135057640ec90242bb84d6495c8a6825122fa0aec26992250eba449a15dc04b04ba453c13592570576417401d86e504ce4764128917d00de026496990b9250a067c92d90e9068e01a410a928328f54b4e13391d904d6495c926825d229e453499692ef135a449c2719224a07740ec968c26b24ad45363889128a07709448be903b2449) (q (ReplayFast.packedGroup 6 0x495c27c873481db003c81290b9006607ec8be82f523b2422c02d819100fe230497488bb119a22f446381ff1f4e0a4415b905d013602e405a88a90a3e14ac291852d038603b407f9205126e173431684d301aa19d43388617249903f689e86b50d6242e4007902505ea47640c881fb22fa00cc0ff908b00b60e6ca1b91b50542021494588bd059a231c97783270522497c8a782b7042e417404d80b5115203f4602525f868a083a150d437236a42e41cd800f204a0bd48ec80332116542492b9447117a22ec12f92ef2502453c1508345059a4c1289ed13d24ae42e4007902505ea47640c880332512489289ed13d247e50dc8da90b90736003c81282f523b200cc8459447117a22ec977928124be0b341505447801e409402d94b6854307ec8be800f204a422c02d82a1046150de85c800f204a0bd48ec819103f645f4019908b00b601fc45d9281286d0e6e84987c70f7e46d41cd9256a86f0a84a0c513d801e4094a6982f523b207ec8be800f204a42e4019908b00b6064403f913d1175497e193825f05224cf48a742f5a1720bd492b839b236a07ec8be8711001e4094019908b00b6542404183af13661ccc64dc6e504b6453a473c7052a250e6e0fd917d001e4094019908b00b6424447e83af294e01fa17ac00f204a529c007902504c6453c019908b00b60834a5e42efa1e24892106c6ef069601fc475821483f753fc92b82ef041a53fc92b800f204a422c64d91b500b60e6c8a78035296e22f445f92cd11ce0bd48748185286e5134902833b068a1bc485c944703f604ca17ac00f204a065c17a48ff8de223fa17ac39b229e422c8498727193646d4a7f9257289a0d1485c80ef00f2003c812803500b652dc45e92ef29c6496c46092ff041a210c92f857906e64b8c970816f05ea514e3429276873753fc1269256841b53fc92b908b193646d40ba820d21d20e6c902825723b253c4a1bc00f204a1bdc02d8035289a0d14a5b8347217222ec92d85d500aa4d04926948709a650dc912439ba9fe495c00790252116016c1cd925b05de003c8128037296e22f497794e329e10e6e0ba94ff24ae422c64d91b5108e4764126914f289a003c81280372116016c64d91b502ea53fc92b94eb010222f4977824d229e1bc4a16839b20b907ee0df81d708da07ea1cdd4ff24ae0e6c37894f087370cec0079025006e422c02d817529fe495ca758081117e239c45e92ef259a129c25285b10a3e49349ea90b9009a09348a7933d05220e6ca298136a88f003c81280370b6252ec253439b993646d4a7f9257041a43a40ba908b037e075c0fd846d05df095c8ec420d82ea53fc92b800f204a422c64d91b521261c9c102805b1f563ea403c825723b20e6c971824d059a0bd4177914f006a01fc45e88bf259a4bbc48894e324b61bd4a26833b068a42e4077924d08da0c24106829d20ba539490284f1094e16c4a2384170fdf1fbc19c54e5809a124c2ea802d098602f409b544d801e409401a805b00fe22f497794e324b6230497f884324be0e8623783c0873753fc92b825723b205d48458373073653c4007902500b600d403f88c125fe0ef21cdc39b074253fc92b825723b2546484987271f563ea4a26841705de1d7c3d9824d0d0e453c43f834729c951360a78373001e409464d91b529fe495c0ba908b00b6548c902803700fe230497f825723b205d4a26552387fa0ceca7f925704ae476403c820509261bdc126914f068e0d1492d90b900aa1754a23802d28ae130aa23c04d288d54864bc85eea9ff4894926800f204a139c387908b00b64e0ca7f5519801e4094845805b2a324894273924d29ae53fe00790250106021c01a819d29fe453aa8fc6e52859547638280570985546ea6b8082aa331d3492b551792220c32a8ac70f09ce00d4a82c6e52a15532e3af828e9937326c845800f204a532ca82800f204a016c123914f2a0f00d40415501806e0212a65c00f204a422c02d94cb2449535e1d794d6a99722ec9a0800f204a139ca2f54b18dca52c297ac6e50e164bd4a1653c3a7864966018805b0105424e8499507001e4094a658086a127541c92c90932a02495aa89c057290d544602e80312a1f26cc1d78082aa1b00c4385950ba786020aa84c00f2a0a4092a83c00f204a424c92b950589f64932a81c51f094954061d789b3139953fe12491d8a9fb067404354fb8baa49344eb925aa9f315a432553bd8e164ef2a74c6f709fa53d2849c00f204a4894a749259244a424c8da94f9218a45f2a7cd259244a1c540079025049a4e148a754f780aa4a12a7ac051098153ce01b9388a9e309348a754ef801e534c81254258e2e5092a76c58512d622faa75c00f29764092a71c34729c552de0079025296e01fa849d093244a003c81294e989ca4932a73c6f109494d76007935d2049538e3778214a127003c812909320ba538c92c541f8de2507aa72c84324b5538e91294e18e2a537e0189388a9bb0cbc1d5530ba6160ef2a6dc5bb25a1532e0cc924ca12709a48ec94cb04a645f4007902500be097c8a78035244a424ca1e54d9857a22ea849c00f204a424c26d80512409534e27b924ca60b4c1410754cb801e065c81254bd908e496aa5dc4f1249952de0ce924ca94f064c92654858e2a0184018948526f9424e007902509a6138426d9092a90b4d64040547b89be) (ReplayFast.packedGroup 6 0x164c61755af823e1762ad6c15b035956ae2318880ab53199494855a393e221caaafcba703d2306244cc45911325652450c8a12abd4fbead193eeab4f04740d755a587c64c0aad1c3e3260630baad0c10f0b5a03da981c32526054ae622a92b8ab3f227c912559b88aa566aacec0b320bd566e219959987ce5662abfc3e72afd566644f8480ab2f199444c9590ab2b10bc1ec8480aacf559c4f1559388a219dc43a55918cfa1aa2ac7c51d0151563608e81ca91c310a432b87fd11c227a4abc558b88a611f23f8c7f10b5d56261ca807925c1240e497890305514fbe9f78c2eab0f0f6c2405585904a21fa9f7cbbf27de07bc5c653ef985a22745df8b8d03ce4fbc5d353cd864a4f321a0c341038955f61f3957ca56f4adc1a653ef8cca4fbaac1c8931951560607c81caaaff10cc240557d864a1212abdc455063a120aabcc76d0cba21a2abbc67d11221aa2abac65d0c4155ce332953aaae314542ab556f87ea0a4c1a6556d865655ae3fe953eaad31d3413c556792e6171aab2c241279522c645886bc8ee71de43b986daaac7111443955619136557e2c986aca22b114c88a508f87ce423aaaec89d29c9556e21387fd10c955668da85f2aaaf0f2c23e5555842e0cc41b3543f864650faaa9c21706cd5546197836aaa9f25744b985218a42170aaa6c6fd290d552e9518864aa9307c4616554784760e9a63ac3e918e9551649c8532aa870e349d1d3a310e55506332898324ce013405d810f005954fe213944d10c954f638084beaa7719ec2c986a6aa7327ac43a55378f460beaa9ac5a901ed54ce33294faaa63022c0d6552f88620f9c240552d823a0daa93cc21706d10c56218831524f154ae2d285faaa530c8ca93c89d2a4b0f9c242552387ce0c7c2425519824a0daaa89c08b04f104ce2d78132aa131994a7fc89f29f719ec35454cd8cca5332a78c89d090553be4f389750d3d53ae44f93aaa9cb0f6c24254d388b2224c24154cd91424fbaa5ec67f250d52ee9f282a8a96f242c17154a788a60f3c240544da56e0d3aa23c36f286f102c161538588fa4dbe20282c2a6bb04ac9335359a5622192985c95b13e94c164b985c2a50b126c30391fca4f31154241525b8cca519a92bc81510e5493644f91d8a47f0cac49752258cf21aa232bc4230cae02cc902c1070389476633086a8a36b25f44fa49399272279a871d08503ae438a8bec1c12145453e22983c324e1432e33281d09fbb114c1e684809f93432c7ee806d00d63f227eed0cb1fba01a47e650cb80ba017c03090caa27b017c272871d010a4d6426750b98de250b2849c19f27914176a7183472615409602d807e9f570644a068fa791d6021a2a9c04329c64b0ca114133809a04dc0db81c90c9503b603a9278801f3e9c09980ed2126003c8128fab1f5215bc2b68553005e00d401b8033229e481485c86f90ba6521a2a9d05d212603b4912800f204a15ac91f84e10aa6020a82ed09301da3e9c912800f204a15ac91f84e10ada15bc2a981331f563ea445e88bb259a4bbc9a090f126fa45f4358820500ee094c1268257236a453c8ec942d006a538c99e821520ba496c1488345013e42e40269285240a129428f80cf03924a6c32580f1005943a607792fca1171c741184fa78ea204ca316d3692859154e0078553204904ce00790250266154e03092248267489492b870f001e40942738fa7005e00dc9028033217200c482e937d0c5a453c382800f204a495c273870f12ae255446289b30aa60d7484594fb02665472845c00f204a05d404345538c5a453c382925701da424c0078fab1f52533c92d83650baa089ca8e82b7026609dc03b85528267089c06281328aa7027c2498203005a03c4089951d0aa6150c9b74fa7801e409492b84e70e1e4d7264dc07720d927463728035117a22ec9779281133a085484686b5884609f41fb462d801e409492b92250c2f139c38793848a5b00d49b4951e87ef1c4402f908d29920cac172c44705ca242c1fb45238e2243f21cdc71d27090c260c8943c85eb1704a6642ef806e4a2216ec99f06f64c9a150c7110e6507ee388932a81db003c81282a12116016c0769205006e020c45d934103f60bbc8be42a1801e409407694bb240903b692682a120ba0b7492b94e9247e53bc07642dd801e409427d80ed81da003c9c5902481db07ec8be800f204a422c02d88bb075e4a044d982f524ae1c4427d89d105ba53248da8c9b01da476217ac8bb26820a8482e81fb22fa53a491f94ef05dd0b761d789b303f645f400790250e2213ec39940ed83f645f438880ed00aa0dec874873301de1b7437286e1229e496c1b285d5044e547493581368543003c812803103f645f492692250e3a070e272938881fb00cc27893d481db50dc8da90b901fa03b4234800f204a0bd48ec819103f645f4019908b00b601fc46083af25fe26cc150914f0386481412f92570e2213cc4b441c380ae070c88742a191824bfc007902503220d141e041c386760f0207ec29101da11a485c800f204a0bd48ec819103f645f4019908b00b601fc45f891101fa46d4169830881fb0c7c076d0b9001e409417a91d9032207ec8be80332116016c89e86b10d6a03f491f807f117a22ec1d792ef250226cca0c8231299246d416682d905ba0dd40e18327052203b492f914e8387424c00790250f82))) (q (ReplayFast.packedGroup 6 0x36bc3898db3091632844d087e70db61bd43a18dcd06d20d1c6584ca18e2a36da389cdaf1b4607f400b801907fe103402a86f71b3a0d9c36d83450fce2b0465089a10e261e346e8882f196557f6385873109f636f2653c3ff08220b1c3a78aef1c5657946538da30dd600bc99e88ed1222580c81c8d9a994f18dc324874f0096157c1ff8411058e2bbc71595e5037a06e4653821311da26e44889493207257a60738de6994f012c0de81b91cea14c465382d701ce3772715d5e51d1a1bac6e4802f042623c41d789492bd2012c02a8d891c56062c03f80611ea13e7e0db8f9eabd337240178649036e18dc2af8f2d0a6231fc25284a92bd2362402380911c5631660818c58abd3136c7a84aef8e9e0ffc20882c70c9206ec0db8637037a4bf4029855f15de3cb46e48e2b0a620a8c7cfc1c118fd2bbe31b8649037a06ec97e855f0e9e0ffc20882c700a601240de81bb25fa00bc10e8aef05463e7c6b78e132bd23a8caf8c2d50e2e017caf5c30d26be08c2af4c1bd03764bf4124824d1de63c940c8870b2bc65344a1555e389f63c827cfc2a3036e14c43749493194e31fc65689bb05aa252425284a9020e38146ab824d09e6388a577c755009206f40dd92fd1b66353c3748aef1b4e09346e0870b2bc52bbe16a871700be229e4e282308e9f0ffc20882c70376101c0de88a72bfa080c10592fd2be200b4b038f9f054657ac6e48db31b6e369caf482fb05aa370457782650e9e353c26d8ae89f3f18dc324855f082206dc2038dc51f3e3ca47a6960905f63adc16a8aed01662a02b04c715007a092c1268d851f1a136ca54c061010652a44b4560787fe104416395fd037a06ec101802d0d8a089c0db840703722a6453e83d703d22b1aafec8a707fe104416381bb080e06f4afe960705f6081401695e51429581eb0196058c9218fc2bd55e5ac0a57946e25605853a0a8c7444df99bf20b5c1698eba9bf3192431f86370c8a378416a8df8ac0706f40dc80e6abfb229c1ff8411058e19240dd84070c6e06f40dc8edf1b563b8c73695fd054a157c249802d040a0bec74d95e705be039c6f248a787fe10441638649037618dc0de88a71dbe36acaf88e6d054a57f42af84932bff284401655fd9cda0a940dd81bd2bf614bc2988ed31d96124c01682050d8e12fc27f84fd04e557c66d58edf0c9206ec31b81bd04064bf4016855f1d9657be2988a36914f0ffc20882c70c9206ec2038637037a57bcaf888a705f257f497e855f2bfe369c6cd8db31b6e01949bf84d909b637041328d4eabff0a8cb0195e6abfb101c1ff8411058e57bc45382f92be219240dd8637037a57fc15195fd2bce00b4249855f2c0757ec29896019d460b4c6f355ff9b4e366c6d182d3053e579aafec3ff08220b1caf882a31421229eaf883ff08220b1caf786490c6e15ac2ae856b037606f4afe82a32bf657e4297849325fa3aac79f802d028a1c7403686c7042612fc47484d3114d57f62b581bb037a06e4aff8da3053e57ecafc8493005a57f456c55ff8ad606ec0de81b904064bf401695f916a657f63d180e6abf706ec0de8acd159e00b2afcd5f90a5e14a46d955f99b7614c478e55f187fe104416381bb037a57c40168dc504063a2414e8a10abe30ffc20882c72bde3adc6e286490c6e124c2af8f291e9a00f438e806d2be23a2414e86f1159e4cf429588e91ece4a04a0c856b1bed57c675b8f4d0e3a124c794803d2be23e341328d852bef136c9c455f19d6e3d34036871d09263ca426c95f112aa4df2af8c06d0e3a06f40dc88fd212208c46fb82cd01cd57be0dd81bd040a00b424995ef1b8a3ca47a6803d2be23a24125824d1b0a3e34afac4f32be71c3c9c455f1853a2852af7c6370c92124c2af95eb053e1bac56795ef1b6636dc02195f11b821c3c26c9306abe318dc32484930abe0a7c56795ef1b6614a4af88dbaabdf0a7c249803b0a6214bc78e95ef1e4a57c63df8adcabdf0a7c2498f190dd61c3caf6cc55133957ae24995eb05462852af5c1bb036e36cc6db8da30dd20924125824d1b5e353c6e0803709e601843878731135a26cc96683af094e02142d88175032204c46ce55e99b92371436f83ff08220b1c6d581bb080e06f46d382fb05aa579c14f8da325fa36cc6db806d09b2498aaf3c1bb037a2afc55e802cabcb0a7c6d155e3837a06ec97e8db3005e01240298d4f1b3a13cc39889b3075e578c0c882491b5d578e04280611b6d254e2f2895328691dc63b887770db5578624b85faabbf1bf437d85d6814f19a4053809f0c9610040e855dd83ee07e45bf55db82c2059401655d986ca5702aebc28b05fd575622e868502ce14ea691c66d0cde348aae9c45d02aa0772ae8c68502ae077aae7c68502ae14eaae6c0bd0059572e22e816303b91cee39d8504ab9303040e955c78c8218ec2fe54738b1a51ca64cc66f0ce23262aa4cba503d62ef2044c7b901114fbe32c87fd10d24d349d4526da4da1cc29d4c5a10c12171a5dfd3ef177e4ea4aa48c18ab8b209422f95c38d0e21faad5c41d060e56aaae0c703044d56fe3a68852ab7b0f4411d826eab771a042bd55b988c60c06411868310fd0bf6180840505f956de34081510bf956d608f9138ab1b10dcac655b3911e208c88155b190462532310c65129de1882ad5c27d0555557e3d095aaa7532efc9f7955f2752) (q (ReplayFast.packedGroup 6 0x192431b849909ae157c66048f38e9e1c4c07d83ff08220b1c0bc85790c9218dc47984990a62157c57748f389a657a46b786eb09fa36044798d7295df1d3c38980fb07fe1044163817905462f5a2bcc2a307fe104416386490c6e15744dd8d7682f300bc32486371a9e012c02480470abe36ccaf28da302f237042bc95f91b3a36cc31b86451b7a17642dd8cc88af336746d986370c8a140c3df8db71b7a176426b85bb1a6505e6374899d25de26b46db84d927bd03ee07d8db701f61d3c0bc84e51b7905e60178061010622f496692ef0af2368c37581788af306ec0de92fd00a632ca0bcd5e5267a368a07dc7130e9e00bc1ff8411058e15e4650817901f6243c2b58df2921f018436f84e70e1e542a07dc061091a0a8c017809b121e2bbc792805700aa3a1471181fd042623a447688f1114a23241d780b501f601fa577c4db2179243e36f84e70e1e4f0a0bcc02f05463d2470d88bd11ee243c18682cd15de015470b856b1bd642448128ea702f2064439392e31c9a38be1ca8ef695df192431b855f15de3c6270dc6df0c9206ec31f86370c8a06f496692ef0426515497e8f190a6213cc2524ca1994238d47174caf89f23d22650c6490c6e15742bc82a30e9e0ffc20882c717ae018429795f91ec6015ca8a81448af30a8c389874f005e0ffc20882c70c9206dc31b840d0af2082c0fe86eb285a23a447883af194232bc2ae8e91091a0184316807f09b6138478e8f6d00aa0dbc70d834b18f632b405780fb11493a4632486370aba1baca1688f1075e23b446488e903fa0a8c01783ff08220b1c748807f005e06dc5eb8b9d142614bcafc80af00aa229407d8e1a9d23001c05c8e358a5e3cfa657c5790dd650b447883af0e261d3c0178caf0c5a4964030856b1bd532be65086eb285a23c41d7802f195e018426d84e500fe3c847c1805510ba387c7c4819110923c02657c3ff054610441638f5504160ffc31b840d0c8a3d142788f1900aa0dbc70b85db069616f46574ca18dd650b447883af11da2324151802f07fe10441638407194202e4003862d00fe38bc3df8843108e11fc71a84e5033a3bda71acf0113b23e22717c2a307fe104416386490c6e15745eb4e019c023cfc27b8f449c0313842728f5e99431bac01783ff08220b1c2978ca100aa380426984fd0c5a018479f4e018a5e1baca1688f1075e0a8c65f8e1b1ebe064c04384e51e7d32fe28f906f07fe18fc20387bf1086211c404883908fe21fc6588e011e2a32fc4448cca9c0327641a28e34994314c415183ff080e57e43df8843108e11fc79d8ef313b311bc65f45798e260a8c3a7802f07fe10441638649037618dc0de857913b24bf4029821d04c6157c6508e010a623bcc7518e130322017c03f88bb25024e1c41c8f349c5718dc3228e2a9c0306dc63f8cad0c6e19147008e2b820e17646644e019c261d4466084f11c3d328631b86490abe06dc32285df194232b463f8cc91baf1ff40838e2e994314c4afc8ef31e62384c3df83491961276603e826f108e3a4442e88491d2d15e6a8b871305461d3c01780190c6e19141268ca11bba38ac2bc809b13b222f446380b90a3e14c473a80550dee13f483793751002176a650cdd7117e15ac4b581451cf214bc27085848af3545c389871f0e9e377404d85790f524b8a4ecc02f194240922bcc2a3005e0dcc6eb88bd1182231c97f80b90a6239d402a8e0113b20ef42bc83491d2e210c7485517849a095c73850bd8a6242f2715c3ff08220b1c32486370aba05144ddc52f17ad244e4dd894909491c4e2088713059a1d3c1ff82c7122600bca8b95f11a9e012c0248db32bca368c3748e2aabfb4bbc48755f185460c3448789b725de524c10995e9abd2015c0258d5eabd335bc0248e74aa2f192431b8dc91b120a8c025855f1e5a2bbe2988bd692271044203871305f60b343a7802f1226579457786eb1c574cf4653d51711d9244e20884070e260bec3a78053037a06ec97e82cd005e06e465395e91c5657c4151830d121e244c4db83af292601fc709817502f206447248ef327ff0e549ff55f19b66136c6db4e2b837a06ec97e8e2b010557a61668dc91e5a0a8c1268f9109e64d92653c1bd03764bf46534e2b917a22fc9668911061a0a8c659cdb31b3a1ba407e8dbc994f01846db8f5105460c3448789b729263c62577c02f0c9218fc31b86452bca368c746830d121e244c4db83af292639d402a8e01196627660dd81b902ea06440bc8e711c721d0e1ca81688e271d3c1ff8411058e2bbcaf28e2b194e1c4c6af87432be239a23a1caef194e1c4c6af83ff08220b1c3a78e2b2bca00bc3a192e313b2095c7388dd7117e244423683109baf00bc324863f0c6e19146508cb380fe0184a2a4ca1833a3a024ecc02f1abe09e474283951c7201744ec808300fe13cc0bc8e7500aa38024ecc70b0dbe192431f86370c8a0ebc4d9873109ce51523a1c7090e4639e474280610dbe139ca8547138e260ffc20882c70e9e2bbc71595e5042623b44dc89112072524c0de81b92bd257943a78055037a06e407383ff08220b1c0db931f1bad1c4e65383ff08220b1c3a78aef1c56579431b863f0c9219144ec802f1b46353c375933d11d24a043898da700be5092389c7551b461bac017933d25de26b447481fd002e00641ff840d2bfa3704391825725c6) (ReplayFast.packedGroup 6 0x6ec97e94d70e8529a62a380888e8700c40dd81b9010e020c0ba819d030e017c7388e390e8639a252ed3812a3d0d861b0817c91eb01842674361a9ae4e2c1b04579837606dc029813086c315e46a78d6b06c21c2438687111b22358c1cb92e304920b346af829d26c90d8601e86e3037606dc39993dd135a355c96692ef094e508c85c85b11b1a357c1b08053026d15e637181bb036e15e439993dd135a26cc96692ef075e53f46a78d57007a42e425394231abe16c46c680530fd70d9409b45798e1e1cd44d983af29fa35ca0fdc75b26e905f607d8dab0af23b6c76b817d1d8e23d46b3803109f6067404388bd075e4b3497789b303f6124c7658ecf0e1e4caa0fdca5d1d961b8ca1181fb265633247738e9b0e121c2c77586fb0fd608149b58ee294bb06ec0de92fd196639b401686e5040a1ccc3888e9a91eb15e40be88f514b3080c102827091eb3b5c0be8a591d8e0ffc203847d11e929662bc8edb1dae03ec38984ef1c3638d247ac19b037606f404b88f5012a00b247ac1b70372296452e81e914c9233e249850a82fb0fa40dd81b902fa05ac0b483990c8a4fd20beced7037606f47208e1302fa124c47a802d040a3a6a0bec1bb0c6e19140de8ecb119e382c2ec85bb02fa29b4534802c919f06ec0db86370c8a04c4467812e91eb390403485791db603ec76b8e131c6a06ec0de849325fa00b473686e513fe23d47674e3589a613bc27a8e2b9d963b4c70fc6fd1941384e7208ed70af23b6c70f8e9b1c2613ec2778d671c37012c7654e138e22384c39989ad13664b341d78e1b1ace061c0434e1f84aa3b6c0178e410c7e19146b384fb030e387c7658e2b1dd617f42f48b929c57021c45e92cd284620ec7734e1f80ba13ec709802f00ae01547368e0b297222f41d792ef136608541a58ee7199220ec7754e1b8096011c76589411c15384e37186e51d96015c7364cc98e1a1cca659c05700aa39b49968e0a8daf06ec0de86d50dad32862a384be96a313ac83245799b5603ec32481bb0c6e06f42bc8ca1005a124c7658cb31da615642958ed70da21bcc5a887c90ef92d46769863f0c6e3bbc352869716a132ce6d581bd037615e4650802d09263b2c01e8ecf0da203ec379841107fe1f2c76b84d719660b0473687810de2147c252894312964d044628cc91ace0e8c65f8eeb10823b1a664c1b90a062efa65fc061195932ce76784931d963b5c01e84d7049a098c1328e9b1d8e359c0368c7f195b06740424ca181f6080c1ff841105821b4c379874d0efd1b360dd81bd0d9931fe27888bd11764b349a0944507463b9c41c8eea914b1ed4a5546c98d921e122bcc5791d9600bc07d86f308220ffc76b88a50f6a1d6c63f8d670092011c1608e6d1c161e0437885bb0a3e12a44a588b304da50347634c7f914a1c7c07d86f3002e00643ad86db1dae15e476584f11d9e32b403084f1117a22ec9669341288a50d477387eb1dd5229676b85791d9636ac63f8d6709e23284769852b1966382c0c988a5208132ce278802f0372014c736941f12962314043808302ea06740c3805f1d8e3904ac48e9a994315e47658ed718fe359c278802f01f610441ff87cb1942014c1608e6d0de232b445e92cd21d61292656d38b1dad32862bc8ecb1dae31fc6b384f1005e382c0c98087117a4b3407e86b12bee3b3a63fced70af23b2c31b8645008e382c2ec85bb04b23b8c20884071d360becb018de505be2fb22bcc0fb1b5610441ff8057058215e2479c8fd12aa13422bcc0551c16012c6b38ed7032623cc2bc4c598bca44f2479c04b1ace1bcc26984af1d9e5214a368ee28af3012c6b385790e9f1f2c2a386c08af33b5c76984f70e2503ee3a780fb1dbe36ac2bc8ecb0096359c76b88f309ca3b3a577c8eb00fd23ce0258d6700aa382c76b819300ae39b47d382128af303ec6d58edf0e9e1ba42bc82a51cda01240298d671c163b5c278819301fa2296a5f894a8af318dc32484990abe03ec6d58edf0a621d3c1ff8411058e15e402988a5043a32b2452ce0b036e31fc24c8e2a8af318dc32484990abe03ec6d58edf0a621d3c01783ff08220b1c2bc8d671cda14c4374821311e2252425284f11dad15e60db8c7f008e070470540fb8e9e0ffc20882c701f637142bc8d85009257940238e27036e4c7a389c1b9177d15e607d874f0af23ca46e2802f114a3a2402987131f1a57d47a647139e521c4c2788f7c8e273ca44528e891c4e1c4c45d93411e9a43c41268eb6914b42e447883af1e9a018426d80828af300bc02b804b00aa57947448d851c4e15e4389cf7d0326021c2728f4c8af3371445e92ef267a547c92f86ef1f1a3c1c4238fa282f30ffc0db840d18fe332408388a5195a0f741b340fb8e9e0ffc20882c70e2603ec2bc809502f1229662c8c7e82f318dc02580470c92157c0bc82a3114a14c47cf8e1f15de385a452c6450c6e012c02385d9054600bcaf48e13114a57e45eb48a58dd607f41518f19285a123447488ed119215ac6f3809b00ce02d45ec80ff114915e61ff8411058e1d3c38980fb02f20a8c6be857911e635cc65085312bd235bc375805504264bbc4d68cb31b021c3c27187309967147c31b864520de32fc2ed4ca181f61c4c3a783ff08220b1c0bc857911e635cc6be82a3005e2bbcaf4821311da232405c856b1aa502e604d80b895df))))) (q (q (q (ReplayFast.packedGroup 6 0x523ca708f2c820732040be8ce907fe104410582c1020657ec6608055096605e47af8e168207124c1ff841104160b040dd81bd2bfe0ffc208820b058205f401881b700aa12bc25c8c7d19863d7c70b8103020e021c475820e9ebf00c40308f3099d305f40e180b5094603ec324841107fe18fc31b864519d20b04a2a86f329c23e9a674c03102fa070c05a84a319d20934753805f1e7753b40414ce9806201849ad8061038606f40dd92fd006205f405a84a3010622f4966824d21e24df4a448ea2990333a445d928102fa0a7414881c301f602d425186f319023ceca708f5f1f4f3a347cfc75b1f071ed43bf4f5f852219240dd863f0c6e06f497e85591eab523c2b84f3b853a0a4432481bb0c6e06f473c92fd0ab2523c7a894251e6b09347534c8182fa070c05a8c81094533a60be829d038602d42518b331903018402f8ea7049a39e2599c0310105128e32481bb036e18dc0de8dc11b023d8c7a4803109c212340308f3519d20a74742820325fa15642848f2519022ccc59b80ad005a014c71184a3117a020a251d2cd115203fc2514ce99b8236047b18f491e6a018427080310c9206ec0db8637037a3cec742820325fa15642848f251902330459b802d00a6088c7118ce90202041c040936709453cee03084e100623cc279ac06109c200c40dd81bd0a563c9497e8e851e63516431649d989da276278ac2c10d813c0641583aa9de706441a28c5e9bc3020c9b894249517017c4ea942493b342e4961941e8bbf0a745e641c3816a177c7a480b50bbe36045458f910e2a370401881c31ef1177e2ef8a8b2c091d4e6d38ebb1d4e1d0c6f045df87fe10442ef82c11516101c12682fb2c051d3e01880371b65177e07d874f0bbe27642c487529dcf11b42398f149d8f2fcc666cc23060e2f7a4ecc0fb0f961b023fdc71527111d4e0dc89fb177d177e5458d891a9e05f420884070bbe358c17d87172c0651e46a945df82fa2a2c07d86f30f96353c360877f0ea606f40dd86d30da200b42ef82571a9e05f41268d5f053a210c4ec45df9ade36242ef851f1ae61c541268d8d0dda00f42458d5f03fa50b447488f1134225243fd84a88bbf35bc6c686ed1b1210441ff84070c6e10343228d6305f60b54b018d5300ca3b1c02982631aae177c1b58ccd1ad53b1e6b18d5f285a4a0ca124ccd8b820d246664d2d87920daa4eccd6b07fe101c6cb847f13b12a2e07d875b0f722a2c69686f30efd38e601a80311b4534b607d8a8b14d202d40be8dc11b023c940188d2d1d0a1bc46eb862d00c23d226ebc4db1e9134b669686ff1bae022271ac0532bb1375e0dc8589177d2a2e20883ff05822a2c69681bd03764bf40dc850b177d2bee030935b07452a2e38f80fb0eb61ee41ff8411058234b431f840715f62a2c43f824d1bad2a2e322871f037a06ec1ff841105824bf407d86ff04061d6c31b840d1086175c3fb8a8b0db5386e521860514792a2e00c884308222a2a6ebc411080e1ecc2b582f895f70ffc20882c11a5a06f40dd92fd040618dc32288390bae08640168a8ba54206ec0db81370ea22ce457d8dd7151534b60de81bb25fa27ec6b98d6f09ae35f24fdc9fb09b613c47a249fb9e32139479040b581f610440dd83ff037a02d44fd8e1b1a5a4bf41608a689a5b0d846964e1b816a386c6bb84df1ae538be28f87849c3702d427d84f91ebd27ee05a817d13f6386c27d84e71b7a384e324863f0c6e1914a2a8e131ea1386e4fd817d1a9e36246af8e138e161b9462a951e93f702d40dd81bd25fa27ec696cd6f09b235ca4fdc1bd03764bf41b0c4f32bc502d61b08e131c6a36f401880b52be600c40de81bb25fa06e47a88f1929661b8c4d689b3259a0ebc2538087010616c40ba805f00ba15e47538e4d1c2e05a40c88e2e816b384c1b08d2d1c6a36f401881bd03764bf407d86ff0406386c0db875b1c723c6424586e30ad637ac04d805b24b222f496688c7094e12942d8851f0f020a4410c8217016a00b409b8e1701fe041c4fd88a89c73384c1b08e391b7929a637e8a689c6b05f470983611b7a3b1c30b8e809a5b0d846de86490c6e06f40dd8e3525fa156470d83610e5a3d7c790850f0a5634b271ac17d1c2638e47634e1b82fa384c1b08e1b1b7a00c471a95f31d8f1cb4324863f0c6e1914a2a852d25ea017c02d805d1ea23a9c6f58e4d20da0e5413c4e919e32185c73a4e3580621cb432481bb0c6e06f497e85590a1238d4af98f189c6b00c471a8f3f0e1e52a271ac203037606dc0de94130a5641944a58b3719021c3c462802d043a021c0298ce90202385a70dce1301f61ee40be86490c7e18dc3228e1b1c6a38e4a2a92f51ea138e601895f29c6b368c30b8db69c3703ec3dc81bb037a4bf470d8db31b9236dc01b94b300c2543a70dc1bd03764bf471a8f2d1ea21c3c70d4e35806206f40dd92fd0e16386c9c48f189c3700c43718969135a26cc96683af094e021c04185b102ea01842bc818b1c2d384e1b08d7c9c17192431f857094bb01b493147438136441a1b0c17d037606f41b087431a9e35bc97e8a5d1abd1d0e0be87431b661cd401889ad13664bbc1d7951f010e020c73a819d00be3bcc1248ea28e8705f40dd81b7037a4bf43a18da30dca00d439a89ad13664bbc1d78215010e0cec0ba8187032636846ce8cb380aa4fa23a1ca5d037a) (q (ReplayFast.packedGroup 6 0x2ed45ce81eb17b91b4e02186f1155642e2251c1b9177e1b4c07d80b5015a328420884070f02128c17d478181f602d40568ca10822101c2b582f90947096425146d381f602d4056817d07fe101cb018d9b0da60b5c1698dc91b4e1ee412a847d1d8d1b4e0dd81b7037a06e450c8b9f176e285c0f3802d01222e12044c0ad01f602243dc87cd016a05f436983ff080e06dc0dc84830c92104431f857b2c060bec12a8ee70ebb552461046d38b2602b2251cce91b65022607d83ff082202d404480491e29070e25181c309b213bc7a244a39e323c942718f208387309c7a44089837606f404486c50d8e00b2044c0fb016a02b420881bb07fe06f4369802d0da202243e58265094502260e181bd03761b4c01686d101f602d40568ca102fa0ffc203875d01121e043e68a7f04aa092c23f8ae70a462af414e8e851ce23a5c26c8ae988de2c6a573cee7158d29fe20881b7080e0becb018df91502579c0598aec8ebb070c0de81bb0da600b407d80b5015a32840be864908220ffc31f840705220b041258ae714fe3c64751870f00da1d746508ea30ad64ed46f34ae79d663d2438e806d15ce15ac9da8df295cf1924208863f080e1d7253fc411080e29fc17d96031bf22ba426c8ea71bd63d44848935f207129fe3dc856b168a13647538deb0e2251e20e1c1bd03761b4c01686d101f602d40568ca108220ffc0dc8db31b6e29fc1608265038529fe6508db303721e043e581c383863702369c0fb016a02b4650817d08220ffc0db84070406081436982c10f0202243e582fb2c0637e4af38ae714fe2bac29180b319d337042778dbc99431bf402584ff194131f62f38b58984f135c7bc475d85f6580c2bd40ad816a02b43ae8c2704b23d8a613c0b5015a0814613875d1e3a1b8c6dd817d04960514a1692ef135a3cfc546c4d90e1e25a23aec0b5015a0814613817d0eba09641258a8d1e4a3a147a4852b007a0a74378933d09aa2aae96184a4951b192431f86370c8a2a34555941320ca252c38788b32a3e5152555cf191cea1c3c8a6951e951b137c2758f188ebb02d40568205184e36cc0dc825904aa092c6e08daf1b4613ac3ae8095177d1d7602186e309d606ec0db8db70e1e51ec4d692cd25de129c10a932d0b620cec09b8d9c8a472aac6d9417987aa05747804103820a4fba056c411080e06f40dc80ad02060bec073410381f605f405a8103151a0ffc20882c10a461d740bc4abd8c9218fc31b86451b6e0a74a2a41798c9218fc31b86451b6e51547a4829d2a3e23b4478891112920c44a0984731e323d6c61387b715b102b61ff8411151a0b0408180b502fa03ec63e80ad1bf205e4468829d13b2547c4788949157a504cb004abd9422309a4eccdf305a63aca468ce6905a63772056c17d18fa101c20882f907fe2a3416080fb0c9206dc31f89d90d8e1b4c55e8a7f053a02b47348ddd00ca15dc06b88d111fa3e0c73490911d092766081817d18fa101c20882f907fe2a3416080b501f6192431b8c270ab227646748bcd053a39d42758e8499d3192431f8ce8984f06ec0de8493009600b24ecc10318fa104429183ff151a0b0405a8649037606dc31b81bd0ab22764613802c99d3523c2bb4c7d9b6e148e324863f0ae631f41ff8411151a0b0408180b501f6192431b85231c161d74796855919d2137c26a8f2499d306dc6748c27812a2f566138ba701662f52674c1bb037a33a2796c1bb037a012c674c02d037a06e407387a314991d7607d875b07fe104454682c10de63e0a291c6490c7e369c6d185231b8205e42b8452389be1d742914c818da61e1263ed0f50da20ffc2088a8d058203ec36286490c6e124c2ac8781080e54dcb014aab853a39d2546c6490c7e15cc0de81bb25fa192431b8559016a03ec0de81bb0406012401686d10dfe192431f81b901ce15c43d1877c93b302d41ff81b7080e06e46db8f190a562a3455581c103ce07a470b8a67163e069423e410382063cfa251c2c10f01070e26c8bbe82073aac05a81bb037a06e408180e7059a070c97e8f1d0e3a01b411888fd04ca25547b184d921e1070e38e806d1b7602d40be841103760ffc0de82c1028a0a745088a15046200b447b804b25de42e478e41039d5636ec05a817d082206ec1ff8407037a0be46f782d31432285c01680490582177c0a240b58386040c6bb8f3f00c231f40be8dbb016a128c324863f0ae22764a258eab049a3cc40a249d98386040c79f8d7702fa02d425180fb082206ec1ff81bd09b605e478e92fd0581040e07d817d016a070c2518649082206ec1ff863f037a040c28f89d918fa15c4a4782c125fa27ec1268c810a563c64661d44b1d4532066db944b1b4d31f60dd81bd1c724bf43a749d98206147c0be80b50386128c07d8649082206ec1ff863f037a353c2958d6f25fa0b047aa410381f605f405a81c309461bcc32481bb0c6e06f408189d91abe4bf42ac88a51c1527660e186490c7e15c41ff841104160b040be80fb016a070c25181798de63e7a081c0fb02fa02d40e184a30de610440dd83ff037a040c27084ed1e324bf416081791f3e3d420bcc6490c7e4f3a081c1031b6e01840dd81bd02f2368c97e874f1b66083e04188bd259a5164252417980c200d479d410382fa02d40e184a301f6192420883ff0c6e00c4674820b13b20b0408185591e32) (ReplayFast.packedGroup 6 0x3fc79480fb09a653ca07fc1b11ece03fc5758dc481ff06c47b380fb09fe36147be81831c4e064c07f8e89037a06ec97e80311e9a018427e8f8d0e1e134c0dc808511764a049a088f508ee178c72d807500f237dc75b909122423b7c1b9825b035e05b20c1c0ff1d12015c0d88f6701f613fc6c280311e9a01847be84fd1f1a134c0dd81b7030602141d789b313ae3e8c2ea87ea8307015c0d88f6701f613fc6c28f7d037606dc0ba819d025e0d7478340ff83623d9c07d84ff1b0a00c407f8e2700aa06c47b380fb09fe361401880ff1c4e13f47c686e51e9a3df426981b703063e8c4eb89ad2a224a249778e5b02ea4f8c10a418381fe389c0d88f6701f613fc6c284fd1f1a1b947a681bb036e17540988175251103fe0d88f6701f613fc6c284fd1f1a1b947a68f7d03264a2207dc0fb0e2603fc6fb806f05cd03fe38980fb01fe396c03882e681ff03fc79480fb002206c47b381831152361401a80311d12371438284c0915303ec7a68183027603fc79481b11ece18fc3228aeb1b8a022c01d8e8904c23c1c7be85fb207d060e07f8f2901f601640d88f6715d6371404d81d70306022c6c288a9290622ea0c1c1b91702060c7be48a981f6016403f81871ef90b9e5558f4c81ff06e45df8f4d09ae3df207dc0fb1e5229fc7c6871309b23d3207dca7f1f1a06ec0de80fb1efa3d34271929881f706f40dd92fd1d12012c02a8d851c4e32bc25c8f4d14fe3e346138dc5007607f407d81b7091a1c3c273806105ce37dc04d9259174e30a445e80ff11510b9e0de81b901ce0b34173937d26323ada657c04b1b0a104461383ff037a06ec97e82c91b8a29fc7c681b717aa13ec7be4c279e9a29fc7c681b9184e2efa575c05115d5309e0d88f6709ce13646c28f29008a2bae2a4939094ff3d340dc8bbf14fe2aae6c284e51ef929fe20883ff036e06f4132826b01120b0c02280c68363192431f857d036215ca4e8cfa310723ea2296c6f100860e6e9b4933c836306c476f857d13a201dc75b8f4d0afa06c476f89d100de3614270852d07363a224e8c6490c7e06f40dc8aeb01cd06c629681b11b8a15f420883ff060a0b0c3c0c649036e18dc0de80cd018e01442ab452d836237142be8649037618dc0de804f0f0214b24ddc03728951e064dd87811d6e3d3453f8e5b00e227446c28edf21e2255c462825b010e065c7834a7f8afa192431f857300de36144dd8a7f02fe021a53fc7811d6e26ec53f49d19e9a26ec3c08eb700ea50146fb49bb93763d3426f82651f191e062be86490c7e4cd40d88dc5037a013c2be86370c9206ec296d2fd0aae4e420d8c0ab155637dc0d88caf184e3adc03b824701f506c63c08d8500622aac0d88e8919d23e3427c86e51a9e3adc02f950d010614b44e84d4f9d121e046c28ce91f1a13e45558df7015606ec0de820500ee03ec1278f07032e021c45e92cd25de504c9968f291c4e124ca604ce9955637dc0558ce91d6e094c03b808899d3309c657c781137726ec6c24c278f02361402f803114fe020a576c05f01051e065558df70afa1924055863f00de1e0407d8aeb85d615c2573c71716a12aae069857d21e929fe45d934121e23d324ddc4f71ef91e060de81b900de039a3aec4e1195d148e0db81b90a4606dc0dc875c8eeb2f1c0f38bae8daf197c21688668d9b3b6c2738ece8c1f183c09f8e528a47148c5cd81f1175d148e0fb81e9178d0c3627094e0816b0c343a68089016a354c03b8d6300ea356c18686cd04c635ac1bd8d4f1ace148c6c282a307fe1044163840d080e0e9c65c46cd811202d46a98077061a148c6c28d4f1ae6358c03a8d5b1abe09bc10988e9250244841c388411b21148e1868089016a354c6b980771ac61c7403a8d5b1a9e359c02c863f080e10343228523053a357c1318d6b074e0dec36687b51afa17ec2f38d0e8d9b358c6b38411080e362417d82d528fa335c23787c91b2d148e1868089016a354c03a8d5b00ee358c6b98d6700b218fc32284c91b121ed46be85fb0bce311a264c2d5291a5092186c089016a354c6b980771ac61c7403a8d5b1a9e359c00f8d81061a0b546c484c91aee137c4d390651b2235bc39285230eb6270c6c686e1277d148e2648d771ace353c324841107fe18dc1638d850aba0a8c4dd44c9811202d46a980771ac6359c6a7830d05aa15ac6c4430d9aa601dc6b38d8104ee354c03b8d6300b235cc38e823111f224441868d8511ee4bbca8f8d5f0dfe01d46ad8011036e1324148822707ba0d746ab81c102ee2dfa264cd5300ee358c02c8d730e3a57aa05ac0b51ae50c36151830c816b02d46be44a383ae2eda05ac089094601e405a8d62894718fc32281b91ab60f5e2fd81d70bce2f1205ac0891ace1c746a7809b00b21322056c8230bf102560c385e72279022605a8089012e02540dd81b7037a06e4056802d141628140f389fe815b02d40448097036e06e45018a0903ce283a044c0fb016a10441ff8407011202b4160821b04321dd410182610d9a1b5c36d847d02f902b607d80b5037606f405682030dfe0124113802d080e0f5c0bec1b70372282450781e9145502b604480b5094602b4291817d053a06e45df86490c7e18dc3228e8109ae5152291c1bb036e06f40dc8a11176a2e7450a802d03ce02445c140ad82fa03ec05a80ad194206dc0dc85230b16))) (q (ReplayFast.packedGroup 6 0x192431f85028d63018404188bb26824a042c1807b0fd613fc9c486b10e2a3724316824d11511fae04480770fd513fe27f8df921151faea2587ea803f007c01086f30822101c3ad87b50e3e1b6c4b687b312a215ac53f496d8c7e101c2068645103621fc42187f692a3192431f89a50f65160e040858312a1233604081b7037a0324063851f05220afc73686f10d9b1294961933c8b0725b4769808101863b3c466806100f61bcc03e8ed70a0e1b340448dab006253840418afb1dc622fc775875b0f6a1c7c4b589b51dde1a5c3be851f0b0526d6324863f10f2269607185728d9b02040618ecf119a01840db81bd0d9a15540678291057e39b404188bd25de516499e496d8102030c76788cd00f613f47658ed7006e3b3c0308c7f010525460618ecf119a1c4a27ec4fd1c3d233626984db09c238aa417d40b11e1030e061807b105e192431f81b90ae20ffc2038bbf0b1e148c241884908f920be008808900a227ea061c081018601ea3f5c7fb1d75030e00880c301110d8638e940281871bcc3ad87b50efa030c3bf40d78de2503203dc08100f6035c269893506c2035c03d808109a624d43f545098406013c01640d781ae01ec417807d010206dc0de81b91e92233474282bf009e033c2a78508919b01844178f25119a013471186f100c200dc04188bd259a4f547bc48cd905e3c943788037036e06f4041852d117a0a449669503019d20be04080510aaa4e4206bc07b00fa02040dc88cd005e00dc01a882f0afa035c0db81bd019e0afc4b68e74905f20bc04048cd92a22334af9808103063cfa4a8c9510afa01f4040896d8a1a24d24a8c57d00fa06e4284c509177d2336027804d00a206e446688bd0106021c030805f00ba05d478c8e171cf23a9c72686e31f564ffc77b48cd9d224b34af98e1712823d12366c1b7037a1b32417d3910a9e155478e46cd805e00dc01a8ecb1cda1554260c2bf019d035e5df85550a1101ee040808900b201ec03b807501ae1304366882f1b4e3a9c71e80310e1e020c45d934108ee3aba417c08900f601dc06b808109821b3403a80590e2220bc0188dab1b6e36844668dc914ba4dcc3708daf10763732417c7110112016404188bb2502423441782d527123b3a417c71127123d42366c08900b23b6c6e08eb31f2200c46f044c18d9a13044e88f488983139c26040d780f615ac06b475d859a08c206bc08900f601dc3ae80d71e92370475980312895035e417875d01021d6c044805901ae1c3c9c4937d0e9e00c44a886fd1b7625ac889858481af022402c80d68ebb1d747b184e71e7d23366e08da11b4e374427389a6905f02043dc808900b201f40dc80d7105e00c46e084e70a1a2efa417c08900b201ec03b80810f72035c4d289d128963aca06bcf491b6e3cfc06ac03109f2546a03dc08900b2008404086490c7e25b437f807b1e923b3c6f58db70136130492c88bb250223348488ea700f2393406a80d7059a0b5c7a8875b0e4e4dd411d8a690eb60164324863f0c8a15cc417877d0c061624a5044c189f23cfc26984f30ea63c6203dc08900b201ec273870f136a01e4a6f870f09ce366c9c184c0936b139c0448059134a00c46d58d9b26fe369a4d2c70f09ce4e223a1c6e3094901ee04480591db637046f9803113a2020c45d928100f6395c03c8eb30e3a271a03dc0811db637cc6e0808913a21d0c7c8875b00b200c404188bb119a4d0404d896d0dfe008403e86490c7e04ec4d2807b1f321c9c9ba89b5059a20bc534c7b90ae520be3ad86490c7e1ecc3be85730b1220bc41694a101a921e63ad88790f6e1eca4dac9d100b200c404188bb119a26d24b6c08900b2020471c86cd010622f4977896d14d129fe11b82f894d33d247678abd133a39e24b6ce3901021b34af9808900fa09cc11f807900b238e404086cd010622ec9a088bd25de007c76d8e851b8237cc72b90b90c5a1d0c4d28f250dde3e447cc896d1f291b369bb86cd13a23d246db84f909e63cfc78c8a691c25274627384e51ef122a66ee91371d191c5e38b942504620b7c6f247eb9bae3c92260c08724b213023a9c5470b9915e675582d31bdd140e3be85890ae513fe3a98e9a898305fc6d042e782ba06aa0d8c1b103d207c454741b1951207ac5944193954a29ec0fb8ab48307153c9c840ff837206dc9c640fb8c9218fc99c408181f606c47b381831b0a3d342818f8d01fe3ca40408e890de2134ca5680fb03623d9c0c18d851e9a140c7c68f7d01fe3ca40408e890de2010c26981bb036e129c9ea85b11c4e011c09b833b2251060e07f8f2901f6134c0c188bd259a22ec9a08f4d00fa3df40c9850a83073d3403080ff1e5202047448043030603ea0c9d44507462742040cf4d01023df20c1c4d3010502060c180491b0a01840298e27005e03ec26981930102060c07d804901fe142c79480531c4e16ec6c2819300c200bc26988bd259a0bd41738fa2830703fc79480fb09a606c47b381831f1a140c6c28f7d1e9a00dc03082631e0e09340ce808529b23ada173c83912a6003a0c1c20301fe3ca407d81bb0c7e18dc32281bd030636147be8f4d05ce3e8c2eb85b9098215e4046819f005a396caf08c7c89833df407f8f291e9a1c3c26042e781f6060c6c28f4d0e1e3df407f8f2905ce13069ee8e2685cf06ec0db8365012e04ba0c1cf4d0e1e) (q (ReplayFast.packedGroup 6 0x2542452c67b11491a5e3438696984f010ca734b1580da422a575c6592ab50bd627894448083010417a4abd80e2424a555c42b2af12a3e334935c94ff115c9cb4a698e2a0b5c3aa878e932b06dc4ca49858372261252ec433039d23fe34488fe8a831bfc2a044078e02101a280c501298527f602b910e93db115cae749d988c61eb411c92b493a319fc35449c7a4ce074404f92da936b04a40e949a5865e04ac696498b88a221ca4b6c235279525463399256928b19f422f887e8d4b198c2cc86a491ff118407281e491a310e4aa048cd88ba0cbc0aa83c7117f20941d548af911e0342454cdbf1b7a192a452c6630b161a9243dc9eb10ea21c43138383125d21e6302929690431a2c232887e8fd7055422e83a68e2f1e7c0684713a4ee2efa358c4350d611b3621a83df042e1ac6a1b92788d2f1eac410887a8c7f208c427461f904621ea307c66b03a116163d286da8b07163498d455188ca1a2c068887f0f32516a2a0c04f057e089a1f8c5410aa2192a0fdc6fb03f50e4601b86e325121c3c37193df006e26b44d592cd2682129c30488f4871f0e441f8838e8af3446c29d452387de262a284c0350dca4a22085c5bd0696042a281c05f2119132e96692ef11fd101e02a90ee87ff199c28a8c64875b01c4077819f02dd0bde0dd81bd0a11083e0f381ef175d060e1a5821481f701b49de40c3a6c208c205ac58927d5023e1bd8232810301d40b9407b89ae529200fc08f21ea01ec00f80b50102030c008818300f6007c0618d731afa01d46ad85e700ee358c38e863f0c8a17ec02c8d67010218dc6bb84dd218a0eb44d38d8912ae25546c888af13661c94845899f059a35ac43c883b0d4a365c6c6869713ae34dc3a88d80818701ec00f8d7d016a06e49db82cd011e35dc0618d631ae613741b040c3811e0bdc705408f80f6007c6be80b5010206dc2a7818315d60334017804d009e35cc6b782911aae357c26b94da803f1c5c040808f0112060c9c88555003e0964061401f8e2e06f40db808f0112031c14880812722155428f8713003e134c0dc80fb276e0b342c2840d0c3d03ee04780890e2e0204389801f09a64e442aa8579037a10440dd840705f203ec4688a17143200b207dc01f09a6020438b808f01124e442aa83fe811f023c00fc081082218fc203864501f60224039806f00e20be42fd801f041e140c76d8ecf1c823b5c265903a8a0703ec044840700e6104403782f9041e007c31f864500e217ec04081b913b2132c281808b2555140e71e82d31bb5132e0e18ca10a06137c27a8f44841f18fc32280710bf606e45f48bef176e022c3078b84803f03ec0448081003e083a1ffc1bd036e031c14893910a3e02043898579081a1b3207dc0810e2e24d40c183ff01f6030e9c88081037a06dc06382910a3e1c4c06181c30d623a14792840d8de2160a07dc7170102060c07d43ff8e2e02040c183ff003e382a1ffc0810e2e060c3898935037a06dc136825903760ffc31f84070c6e103432281b9013205d4265802d0a46210c41e85d706d217e41d481370e9f05cc0d5452387fe101c23f817c89970ffc31f84070c6e132c352847f0a45132e04081b7018624d438981bb07fe18fc2038637081a19140dc8843107a175c1b485f9075204dc0b990f5276e0b342658b150e9e39347248e3d1cc6394c72284d728ed1d3e3a7837b070e3c3a3a7cea71d5e3a8c74f8ec11c0a13744a24717802201140444713836e06f415f80c68d9b3c6475194051bcd1ac60db81bd0192147c063829103761ac4528802c8d6306e410290f5276e0b342c286e50b06187e78c83611d451616324863f0c6e1914a2a8e6906c301b41b0458380861b322bcce6d1d96010c466452d80da27b2281c5791da513fe2378b2c89973aac0a28f711df6394479f8f6d0e324ca2260c0430de24cf2107c6490c7e01bc2bd40c3836e06f4063877b019101ee040807b0186083c4fd84fd1c01083e040807b0186132c260820f0b0613fc0448059010622ec940850300ee3a9ca12856b1ea1140e31f820f0c6e1924322808100f6030c26584fd1e3213fc6db85830982022402c8083117a4bbc85c945511764a042818f510e2e3cd227fc1830101132e324863f0ae2083c040807b09fe1bcc3ad87b50a5a01f40dc8499099514b69ca8f1889ff160c10780891e7e13fc02c808100f61bcc6db8031010622ec94090f500ee3a9ca1288a51ea1140e00f808889ff147c0448059041e36dc0188f3a841f030c03d8081041e00c426085030e9e38e46dd82631b7a36bc0ce8087117e25ac27f951d0a3e161227fc07b0a06083c0188dbd00c238e41318daf033a021c45d9341286a374439088c125d24a0404080c3098236ec04485830b62186c30f85e70d2e36846e9807500f226d427f4503810201ec061820f098200d401b86f30a06051473a85551d02130c2d881990d32021c4fe88c08a07020403d80c3041e130403e81b7037a06e415f80cf0aaa132e2838bbe898300d401b81b7037a13f43a78e750a9e1302107c0c30102132c0c18e0b0996020403d86f30c7e1d6c3da877d0efe147c2a7855505220afc10793eb05ee01842968cc285ef06f40dc82f700ee039a107c061041e39d2265c089010201ec38986b10a0601d403b8061010622ec9a080612896132c71e85e71d5d140e379875b0f6a) (ReplayFast.packedGroup 6 0x1e3a9ecc68125354f563d1947290c70a2c05e945685330a6443153d18df21bd41b653cf8a9e1b02798c6811e614f2e2d293c389564b5a9dfc6fb0efd4ef603c82fca76b0a2cac75395840e081417d536b9cc64daa9c8c51b18c94e369f28862a7171a0c4415389a7ca0ab29c1c6ff0efd08e611c82fca6ff205443b5377865e201c4018d8ca6e7216ca2447af8f521ebc36d53718b4a199c25585d6a6df058c0af802ca6d70bf4aeb82410059377642c8ddca6d318cc28e8deaa6cf0294a654e538cd610dc7295365a36a17ba9b0c5ad0c953b6e21b81271db539a6344929b1cd138065478437036e19ac81b89950f0638046bb416788ba059a961c8090cd24b0a9aec7890c8256ea9adc45f2b094cd61b3870306d53bde3448ef6a65310dc093836d009e072a314c96112e214d431485c2a63f10ac1559319a7ca21a2968c32f1ea311747a84db3865e36ca961c12b24e93b5e65784032b2922c6138827900e64b8a43dc44f121221ea116c1211dad08ae116822b116105a603a816890e3111c4f5891d10e224ba08cc11906d543e622c90f8a55709f4153529991263d3294bc8932b294a563a58854a4f3115c93b52718cce155a936c8071006361292fc68928e5495e22b9270a29b111c2278d10a2531a2494351138e9a1f92887c5911dcd441e44e8480a1f3225c76750f5850a0c4c16150ef82a65102875c1592ac942f69b7847ea12715ac93b4f49886a088c7a4508d88ae1202845c7270f6541b631d9065817602a2831ce79288140fe2d5881d10061fda3b0c7730ec21b6a81dc72910a540e6068883f1b89409619783a69f571a247d4c53b00ea49da7d3c435024e02fc0e54fa393ba3e7e4f589509f3339e40ee4f958c5e18cc2bd4f918a2a15ea7c6c6810ae13cd621a8047008a3cd27c1c04501311e0634087809efb27bc4a84f798b5e192a2c2c6870d2e1614440435786ae105a7b8c6891cf207942bb815327b13b8e344853b1dc649da7b6c4350446049c1b34f67865e20941d44f6380e205ba7afc01502dd3d5613c827100e64eca7a8c1632a8d384e2318e129e9b20944104d6b8b72470a3bcc7791ad53d2605f82c09e8b182494b41679056059c1d54f3f827a0e3279dc13b0a753cd6950840b06cd204e408881324d93cc69fb85fa9e5b223c767438f828220541c74f299e4a05ba07ac68b08ca03d2792c33101de0d9a78ec40b06dd3c3e21088649e0f20cc4414f018f3e220a77dc0d304520bf2313c62710e53bde20183311cd339e493b48719cd221c2777c15703553bae404812506d93b9e3a5850c9c271eb43d38e129dc7053473c4edf900e087c1b6455181a21e4c2a8428d851a1d823c0c7810bf50e2e406838a9db708741b34ed7843a0db2769c40505913b3e3cf8e709d9704841b34ec18d0e1e7c2b84ebb80a2176275bc06f00ea06a2086c803195d04260ad85fe8007043400181088fc71e8c2c687e29d5f1a243d18eae9d6704941988e809d5f0394a394eab8412385a753c7a101a123fe0ab88fe9d470474aa94e9f90b60a2420b4e9b886a0894403836890f721ec171492b82a624aa74bc20b0ff20db26d0c7631b41382e44288252b8503160628e0a9d230894403836c9d1b223c98a4e898c0e4a5a742c74d0fb53a060a695349cf303849e84e758e9a0c8410b82709ce31a1c4404e6d8b4a4fc2734c3f505b60e2a731c0e32821396e0dd833125290b8617083f50725389e06f8e269caf088c090836c9ca7049cae44e5184160d9a726d3b700224e82724c68b250d391608a8127005939060aa88fe9c7b199c6e84e398956156a4edd5db0a7503d64ed807701e937ce10b836c8823102c1fe84111be538ae20583fd06d1389e06c802c9c4712542bd4e1f8a764a740b74b778cb221a23fbc3330fed2dce5b98b770db5235e41188d68ec3146c3b04e17866200b2709c435252a4a9c19986da9b57199c2558dab0bad382e33581d29c0b08dc06f82fc9c0304540164df98b3e17ca3c0c6410ae1192628b8519051d18de31b86490f0215726fbc0510a1d37ae9338deb03a137ce95390f9082d323e221843f191d37be02793d29bd701340654de7886e37960e89267009a4e826f0c88f0e2d377619984169bb7124c2824d899b120dba6ebc4950ae1374e011816e9ba312ac2ab4dcd814a0a3a6e4c4ab0bb937163458465110537063d686da938f19a44e34dbd911e32a26ddc439018a0b1a6dbc7a1062e1f726d9c45d082d36be48395aa951f10dc5474dab8c82155a6d3c1250bb9368e10f82789b430c843664d9d901a21426cdc32f1b2308d41d44d8d8db6207c12183a89b13102c164481f903e20a436d4d858f2a1e6c36d4d81865e418a6bbc43724cd35ce10b82789ad710d418b8225050a0b0a3cbc7970f3a1b6a106c03f04190e4626c8390821700fc08540fb89be03ea6b3c7112855029e0db80a6995b017c6564cbf89ca32fa57dc4e515f5358e211956e9abf1bc48944d5b8e1e51ea6abc4ef29a9354e26c947e8f07004c3c149a59012269243cc66d10f1353e385942a9a6f1b8466441838dde060a081c427020534b62d695b699d3022cade4cc38b4a56ba657c4372a5931fe21a92788ac313ec2b04c7d80864b42141c0652831080610082829267123c4994513891e144a498c48f1261276618989d8931719dc4c549518896)))) (q (q (ReplayFast.packedGroup 6 0x39e4755811881cb0bb407080e50d120f7c46187d90fa609dcb0a931091871a247ea86891bae0bb41ef8a8f113a038406d80e52b4e1f5446195eb2bb9569e344874d0fbe4c44364961304ed083e346820ea73f4f4c2ae4edf83ea28226d9c1b91b650bb617683211dbd49ceafa8b8c9dbf0bb41ef874d1ae537be51b857f14613736722926685e70bcc8fa84db2425081e10382c29b130bcc7fa8c8189b24012179c4e709e6478a176c89d05da0bcc3ea87d919020f843448dd711863622179c2ed113a0bcc2b487d31b9a320664095489b9b0f8407280db01c24a1cb05827704f208749718dcd0d9658ba6e6d60b04ee24ac36592e299030f84ad342f385da2274179941d0f0740dcaa442f385da0bcc3e48c8107c206b40d7827704f2087c1b2878510a21b449cf94c485e71d343ef42eda21e373428a858d05da1f3c3ea83df283a0c6c179463791ce586c6f7855a85e718dcac5960f05e601dc9db80e70ab61e0ca4381311dbd0bce13a962d24e609d49e988e70ab50bb68878dcd0b1a1454b1a83df0e9a1f7c3b1801f04ee09e403b82ed043a239c9d68571218618f49db93d305e610dc1ab8d76ac6f18543088b90ac6b3734b19c58d2839373644e874d07be230cb1987d904ee09e410e95f900ee4e8404480e501b6577421b8de7039618d472283650d961b4442892e31b9a0e72b19c74d113a57e41ef88c30d12036c0708dd72c66577421b8e45039558ce066843726d215c2b18cb8b0c263072b17d607034d0cc62d68330a08b0334b06962f0afe41148d2562f975207dc60d562d91ce586ab15d575176912ee2e684bb21821c041b656298dea1be41b456278cde1882b0fd61f0979589610b83df04f1588e2c8850ca747112c9d183929b13581c0d74b9b97c22fd41838c2496ff015c6c4420f841e2e040fa8b9a841f083c0f58b7eac432f2c0f78b98ac3f10dc09380510395587621b8eab06d60da41018e44ac3719ac2ab5619a98a17e2461c2031185585e1ee812524c958563949613a98a15e2b05c2032c154b4e3b6827d263d32063638c8086630cc496946c98d7e1b22b08c5cd2c214a9e1ae92a6ac2317641b285d6ac1f004c00880e6ac1b30640fb8ba6ac1708141375447886a511a87bc1a5034643da81ec857065e40f2b04c19f0a75581e09081111cf15776aee8ba503ea2e2a6c4c43500a201546c4539f822204847314f1da73e0b14161804d1e3958160ab85faa08b4114298918ea04b01d403b9024aa9355240fb81f11735580e5f5830717ad4a9e2e6835f0bb9385e9538e17082d074e21b8279043a15ec319853f03a558064ef9574abff2ed41838bb6abf7461c8ad82d523a957e6afc81ef03f22ef2afccb8103e22e2aafbc6410af557d63098c288bdf19b42f74dd38036374aaf9cc572aea31a2a01c67502860762400c801280557c61fc887eabd74b640d742b1856242faaf4d2b110cd579e1959510879710cc1e54cc38cd2330aaf2c66903a1578e37f822681e703cc20b4081ab1602020b4d58b02d15766362877cab930f7c76f55c38cd21762adec0bf0236072a1cfc4651e9a0c040b740f3873e03ca158c82108664234232868b0a760e647d492e501a206dc42b80f3082e0bc415881cb0602513aadbc1a30a75562e011801d01cd56262b5850481e703cc19c47f387ba0874048826e86731fcc19c42e584fa0b92ac2c7470122088413a557981c60bf232dc4250cb5481696a83268cb7196c90249a98cd6046c4d45367829e4d9a49fc93f12a155be21083b315d64a4e94993469e771a2479d551990125462ab5c1432749556e0ad806f0359276e34289da818b10e406249b58cd210e405f89b4aaaf115c893537f8f12112c9bf54218d0a5082aa9c41b069d26a606081cc90e307fc4d4822e8c4f27ac3138870aa8f1084433544da89a21a2aa0c81d0b5617e2a9bc81d104e1dcaa96c66918c943be73c90ef0059546e2d095178936170aa8ac1052751344622484511a21544613e8423115942fe21990be9b771dec6dd550d864a4eaa79fc32b076a3cfa434c42710d1540e1da834ea9e7096442954ed920a22b41a182a8a9cf188c43354e18866115ca6dc3e50901536634481b7254e19ac4ca8515253a39a2a6ac3d10fd54c6e2b5931aa9970f4c1d454c38ad64b92a60c21b04e152fe1f4874d04ed382e22f8e0aa95b264440b54ab876a0e32a54c431063e534a3fac7f50b5a0ce2a50c33707510d36195834ca76318bc9d8543984e250e4137548f8ffa1964082953ea913114caab537f8ce64dfa0a5c3d308620c7cac54147829600240a347e58fca15ac3ee438b8716214210cc219012209e2a42c82b10a5520e02280c8a8ff1afc3d952ad88ae4ab29ccc31f08ae10c49cc547d82824e92a3dc81513255046138941104ed51b606882eb25c93c1e22f8f06a8b7114c1e5c3cb08fd382670488aca8b30c9444293aaa893224c43f5445864a50de44e93aaa83f0244ae05367866a25b2178c2f126cd5066149892ea8230124ae042e384520b8a1fac3f5067a0a9a9d2c44b102a4e944a84e398b2e38e2a06c65f020e55aaa05c31d08aa11faa01c8050db54ffe24b84930bad4fbe027804d06cd37063d38dc09ebf4f947af80caa7d30dac0298368a7cb006c00880ca9d97009c00c80c69273087476545378a6e24e4aba53e3937a) (q (ReplayFast.packedGroup 6 0x134c12c824d04a63f64814800900aa521c25f84fd0b62147c075810b832e066c81140eb81d600d4a7188ed11e223241d7810b00c201fa085c0352342415414e933f00fd03ae1a386ef1fce3efc813806384260a74006c8ed11de26e44e587ff0d761dba004d1cb217603ac0048fc71f7e00e40c1905d11de00340314009806a0024a7140eba046487485b80610419003621f88ef1396234c47486ef045220340048d951fce3f1c7df846b0b7a042c14e87ff001a03ac19686bb1f9e0e4ca62891f059a0804456400991e20ebc47788d3197e42bc0858009041940a692a902909ca48aa545d1a122da2a2c91451cfa39e475c90e84e1246d475e27284f72421473e811901709ba40428e5d1cb204606547e351cb833a064485b4fd99fb24524272912ea097412c90891e709d2487285dc345068e42ea8c5d1b12342135c8cc5117a3ce13c490e5001a002408c26d91fea003135c2729000a0f701b416a942526be0c2a825d04b23fe135491b504b89ba58b27f7d369229135ae1528265229125ee6b5897b108220f48eb904b1fde13948e5504b84ca09ac12c91cb222e462c8ae84dd00da1c748e78ca129d2476c825821311d24a04141942520f615ac8ee4d6b8ea21d34617497b907a21048e191d71072477c6b58fef05ea252c46280372c6a020c03091ca8beb25ec2fa4d6b907a21046b5826b23154dee38e937a9ad720f442096351072470c8eb8d6b0e8e58dc8ed8265222e1d3412c8c7d22ba0a4495d91dd218a472ab1bc83d108258dc41e88391082475c6b591c32c6a31f414f963784ca445a489c531007a244ca495635908220f48e191d709ae472ab17d1cb09ae470a8ded1c509ae46f2b16d1f309ae4842b12c347053e0842b11c7ff0d724fe2b0ad14123a6492cb09c04329c558468a4914110ba4512afbc49b0b8957d61a391fa9ad735ac8ef55e58cc2175a8b2d16d09ae45927f5cfe909ae3faa7e9cffd068e3fa27e8cfd109ae3f4aaebc4332bc956be617857f1871569e217856f08fd51f633385d6a8e705149218347239d511e42e91aca86345ec42e9178a17b10c485e5403a3f647fc42e91f6a76b406c811885d203d4da689784d7223d41ae8a3906b2861276e22b89daa52b0f9c44e9294a6cf004c00880932bd54c46195947ca54f163c9975273863e10c488a526d8d124a1c5d15257a5aa5522846c3b308e941a657587fd2acd411622881d89ecf0f247b34ed787b23b5a73ac3df1ce940d633495ae997f00d465f4fd58892500a78ec3d126cd08b61ee822c9dd710cc8464e8182263a024d2c4371349388e33089d0830700fc0c147a981ba4ed2146c7a90519381603690349bcf01d48344da3886e3914755836e9a27368c689861318cd368e30a861118d5333e2258cce993f1b143688784990353dc1b34b7f88562192461c68d11852ce65528b3b0c0a2ce25acc3e11dd52a96305861116b10cc60888330918706c455281f714f51d8633786710cda327a39cc70109851ac63378671179515e6aba8bd28a3718f43238576840f1a042fd40e5840e0f7c0d7811d01ca2274aa443598c7257da112c01b0022031a103c0e5113a57e20e9c051097d04aeb1b927282331454b0d40e58a361f140e987b70f861a24072910f040e202408c86b127d64c249fb9610823320243e287b70f861a249f58119254e04aa103c1d30a361f143de8d7301ca074c28d910f0f8a10d43db82070f2a1e6c3e187bd0d12211441f93eb27ee15cc1ac87f7092a089436d451b83a60c841ef81d301ca1a2428d8d72844b201c112451b9c4610d43e987390e8220f442187c90aee081c32087f7051104ae095944686b32dfc25e4225844a1c1a144c6db05121d8211fcff5190240620e9d10f03a61a24072880906b21f0c1ef93eb26124fdc11f435983a62024887868901ca51cc1ef857b0c8218cc11fd6110af1074e07281d30f6e1f342ba41d381ca074c3e287d90ae9074e0e983df0e9a09e410e8da304ee582c44e868901ca379c3e18e2325aa15ec320851b0a3a230c401836506b21b6c11f802d01ee0534aee48c38d12230a6f3c3df0e9a582c13b868901ca1f7c9b18573092a49b4461cde710a1074e3a683df04f2588c47381d30a2a1634b0d41d3886e1a2407281d30f864da42b941d387be1d3413c80e50fbe230c1b2868903a5230e3448e2304f2087413b88511186379ea6281de9187381423095d72c3918de28e85728af349dc2b7c40307f20da2176c023002a032a08cd2a705d9039607287c502321ef4b1242078406081a1ceca0303f228aa176c4351e39046607287c50f361e8c3e187bd0f6e0f7c1ce811924ae038406d8a8f05da15bc286960b04ee09e410e8c9b0af217349b79045145628641838a14873b0f7c07287c50ada1e8c3e187bd0f6e227446186372a92393417881b7086e379c0e5863504ee09e464d8365073a2142461c3df01ca1f142b687c30f7a1edc46186379faa18dc13c4fd58f861ef428648c3913a0f7c072856f0f8a1ef4461827719364a1caee48c387be039417887c50f7a10dc6f386351b66326c13b42ed8ada199c93884b927a64c6a111c5e51cfd04b631e86470ae1039617680e502332274547954881cb0f7c17686891012039408c8dd70fb21f343664119886a04641b4836d041204b477b4119886a038406d82030446) (ReplayFast.packedGroup 6 0x3d2c1258eb51a8e0984782825d10b62164200840910ae080c16682d505a60b441678f931bea1c943d9856b28023d941ba94f11ef61b9c793850508d61b6c37f87031f1e12847cb446b90ae2c6c5a4846f08d64be2373c85b10b2080c24987050db5128637385b90a5212823ffc2d50eaa21c23f3c70f0e223aa23c8cf4f19423d023b7cf0919423bf235dcf7f19423d8235cceb11db242446f846b79e963c9c26d8d828c331b8c3708f328bef1c7414192830981174e03680c28b9f0a7c99e45458a8a1364271904e8a8b413427790508a87019416980c28a2f57f418845019116558a27ec89d07b6502a1f8c76d18710cb621981ca84df1c7c3938272845f135429486e926fa000425240c38e22030a106c4310646120a0edc8571c25051e29d8bbe8217119494b40eb88b2512205cc67f08ae14ea031c51525ed002601b86e9094d000e41e80030012018c12c916522f5018e41e80030073400488b9010801320f441c884112f6000c004803900c602e4135810a8173466405c907f05a603ac085d00123cd03ae0cd920704ca447c1a391e7162a03ac47d40b9a40e134c8f3900104ca01bc7f783470172042c04c814704020dec86b4147a332481c242819f08da17741b690a70b7a3392085d207008e02442ee836d18c2429a05cc175032a026402390a680c720f441c897b0e9a000c004803909a61c8427884d720964044915826504d61bb42dc8fef2316010c1a394e311d223bc4789281137a4ba44e589490ffe12a435d86b90fce147c14190830b3a15ac346922905aa1e44117886b06e620d42f1819b0c3100e68ff9255246e00e4800921c8073099413591492362010ca7188e92502487438e806d0506509454540098afa412a001c83d00060024031803922f5018e03184dd239e09648b64063a2e600e612c91ce8013002400184d312f61d1c4208839107a473c025826504d61404a4385b10072018c91b9243028a51cc90891a70172051c87083ff0215051e0c4800c82170eb41b9819b040102e6921923721620654085818280c720f40018039239e14043a384d30096521c333826b04ca00244bd883900c6495490e914923620d1c377814711d223bc94092ff2242267c1b990e70172176c93a85a91ec605d43b740b981720eb20a3c211285a0a7c82d8935249d02e641e883924aa09948a4897b068e09ac2d8874d0e8e1c8440e80b90bee439c0c0800c8173173c28084930ba60fc42a18517249e416c16286db1ad62b62031c003107a473c280874709a6012ca4386670b6209ac132800912f620e426e922b234244bc1a386ef028e23a4477928113961ffc35c93f921be02e42fb806324e902e626e84d3225e48ac1a386ef028e23bc97f80b9215e06543b740b989a644bc1a386ef028e473c02594870b6202e40314147842250b414f9055126a489a05cc8e911de4a044e587ff0d724fe414190df2106076c55e406389a6473c02594870b9e44cc01ccf751eb613747c4400d86f60ef4493800d25021ada006c929124e272494096228013000c41e8f8b1eee13747ae4003a9d2134c4bd8747107220f4001804b04ca09ac6508501290e147c2d8800920c2410c824905f068e1bbc14f800d042100263a384d30006012ca4385b10a02147c650826504d620f441c897b001200e48c0915921f645fc1a386ef00c500e600194e91942099413582c512f6210441e80390172066c8d840b988da066c242924f22920a945e940398e8e134c001804b290e16c4a748ca104ca09ac162897b108220f405c803b007244bc8a491512216426415181472192067c242846d18ad02e63a384d30006012ca4394e91942099413582c5107a20e44bd874d108202e4106922b24ba46e410988e925022c542428ccc841b0b141a3905d06f608348db90cf054a01c404c8b59179d08361a394e3021723bc075d2ff0edd02e63a384d30096521c2d885010a8a147ca748ca104ca09ac162897b107220f4897915322924544885871d054608340a39075219201bc04c8b59033e42640e68349038231ea001c83d10721d1c4bd800929d203ac001826f00be13f401889d5000620f4a7484fd10721d1c4bd80eb001202e4018826f00be40a426988e71fb22bbca7140b9800620f4a7484fd006220e43a3897b01d60024137810b0a3e017c81484b900fe22f446088c725de4bfca718fd904be0cb4a12876f0676089c14880b911921394545d08911a715ac92948c9951615ac841476f88da0f0227ed05b09ca4152196d1b109ca4682085d02909a612fc2e6802f1fb2538c47883af021509be8bd84e522d9042e017805f00fd000e075883d107240a43a3897b001253a4269884120463efc808810b04be3f641a386ef0076085447688ef1192234c137906f097e16c402a80031f8d09be01d851f0a8e409c15280b90a7a365c6cc8fc104de3f1c02a94870ad2174a137c5bd00070704001410b9fc21c747df902309a609bc7f3875311ce173481385b10a3e151429e82a3028e3f3c0858fc7293649d401c83490b5208041b9820d1f8201d40d7816e841b0a0c05c88c911f1080699391208217365c6cc810b0ba5051e2f3899f06f623ec1b892ff25d2051c81981f10c31042e7f380ef0bee11b4085807503b605cc1b994952241042e7df8fe70e3a51e47e040eb907a042c4bd4009a9d2))) (q (ReplayFast.packedGroup 6 0x203412f88d50642318471f8ebd00ba06143e387c50f763ab475c84f90dbe1cc442689b31c6a0ebc70380330109318602f8c5b251923564bd88d50dbe39746308eb891ab1c3439789ab2502231ca288ca2918f1c3439788c700be339a463c9b3075e26ac46a8e3f06fe0614463941a9947139c754497b90b625ea630c05f270e23f41d78185010e316e27d84e71e8d2a3612f806b1b0635946ae9417250226ac47d899106fa1c44035872f0d6620642f48d7e92f70ae49c1494189e654021adc4f11ef50bbe168825f081e10241d3806b06b61b9c25f82ee86e3139c2798f1a85df3f244a082ef1b0635948a58d7085df25041b882ee9283216442b8e591cca393c72587e7106a178c267942715190dc61bd818506e2267c8178f4a86e3216442b88fb11fa0dc41d7941b010a178c01b88351e6d0bbe75a8e3f1d523a940c286e305dd0d6e03582d104be1c241ad8eb51aca38fc75484e712f6250445d497b830a139c0434941a68211dc758435b80d60b4412f89410e4a3e6c6c98e651eb2139c817818506b525060358fc905a2097c2078409074e25041bd8d5d1cb2393c27392fb12f5315e9a0945e961f067472a49418c7a190c2fd870929924a044d5825f128201ac7a58f53139a35d455ec4fb1e8d250638494c9250226ac47e83af11f64bfc35f825f00d625ec4a08321157a2c3c59dcd8309c61872587c06b030a139c1de86b7067627f255ec06b0e6a360c0c283bd010a0cec017822692f7357472c8e5f09ce27324a0c94109a652924a0cd091a1e179c30ecf7b09ce35fa168c06b04ee1cfc16846039e7a136c6cc42d18406103c20483a700d609dc37c82d110b6216437386db097e1d4431e86430c06103c20483a710ae2c3c59d8b49102a3c44761837b1cc912fe25f8d7f1e8e136c79144bf897e35c42728f1a897f135c2788d7485a3216c42c863d10ae1c8441a95e10db501ae125825d04c201ac168861d12f6103c20483a709a6012420988590c7a215c32187e70bf620a441a8705097e1c9417d8ad912823b447548e4f1ea63d1c1bd82d509ea335c6698f410b32182c66a494189c6137c75886bb12822af256ccf0309c63be255ec06d133e390ca128e5e92f71874168806b04c2092c13287e709a620a44bd8f4711ce3be47548e4f1eb217a4a4f94431c312a2e0e889d5aa922f1c61081e9175d187612e824b04c201ac168861d10521b9c31e86431393209c2fc461d8c3a27224e5c9cb09be13ac78d49cb9e82136478f49c9881e10241d487e709a6104c20088290e0a25ec77c8ed11d523d647a3837d09ea3d0465094f508fa3d3c1638db908da0a8c65a497b89c6137c7588f031f0e1aec036938712831b7ca0a461d90521b9c30e88719da2138c76c4829905213642718f2290533d1c2778f1a8c3b134c0248413080218d432186bf0e4a18747a384ef09ea20a478d8f41075a239c65094f50bb60b1c40482268c3b104c20482fb09a6100426c84e309be3ac47818f611f023c8c16a8ca129ea1aec23e82c71b7e11b41518ca285a301ac130825d049609947828eb51dba3d2c036871d05a218741b9837d1f3621c435f87251f26509447e895527f60eb42698413080218d43218f7b09ae13747938f6511ce3284a7a85db058e20244fe461d8c3a3c12438c6e71e4e135c7bd461d9d6a3d2c89088fb25fe3b7423683bf03363dea168c26504963ad47a5825d04c23c1472c899f06f623ec97f8edd1e0a11b40c083be80d709940358f4b00d60994168824b057a3ad2035c2d126824a04130825d0496102420788710c3a0e9c035871112824fe478184771df1250642c863d10ae190c72389411cca393c2fd806d106a50943928e5e92833954a3b8e4e80d7092c30e82d1268238fc3f38ea900d64df2463c5e91d61187612587e70496097413082d110e21cd44d892e9118e25044bd934125025094a6483731392424442c88570c3a20d439290f11ea518762f184cf1e8e37b47a9819b0ad6187434c8f409393216442b8f0b0e4a20d42f184cf1df125ee168826112f60af477c497b85a24a049a09387128743c47ac4941918e092c168934126fa3aa2463c97b0002092c12e826105a221c439a89ad259a4a044e4806d139625044a182d51ea61c943738f1b0ad61d0c463851f20ce504c7a78db9057e50224a1c06d11921004204847d08da250c55e49418826102417d87250dce3c6c37184a71e8e16c44a094231c323d5c0cf92ec9393092c13088c904ba0b444388735135e24449a0804904062724166943a93932a2c75488c90802102423e846d15b2019c6f180711392562c4ea816a939311b40338de302be39e44e48a6495173aa44648401081211f42368a8b17162b662048097177e2c6c7714abd99b2025c62d497b8496097413082d110e21cd44d892ff268225ea4e5d09100da37b24bdc8c9081e10241d484010c7a215c321847d08da25ec7548ec313962a2c55e809718e220542fc8c6c957b2efc68c8c67102a055c68a4a8b831a381c1d689d58bc64d0a4e5c3bf1393066c758497b80da3d641be83bf1287066c7a348c99df201b475048c79d5a01b47a048719d3a11ae9a090f11da10b4612e826513560b4439a8edc85a326ac130824b04ca1cd47828eb51e960b44a3b8f7a85a3099412589ab0e6a250c7a582d106c23ad2168c2651f36) (q (ReplayFast.packedGroup 6 0x2544d58d7500da315a04ac0410e6a01fc03580951ae2010438884d30e5e1b7c6c3875326aa35e204ac547008101fe020807f012a139c02f8600812b01fc94089ab00823d1c27d913a80ff010462d8041001201fc04a81852275025601b809480ff010403f80fd13660ebc0c2803715d9061603f89ab057a3c6a07ec61905410256371885906be1c0c40585b1094e4af4150407f8082002412d807f012a017c76894af1dd2531c382885906be202c2ea8e0d0ac23b6204ac9b3075e021c0cc8ed880ff017c02087110012509403f809506be0d747d78e2d0dc200cc06ac2d10e61025602f9425212237ec38894c91ea6535c59980871b9615047d08d6713564d049bd81411cbe01d402f8541013e3e8497e8d6701de26cc71683af0066020a03fc0410e6a010402f92fb0dce1c948488ded1eb2505c72794d700ea017c59980831b7200cc04f90e91c31010600482631d6a01ac6c1807f1cb201043648f4a80830f7c131806b1b06096c0208f27006e3d2c04a8f7a8083017c76e86e713fa0a447a589a700823e6a03fc00907be098c0358d8304b601fc6c18f271d6a3d2c35b89ba80ff3ad402f8edd0dce27f4148807f00831c94020407f9d6a3d2c7cd807f1b8600c457d8f7a80ff3d2c38280570926017c101807f29ea15247bd84d32a3a16c40cc895280ff3b747b284e1280a37d403a809f005a03bc7128033289501062648f92801301ac204840f030a0b2c06a86b305de09dc75a800907523e6c0c8805700fe03f40208e2480ff3e6ca2888fd075e017c15b8dc300623dec0ce807e832300247cd837d0c8e18d4793819106420ae415b8f8f0abe370c2988d0a832300dc7cd945111fa0ebc02f80fd1c4a06441ad808481fb38d442840418322273c4f08f9706765702004cf4b0d92002479386e70e4a3e4c7a5805f008238940198308808314b46fa80750dce1c2407792fd013e537c6e14009801201ac24c80370d6e01047bd8cad117a4b342528f8f0dd2088407e8e351c49129642d82b90f0a38d428f90411c49010603584990d6e3e5c01b804105ea3dea020c05f0081088601b805f056e370c29884a50083252c46281970109002602f806b10b2215c35f86ff0e060884382821f1f1e3e5c79380371e961adc38e800929920dcc41a85e31ef6067489e4009806e23dc47e92cd075e010400480851c4a16c40ba93b88df33d2c04186c989ca3dea177c73f04061be412f86b3059601ac42d88590dce1b6c1778f1b006e12fc3648ed10802102441e875108fe2ba47ae46c99d523d64a2888fd075e32b47a342ef85de136c3a6875116890bbe1778f371d9a1004204883d0ea211fc79e84bf15d10bbe1778ea48d670354165806b0406360c12f86f90e7e1b9c42d88590db61acc6c984bf1ad21004204883d0ea211fc5748d988d673594177c409081e20341be83a90e9a2c5a06ac06b01aa0bbc6b28d71275e35d22aac04f056e4e822a3c6e30e221cba177c2ef06c3139c39a84e700c24bea177c0d51e360b2c27986e3006e3aa415089b3075e0bbc7a340d5859601ac396827701aa0d842a381850d6603bc273871f0aaa00c436486e11f0a535c65646c98062139c1509289136605d40ce83af1c0a496403a8df08a8f1acc2ea85468aab01ac39682770e6e1b9c36f86e11b9e3e9415b85550d911cde165806b0e5a09dc06a83610d661c7c27393c08e3f139c758819d0e3e00c46d482b71c6a3afca6889d68e3f3ac40ce873725120ae43708e351d7d1ace27380610d663ac470394d729711ace42684e700c21b9c396806b0e3e1434a1e84e700661acc7108e1d126a51dc7148e330dbe1c9407d8e2c8e3f213427386e700ae1c7c01986b31c420adc2a49477274238cc6ec87250a5a38b22a3c4e700c21b9c384870500ae1cb403588590986239c405850d0b2e0cec10b83650a92151c3598737102e21360ce81911c41205e042928b11820b3497f8c83064d1cde7588eb9033a1b7c944471f89ce51d2359c0310066367a1b0c0d500d6359403587371afd03560358d750dce01ac396827706c23aa47a7805f057225ec36487d10aaa3d0406a8db886c30b2c1b089b3075e3d1c27d94fc86c31b9c38492f085df13ec65642cb9df20bbc77a86e705961cfc78242cb80d635b4750805f09ce0b2a177cea11df20bbc782806b1ada017c6a942ef80d635b477c84db1d42097c76482ef0e3e0d82177cec91d420bbc1b0d0c51e150bbe3a6885b10ae1ecc166836085a3017ca87418585a206147508e4700d635b412f8f0505de017c77c92fb00d635b412f8f0505de1c4440b8f0d0d660ae4a158f08902f1c44a6746b39df238d47078033012a3c0a177c4fb1e050616168825f05de2a343598eb51cb2017ca28818511fa0ebc40b8f27006e01fa40bc25f1d6a514447e83af030a205c4fe833b13c1205e12f8eb500be0adc40b8dc28d670b441778a8d109a1acc4bd88d51d721b7c65188c691ab1acc4bd870d151a017ca2888fd25020ebc4d592f11cba06144f0833b11aa250479548d592f627f415b8dc7102f00c403f46b38e1a2a3419088d50e6a1cbc27c84f309ce1acc754837d28a223ec4c8881710da2c3c78f87d91e792c3e4fe833b13c2061458748d5935626c44d9928125fe0ebca288e3f00ba0dfc0c283bd12820cec4fe8ea4909b0bbc38682d1151a) (ReplayFast.packedGroup 6 0x4d40ba926b044e3f5c1a3905d102a2c1a203c6d1080d144e1b28a4b04d2407c2df85b50b82126c2498d8920321bb42689005098a18642be8d7b0c0212fc33687050072000c24388490a5a40844cc87e912ba2d4c7e285b1091200ac00c86872536152c335854d203604c409b8fbd0eae05d419d809d0a2624cc496898f078207dc4fc47058926186430084bf110a1c1444286872536152c9da47058d8a1b443be93b489a32db424b93f506ca13442498d892032000c41186ff94961b9e4438b7c89a32db4362826909ae13bc803900d0da2124c24b84d10a16175c31785f90efa000c42e900889a309a42dc8b6084d30d9424984bf09a635bc7f88ff509c60d847fb826907ca3fa43738fe304a6097c7ed8fd10b3a01b438e86ff0a161c0c2f1868109a24a6c4a7854b0a9a4bbc7fc82131f751c0e5528b690c0e2d7237fc4931fe21c7403684e31fee20e45258fff0c1623cc9c346e789263fd47f884e31fee1b9c41c8fff0bca2db437cc49727e91b9e18284931fea3fc42718ff704d20f941b286e70c0e18445b48681092e522c2fc46e7860a124c7fa8ff109c63fdc13483e5092e121441e8fff0dce175c31785f90bca2db2373c4931fea0d9424b8b5d27ea2a92134c4931fea3fc42718ff706ca1b9c0018fff0bca1be430a86bf09263fd41348fe30dce00e47f884e31fee2124236852c8df3125c9fa8b688dcf1b1436583650da21b545b9849304d23f8c7fa8615165a11bc53983e91fd502b634180ac8da72db41ff8b6084d3124c7fa8ff109c63fdc12f8fd104a63f6c1348fe906ca066c35f84710072000c4218fff1fa60df410046bf8926125c5948a650c16184434d8b271646000c9f98cc311851ace2388b2c8d47006401394fb0cca0322295cff109de401a1b2c36506c2164c528439b8da257621b2c493097e180430c856100721a8c249836523c60bcc2b0852b0fae16648ce8473146e28ac24d8485147a211c1cd452b8da21b14295858b0ef914ae2b092150b16124c8f18019004e53ec33280c92bde41421b2c49305e615840158019004e136c29586610cc61994064904f141228dc8be80b3026e285452887cb0fae500c1b282c48d47124c25f86010c3215842c9858b09263fd436886c50032009ca7d86650efa032480d8fbd0a622d4a30cc4930c323fd480284d520251866249861909c213b48f14619892647a426d92088c03124c4fd8d7c8bab19ec6eb4561892a125c35086a30c95129624984a48a8f4a0ca71454180da0b544e2942486c30d8424985411fe213747f9454189d2135c801436189e20d82296c4931fd63fb227ec42f09f914ae33d929a815b125c056450b8cce4ffa273c493094f1d4404b850a894b3c8c790929a89431b4436586c5080f1b545b9439b8926125caf2437190ae19f494d4361892613dc27291e086bf01146fb405b80b613e4041435d80c200d41cd435b886655ea184c433138d0bbe1a2803f042a035c37591e51942487a174c54f243d0b460ca83bc859714ac36941b1838a4b2c34f41938362064a15cc75b28fe1df215bc043094d098e23b8e4684b71a9c45140d58e220352124c6470c7a4ce2117c4a1259a26b4a154221a8464af499541918e96376a0c2c7c701fb216c42b82e92115025601b8197251101fe1b88d7509b235c2035c20f0eea2e5202bd5f9172a30840f68bc680a757745ca8c2103e62eba020d3571af2139c7a0403d89ea13747a54033a82a4242004c03d00660024126806b1aea2af47a5403d80660024124824d007a3be47a5873513660ebc043819d1e8d00f6019806b1ae900ce004824d00d600cc6c1870f008235fc39a89ab268200f46b886e70e52364c2f29342807b002403580331afe01041268d830e1e091c1248d6d0e6a26ac9a084771aba01e431a86430406126402b93dd0a163564029803d0dfe1c0c6c38d8f0bae16e4699809510a900f60358033001209346c1870f1afe09246b693dd1ab2014c02b8d790932142c3718041048e1cd44d5934108ee357403c89ad259a123442d885910ae080c03f803d1b0e02545a28d39167e4dd436d8d8b047a1ca43aa8d091026364a04acd7f1b061c3c6b4873513564d0423b8d5d27ba35640778d790932142c371840108121f0c6c59137122635546a8809f005a53c42368b1a807b1f3401e407f9ada35a442d88590802102423f8d9908de2c6c81d86da807b216c9c1877d057e147c6a8803d0e85015e004824d00d600cc6c186e300821c3c6ad8b51135a26ac6a892cd268208bc02b86ff1b0d015e387885b28be08bc0008d870e860afc7174041801209340358b3b0067002412683610d920024126836104923c140198957118a53f47bd403380661b9c384945c806701841b08009049a3c9c01b803311764d0445e92cd048e092476e8f0500d6216c42c84010812080c7bd850b05ea0e8c7cb8f9b0e0620dc39486db08fe2ba47ce40338012093437c403190b2215c39483a510690026035804100fe35940048ea51d520e44758400980fe3aa402b806b00fe3594004804104c60184018850d20e63ab2018c07f008201ac6b28eb109ce018404a8031006636a47038549080e3afc97d89d6812b01fc020806b1aca3ac427380610dce2bec0418ec3075e1c944d989cd1d7901fe020806b00fe35d404a84e31afd025603f806b0082)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b42b391f90ad241f404d82df13a62c52262ca51060a09a426c803909a6008400c84930f9a47fc04c83e904be46fa250c26900721b44362849306ca0e6c3e887b90f9a12848d4905923ea491c92484bf23a211bc3c2829120f645d4125913f0a2e42e225fc26104aa44fc8ba829d00da1322250c269092613648c8849304d213648ff801909a6008401c80990da21b143c283e9237e11bca918a2a893f124c4148f7a86cb1f2c1cd401f8072124c0e1826b003d0c3e2ce85610d4509a624991e3007209a48b48259242613ac904824b22461bc40218251233a0064013830f2a3e26742e7905105220d92187c01909a6008401c826922d209548e38251233a092c12c809902ea1b2c47688ef12224bfc23683bf06e622c4166830e84d300e42698021003209a48e3840787d20262134ca510926478c13491230de200e426980210032026424f919d04d6484c2758711080e48243ec921c893f0ec48918229060a09c418283b10926478c3788043093e487412fc46f04bd127e3de87c9242e485416a829f194e173a203c17508e21cbc0a489ab21564a040cf902f21b50d96065854f242909a6528849323c600e4132921309d6482412e826109a6008400c809902ea484c388849323c61b8c8ce91c70d8a00642368269044e0cec9804269a38e4674909846d0e220a44134921d0f861f3490b921505aa1d5418593e3121909a68e3919d08da221412fc485145509368d184d5232108fe2499317028906c6218943e82d744fc14f9244826f14c45674131826247a426c922c8263137c26a91f48073124c09881b10e9a124c09881b1047e127c01c8843107a04dc435816b04a60934449846d1455093612f81310926464426d919c82d7097c0988493049a486c90c91690fd251441be871b02d5093626d91fd23f6458c38c87e928a20df40b5d4ad11f504de2498131036200e441e8843047e127c12f8365026e05ac01b84db243648642039169049a09a48914407a43251441be89cf11f642ac97f836106760eec23488a286c300ac00c8493092e0d820b5c493026206c441e8843093e097c01580210032125c8f191fd23f6101c88e824d22c6261c4e785e30bda428c86a816f02d61174987836186c204d2203c25f092604c40d8884323f6127c1b2803504d3538c1a388ef25fe228c2348197078104de24981310362134c01c884304d20d9409b850b0b3904de01c8365114605d42498131036200e441e8843047e127c12f8469026e0dcc1df8929124e4bbc9408407006e136c90d921928a2538c8b4824d2245101e24991e323f644848b1824d223a00d4a71413782ea124c09881b10d96134c01c883d047e127c12f89fb04d20d9425f86d90056008400c81ad035e128422b92d51cd21674971866b026e0cec20384db243627848b444a1892604c40d88039107a00ac01086f902e5101e8fe89e122c500e6203849300721b9cae28b17015a1314134802b00420dcc263817309422db40a18ab8898f1164068868b212513162498039047e1acc24f423f880e124c09881b110920f9401c823f165a222c5be423f892604c40d8884900720f4c1f48841080e00ac01080ad104205bc11f84a1162e04f40a08ab08943097c098849321b6136c86a44078d8a1b2c1b28406893f097c0988493238e136c8df425f8262124c269825f13f609a41b284bf1496182c30882f38da6167212fc49302621d340d8c2f309ca13ec27891e4826309a4098825f0fa606c4249852b09ae138c7fb425f826209a41b2825f09422dec056849f0f3e2da401580210926034498a8ab5162605cc0a18fcd09ae3f2a250c493007204c413484c50942135c2718ff70f961efc7fc8ffb10ba21b47fe88391ffd13162498039026209a40d887cb0f7e4ed480e883910da4082250c4931fe213bc80387cb0f7e4024805885d10da403441c900e893f06c43e593b51072440a1b0c5d70cd204ba12fc493007204c41b0860b0c2218543a6823f10aa097c429436182621d340d8426986c2186212fc74d0d961b140108019111a221c12f832504f209dc1348b7116ca521440492e3062a089a134c6c5003252a4a69842f044d097e5988823164d08fe1f483e5111a29920d8c493047d04c61b28493026206c46c49019108620e401c86ff14962234596868701d506c6249813104d2135c2779007108600e41b2869b094104c61b286d10d961b1436a84d10262182c5b941318262097c09886190afa1344134836516c21b44362877d2036407c36586d50926125c2ee85d701f219343348b7316a62a44336853110ba217c0d8425f8a162d82098c26909362d4c289901f04d217047e2849f0b621b2c2498d89203213442f1802b00321b542628039026204d40ba83e91fda213c41a837320ba3f5c12f8fe52a4a13fa098c6cb0daa0f7c7f6884f106a0dcc197813104be0d8c7f2945b09fd04c67f6901f005600647eb836920ba10dc0ba8130898b144c80f82690b823f142df85b5093e16c436584931b12406437684d1200a131c26286190afa35ec1b286d109122214424883d0a5a40843f485eb0942121c4cc895d0c020cec38f8fd703fa538c38288e9120226843d9875920391c7e12f824d1fca3f7c1be938711f64bfc23683ba8e0b1b1424481fd29c623a44d087590eae407495d901a8c031b140158019026e) (q (ReplayFast.packedGroup 6 0xcc132823f04d6093414f82bf11d24a049c3923508da1d343b1883d074100ce8df84d52399007e13480390926007c019826504b209b412f809b237e456c8e99111057e04dc03688e920f24a04a1283108137097c04d8039006609b4132826b003e09a418582312282452423784890f7e50bc8a14489890a2cb2118c269061601b412f809b003e124c11891ff249e0afc09b88e921124a04a1288d28463097c04d8039006609b4132826b003e11bc118829f0e9a0e8659690bd15b908c612f846f04d20c2c0368231007200cc00f84d30042006441c800f270e0df447d92ff077e05d404c430b84be026c01c803304b245ec237826d04d6121416bc74d165908c604d80390066096400f8231286245da118c25f013600e4019826d04b209ac00f826900da1c7418588f705060b5c118430b84da099424992ef2c220c2c1d086ef053e0afc1088347237d0e868fb961323a50b5e134871d04be0a0c0369425007200cc136800305ae41e4188c56b23a90b5e134871d04be0a0c0369425007200cc132801f09a6008400c849308de267c04c82d720e215ac8a142d782ea0b5c1e0892925de0c2c37794e30422010c14f91f6861747ec15f924a85af0d141a390b5033e439212fc09b007200cc136825904d6007c134918722ae46c48d5806d04be23a49409387235e20e4a23425f892600e4019826b232209948828043003e46ac374826d230e134c362802100321b5426080d70426538c10a82912136411c8d6833b01323b2c0b5c11f1015026e01c803304da0964132826b04d2124c421883d013646448c3910522ae46b48d7804300da064a04dc0330fa620f4421803904da0964132826b003e09a4249809b0e3a05ac036825f046223dc97782d7223a46fc8fd86eb2c490b5e01c803304d6096413687d3107a09a400f82651086026c38e816b00da08c447b92ef0926097c24486e9057e41c48889145228e1fa41be856b0ffe450a15fc29f098108c6a128231057e4e1cafd856b20f10afe928856b210d097e8fb9141001e474c92580430327151c9c3416b84d2007c01c803304d6099412c826d0fa6210c04d871d09260a0c47b92ef02d658548fb416b84d2007c01c803304d6099412c826d0fa6210c04d871d050623dc977849302d61bac14f8211026e57d48df416b84d2007c01c803304d6099412c826d0fa6210c41e809b0e3a0a0c47d899125fe034c0158021222245148a3837d20d61fa440c85e308da13149544137853e17da04dd15b21e645dc8bc829f068e2b743668b028067007c13480390926026c528803323ea421492286e902d61f0c3ec924723521c543aa82d714d2097c09b89bf22ea1274977824b0b9e44fa0b5c033003e294404d908524920afc8ba9245093e124c0e182690072134c0108019013205d40b591a904ba1f1c190831b227e491c16f8193157d05ae38e9249092647d43628019050623ec97f830b052205ac113826106760e848e8430b8e3a0a0c47c891105a617dc185913f08de09848e842bf892647d401c825504a2092c8e891a9227e11bc0b58517098100ce528809b003e09a401c84930e1e136483e91f700660afc8b1825504a246fc8c884bf1222270453491f90f8647fc2378310898b05d41df44bf892609a426c870f003e47dc36f89af0e5d0afe24982bf23220b4ca468282857f124c3e38321063647e416f8abe806709a426c84930072294404d907d003e47dc019911d0032009c14882a50a8a163406540338dbe1c3c12e824b232200cc8b141938e3a006424a8497004e0a441529059019615343258567248e1d5416f81928137026c528419380da229a04dc58d013504de922875504be1e3c8ba89bf049626dc0b594708137006426980210072026400f82690d96026c3e187d90ad204dc26c91a9248e491438a875504be45d412a824b227e05ac26088e911da26f44dc878f29260b3482c8193276d097e38a8540826f124c00c84d3004200e404c826923ea46448fc91f70e1e1d5409b824b0a82458a09bc49323ea1b2c01381372812520c21c82c321ea10149b695b7032744a44584137892647dc88e86df057e413a04dc01f04d200e424981930136097c12e813723ea413c88e91f70e1e128637282bf98aa084a09bc26909b2416489f9245054a04da12fc01f0fc9026e00f809a832700e4a04809b86421f9200fc2690072134c0108019004e1d8c00f809b0a9e02641b2839b0196520c24f87d10f721f3414882bf0872064c12f84a109b246a492484a5253619a4a918473163e126c59144a58c5e499a250c49323ea4474851870f0dca00fcaf6425f8072009ca418495092e0724a7c419384d200e424981930e1e136483e9191223a47e48ff82d70dca1cbc4d589af25022444848830b22c611bc12a91be832747d48d49247249244fc84284c105ae17dc476917512220954185846f23a1026e13480390136064c3e887cb0f721f3482c91a9248e12fc8d4924904be47420c9c4950942152c24b8763003e00e404d84a50c9619ec2b48689032613148718a0e898b416400c84d3004200e404c819f216607340e08a08832700e4136826504d61b44362877f098a0b0420281d108fa064a262c43908622752252c6d10d8a100420980091ef61dfc13582c0813712842a582690072124c26c8545094a13148c8825122c6) (ReplayFast.packedGroup 6 0xcc103409b88ae514a019c033003200e426980ad02fa1b443658021004e1be434080990b3a27b40cf809b06321ecc0738f90813705f400c84d3004200e404c83e9025e007c04d84e309ae124c2428837107a480485285bd16c104be01c84d30042006404c817d07ce4c0c019803909a6124c24b859d25ae067c103409b806604bc00f809b032605ac2c58b290c2a1afa0c9c19302d7026c019836502d5064e0e18431013600cc0b5803904ca08c4135854f0325070e362809b006605ac3e586d10efd05ae100816b0386026c01c8033003e09ac2698021003202643a680210112134c36886cb0d8a125436a8493211e16745b9855f0c16184431a86d28403026c09782d6838700cc04d8231007209ac00f84d30042006401380cb018e02642a6817d036e10cc52e848508fa10242b0826882d7026c118803904d605ac0be8431270905ae04d82650071026e097801f0072134c0108019092605ac8f2809902ea070c133825d04a2026c88c915f029242840cf90d3205e0deca4a41c382fa05ac249823f2232006426980210072007c0978033038602640ba91e51e36125c1f1820101360524850819f090a089c3058207148508fe249816b0072007c01981c304c205f42498f1b0402134c24282270c16184444e84931e360bca113c6d10d961b1436a889d16e508062b0848482d700e42698021003205ac04c419388fa1014160416b803e13bc0b59125003e13bc09780390d8a0064125825d0326089c515919f22d610bc95692b90042009c073908105a628620c9c01f09de467c8b5803302fa10c4956819321020b4c50c845526a5064e010802701ce15ac22a92b482fb04bc515416b825e28ac00f84ef00720fa48e4816b22d600640198251233e1bc424981c3004e05f40c98291053e0ba406541938032094402186f109de3d2c01384c111e22524242856103262b5c06586110a3e12a20c9c6cb0042425493992e282fb00e4128919f025e414c14e8517285905ae11480430de2082c00f812f00720ec40b588ef11e24bfc4a4817d095209c428f801f09de3d2c24981c30066134c00c80270326487c298905301960c84187419380661f441cd417d82ea13bc2dd83bf215a0dec0cf90dc82d70ec411480430de2007c277803300721b4426082ef29c6085414890ad24420cec0be919f02d6414c109921f0fa24efa0b5c6c500321b54013816b018d05f610593ba8067007c0be803309ae13bc274920a82fb04bc00f803909a6008400c849302fa135c274826504da09ac11f91bd008602640ba820129c6483c42181928403006426980210072007c097817d09ae13a4132823f0132124c13691bd04b2459c47792ff02ea0efc1e0837b068a43640cf90a882fb05f4097801f0926478434c8a2b278a292a0bec01f02fa00e4136826b025e134c0108019013205d40c9c6ad090a1afa0bec493003e137401c8849237a04bc421826504b220f48f7823f22c247c41a3806d032504be097801f057e1374126817d0066124c01c8849237a09ac236918e82fb007c15f84e3049a04bc249817d0622026c10087d907410806097849302fa070c126801f057e138c793856108d2134c24b830a82fb00642698021007202640ba82bf049a04bc234801f092609ac3e9823104ca0964421883d02fa080477a856104bd0806236915521fe46548cb837d068e08021d0c46d23250afe249824d057e46ec188c03909a6008400c8406857f124c1268311025e0afc3ec846d23190afe269812f049a124c78c8f1b062215842ce8469003e125c15f43118926093401c812f003e00cc135918d109211b48dd424d849a007c27484ef09ae04bc234803909a6124c24b826b03863d2c90585610fb20c2e2ce82bf91461a1c05680630e0509a69ec8702849b007c26b84ef09d211a401c817d049a09a4905826d238909a600c84d3004200e404c801f09ae04bc13483e9013509a62698039003e09b43e98ef904d1097e12f859c849b11a4097801f09ae13bc274817d09a60934236919f1da21f4c134c5610b3a210c41e825f8df2142c381424d88da466a118c26d007104be00f8039025e099c1368231049a135c2778473233d0936249824d09c611cc8c6424d88e6464a118c493049904be00f8039092604bc118846d231609ac126c24d09ae138c901424d8926479c27792228463124cb1741378cfe04c633286a8825f007c01c8471013609ac0978473230904be04d826b0926135c23991828137124c04d84d709c6470204dc493239213bc8dd4033892600cc8f284f523c100ce27184dd23d5007e2498269003e04c43a68269092600e400f813104b2026c8b1806d04da00cc132823f04d6093409b823120962cb412f883923fa4e1c992812e84bf124c8fd95a7068e2c0a097cb2d00560064249837d274e0efc58b833b068a05d422990a3079604ba118c493108620f48fd91fd068e064e9c3837d264a0eea09bc493007209a400f813104da00cc135846d0499026e2498269003e00e4098826d0066099411f826b049a096426a804322de01b404d922f026e08c4237904b0006210c91a8193246508c612c916f0e3a01b436886cb165a08c4260907b15ba23a491894a925021d743d942318da21b14148877e826f09a400f84930e9a04c204dc269003e00e4249813104b213548b7806d04da))) (q (ReplayFast.packedGroup 6 0xe6c0c882650777405426d8a3087371b44362878500660644249920d23da48e426c8a3080671d8c010839b006622743f0439b864a00ca1b8d4090ae906460c88a50825f008409683bb003e04bc2c48b44825f02b41dd86d10d8a1dfc1b8801f0042124c1cd8033025e3d3c7958f8f0b3a233c1288d5300da3ae21ddc5910b1a007c56583710da21b143c2839b166e1db41dd43cb80120f2a1b8c75106e10f2e7418e770b723a4a1b8c01f0012215c0568a4b15960dc45a287d30fae1f2c74c8fad053e3bc21ddc4931e563d3c42b80ad149600847c784d9025e1f647d6859106e10e6e00c802701950d860048145053e3b52187c41309510a3e44d86aa83c319642d0810520d1008601080c7815a292a010c3cb0f120c3c063839b093a00843378493092e28dc2638a2b0ca2111443a831103f207dc4fa8a03141225d434f903504c2386a010c3cb0f460e6c443802108de1a2400f8a3108ae07841b083cb092614141dd85070f7a56dc24240218f1212740f0839b0cde10cc52e86530042115c4f69129051e0d841e58493167214141dd87bd090500861e581e114ba0d8436280210daa009c0739309252212fc239c80b2529078606383cb0032009c1e0845703c211cc065428f8d3e26644f58875089e112c57141e189921b441e584c50782115c0dc802b0032009c19692c50c6a19a409a81e1041a3bac147835483c31a243e281e089933b7c50144c58f460f2a1adc89d06b512fe00f8bbe893b0f2c0638def06c20642239c89d04190eee19283ca873711cc1e5436187960c3c52b83bb06c20c44177839c86c319bc1dd83610ca60e6c2be849d0d3e28ac0fb8a09151e386a24ec3cb0f1226644f584c487770d8421783cb0f8e1f0c1dd83d909090ba621782e887770f2c3e387c30906115c1e0436187360f2c3e387b90f86031c1b083bb2a4a0c3c598866f15ee2c7c2be86c50daa124c329849d05d6202c5918aeb0ffa279c92e92071f6a25d4292869f0b66256a24ec49d15110eee1e583bb08e70c3c52b43bb86c20e6c3c4866f088a21d40fb89ef13be28241758a1f15d628f21b0c39b0796031c1878789077607e45338a770ca219bc222887514be109c24989ef13be2bac4328a6d0ff20d842ee43bb87961f1c3e1868d078228ac85f824c87370f2c18784c707961f1c3e193aa818f0f2c18780c728b2131a1b8c8871691031e063851f0796125424983bb07360dc4b0d87b7097d0eee1e58a0903ea0eec3e187c7093a549450143bb879611cc3e28493018e2824264855b03ea11bc24e8ecb0776280a239c3cb018e1324249851f23e6490490886e909a21f0491d84730e1e4afc01b8043202e09740a244d1818e0f2c88984c98a3e0f2c24987b70f721ed425fd1f3242248ec23986e30e1e25a495f89ab0002315a1e6c6e300864afa1b8c58d0795031e24a84930afa0dc4b0d855b0032009c06383cb141207d4237849d14060c8c1ddc43125590dc634e83cd06e20f2c3bd8763061e1e2425f866b14ae13244f789df0ca6219c213842b15862a6494883ba899319bc1e587892b2621d422787a3153912fe54a8a7d14f6194c21595e92b250f361b883cb0f761edc3bd8763061e0f3485f84bf098f221c4468b30897f0f2c3b1877b06e20f343db87bb217e131c32984bf10cd131e2be8493092a0f2c3b1877b06e20f34335855901561edc3dd90bf061e27744f289eb120e131c5708b312b563abc57844c787961e2433784c590ea111422787a315c912fe210842b158d0f361e5830f0f122a5453e866f110e194c21587a310ce2a044ee844f2a710dc61e587bb0f6e1d8c18787890d3a1b5c34881f513ba27ac52b849d140621d4242844b079a28920b5c16b06e112760fb8a2a8913127424444a980120b0a239c49323e6484426c923a80ff01fc35b43cb8d961b441e587b3015a292c96a847307820c4424fc43325710c461888a2a893b1dfcb0d44898da21b142498ecb0efe156a239c3cb015a292c36886cb0f664b54237ca0903d6283a1f1c43308f90f2e0568371949600ac01083a107961a2c23283e311260dc21f1c3a1061e29cc0fc8b2c87970e841e0ca0f077707bc50143a1803e139c518439f88b2224cabf430f911e0c3a1cdc49509261efc3da961a861f1a1c1874371873e14ea1b2c88d1e1d0c460f88a0e861f557c0108495004e1e7c2bd871701cd0c2e232830085e720246d342eb823e0baa177c49704c10bae24984972b850ba61e1910c84bf10bc12f42d788ca573a162c32f08be22fa15fc4212a9509a621392a315d50986342960484bf0cbc1e1836a849b282452581f5140508fe22b958684630f7c6f9422793be2baa100c45f1ecd070e337850083274c7434f40adaac2007c0568b448193198c2c5932e815b19ec05686d10d8a008400c84950926009c2c792a70a0e15cc2ea86ad0cca198c3c488850efa03240c980e705d61ec410081c3146d080613282c4838700cc0e189dd13d6283cac98a5683871b5caba8a7c83271b442c786ad0baa1b2c9ce417d8ad61ab20b5c1b70cca0dc2097c0091d163e3c7d08dc725ea3b82056c01f015a55845a240ad8926163c282403990162152019cb530eda2b7200fc0210032134c01c8099003e05f41f193cd14a1007e00f8a4b0c16290c0be803909a600cc44e957d0042006404c4033892e) (q (ReplayFast.packedGroup 6 0x1b9417b8f2f04aa3a9407d8f1a85ef104c182840100120b043db82b904aa0bda15cc0450c7a102442b82b927d601bc1cbc0992b6e4eda17bcea5001239dc37282cd1e36272c2e9426f84de35c44e582f685f7095417c42f7860a104c2048cc50f6e09547978ea505f60b54652426f801239dc27c8035198a26743db92ef1e5e26b4a58422f8546000c004822f04de2114383426f9e4e272c00c8f27001239dc795829f0dd63c7c31a86470aae104c18284010586216c42c8cc1198a2b2429787df0db609bc6da937528123a942a18de8845f18d43238557060a0a8c001800905ee1ba41cb870707320e84117814506c2010caf6422f8742002427583111d2608bc74143a18012104c182840105863a1c7b2829f0a5233041cec4d51e950e6600c86350c8e155c0048413060a1004161885b10b21c2436d83991d0e3d9414f852915990e66102871113963ab42948b34872f211400143118dd2010c14f930685ef3da47c784eb108a00647c7800910b621643838fa505ee1c2438886db040a3ae217bc0091d16010c1108f7e8547212400142838546369212bceb103323592001c2f71f3a3d7400182571f161394141425785ee3e747ae800304ae21047dc85e51f15095e17b8f9d1eba095c001426d80864b3497782b70ffa085212bc0091d32095c1368ec51b324dec01a8957118a2bb217bcf5d00123a643728f8b09c60bdc1118fb885ef0bdc7d88f5d1f16000c271870f00123a64372883b0e663edc4d689ab25de4d040c18477226e38dc7338dfd034203bc1cc80751c0a05bc76285e304aa23d46cc42f79eba3e2c271870f0006216442b82f71d8a1c9c188839704aa20ec41a8d991f6e178c47a942713ad0c4600c885910b63d747c582f71d8a4dd4393820509c61cb400183b10c7a190c7dc85f90bca212c40387f910021c046768d2f1e7a16dc2dd953f06560f4c68242f789c6002474c86e500da0bdc9cd8fb885ef01b40048e9909c61c3c37282a1046626ac1b9934105ed0a0e1368d9881e3068c04c40039e2e03c46cc80031f3a3d740048e990a1206747c540038006213c00c80031f7203c46cc8f171f1606740048e99006a216c42c86f505061b6c3918f5d18b23b12141c0031f7203c46cc8f171f16067414180091d320814762837d13c22c2c1a284f11c6e53dc79e400380323c5c0048e9910b62164200840f0e421d1c41c80030db63edc1b4834715f10a0e7ae8019050608140788f1700123a6442d841310b2100420783111f3a1c8c36d86f50dee1bccb1482531f6e180c7d68ef105860d1c14f8caa8623002474c80f11b323c5c0cb850885070dcc78b80091d3203c46cc8ec51eba448447e83af197e3e2a078c2831d8a00641028f8b00123a6478b80f11de21004204847f10b6104c42c863d0c863d74188839b073a17e439483a50db6096442a86fb0e023e747d682c31e7a0a7c6af8cb7076632ea1cecf8b1eba0c441cd803129e50e6e31e8409028d0c4600c820510b6216427184d71f3a3cf439186f70db50a0e7c58f170506399c7ae899f11b223dc977839a85a3002413842839e2e03c47788f8b050623f44aa88fb25fe23dc97782290802102423f84131eba0b441888fb105f60b541cd846d19b10e6e0048e9909ba138c26b8f771f3a3cf4a748ca11baa084c7d642d184523e2c78b80091d3218f4204840f0c863ee41d485f906fa0eb471b834505a10c46036871d1de20bdc1b9846d29310bde392885910ae20d42f184cf09c6000c7ce42839eba1c740368283284a37f47d8856b1eee137426640f184d63e740788f5d09c63e2a078c0f105ee09ac7ce42f79e2e002474c86e50e221ccc4d689ab25de4a04996902f1c6e399c177c04705d701c4a51416b935a0a82078c2511d89031e078929d07f2499a056c5a50bad022620583fd06cd00ce36086fd0ab100ae00c82f70111008600a93fc803302b452580190736287a00cc0190622031c015816b05de290c1758e1b006628f43278a57098e4a44010862f0d3e4a1c4cc8f9f14490e6e1cd802b05d628f400c8311018e05ac1778a430b42386c019864f14ae131c575906913ba03e44f5850112a22034512845d07aa4a1c0aa862f07560fec93340218afa00ac0638021275a4a42175c2eb018d0e6e00c8a2a818f031c00c839c8633203443c401980322942126c431063e4ab209ac4312571006600c812f864650da00cc01900570e84056824c804f221caba401f86320f8a00cc019003e294200cca51113a02b4525812f0742006401380cb078210cc0158019047e04d41964371864a0f94ab4401f8b1a007a097c3a10cd206dc097929b015a292c34483c0819f22743a58852806719bc3368b70803f033c01084930066007c76590c2803f007c1b880330d8a1b5424984970cd640d4948847286e300cc0568a4b004250741e040cf80661b4436284950926122200fc01f019d099622a831d08f9033e0678032832310cc88a40cf804250745df4033815a292c0c88def07ca124c0198c9f23da09940a280430de248341cd81910032009c1b8825904a640548d284db00c218b482b80cf086611f422b8bbe86e300cc64f849323da09940a286f1004248f4906839b22e201b41dd826b234a509447b92ef285a0dc482b43bb892600cc64f91ed241a06441dd42658066327c906849323da) (ReplayFast.packedGroup 6 0x346428182db08424d2423a405b800600bc07e82a3006e01040fd80650066002c1c1838501860ec4004885700b609cc23d8d19084211d449d893d13be017466383211a71017613f876729ce24ba02dc71100121ccc4d589b325020ebc281878b05023dac7478d49006a08544ce805b04b5002e00488571cd63ab475e8e9d03fa1b9401a829b0e1611ec87e800b135a26bc977896b107e2674761829100ba268c3aa8eb90f9e1b04451851f0d1a160202ec7e9108a3afa019c06503f6010400182a3005e03f401b800900663a3c75e86e500be08ca019c06503f6010400180090066017c13781a5107e3a52019c1fb0e16019402080fd005e000c004885b0c8e18d47358ead1d3a00d487e89ad13664bbc1d7899d00b60a4414d805d1c7e0ae46d4821300663ae215cc01901fa378c001802f1d3a11ec02084010c6a027c5df8c0b145a30641e8936f251e0134933429b801239ac01a870b2a0909be385800900be532494089ab1a6e06944228e92834b1b941194065818607ec0208003054600bc07e8037001235a46b28d8b1ac21b940328d55003200246b0871121fa26b4977826f013e26ac9408d790c7a18d441f8d93282e35744228d8f0d4e35fc0c186991ab22cf40d2426f8012358442d86470c6a354401d8213133a361c14880338f9e00cc3bf40c383f6010400182a3005e03f401b86470c7a09bc2bb406585be0194061426f881218f40a3806f0346099c04c8e9d1daa3b9402580451d9a2b9c6d641fb805e0a8c76e81fb0546010413742838a5e0a945eb426f9ef63d9431e86350d4e1a640cc8c7480830a8c01780411dba3d947bd84f703f7099c6c14041805e07ec13380408493544449e403784923b7476a803704923b5476e80091cde1b9474e87110f12211441f87331dd23bb44d689ab25de4a040c194171c1a390c07781a104de01c47028ed084df26cc1d789ab250226b49778edd001239bc3728e9d1a8a35a401a850300b6267435a821484b710ac1fb42498c7a18d442b847b0f8a096a110c0090dca1b84749412d85421ccc3868ec281fb00bc1518003025a08843e280fc844318f42048edd1daa08841248712844318f42048c9b04420e540a3426dac0224f2124c4f9045f09546b442219dba07ee76a803789be3b42017c02f0c8e18f499c8037005e012c20341458c6a190ca3740d59d5a13d475840878c7a10241cb402f806e0a8c0018009010e03540fd81451d0e3a2c6b08e7b00c2243c017907283f707ec0208735135a26ac9779341133a000401a945f1ae907ee7b28f8f1b063d2c37584e106b90356182808310b61bf43bf87b70259021e18280830012216c04386fd126a1dfc3db80d5028a358473d8da5061a3a3a06ac29d1b86354430b8db8810f0c1400480d503f6021c7458f8f0c2e3d3a043c1fb010e0144004829f1d0e39ec030907283f700246b0829f1b0d03561b08f68810f002404382831d15021e14f829d1b8d020e004841308020b0449a830e806f0a8c00480371d0e3d9479386f101060a440438d8309da0d747a5408780120a4474386f10086095475a933d11d23d2c26a82bc81070a8c01b8f271eca0e7415180371e4e00247438f65045e216c04180870f0a147c4a38c26810f0a8c7bd80091d0e1bc40218d470c6a215c32186fb0eee577c7cb94230b72252c63e8d2b1a6a22cc149829b2aea08544ee8343125e112c1e98d0281073dec42d86350c861dfc9df95df1f2e16e46994037845e0c14001800910b600dc0a28f1f0086020c7b5870b010e272c1e6851f0f0a1bec7b782211ec1021e00481451e3e010c148899d25de26b44e594b281073c7c004814510b61edc0418d7909e6021c14886c1277e147c7b78c27259a26b469b883f1ee5021e27987b700120514021885b081a267428f88f10efa252437d8f6f05ea3d82041c08310b6021c36392bb0efa0a4428f89cb0819020e00484130c8e100431a81fa806f08bc18280030012104c32384010c6a0354275803701061edc5a0808703f7156478a40878492104c20482b905f60064022840f0c86027c87b8098810713ac0418f810c7a18d435392b28107020c38584eb0dc6002442283cb25d609549318e6a81071c2c275885b05960f3487e851f135a4bbc26082910f0a1bec041912b0a35020e02186470c7a18d43218dcf044222a201bc003045e035427586e3060a002442d84130c8e100431a80370ab20b043c286c10df61edc041870b29662d444d68da504da373a041c0091d1e0b2c6e540378032000c151822f01aa13ac371800910b203ec01b8d610106362c0fd8d8f04da40b2041c0091ac2010c42d870b29660f344d6851f25de130414887850df6363c1108d7e806f000c11780d509d60024323863d0c6a190c01b8083010e1edc74787fb28a9021e2758c2e8107000c15180fb09d630bc30b803709d61b8c42d87b71ea61c2ca5983cd135a26cc28f92cd25de0ebc15b84c1042a021c0418291020a01743c286fb00320814323863d0aee027c1368e311cc2069602680ec81f70c14004827281ab002473b86e501f60a4414e8db504de3a940d28d7109f200d406a41a59d4a002473b86e5080218d402289cb0a8637a4037809927a60694933426f84de09546b8426f801239dc30b8f1a81f7002473b80fb1ae213e401a9381133903ee004826f1cee)))) (q (q (ReplayFast.packedGroup 6 0x22f445d92ef2682538ca1a883d1f6501ee00588430005017e0058071000600141298843006a017c7818f851e8e538c030819715dd017e01a84e51eae3be475494e3033a017c5774071801601c442c800510b60064b05805c80e3002c002800300121004207807110860da2038c00b0006001403d8071180901ee421806d008e20f4175884300e20964321863d0bfa103c20483ab00f6100423e800900fe01f47418e3b1cd644b4236942919fd01fe321863d0bfa103c20483ab1e06391c7508f11070e17a4687407d8c8618f42fe83471f0a398475f8fb308da0dec2f48cfe80f700247648e6f068e3ba2038c63d0c8e1ef43e9857080db00240368e731d260d24701406da6a20d1c1a58e0e80cb0dfc761405d8e7e0912019c0091d2a0d14719400b800a000c005805d00660024207840106ce3b74782840908fa11b45fc403380ba00cc00482711d0e3c1476e84010c7a102423e846d00da067c0a38f7b00e201ec148829f1f1e24d479384e900ca3d9203dcedd08da05d40048e8717a6020c79380e9098101c676e80091d0e104c2008dc305820a745e9406d808e01cc04c405d80123a1c782803304e201cc1a28e2500ba3c9c0368f7b09ae3d2a036c0470c7a1024a51814680bb00247438347068a3e5ca7b8e248067002413c400b800a000c00580091d0e360c01a8f051e960184036803302ea021445e88bb25de4d04a718f971ef620dca1a8f9a80673c140368d8300ba00ca036cf4b0d92360a02ec0091d0e3c14200840f00ba53dc1b48f97068e317c0ce8f7a80bb00247438f050802103c1b38ef31c4900ce6c1807f006500f60168037813e1c4a019c1971719002e002800b006609440048e871e0a3ad499d8015008e012c7128f2701ae23a49409341006e3d8c2f18f4b1ef6135c9bd40379d6a0dcc8908f4a8067002474380051e0a000c200840f1cb200cc19d836906ce53dc79382510de2010c75a8069042a23a49409387106e3e6a019ce5900123a1c0028f0500660d1c1a28f971c4a53dc79382511d6a3d2c03d8f7a8067002c00282511cb23c14204840f074e3ad41bd818118b9002e002800b1eca00247438f05080218f431a840f0066067c1b38e251ef61a9c1a28699007a33ba019c003000a002c31e84090a7600cc3e787c50a363e3c7b280091d0e191c31a806f06420c6c9db8dc30aba0a0a019c4090c7a051c002800b1eca00247438f05080218d420780331e4e3dec35381ab0d3253dc1b48f97068e33da019c39d1ec9002e7a580091d0e3c142008635081e190c7bd800b033e0d9c7129267068a00cc79385d909ae16ec67540339c4a002474384130802012c65081451f1e15246e182c903820a9463d400b9ef63d2c0048e871e0a100431e8409081e190c72c85fb0356051c2f384d704a23c9c1d38eb529ee0dec1b48f97068e338a002c0030546001400580331b06099c7a580331b063b7401b83e900de00247438f83013209546e1804b1d6a0a74793806d098223a494094250ad63e4a01bcdf51e9600cc6c1863d0812190c01b81a32b6e39641eb8f7a806f3b746fa80331b06002474384130802102412a8eb505f20b4c01b80711f06370c16085de806f37d431e84091cb207942514033907e3e6c7a58f7b00123a1c01a8afa801700cc005830500120a8c01b807d04e500de0058033060a0014001803700ba2114110804110521f9c004804b010e39ec754872f135a26ac97792812a3e42446dc8ded0a924e82043c82900961f9c18280090c8e18f431a864309c63a0c758872f135a26ac97792812a3e2c5435c88a9059a01bc04340658f9a4f3a02dc0091d060a7c02d405d810620a202dc6bb105100de00580330546000c422883f044204b44d59341006e250c761403781f6002409689ad13564bbc94080371cf63aa4a8f9091282e36e46f68e4f008a01bc0784037a68200dc15e8eb0806f00242f2943526f601641f48e6b1f06547c6d440338006002441f8255006635846c98d750dca1c3402093df1afe26ac2f29341268500ce62d8003107e18f4204814700f20e5401984090c7a051c32183e90bf231cca27819903163882019c4090c7a051c1ca83b110ae0f7c1f48bfb1862302c9888b8c805f18f420487128017000c01780331d3a08bc41f800b1dda3b6427d8cc913564d041d18ed08067002c38888710e6611ac4d5402f80060014017800b108a00cc01b8c5b04ce01066bf84e31ae900de388863d08121ccc4d689b325de0ebc01b8713028e01d41338d8f0306356407781a11c0a35d201bc05f2a0d00ce0018005005e093c1338d6504ae1424754402f8012215c737847b0fb23a0c451883f0d1a00cc127802f1cd500ce00484fb04ce3582017c0091d2a099c6b0819900be40c473d4005800607ec002800b908a0882002c065000600bc07e82a3006e01040fd80330016017c1d88009000a0a844d689ab13664bbc94083af0a06111c41f8e951a9a00d410a899d010a0caca88891f071a061c7c3400583f6000c01780fd054600dc0208065001605ac002805d03f6000c01780fd054600dc020806500161c440ff92ef00b6268a002c003005e03f41518037008207ec032800b00be1c44002950a80bb000c01780fd054600dc02081fb00ca00cc0058383070a1c441d888570fd2204439989ab108a0f949408d4b1f5e) (q (ReplayFast.packedGroup 6 0x1db47bf40038032003c003820500160014001863d081200bc37280291dea3c6c38793df135a26ac4d992ef26820ebc9968477197e38547258d71008e01e40778251005a3b34a8f80371b6900a60148ef90e1e1b941c893df27ba35b44d689ab1c1e01049a0826280531b942a9802900b60e447ab805d00861b9442c92cd25de0adc61384c1042a16c419d880b0df61db47a7405b8dca21646ba8d8f1abe4f7c19d89ad259a4bbc15b8c27098216c440586fb0eda361a014c5530dca00a47ab805b00bb26b466488371eb1016e15d805b1c3100a615d85530dca21646af93df067626b496682b70b62016c71888371016094437d802880b718f42048147008303bc0cf8047099500be00486470c7a18d43218e7728aa1b8c0048e73005e39bc04a82511ac100be38786e3001239cc2008409060a4f7c1c893dd13563584701934108ee11f471d819b08da067c63340299c523834719870d0621003e0058829000600140058007001e1fe400486e1005e3a0c0308f470e1e31547a384df0e5a18740048e830422016c014402f801e1fe4004840f08020da437084fb09c613d473d805d1aea3d046508f4f005e3d4c38592f1135a4bbc108829f04a23b42017c0091cf606143e18ed101060a7c658400f95b2316c020800f09c613d4032802f0f2220a2032c4e30032216c42c88291eae3d4c3809374805f003c27180090e1620a47ab8e7b29ee386497892f32659003e7c2800f105100a61288ed8801f00640048e830dca081442d88590e0253dc36d8e210e1244d2003c00b0e5a0014004800704e90036958898a800f002c00280030012191c31e86350c86001c00787cf0fb20c840068029005e01a4973855d00ca2f546d240658c6a191c0018007001e1f643e7831b064200a4002800b001a01bc01780690aba190c31e92e70f8a01943888325060a103c37290fd135a4bbc3538071013205142ec902b177e583410a87eb1a2e3374683956f1a6101c6048805280d3100431a804524ce4f4a032c0091d4239ac75c8ebd1a9e26b4977932d1c0e00be177839a8053000c002800b000e003c017800d80320c94190831b0fb21f3c200863d081218d44e5804b0d4e00a493b89d503a2499c17794f7001a02640e7810f290e430436395cc805318d431e86a700961054200840900de00a4177853b0d5e2a2a014c647080218d4933939f02890036004863d0c8601bc2fd800d0051003e005872d000a0b42003c00b000a000c42b8071000e1b9403282ef00d220dc0078ec31d42381c386932d032a4f7497781491d4a26b4234804b028a1ccc451858b01a9003e03282ef106e001c0348711001e3c4403f804b028a1c0499d948702ea01ec27a8efd0ede15242508db080f716c437282a113624ba430d85e51df1003e207840900ca0bbc0048401106e0ea400380690826003c03d807d0096051499d808509ea387465085491c520b246cf82a51971021600c840916163b8c5df407d9c2a13bc684407b86fa20dc719400f8e221b949968195068a4f7447792ef25fe26b41de82a106fa13d441b8f731e6e3284978800e80d30bbc7818eb11c424cb4474928100d20df441b8f8680d33ac48908f4680cb001c31e840900ca3c0c7588e55205e23dc977932d1c4253dc29d8829177d019620480070c7a01a47508e3f0312019470394f700fa3a92032d32d068a23bc97f83bd106e0192034c409081e0e9c00380691c8e01ec707883708f23c4203fce0f27ba3bd203dc63d081253dc03e8ef480d318f4204806900f637fca7b8e4b00fb13bc0a3407ba65a06541a288ef25fe0ef441b837d1cc901a6372863d10ae190c0c4837b00d240bc6ab808f11ee23ec27a92ef25fe4cb41df8469114620dc2fe807b009653dc0a2858b1c3901ee79b85e91821001e0048e6b0e2239cc741885700fa38ec1778e03032a4f7473b804b028a147c41b8e9506fa01ec47d89b111965324000800725e23a2c49a80b71b4901ee97f807b077d01f6388800906f601a46ab8e7729ee380ca4f88370bd23a52038c00b000a002411080711ce639ac388807d00da0bbc71d9415205d01f60048e731cd63a0c03e8e3b03120deca03407d80123a4c741840f08020da4323863d0c6a190c17785db1c0616f467584e328a901c6002807105de01b40058005000601c403e8009081e10041b48cf10012103c2008369082618d4321882909ea138c0258f411eae4cec650819f1e9e176c0a28e190a9216f46dc82c927ad01f642b8f0300c23d1c6af8f2300964cec0ba819f028a38840a4807b88d203244514071800a002c31e8409028e003631e86430bf6102420783a7001210041b48ad900ba00347588f471caa060416e400d89c6066c7ab8ea91c9e00341bd860719c5017603084e300bd002e005807104d60172030cf03068e3e1202fcf57068e3be202ec00b000601c4002805f04a601744218d8e80bb35940048d611ada216c42c84010812103c3fc834706d2017441e8d9280bb0064406837d07522bcc02e405f801601c4001800504a6002402f8e8300c200242728e7a80c300247358e730c8e18f431a864328aa51dc41e8e9480bf002c0388003000a094c02f807b006a01f47818f851e8e538c0308197105d01f601a807d1df23a844648199287901f601a807d1eae3aa4a7188eb195901f601a8061197e) (ReplayFast.packedGroup 6 0x2baa101c6610cfe388c3ec86a6804b1e247c64017949a0c9400b831b142d005e513801705a60bd200bc291060a0c84508827d144e1d3417a8017146619ac1018a470596194c81b8024840719fc2cc828e804b110421082050406286c1508a4705960bac1f48a2104ea0eccab7832b012e4d1c15f8a39145a24ec3fc8e6d125e28fc3058efe802f0bd45088a270842005c012851f2aea032c4f488b9268e1a2417d8a1b05420ecc165928714410bee21b958d21960bea17ac2a105e90b4e4468889148e0b4c529421b843643d21d3c0e9074d0eb62d28681139108de11b9578874f19a40189274874b226c91243a38e9a0c6c1d0c277009209c21cec4a50a750e6e2d3806287331db429b4397836e1a0c2d2946919850e5618b92a487230054008816e870f03e40e2408f88b6023a043c3c9010d0666333819881db1814076423f885e08fa1c2c3b526210a261ea8288845f1a14117427f88c609fa111c015044502b633080ac858b0f2416243838cee411202dc40500b5065644881948457108ca7641ff83fe08aa1bfcfa91c3d0df6223862686f706e473442e1888e0b8201fc45b007d023e9ca808e86e7374c7af408788b6021a0b5c43702d5051603d814486cb0fb41fa4361951e587a1aec3e12a310d1e2248f3e86870c94a78420987ba24e2033c20900cd016e209805a80b3223c02c43118b4a081a187c68127a90c3622c889306010c261428dba85230a4451342fb8596289a148ca0503ee0a4217bc3b30656554a17aca0b148e07c451342ef910e2542175c2050412535216ec89101a205f497242db878a366a169c8950e2d0b4644d86a4831f0b441f4818e85a30a84165c9ff03f2291a15ec32b291d0aee32983648573194c4438b7e85230a84523419b91be195a0ccc5971ba1065e1f2818f852229320c5c18b031e06640cd8fc28317062c7f6818d1f89062e0cb818b213d04de44d8136856f199495342a582764e92151c67b23b10a86ab08a4c853f2244185429d902a0a0214dc59f0b910a463a68a58851305742f042838bf217ec406813b2a850a0619594aa84ff1e84441427387e22f7a137c2ff272a017a05ac681016909ae17985cd16b1098e197956484b70cbc1e3836a84b319644ac425788c24e5a12ac6652aed094e1839346849f14844ae401f88aa007a122c8852a650886219866521960884933423d8d1208ce93b8fa900a9007e1f2801e845f16b40b085fc8447008c00e8148844302e40d28a7e842b0a1405d80dd2b1d084e1f081aa8423176c65985d683fb199491241fb8cca56420f2c7ab0f4a003a046c093011a002a0edd3f727e90706415815d0bfd069604f804d0031067693b83f903a10656412894483131fb42e8880a830f162c89840ed8b4219b42f84019803203b20c2c0190611060e00c89da830300649b3416b803237320a4c0192c39051e00c8da2828b0064144412d80323aaa07ec0192c0d03ee00c95ea81e3006470b40ef80323912074c0191001035e00c936e81ab006487740c3803224aa05bc0192a6d025600c9062811f00649b5408780324dda042c0190f5d020e00c8dc080ff0064700407d80323dc203dc0191b0901c600c858480db00647cc406980323b8a033c0191ded019600c8e6280c3006473c405f8032389a02ec01903b5016e00c841080b300642a840558032271a021c01911a1010600c8772807f00646c6403d80321e5a01dc019103d00de00c95da806b006496c403380321dc2018c01925b500be00c8de6805b00649c7402980324dd2007c0190db5002e00c802c800f1a0c30f40058b42000e32c9068800300640148003001e001c102800b0e5a0014004885b0c8e216431e86350c860004a2a870f005e00c419d80330e521b6c4e186dd00da4f7c02a89ab268211dc47a84cf1c76358402c8067298a0e94077819f1bbe389c97040338c86191c004863d0c6a51540178e7310b2214438094f71016380c2d881950b0e186a018c007005200043218647001218f431a9455005e00140058003001e1cb4200840f006220342fc8ced19022142018c019000e00a400086430c8e002431e863528aa00bc005800f040a216c42c8e950e521b6c36e8e7e805f00242f185e50bce3a540188e3a80030064002800b000e000c00782050012216c42c84010c7a215c20786430dca000438094f70db60d9c38487290e6617e44d692ef005e33cc6768215047a00fc67088151c6500be00c800b0dca0014003800f10b2216c102800300021c0436d94f70e5200a401782231df20d1470c402f80663c42000c019001600140038003040a1cb442d885900021bf436d872910a10006002800b0dca001c014800f0e5a00bc7848f4f1f4a1c3c9ef8347135a26ac977934110a2085423b80011cba133c2f18030805f0064002800b0dca001c0148003001e081431e8409005e017c036870f27be01544d689ab13664bbc9a083af042611dc01a8db11c8e01e4077803c806b0d1c65f8e611b1e01e4a51402f8012103c200800506d2003c5fd40298006003c003800b000a0024323863d0c6a190c7418f030dca3d1c9ef89ad25de4cb471094f71f0a0184a718211006a00ec6bf88a904a224d476c829f1efd000e007800b000a000c79180091d061b9442c8f471abe4f7c19d8061135a4b3497782b7184e13042d8880b0df6))) (q (ReplayFast.packedGroup 6 0x1db4249418381b60e9a09fc13f140e12842608a410306280444384c9141a573c1fc81cf1476125424b8a1c8993194c443866f0922123c0da81f112ba2564514899913de135c34f959328ce1e24319857d1f19060e52084c9110e07bc506868508ae026c1e8853b1476058424a8a1d0306049c03041838d0a0f4451d8495143a026c245848d065a027c0c18a4f00a2011407291e689c707e459044e188a6137e219834289bb20341df44db87fe14542c688590002066401984ab0e7513660d2853a899f3e9c03044bf814e131a250c13f14aa12fc26784a11649133e18695b3165512fe23d84cf097e2d9a267c1f109b2208c2678821111e293a26ccaaf1bc22daa267d5b3156d12fead98b748947227419190be892f055c08e821288f355d4183929287af1a141e8425f8b5a058408a946482ef1e64003413f940e04fc1eb8177098228a40f8888d141a293c8948a2304be378452a425f8ce61244246881526ca25420bbc479097e11ec245848f065a02ac0bb8b4f04be14e43b68b7515aa43e405f80bb06462de425181910ce62acc58881b50286125a12fc47b14ba2d6c245849112be258c4f589730b861fe43fe839f15fe2de476b825f110a2544588417788f20cb405584bf0916123c3368a3502ee14d44b0839f1336122434f41778afe293c51790f914aa12240bb880d07ce033a23cc4d708f6292408f811d01f212fc33684cf1476122c248848d0b8a25bc4bb85ef101a136423c8a1c89b3221444688871546208459744d7823a047c23d8a491476287424a839f091112fe23d8653097d134e2e1934d1555117e245848f15462a5c554888d08bd128e06184a2899f06d40f884ce87af04fc26083d714ba134c0f88a2889a7134c1eb44cd823e1332269c11f141a13360e789a909990f5e26083d71476283481b8a1d092a22144468489056228a2268c45700d10f5e26081b50cda40dc51d83d71439133e59083d715e91336ada83fb017a3a04061800b07f23adc0ee449d88c2017c0ee44958cb211e21ebc48b0922123c32c87fd07ad11ae0619432827f04fc50043bd88ca0f2c538417f83e2296a0bbc66d092212342f783bd116a0fccad1413f88d604fc0bb8a7902822a1422e8f3a82ef13042358177027e05040bf81f902762a8c584845d224d061624a806282ff04ec09f817f253e28320bfc13b02fe0614aab8aac82ff01bc0bf848d200912264438a5488d705dc260848908d607e45068a29093a28ea265c68b07a112562d48060891311ac24481f9150d122653c865309122a4c345848d092219b42f8897f124a224c94c80eb150a20341de83f3050208fc541448989121252235c66d036a194c23544c7806244e225fc65d169d1276219845704790f462198457046505de23d8a4907a205dc2468f4282ef193c339848b09221274235896f02ed129644e823e8947115c165946687a30f4423d84a315662aec0fc84a4894712fc52a84c708f6128c264c1f91451131e50384c5847e0ac225fc4bf098311ec52444bf897e29520bbc1770b8912fe0fc8893145112a621984570685129655b90f91545128e38b8b74894343e45b5449d8922123c339895c877b124424683bc892f197423544958ce611aa249c48b091e1974aa29574891306cc503446b8922123423544858a2a31942d281bd037612140ad952a890b00d400584b90bb1120e000864a88ff26a423ec46500d111eeab08a4e88f3122c2488aeb0ffa4d3a1dec3bd2a4111de08780d488e712442478673261625420b3c32f02cd11be10387811e6216ac2d687bd2b1201ec25a806088d70ef44bc85f088bf55d43b689e512ca14e2209c7f910ce1d8c6d544118cfe1994355440d8a3a1414286804b006d0f4633a81b50922123c304825907a1101ea408f8c87a325e41e843f790464fd21fac491091e19744ae89dd2aea2b6a1f6c51900690f5e982898c87a31244246813f0be10f36342952a87971a1c78043c7865e0f2499a803b29b9032e15980ca87830cbc1e28edb1ea2002a1cac28507f60cd41618395009e002a1dfc6811cf90ef6247849112b10eee33f83af81ae14ea1d3c6890a2a19ac03080c70812100429d801924cd031e0db80c70c9500866e2845f271600821bdc43903a10c0e201830285f70114037939300863e0a00bc017074d08f600b823c834b005c0d2408d802e02320f2c01703c908ce00b82328443005c1104019802e00620c2c0170309060e00b81828303005c0c0416b802e05aa0a3c017028d051600b814481fb005c07e40fb802e03ea077c01701dd03a600b80e881af005c06b40d5802e0352061c017018502de00b80b6812b005c04a4087802e021a042c0170109020e00b808280ff005c03f407d802e01f203dc01700f501c600b807080db005c0364069802e01a217ac01706f5019600b806480c3005c030405f802e017a02cc01700b1015600b80548083005c020403f802e00fa01ec017007900ee00b803a806f005c01b4035802e00d2019c017006500c600b80308087005c021402f802e00ba007c017001d002e00b800a85d7066432093c285a7072c0e683f9059718bc29d41979046371200bc017032d063e227927a802f005c0c74197944e005c0cb42a18ade58241b64291a5ca228a147c76d27ce55d2136c26d08e909d621595750eda52ea102c65329de) (q (ReplayFast.packedGroup 6 0x3114624844f0966307c44581f103ee07e45e28bad1726194c21082d517b609f4183828f180244a4608956f06560ecc61e9347057e56d408f893d01562414704834b054d0a3eac6903701560a3c61a42d583f22e4c0fb8bad03e22f14445844f0cde4b7461e82cb18022bac3fe89dd13c627ac48e891910ea44a4608956f06560ecc17b82d5071203e409d83e903550b2e7d392912b1a047431880bb01860b2c20180f701a912ce6238c4509662eb444e9525217e2e4c0f78bc48967311c44e81f52a4a2e4a256c81b02891256343887f103601c2248c3e11d21123e2c98c46891b226c4e8448b82fe131a244c1951821121605e80c288f700f417f4473a5aa2fba235d1030f3e206c34b8041028a1d043ed42e9864a2274174445f913e529a1f9c0c918690fbe1f9800e827f04fc26081f503ee07ac5148a01141a27b4520866d08be224ca19882102760fba22fc13f0366130432a81f7145207ac50681f5140227b4520845f14aa11cc8948a2287df20341f7445f8982122409f84c103d62834a19813b110a208440684c1027e07dc0f5845f0d2637841f78b6a88bf0c341858aa288330f8440484078e9a21521fac827103a003a03ec07b00f90fce2d587f687df04fc32f81b30922123424785f487af199c24243cd8a2a16247c643bd821e02521cbc14f01760232180c88529c1069622b868509b2026a0acc15902fd04a609484a1034a0f3209fc47b027e2922141c5891c7902d62d280b50a2a4f0c0d29320827f04fc50341898c222efa0bfc0bd0182002a09fc13f03120a0c180817f072e184c3068b63061a2d5a1cbca7514d60c343028a6e82ff0c041cb8a7514c629ac3028a6f02fe208c1de43a7876609a21cbc61309c50c0634d839708662a3c246830114ea0c344498a6f0562529c52d8a6102da050c86f43018c2a18340f78301155e0c3455d430189960c021cbca010c2a18340fc81ef16322c940538aa286032d1c0538b6e85070624329813f0922123c34783a713ba25741808a3b0c0a290414182d714a90c0609f8189060205d40e795b514aa28d420083971482182c22f43a786021a6c32983a714ba073c08f841910ca1fe473683d7163a2c946e4860b16310f5e1d3811f0ca61a6c0e7841910ca1fe42ee8e6d060207c451a8dc9096e0fd452043a786021a6c1eb81f1074e40dc51d8aeb160a18145758afd05ae2a7a1d3cb5515522d2c16b860516990c0634c869b0d1e194c2458491091e147c1d384070ec613241f983ef12ba257c29a80ab2b6a5634a8e84e509ce13a43028aeb15fa2b0418084391da50fbe1f9868f0d361a642648653080e1d8c1d3851f036a12cc24a84eb036a12cca8e869b09ba014405d84c30dee0fbc2358aac87df194c34d83ef10ca1fe43028aeb095a047426b449595a22b7c54b860505ae2b4a1f9c68f0d361a6426486530916124424783f3015614d44af896512ba148c43287f9259e06d424a84eb96c62aec3028aeb16de125c582449589163ce4273811d1c2216f424a44e7892a2bac27343f38d1e1a6c34c84c92b1a0fcc274d5b51475132632984070ec60e9c28f848b0922123c4ee89e512ba259429a80ab2b6a563427284dd1e7212542458f390ca6139c26480f90396223c21c8ada89cf223c58044ddab6a547426e44e596c62c142738ade89bb56340da865309ba139454b8a9f09cf10e4ac084c889cb181423295cf15fa2dac44780590ffa1c047da44ddab6a2b445568439059250cc0e582870236030a26bc3e106d9132624584910ffa2bac9a685c8895b2bf45808823111e212a24ac88f16bd0f5e1eb849505ae12b4338830d154512b616b86830ca6122c248848f061a2c8458e8aa30cd649ac81b81b5158a2bd44ae882308561ff44b789dd0b92219407c88852be2499a24ac3d716aa2cbc5b1866b13524b1c3089467017a2d1c087808d07ce56b400543d787ae0e7c5b7860516c50fd63058b47154e01645a14189827e06245208495095a221c34c8a35074e0fd4259d2dd142512b63068a00892b2904305860d08bf0fd45008a2f095629740e789a92b6a40d451483f9017a18e42d481f100163ea4506440789161244247853312ca2794291886687eb29043028a3a87af2c943028b2083130624443866f0ca606dc248848f07ae29740e792dd2b6a39b41fc8419080202ac3fc95cf10ca27744ae81b507fe117a1ebc189027e28ec1eb81572b9e10f424b88870cde17fc406887313de277c1f9caeb14390fae04f81a91d6e011400543d78cde194c2458491091e0f5c81b958d015628340da895d0d32257c29a8a3487af221c33786530922123c50e8aeb13ba2574141c1b51419062609f8a010c2a06243098a3a839b21cc43a880d0f12101a0c4c8870cde194c248848f031206d4228895913de07320c4c8870cde194c248848f03120fac1f9844b088a113c4ae89dd10ca1fe41418aa715462a8454d93710866529c1e78aa9113a42541fa4283abaa029c586418983120f5c54785a5110e19bc54f8681077e20ac55083b506560a0a0e6c4dd10e5062624a80a703f22c62053c685151e169433481b7014e49d493385d9039a20141fc84010966062429d80a3006d029e34285a50252128405380370799128634285a50cd206dc0ef9277033a00dc20494b4892b07e45514493aa821414256807a874f) (ReplayFast.packedGroup 6 0x13cc5df405587da015422b848f110a083427382b1099f221c627448f891e1a1404d83d12baa128c26784f7188113e660682bd17f913de60282bd1829123e04d868507a2194c22b89ed1722133c5c384f70762123a273c4cf013501562738055110a13e40fc888b06162e6227cc88509420c2c61244a190d613b202ac4e707da49ac02a81f9171e194427c95d5171210e4342927703be1284202816102ca2e4416e800b017e3e9c0e58b870ffa03e419583b32a7d13e62678b8702522e449358b8f0ca257545c483b309ed04a621c866906f604a493344f7abaa2e2419584390d0a1ff4a9f80f924ce072c31880bb017e018401b80f7080614ea02acb8b00aa5754604868524ee077c2508405183a0b7401b8fa7057a2fe202ad5d518122e2c21c80e1099e01545fc84f5983a0af61da82bc894326d425044f38b220732278c25f1f4e02540308165006e13be01682dc899f097c26744ed911a221c61244e789ce0fb2275c1570bfd13a604f837a89cf12bc1dec15707d20ef4777446f88723a8a1f6d39901aa57721e2c1f7176103560ab83e9035a0244ae881570d0a036c45580d485d7164423742258f120d620ccce3903320bac11283ec822b02fc0054089878a085c1978db301123d447b68287022a002a272c9d90f42118c3a6888f1b6e21f440d804084331d341f4821889c71d34447869722061e7c40d80410fb913762308285087212bc1ce849d00be030c8369276873b0534087839c89b310bcacc44d788ae132e44e957e80e3201403882d583ca0b52264c6c30d9d120e33186a10b2a120a262c665095e10e40219267003611da260c1cf0f3e223c1fc8e70895f10e4ade409380d2162425780930a1d12ce04881ae891f0c7c1f14489a5622baa242c0bb0c62035406180f6863b0c74a93426587ce0992208c931082111fe19094c088e71a244d4866b03065104242819c878f10d40dc832f02aa1174ae98e9f01fa0f1a15ac3e708ae392444980f5092a561403442af855e0ad420b446d8c5e3792235c11b017e0cb2209c67f08ca530c44041ff90b24c4a09fc13f03fd104609f86bc87e70a1c06b43cb8ff236821d3c803100e01ea026c437009908ae4ef954704564d12184c439047908ae311822a85a30c5c184426f862e0a1421c846103721de46ee8f49007a0bfc13780df01b20b4472d434b80be218a16ec51d20c90b5641b8dc485a318d40b5428f889e579a136cfab00fd09262098864840715f40fdc88f08d504de22c88932b0d0036623800d064204da006c00d026e123c9028c1f03f6311444d800d026e0c1412482dd297a080c6248c11187a2224222826d2b520e9c600426d88fe1ab2124cbdb0856003409b8305172607cc5d684110b321f1c61a84c101a2300462483b91112111413641fb983e2f6c215800d026e0c140fc8653111a0f2c0fb8b9318922eb4222824918020d2c0fd8bef0faa44a41f48c1107660cac23a82bf12761fe46ce837c849310ac0068137060a0a3c13e847283f7307c1e58c49088a07dc5d681f9172622345ed842b001a04dc182834b17de09f489483e9051e304460083b3065611d4789824883d3224c262400d85aa2f1409b8305001a31240fd83f308da307c0f881e9088631145d695a925ba300461e82d104d111b61f9800d18920b545e2843108da31140f5848888db1164acc43f3801a31245e283f3183e07c40f48c4504aa2eb21f9cbdb001a312422c82d5178a0e7c4498bad2b2a07ac1f98c0083f7003462482d5110a07ec60f84592a5e11b20fdc885001a31245e281f103d231140fd8bac88db2f6c0068c4905aa11b4244c39f175911b644282d5001a312422c959518022f140f583f3988a19f49269577187a198c4708c34801b0b545e28137060a11442368489091e307c0f88c452b52300400692dd008630f413483b1076649fc608400d85aa11b45e2848f183e07c462295a9180210842448451026e0c145ed800d18220ecc23a893d13be55d41f9400d97b6311c5e2848f183e07c4622848905aa04dc44d83d50d5a1f5c2cc8853186a20340069574891f311c1928136891311b44438889188a12cc60f446d978a2eb40f48c1f03d611b4622447f97b62eb409b87d10b3230d4066876d2b3911b64508c4685ab2f145c981ed183e079c5d681ef09663112168c3b3091104de62382d52ae604dc23f8c1f05aa2eb40f48bc50cfe0b74a5e8c49182222241688c0107660caca06848e8777118412b853b029a017a168cbad08fe307c09b82d503d22f1416e8c49111219fc62383e105aa11fc60f859b11360b44615826b097630d461e849b238611b48cc404d8cca432c933804d077504de09b8b92891f30f42478786826f11fc60f81f3175a07b45e282d5026e311a260c437219619946bb8127077637941b9946a877711741dd809f272d12cea668c4688ff53ac16acc4505aa12cc60f83cb83e22f140fc8b930d164a1c60892d517de07dc5d6888d08420f2c5ed827d060e0a3c600956f076630f49a395b508fe24f40558c35120a1db4ad543cb8d164a1c608943302764b9423292dd187a13046008aeb13ba24746238993101a0f2a260cfa72b1a027c06142d5988a0b545f784c1183e0d2e0f8834a872b01041ca44c185aa2fbc622845509820f8c1f38b9303de0d2a260cbad03d60d2e96a8bc485ab))))) (q (q (q (ReplayFast.packedGroup 6 0x1074129419b884211e2053d5f900962e2c02a95dd09da039c30a9631014e3062025d5d500960c2a09fc5a3027d05a621481b30656066a09ac437024e072a073c0e703f2306c612962717a5039e5cc8b832c4e2e3a04cd277080a04d40ce4077a07e201c007404b84a2012c03b80990e96164428280e70ac60c44164951d1161039e17585910e9640fc0b481db0aea087c03d4099abf2012c340809901ce158c2ff853b106e100c1fc93e9090d039e346804b00ee026481f81611146208c0f24077abf2012c128850f01b60384073807725c6153c0b595dc81cf09442ad40998d1a0a4203bc74d07be0262025c25100aa01dc073874b221e1644175850513fa012c0ed816900de158c2a4943883b71a042b981db0ac23d52073c68100ee550434688a310460fdc2ff85ad03ca4b94afc4077910a0004128868100aa15742ad95b304ee3934ac5960f02d2119c2fd85630c62190432285a50fea49a421d841705e202942b880e70fa601da13bc2510aba156cad98885037209dc2be856509e905c6213817089eb000402a95dd2a5a194c095855f09e909de128855d0ab60384291879501b656cc44280552bba005c13b45238d0215c42b0864104a2156cad985570a45156e346859d2b5e01542ad455dabf2143e34080550d1a4b9493b88a307f2143c3e1857b1f2a14742ae450fa882059434092770d1a4b9445182510ae615d42b0879b2236143a175c74b05d6443a2b1c83f0bfd158641f948084ef194c09582772346157e5cd866f0d3e266c4ef851903f20a545c245238d1a228c287c74d013109de291850e813309c413b80490131156e3608ec7066f09cc8d242518ab6015419387d50fb21f14340855f207e0394128806f24c215c419b93e1001e190428e95c90bf6011c01b455fabba0154193855b0fb21f141828681110a49842b886410a3a17ec03a84f5002f0eb400b44f58abe30245fc84f51715157e0fc8b8517122e1cab78b908ab7156c02a832707f21a043e287d90aee14749d8855d9bd657722add4532bf100ae142802a8aaf1a04b0c82068a97085c6b98f3504e201cc0a480bb0a95130e02584c289cf0ce4273439590b64e4219bc8270e5500ae12083370056105a19bc33704860e522a9c6831e0d154663b81ef1939143602580470bb10f5e34083d68a0f141c28680510e92130a2a6c54d10a9153e318862f13911536282850d00961ce203bc07700de09da2a1c6450a85152e10b8e2b254115269d985fe8073503c01c45478ac6192a2a2d3b700ea17fa2a1c6430fea105a2a0c6471f1902a6005811501510b7614382dc8a730fd419c8e9e8a6f4adc434453586560404a81447f8e9a0fa423f452f911a308a296ccfd19f6126c67c406587da0192014c02902f514ae0ab95d101fa084a175c59113120baa294cc0b0afe30320e6d421104e0732249c5150b1a15c21e6c58d0d021d2c24983cc8a4715fc29142eb8b221a04175803701b618da25ac0350bb50fb60dd936083cb05a46e280610ad61e940f284b507da1412291cc3309f22e3a290c217064249ba0b3c3c902cd146e1d98c0e8a3330745758bf88a27144c66145178c624cca289d53d1cd9143e5fd8b8d18520af4605436f86de20ec1b3450b906e20fc1b5435780120d5a250c445089e333a243c0610b5a081a1f6c73d0e8a003a164c8270bfd0ac600482c8839b169407483f5096e51f20a8caeb1a4104d631980a8825f056c0a841158176045202fc68508c249dc29d816100bd015609a81eb025e0154346806b13aa54a45d8413580aa1a3409789d500d654a45e4412f80aa04d4097801f2bf104d60978135110a0c5444684a12b72309209ac12f026a073415881f118450ac602a8bbd00aa0cc45dc8439039e2f0c0978aeb2b6227744f58055095e04bc5e581c3101a099610a821b9a5a0fb20e6c439025e09940e68439025e086c0f88c25039e307418b83310a162fe20e6c055177a015421c812f04362f2c0e78bc30d620c5c257828506622ee421087fd15d627744f189eb1232070c40682b102122eec0ae845b07aa0b9c0e683aa84ff15fc243421b8d0609fc41688310082086c0a2450b8cde12bc09782850ffa2bac21389dd13c627ac48c82b1181220ac0ae845b07aa0b9c1d58109039b0ca40e642b1895e10e4225832b10e6203408481cd24ce072c318862f017617f40a8c1510015073621c80f9021e0d44005820b01760b02097c055039a04bc1588503036214264439620856304bc0e69529061a133a097c055056204bc281cbc90a0307bc5cb44ff976e07bc5c2412f825e073227dcb8f03de2f02274cb8703de2ee2235c61304090ac60e6846b0562073452e952918820734a948bf3039a0f9c02a830d2a522f2423584e889ef054408781aa89d3113402a86b124d630146278aeb13ba279c4f58975131621d440687891a5a13a45df95af090d13a69fa820d0c6213a41ac44e7805a105a106c00b011a56b20e6c1cd111a073444284a1184a001c3cf8c22839b0154afc84af0562073402a820d091f07c45e443ed8212002a106cc23039b0154afc8439039e56cc35881cd184a07c45e541cd841a07c42228bc3039a2ee2106cbe7183a2fe45de844d039b2bac4ee89eb041a15f40e64331895e0ac694883312b1a18c405d800b02b6081a106c66f15d608144ee861113d6) (q (ReplayFast.packedGroup 6 0x111ca8890c685330cac211893d0532245c1a645398eda02cc9c49574853324ec49e892f13be0a62154d31905510fce21387fd0cb20fcc2d086072acd0fce3fe8b76875f11741d7433f92060cfc9c682a8845708ac49e40f787f603da178c0d1107a3712079c2f101e50f0e33983f2866b0cd4089953483cb19cc0f2881502820f0a1a3c98b13e224841a34535851e27ba291c3d528c1143ea5b89f28a1312e42ac44fb888a24fa27cc1110242002a27ac6652b3d0e9633283a489df2e5cab08b9484af1694330867f130a095c06c805f00623aec26344e98276025218fc76d063e55d2271cfa32ae90c7e6d789e4810b57240424195832a0c7a270c49b21a1130e6b189368963223c9ad44a38cfe49321e9c45b046a0f4c01d94a085170ff41458dea846710e4119431f9122034414f86650d16119442b92e50ada0dfa180c68b08ca50cc7d48f288023004418081f918350c06180835f03d20c7a23bc6532a8d102e447840a86bf00441af8c3888df25440a084e886bf0d7c0088c3a86bf221c0fc801108de34741af8cf5094a11da1afc025002234fc0f08d3d0602009423b84a309c20d7a23bc0110aa111be180801108de11dc60d44a993e222d47a24477894a13ea237c011004a00345fe8385181a138460d431f802213ea180c4b1002300444468011063e14bc11e801106020c7c23b423d863e08f423784c308b20044442843329b511be18f846e890f10bca53431f8022221418f87172bf243e418f440d89364352205c825079256fa18fc011063e08f425484ec87e7050440a8f4487874b247a2435f8866115c33495d71bca0dcc0ee432393ba553c4f1408f8f46023a18fc01103ea1032184c7fd2a29033e21a81b908ba0f24197955127d20da474f8e9b05b600ec067423d8a1200460fc80108113215c044415f8872057a008c309063e08f4008431f802207a400881f521f22ec2184c02503de0c240088c970f3e324c306888f1d1a05b4646814121cd0c2600890f90a0509be0f08c1c847b11947968c2282bf11943458232802307e4008404b8516012a073c40b07fa0daa067c3f31b0100460088c25019e004461140cf819e057c0128011001a07bc3068d23177a08f45fc84370af2039c4ee857d13d61a2496a895117ce3024227845d10ea49dc3c493ad1bc908f60088025001a057c06781ef177a18341c28c0908ba039c0f0857d0afe307460c86890e963ea493b853b01b6035c1af84c682bf00940088d23019e308c012800d03de2ef41848bf904de2f9c227868902be21cc4f88a8f116a307411e8f4482bf203440a8c0907920cbc22e94dd1eda058c0af80d700c213ba184c1ef177a0e140f08c09183a0aae22e8308847b04ec0a0853b08ba3022067d5dd002300440678c07189e227411f9620819f0094067800d0866588422b81e1047a310a0b7c457063e121a067c1f5176500460678025001a1834191845709c613e413983c3151e13d40ed8bdf0d124b5400a8011026a2794215853b17e605bc055890704fa453c18282aa89f300940068323094a0094006850f0646115c219889d294e13e2287c951070a27bcb008bce89f32fdc0f0823d181d0fde4cc899b13d6277c4a883f689c7009400683230c1a128c2718a8f1f4e13d622b866f18821a242d092790a76036c09d80d7182a2544274c8152ab1138e012800d0646128c1e1c4570866138a191c1ef08660c8cb1589dd13d625445e48bbb08a613d427483c3220d13d619284f4864707bc5e4832309ea557427444f588660e14a448bba89c730140f0823d1881033e27a84e30c1a083c33781f5173a1884aba857f13ba4b545d38bb113d610944a8844f174621cc40683cf019d13d623b83230862083c22b94f089c7009400644c383de325a258c1f517510d6e20e841b179d009601292d506b5121e1f283e28907221c5e5423986361e7411c435b8a060094107835b2bf10fdeaba8bd08097116c9bc402b801200aa012c04b061a0fdc0128c3a87ef009402584fb171e575434281f517520f44619888709f2129461c4025804a0fdc5f9402587ee2e5c02583f70906121c6278887089e026c34283d1086601546f2863300aa19bc0ed8c4117be277430989eb0c4221d42be8024890f0fdc281448387ee11e65cb847783ea2ec2237c1ef03ea31e2212cb8503ea2e7a20cc611040910364438bb287ef511402543f584fa48fa0b4c59102d10d56876835483b755d45ef404b8096076c0fc8b8e802f06dc334831106ae0e540b2851d002d02a601680a8811310e4044439b910a120a17dc2fb28110d8e08d84768097147c0254357836e54b2175c4250a690b6e1b18356859310d4aaa429d87ba11ba148c3e924c90866190821884ef0c842714267911e1062129c8590735078630481e083cb112c0f24177911e05da09bc42f026d094622d82da83cb050414e404b83b6012c2bf81f9171a012c2be81db03f22e5c0b495f883b7306c02581db0afe30620edd5f9009615f461181698e96443c0b481db05d61534282826709861bf43f241db8d0a1d2c2b9840d1e6105a62d286810b221d2c9fa95410a0a12c41fa807b24c104ae4158538814f09f40b4404babf2029c0fc8b852bba575405381f9088201545c48b83171e2234aba819b13ba0ecc02589eb170e2e6407392c30cde2e5c279812a833b) (ReplayFast.packedGroup 6 0xf5a003d03f111e208c0bb80070f2601dc00787411095042e447810a832701240b2c48f1845051e02481218f0657e2067c0cf00920484ad28bf282432edc0f88be681e310bc078835c82230474118410b87c205dc31f80070f2601da07ed2910c6a04740db83d9085e114c1978191055e4402065d3ef0142032a078c4030685033e02484fe80fb064c4a8404980fa01245f9407d809201f42528be280fb01240678be68093012403e8c0481131a242198995030649e203ec0cf00922fe41f280cf00924c0c5fc406784e20e84af1404980fa012415d806680fb0124033810b00ce012403e8327119a03d423287f300d101f66f0804880cf012409b80490d16119442b81b92bba4b94a198fa9086e536406d802501de072c03e80891f4e019c07882b30602051c1b78845104101f61b982ed078101260b28121019e308c0678c25110e033c0b282090d120f840248055086a0f1c006807d183a302440a895113de27c44ef88b5130221e43fc813b1cae077c03380fd06d501f621a83e1024a3acc404850506ba3a4472b826b08060ccc2c8807c8093113c1f081b3019e2f4c214827d04da0394295800d0d124a1c604895113de277c45682b906521fe4150804900d20fe41b58111033e0252136cbd30a560034344826d183615e44ee928713d62544604426d8a56003413e84290d12113c1f081b3250e302440a895113de27c445688b508fa307443c813b06ee0e040ef915d1936124a104c20902430f642688121096508262768ba5206e0b2c346854f07c20474ac6820900ce01140d74209823a35dc21b903707c20b2cac68caf04124e841d38f9482cb0ffc0678165110a08fc06783ff09da05961368b8b04da00441f195dd1ca6125c0b2866f002200343068a8f00fe30742d0846f181211741e48494896f061492f449784da308a16dc78905b50f8e1368c2482cb097c0b2426d885e0f6c13684e9092e12dc22b83e3085e1a2493c853b1f52036c077832d0aaa440479444e9894a3142136c457002209b42528bb0896f115c1364497834a009224ad0252b9506963359467034a074223ec58d0d1206e423bc07b28390ffe23b831183ea2e5a05ac3ff0002162405a831088ef06fc25295dc87ef16341ff854100f71e6c28a825300f600cc25b927085e3107418392aa85ab30544a88c84854f1d8c4a892b108ed01b619a806c845b20544a891b510f1033e0fb80cf045a2f8c5cf888d206e125c94882cb17d600343178bcd2aea4a1c4ee8be513d62fcc4a88de117e908b60fb80cf045a015400682a7174212bc16a847d180d0b569358bfd0cda301496e8bff0c0a12bc21c888d0ca644a40348bf7080a0bbc4f789f513be25d419084770d3e09fc3b1857d17f60b1c04b8506854f07dc16582a717660aee972846507c2125403480fd1cae124440182d4854f07dc1e38ba307c2015400682ef13de277c15d87f91cae152a116c44103ee033c234822d179e2e84446830704fa0a9c6038e4925ca034c2398bfd033655d413a83b113ba082c48493db0f1222bc6e282f1064e3d52153c88d088219bc2398bfd0eda55d460289dd13ca279c4f5890712ea56ac05591292b6a2fdc5ff82ef04fe00342798bfa845b033c23483e1045a0a9c81b811d2b1a4a44329862f07ee102c93b43f7ab1a02ac81b840308ca32bc5f08b9b18761fe496942a783ee2ecc46680f508ca11a47968069064e1fca116c0cf07c211a4346886b0cde222c274852b001a08b408e958d252202ac3179287054e0fdc2a6854f864e3b1c45186c104e646da2a6d2912b1a02ac21b81cf001a194c1f0854d0ff20e9c2a7869f0c0a2f643b6827d060e4c7a2a7c57d27591536657932900cd0a9e210960317ae303413e82ef13de24144ef82a71d2e0aea274d037045b14ac00683e103ee1a249438ba305de20544f789f113be22d415d87f9045a019c03483f906ba0dac5d5811109d1152e0338c7e84631fe4118449588ca1254248812108f914162c68689037204945ac88090cce265c2ed8009030a4fda255cc4312a2303a205d409035d0b6e069925e844712ac28241658b1a153a067c4690ca622340b2845d03f257742a68a8f2baa2e5c21b83c9065e2e44006840b0c0a19b45cc80cf0afa1a7c4cd89df05761fe434493e90446018493b40cfabaa00340fc8b8508d2577444682db13be033c2a582ba85b719b4220845d13de21d43c4868924ee3ea406d93ad02d5033eaea800d03f211a4aee8a8f17221684302832f079210dc5c2845d0842223432981b9120a25c44ef847705761fe4067955106d22e0c07c82db041609f43b685c5054e2e3c24c80ab0cd619242ac454b8ff2033c14a416582ca07e45cb416582ca07e45c441659bc2153423481f92bba2e145cc854b111a15443fc82bb13ba27ac177800d004a097c72981648aa30ec45478b9104464ca40b2800d12a220544f888b509d313a443c4165804a059403f454b88d25774210888d0aa20154006895109f627bc18289df05760f7c3fc874d0a95154623495dd03f210844468b83052a066c27d8b8f001a01fc729825f02cb059404a454f8d0a145403085728a9b07e45c34549a13a0d141a491092b8246ca079c1b910ae1194068882125ca03cca1945398cee050c40a93a28683197c21180b30a7255d44ee89e7125e22dc1a0434d8656))) (q (ReplayFast.packedGroup 6 0x4b540f48de117da34ec6078bd9183a0ecc0cd40f38126029c16b800d0c0a07a496a84731bc23b1c19386c104e646aa053c0a725aa0124079809317b230cc5f68c4109ae30740cd91290a3503ce07980a725aa03dc0068093002b57440ab83bd002a046c1f582d281ef44a42d08605009203dc575800313ba03e44f58951052214a207bc6050571030e4d480f7029a0d2c06140f788c2127429d810f073a18e407b40f381e6024c61284570996313a079d2d508d201248948bf5173655bc60b40a788e6024e04980a71c9208b45ec92d5009203cc0d98c33181e0a3c5f6422d814e0b5c96a804901e6041c002800c81e74b5405382b501e62ec2053c06f014e2f645d581b303ee2ffc60e89ed001a4b5415040a7812608b496a824b0092029c4f6800d0b4208ba053c1f700de051c5e98bf918361a2496a928717ce302425080a6845b0ab41168ba513da003215cc66f040908b61568ba52252115c344853b02762ecc1168ba2855b01bc5d08b9d25aa2e7c18391292ade2e8a147c27d088e0d0211cc349071904e618380d1876613ea049c65300de04e40d981f70126392411c8bd917fe307460784290656392460792e501a6224ca9280d1060a51b43c482e517d908e609c809303ee0b5c006860500de064c00685a1045e2fe2049c13903ee08e41258c1d08ae27b4006860b185231043a5809284971a3c0fb81b300de1814308800d2baa573c4f688ff181210f40a38bd317f258345f3828f13de13cc6114239827207dc0d9806f049608e45ec8bff183a27b4006831d05432fb48948c43181e14d42554239827208e40fb81b300de051c28c8bd317f210b44ee81070006168400695d511fe302425083f517cd0a0eaea800c8497310409c81f7184608e64f6800d0b424b54024822f820e000a09cc139176243e4079c06f0876223c0794193a5aa0ad209ccbab027256940c941df8c0a00320c9d129027227b496a8049189e08e45754139828e04e40068bb1032618441e6960c8327573c21e81572ba201bc5d0866f15d61ff410289dd13c615f44f5897310e620349f9822f0a2e571c2cf85c30b8e126407c83eb0ab104e60a39129032625444f789df25aa2bac02440058c0a0012078c605040902161478f7c80df194c19d813900de0212067c33b010b01ac96a95f880df03c419d81df151e4a4481b8633019e2f04042808300de19b4141899b0542092c34f42a18afa3b045e4428393be58aa041d0372b1a4f94176811d07c209c4041874e819f0cec090408583be2a3c078833b010a01bc067824b8c0a2f0a067c0f10272077c81b8bc10676021403780cf179619bcac693e505da02ac08e8a8f086e0f84125825b22020a443fc820b177e083c34f899b120a25c4a8d8c8705e23242125c5e30e9d02160ef827107c204740d5823d2b1a40dc0d79409252218cc81f811d010a56ea03ec66d00fa064a107c57f1781077e09c833b024255220c9cc0903ee2e8a0a3cbb303ee309209cc33b0242077c0788bc882434b5402440f1867607bc0f880f10272048403584631e5a31ba090c13903e2051c5478c1d028e075409c81f10ce2064c08e8121183655d44f3897504fe07ae1488bbe832704e40f88bd2828f07ac09cc13701e307c40f781d5067603c41078121151e04e40358c6918e231ac01295f3028e2774104897718c60f240c94139841e03c412584512b1a02ac948863107c2047454781d5024210dc0f881b5183a306c5e98027027227745f389eb04e2262c604880d04124fd4006424b83e23092107c0f103d70754aa440f183aa0cec078806b09fa140a078c0f1206e5694360811d03aa0cec346827303d601bc1488bbf2b5e1674305922e83d7007c078c1d5041e10bc0f5833b01ca13f4078889d00de2eac5d98fdd04122e8a11cc9dd13d60b520ddc1bb0b5203fa104c1430459016e447955e807b0c6cae4823900b600f410482fd0806092c1b34271823a10dc0db832f08b6021c12d426d83b630e2128c74d10a1020e1f0903f1046235c3d687a7010601dc9e8885083270cbc128819312d906f603a93bc809706f4025423dab1a40dc17693e502e5082618d847a832704ec18c418f8a2a0a0a032c6810a2a0192043d373010d01ae037804900d657e20b5c0ef039501ae09b842f00d6178c1079621151e2e444438503113a529c99b822d171101ae346806b2bf204dc217860d03de19b45478bcb17922f0c241889d0b42529c2378bba81ff215c343949c80df0034003c007019e012403780ff179207ac22681b50a3e00941ec842f00aa0c345d8811d2b1a133c0558bdf027309f4aba842b0eda064a07fc51f2b4a0092037c007041201bcad28c39206e03960f58bb080df08240128671000e10bc06780490d1a015428081ef00d64b1c07f8b830cd602f413e926702d604e45cc88870d02163428a857127d61e24069806f031e039418294e484631a042494209800e0124a228bc883bf0c94aae4139885e215c22c88970d0604e41aa8480800f001c006419393ba27944978907065239441564147847a31b2003c1470326033c0248007111a001c0ef81f1004a552402a958d176a02ac18f4007800e13b40038c9903be2ef4aa4844d000e4b0c02a8579184a30744ee89e713d625d4279827f1831077e60d819f83e22f020bbc0330fb5003e34083f7082a) (q (ReplayFast.packedGroup 6 0x384afc4177862e4ad2070c88507d21d340e8800d0d361a546f0879f1d9e440c34b82770386552444683f9103603845df81cf183a16840bb8199183505de2c6817683a3208c42941c3812e443a0ddc12f2b42002a0d2c4230ffa1db429b419989361ff42694027804e56d20c4c06b0092314a011c02307ba13e4164407b8b1a01ea0c2c6592ad905a61e6816880271a24009418181ca312a0bcc41b030105c600482ae82471b0c1e941078cfe08ca07dc6590611001e2f18006812710cc0d2406b867601aa046c17506bd00460ba8010802706e40c2400f801e5694007801314ba03ea01cc9fd035e507c2ee4035811a49f40054013820e2f7c009800f2b4a3102009c0350026003c03783e7252a22743a580390e02129a01ac19901f6004c01a8aeb13ba27ac471842b001e0e7c1f38123001a13dc04b801f052206b4291811b02760834049959307061e24069851d2b75024e0da8bf50126305a091c1230009004e0098189001e56940bc817100de004c007839f180a0f9c27b81b700021ac45e48aeb040a277462795af13d61a0433592c702fe1454ac9864b2ab64d720bcc013001e05c41cf8761001a01bc5df8c05000a05e407c9097187106660098bc882e303ec083d5a5001d03ee00980e581ca2f22049c44907e902160838004801f02145e980130126003c04281710eda55d44f2896513ce25d40dd819913ba27ac07d8bbd0ce256cc612845109e506665df819f033230720ddc17100260214049806f001a06ec0e18c1d023e07ac0bcc57f02f1070e0dd800d2aea278c4b989dd0ca218142d08621177a2fe40da87fd049d06ee3368671192505e6305862082e302140078c1a810b05c4009808482e307c40b881790376024c009806f2c561db44ee89e513ce27a448e896512ea22e40e183e9035606b408f8097178606645df41c3883a04ec0ae8bbb087e0cac1d9818113260e24182880d179208a41f4874d282221420ddc01300de2ee20cfc11f0b4a009c89c41998afe194424d827f0c4a14ca0bcc00f0026067a0b8c1f1012605c40e783f902f23cb40dd809302e2047c89c80ab0332004c18f8c888377024c0b8811f227205e4007801305da4f944a68ca9104a20fc3a74199801e004c5e0417183e20034007801300de19b40b84181887e42320bcc00d02f2024c08f800f002607c45e581cf22722f04b1583fb07f202ac4ee831f13d62edc17781c3177620341ea8d9082f3003c00680130ec201bc0f8817197722f0c3028005040a055607c820f03d503b61138d20801f004c00780e197a602160f88bb4801f024c009806f01f602140b88bf90ca6038460e800f2b6a02f4006811f084626a433583e9035e06ac045800b029e16a40dd8c0927e230944a887f926b103865fc8515135219ac1f480e1017a05540008bbf01da0034340812f07da06b4045817e81db19c420c861115d6278c4b989dd12ee1ff432985a1000a170c07c84d524ce03b42f783fb07f204ec0a1880d07563022070caeb13c624644ee87fd0cd652440e880f907f60fe400280e1001905c604280131779055604b85971dcd038621181b507d21d340bc8c0908920cac497835104fa0a5c105829317ce0c6c13c9047012e0622042c0fb012626a4335801300de07c420e8bb90a2a163432981552bfe2edc1f480e1015602f47608bcb02e22f0c007811f001a06bc09c808b010a2eea0b8c27d088210743fe8aeb04d24c7c4ee89e313ca1d8c4b989072ae20bc41b28499068a24bc31585c881c3194c2c689a90cd656d4a48858326622f0c07c84992a9a03841e681de82ab16340f889a90cd61e8c18d823702aa05fc0878f1d24ce36f45dd83f907fa10045e582ff00ca1d3400682a726c505564d494910f52043c00540fb81f6308a091c0f9052103ee009848e81c31ff4575934d0b95024e0099548810b002c038c14f066900d60378c04802700d496a82b5002500d60098de100e2024c04295af00264b9407080db006a0a4207bc549231103ce02885dd108a03ea042c093002601c496a83271d8e1b04346833708ca01a4972859d0ad640e40c040718126004c0dc868b04a61194038846501ee01a2009c0930026003403ec5a504c101b619583b30549009e08f866927e2176440281d28027009c049806d2b6a4f940e783fb1d0210041fc866905ea004c02280f280db11cc013c1232b4a01b45ce81232b4a009c036c06d028e07dc60d857913ba27ac4a891291811009e0368ba91766009c4ee89eb00f901b6091806d173a07dcad28bd280db048cad2806f0246051c0368ba517f206cc3448eaf250e2f9c042822c80db01b42be806f02e2194c04981b903ee01f44f789df16fe09243fc800101ee1a2403d84b680fb2544936406d8ca6024c03e8ba502aa1b5c036898082ab19b404989dd13ce27ac4ba89510d3e08bc116407d8ca6024c125954716fe01b63b187f9033203dcb06860b00fa055422e806c849707dc329866d012627744f389eb12ea254434f8ba3045f182c94395d307aa583431d81810b2e4f4c99041238246024cada80ab14ba08bc61c8bdf18460c7c96a8bf2845f11cc091422d83ee3022091cbb1012608b41f384d1024612ca116c1f71845055e31c927681ef048c25c85dc81e70fa407d40d184fa06cc1a040a788360342049c093014e392423980f30242) (ReplayFast.packedGroup 6 0x7c40038189170a106c00f8b8302722e240028b91002207e40f8800f170211745c284692bba001c34492771f5214ec06d84c7005e02ac060831f171d0016007801103f22e14234801f170609f414a865303e2062420d802117321114aee80070b42181457587fd000a03c413489e30afa0d144b982750552170c5c787630932046200fc01108d2003caee843903f207c40c4802117322e040038689003e2e444da8117055602540368b88803f0044234800f2bba10e40fc81f1031200845cc8b81000e2bac00289dd01f227ac0e582ef017e02ec1d78b88801f004403d800f08d2495a007c07b000e00440fb806b001e0154006801f00920214344928717460bbc19583b3274a27bc09d89df043214ec04a8aeb08063a045d54085802207dc5d8807b81c2007a035c01f000e003c00881f7004206645d9401f8022001c00781f108d21a344ea84af1792007c5dc958d01760f8410b829d06421d34a89812c803f0044234800703e2003c34689d525ba2f0c02a800d24d600140aa80f08023007c00881bf2bba51140088311003f001c007801f2a5201aa00fc01f00d6001c0079529002206fc34689d517ce01240038011001e01540068085183a06fc0108147089e1a344ea806b085a19540d98689250e08b41778815065627bc4f888ad11ba277c490827b0dae26043b18321043201a420183f91d020b1c04a80ab027608e40e2406b80d6001c007824d184501ae00881bf01c9007e00881bf24ad0046008801f288a2ec200fc01100d65772008c011003e004496a80fc8023004403594450042140c0468b96802303f4024806b036e001c03d8c230022031c00695d5016a03fa063c06b002215f40db8007018e1a2423b407b80d6042c33780fd009206dc0038c23002201ec0758c1d024219bc0758c1d0cd6001c1c28c090302117400086890a2a49dc7d4929d01b6122a03dc06b0022001c0b0807b18d50586035810b0cde001c2d880f1040a00340b48d128217008461240fdabf201ae0c7806b02c2001c007952901c901ae0708007001e063c0359529000e003c9358c39000e003c0108c4f0d324b7402a800d0cda194c6208bc90b4206d41048197021501ae003800f031e54a4003800f25ba3104003800f25ba070c0c78055001a19b432986050d3e26644f5806b01fa060a0e1c007001e015400680f11881037e23081dd0a76036406f86390c5e12d20c7cba5000e003c93592dd00aa003433686530042309460e8c1b0c0a16840708bbd036a0824604818f0afe30641ea819717f20474ac681ab072e06ba0cbcaeb0ffa0c8a0c7c007001e015400692dd183a1684302926b183610e4336865301e21a7c5fc899913360474ac6895d13be096c05587f90c5214944304183800e05de4a88c1480830364431402b887206dc10a87a3062e0a1422d81ff02ee090c0158041058505961d98184802755c40c784b90002004a03dc5150cd61a240dc8c6f0b1a01ec0c0925f0002004c0608508811b02240464161800e0934007412189b60032037c357001901ae6278021800e0084090806f09ca00840038121111e01ac03780639e5a100c88183e10d2e206c74d814480430084031816482430584010c02102410586010806317f207c45dc40eb800e11aa010c0eb1bc2058401083c482c3018c61140f18cda001c07840eb8042018caa44021804203ac07081f91bc22e5a075c063000e03acafc92dd001d03ae031800701d6015400795f881d700840318007001a19b407595f903e2003c5e1860504060812075c48f0043018c00380210d060154012800f0cd657e4232943325ca3ea40cb816102fe524407585a5097d03ae003800f06764c3407540ff9716307415e8c0881d715ac99840c784de2e2a010c063001a1a1c075846501c24b947d480db0042131c00880c1030500460088b8a804300340758de125ca50cc07084650d0e06dc42b81c30cd649ac28a80ff0306031c1bf85af0fe2030401084c92635070e0088b9681d719b403180072bf2003c96e8c1d0c0a08142be81fb184503860038199001d00ce2c6888f00650096003802500aa003a031d5830386012434581b901c205d4003801110ae224c18681e91e9a03ac0068425101a19b430681f503c22e8c5d5844702820a0403189228387038487c81ef17910386a5480e08217305407ec0fd18090386003800f21f22e5a003c1cd0a5e074444688851952070c08581cd01c2322c03583e1000e22140ef8437023a4a44317935b1d9e440c34b840310364cd40a281d283bf070c0e695488217042c0e6852e8217042c0e8c1cd09d900ce3cf91030d2e3a1440d80328217073408581d109ca01ac0ea88852a92047424891030d2e12b2085c1d103aa073444295492bf20474948810b07c218bc9ad81d3847a06aa0e8c1cd01c222345fc41cda8b2133c09b945901c230120e1c0e1110a3a9c02440e18386038426741c3a8b2038427641998386043c1b18199003604520e1c4af00d2100c21c81cb090a499a0ccc6890236043c1b180610131055e1f481cf023e1334ada83f9035e4994a048157004d064e18d874d0fc506063a58597044503a60dc8667072a0eb42d281cd01d20842070c18101c214ba0c0c18103d203840c9847880c725f46fc80628327064c0c0c45901c2221434681812afe140a070d0f91bc2)))) (q (q (ReplayFast.packedGroup 6 0x27ba010c2b7001d006e007953307aa000c22d800f110a006c3398025023e008496e81cf2b6a06bc1fd9409056e009c1ac82350f120ea4406886f13de277c1364025801e221415b80010049006e007888507aa000c12a8665056e4cbc06480010afa006c0558025023e4b740e780270d820fec2d3828d007e00e43a388050e0e126466583991a810096001800f07aa006c0648665265e19ec2f180250d820a34015401ba55e432c3d4811b021e006a015c00f0cca000c14583d508b6178c0db82ed005606bc08d81c70a7e07fc099402b808a14fc0918f78804b19ec22d8665036e10e4142804303fe105c00e824101c616bc2a383028037002c1fd90ea801f0044001849f000a003c00d8889110a000c6548c4c8037001400d800f0006304c19583b3000e00945ee8035186e030c5e3956b005500d600284e3005736f46264025800a000c26e84e5178e55ac626401b8006006c003401f884e11d415f86230531003e00280250006007c65e800f0056346c0618c95000a340419587a31b7a16346938035110a064a01ad56b0a720ec4114831b0e9a019c3ef402b800a340401587f90ffa347c9f8863900b6349c271888507d2101a015c0050cba340455589dd13d60c6c3a692d50f4636f464a8d271a2220544a8888500550096001801b001d007e002800309ba325400784e505a2349c68d865d004a34043d180350ffa007a01ac81508a20c5c2138063110a1d34015c14306561f743b1886913ba238c48e8fd51df60e4a012c0030056003a00dc3d506363c7411a83a3011d000e00d86652b52000ca9d8c04803700145f8801b2b4a001a00dc01b004a40dcac682cb015600d402a40639f46219202ac0051842313461b8bdd11120c7a01ac3e10596563481b811d08164b92012c0050006300a00dc01b0006004421b811d004a00148a68bc71842304c626867502862054444887313e222d40e78291187e3a245df4025800a000c00d801107c204742f18bc71842304c0a1802517ba001c1338c3f2b1a40dc11e80ab186e069c18f809708e20d842708bbe804b0014625888f00c5006e00183d5003610cca53845303222274012811d065e44042858247299500960028cf6803744a40018011086e04744d2825b0ff2006c0028bc71842313461f81b50cea108444485a10cb221944ee89e313d625744b995930a2240dc9488c4b0f1230dc31785710b2200945df401b886e04741ea832f220206dc81e958d206e032a008c0051805000e008805504421314332848d1d8e274444282550036000ca5e847319b600d40e7811f2b6a0fe40f193e5013e50240798068806b337c0538cd080370154332801113a2221457589e312e619643fe80350007015433280110442095400d800300d61234763866513a2221424694bd02ae310c0538d0c80d7000c00d801100aa199411094bd13a212344428ec72ade3052001c01b002201540018665091a08840ab8d2080070154332801113a2221457589e312e627744f586590ffa16842d88255044252f423982b700d603e400185c90c0e14b44a88d1880d7199415b8473255e499c0f182fb258101560028bf1000a015400384270022378462688892252304c19583b3102a04e41be8bdd13ba4b740244055800a001c00884d7184101265758c3e80370664008c01b2ae60042017c607000500460028011178d006e5e48011803600bc02a800500222fc2017cbf30023006c008802f0092015644d859b02621ab431c8599004d012600d8011005e4b7423483271d8e047c95785e301920122010c11f00424aba024c33b0d8209cc1768e4d27ca41dc0eb90cd02e60f540d7804501ed00be0038005023e109c2608c4d11124b74ada8bdd015604e418f8c13186e00861ea802e80370084122801a806b168415b80c917d22fac012c6072a2d006e0108665003654ec620401b8cca54ec008846900363b1c19382b701922efc36082730c0e46aa00dcaeb13c624643fe85a10cca110c21c8043095e499c00d801d01f2000c17b8607185e00941d880351829009657589e312321ff417b842704d20d4c182820b19d23052010c005009200442218675036a109c61f8bf1148a31342d0865911122bac4ee89e513d227ac4ae89071172564c4c5895118961e2c3c6880f182600845ee827d060e0674497833d06ca09d419f809d0ed61042010c3d50cea19640da85a115d627744ae851113d6262c4718439095e0c8401080250152045406981cb070603e42f48002804b10e4087814f004a072a024c0050022095461f8bf10092312c00288850b4219d40da8e0b2206304c40681430766264c1a6892317ba25f40fd85f30b22181c6164049800a09540248307189609dc5ee4049800a0954343956f182612c46254011809255cc008404980225114020c005184100be0388159035500860458020804b10e493381a70c62022ca4b8114804308eca5f401fa5ba347a008c0072a12308a007c0051a49001e6258005801e00440fc81f108d2001caee8b81000a003401295d50d0a033c5c48b870766007c5c2805f008226140609491098e03e40c28b90803f00440fc800f000e11a4002800d004a033c5c381f1170257545c483b300aa0d6c5c1802117320a5413e819d127621ec5cb87892c650016008800f03f207c45c092d50022003c0fc80211732) (q (ReplayFast.packedGroup 6 0x3054219845e8137001c0f68c23113e001c33c8131012f079c5d84081800e301404b81d5010256a49a540978102308c0f68b968103001c44f8137090e313c60a8081172e079c5d8866524b62a3c91280f91882003432c83c30b4218244bc88a527da163c4b88c392bee30ba040c007113e10bc1ed80810902100c24393c506ba025c33c92250c6217ea04bcc41000e0034a3188a50b1e30e461784bb0c0e1032040c3db000e227c21781d50276026caca8fdd11324f142018455182a313c1ae8bf30cee310404f800d01022054452858f187230bc25d8e890c0e126c94288b5298a27c49bf8096813f001c44f809b2b2a100c84783db085e027c0d7825d06cd027e003889f01364894331959502b656a45d8865f085a22646278677087a101409d80f909f2027c0e288db11c60764069958f2a46033204fc007113e48943318c392b522ec4059809daa462f7a04dc007113e07545cb81e7090e2ec40fe816c812f458c8fc82df20f9024e44891d8812356a40ca408f8ce612a4ab1408b913e08fa027c65f12a2018c4f787f911ba0e1c1b64019800a01a403d8449036a004421984270032017400581cf00ce01ac0278aeb010b2214a868006809f0cac4ee892f04fa4ae403a4019800e006422c84de803300140348007086601ec008801900d6516402d8175002201ec0028069011a0d1c40683bf001900661da8427065604140c287fd110a0d3c48a8007027a112448e8389036a24bc471957b00ea09f416c8067070606c402d40058032024c04d816f010a001419693a12812013c1b8400584420064049807102de019c3b6842b0cba1a141e8806b2baa01ec04289ed000a03e404484a5002102261da832b0ffa513200cc00d0006022caab8dd302de023c21980890d120dcc00c81ca811f022c006800308ae10cc1c88995253e11b429d408d80ba01ec008838500b5022e22b8433079e120444e80858442001a00cc45724f2006429d4083843e0fba002c00509dd01ee0028c1280eb00145f84071800a30da035c005187d01a60028bc680cf00145ee4065800a2eba02ec0051729016e0028c4c8093036406b4043800a308460983b3180500fe002888511121c5c62640398cca35da01ac003001a00ac33c86650d5222141d282550016032415b8015033e00d4602835b189e111461c8c151792310432e81db07660cac0da89dd04d250640d2403580060704006402b800a002c001800d17ba00545e38443189656cc6268889007226a4015803f001e00d40138bf104622774144827d0f1224241714039800a000c0068015178e002c6018bdd0886312cad98c4d0cee22243408c370cba55d44ee89e313d625cc2799563185a067c4068c3f006a1ff424d83d502ba0b9c2fe80f9053500d60028c03187e1ff460983b3006900ae08f8e6d279600e401581a3107617fa01fc66b061e038c06e8065081e06ea01cc9a90352524405e812e806b00146018c2106b62f745e3800f187e304c64781b513c627a4134832b1232130a017c005180630fc0c28c12805719a408f85a52b6a143428984f70356056c0bf4027800a30845ee830717e1002e00595292a46009644f8006803b10e401681150581002e001800d095e002c00e86790cca010c354815b04ca20fca98401d8016000c006801d104610e40e784dd101a00146018c21189a2f1c61f88890912262a00ec003001a002c257826480170664001800d004a20ac4118467003a02dc40e8827095e49ac21c81cf036e0514005958b067200bc0ad955b004e12f4015402fab164c8c017400b87d212bc001800d05ba04bc012882b035606b4045800a803b000c0068025104610e40db80070cca010c00e812b278e056c34086a9040e20fc320955b0af50096001800d087206dc27580352b161514084837b03964c8c31a851702ba068401c95b308ce009201cc003001a13ac01a85451306001a01ac003001a12bc16e821a805f4edc15884e680571d1c41f883b0fca05c43834027840e443c9b68542804b105c3f78250801710e40db811b021e002c32384e6801f00140248c028017046c08780a88007000c005800f086e4ae2010c00517ba304c61b84e31899003e00192d5001d006e1f083330219003e002800f0016000c13895a918422f74609801b189a22242719037186d006e00580030106003e002800b023a031400182712b52308461b8c13084219740078c4d11120444031400f800a002cad4800309ba2f1c610844304e2304c0a18675023a003c0ec80d307c23a440db846300ba4b7a007c00511ca27d462584e5189a22244a8400b801e1994a9d8c05001e000cacd800f0cca54ec0079533001e03241f4800f110a006c00185e3004a008496a802b001600bc01380f904e600d2013c027255d00d601a83b3030a310201acc0f07e6302a017c15113ba27ac0bb402b823e56d4013d3e5005d002e0078021004a221400d82551a52009c33280030bc6022c048802b0cf6002c017d2af03560bb40b9400b800206dc07c810f00161ea4051864b0b3e350c0178d38804f06bc07c8026805719fc1dd4025801e010c045800f008606b403c807502764b74332843924ce03e40018285110a006c12a831305f206f421e8789004a009c339887513e22484a3d8c14804f30540b28d42804b003c96e888504aa34a4339887501da) (ReplayFast.packedGroup 6 0x56340d780ab2812015401e80748023001c0008a8f00d6002c020807b00ba00e40f68305004e01a43a683df0022017c00f800c802304d410e804504f1003e0008007001e0cc4001400f80b6002c020807b0002001c02e8039076e07b41828069042e00947d3806b07be1d3473a8d73045201cc01f801d04be0032000c0190082001c01580570002006401a80408003003c0088019000e0104015805d000201ac08283b9005e0784141400f8032001c020802b00ad000600c8041000e00ac02b800f0002006402080070056004c04681290019004e00082ab000d003e003815f0003006402080070056015c96a80670032009c005801900820044003802b00ba0ee403a819d127a277c007819b002a19a40388763030200cc28a858d0b06000403780bd018207b4046806908ba035c00981dc8033001c00c8433006d000e0038003001900863af802880330064003c04f0042011c126800b00ca013c0108051008e001c02d8041083e01ec32f888900920ec4021874d04320c8410b9513004600b4290876310ce014c4ee404980ca013c0108051008e001c02d80411112197c03d843f083e06cc02c801106565034035806100ea01244f789f113ee277c456892111723c3c0bc87f9059e0fa43a6838a80c3222432f841f08c201b43fc806300c101b644488ff00da037a02cc065009e00840288047000e016c03d80411112197c02489ef13be3c3c1e586d680a727ac024400780a601d4272800680a70b3407a800b08fe0162023c04700150146027912900a6052c010c00b0042011ea2280528043013c6f0804f008e39040278047063a0104230805b11120144010806080db01b40064061ab9e0032028c0471d5e013a023c06500ce10a402781b300a201c4a22805b00ea113c033827d008e0104013912900f6222402489ef13e227cc4fb88ad1242242c45c847506f20ddc1ba806105b60b82024c95100910186227850f10ed014603380650a3e02cca22805500e9013e4ea804da88a002a01bc037294d00e602b807b0072378402d4039808201741db8421111213ec01c404981aa0032023c673007100fe1e192c9071d00e6002800c806f22740054031886e06dc197903d1066154c0bd87270ebe01dc0418368802f04740ae8212800b575403d8007000a010406a805d0062004401f8169057a00040f9806b002e0192002c085000a019406a805d0062004408095d500f60ed401780e9061a01c402d844b25aa01d4068939900cd00c60058de1006212940054031a5aa0354029803100ea10dc6bb84f1039619ac05580548063035402e816700f601041db805b006200d601f8006806301d402080d50d0a06e402995d504be049c278807b012a018401b802700ce49dc28e8099083a09f40ce8409039224ec325822510f500965478052802b110413e822b0339002e0038015110a1ab4003800b1792009461180151112313c4428412802b001c0058bc90cfe0054627889108ca4b940be8880802b00946118031176207cc5cb83e9002a003401a8c410b42001c0058bc9297a305432f81b3084219cc03189510ffa27bc60289df04b21b5c01c8c3904e6149c10b804e807303240034035804a308c0188bb103e62e5c0058bc907d200d40a99530806b00946118031176207cc5cb83e900162f2401a81ad0356011c0898094806b00946118031176207cc5cb83e9000e002c5e494bd182a0054006867f0126313c4a889f11242197c21080630ff21e1c09d814d28f630145ac82f3024a585c10f92fd01ce09aca7a80db28ad00c600a800d004a308c003800b179219fc0018b97006a30140f083b9188247640498c4f070a305422e8107272e3ea429d8bdf00622fcc0cd8187187100c606c8049098e00c40228051031621142ee4035802a00340018b97004a308c0058bc9000e01340488a8f182a313c620801f902a05040474015802a007c5d84015802a30140058bc9004a308c0f9852b172d007e00a8c05000e002c5e48025184610dc01c90cb024e02ac02f8bf3006a30e4278831f17bd00560058bc92baa30540128c2307660cac00f8c41057a50345cb80151761007e0128c2300162f2400f8129176207cc03e8b96803f009461180811d8e007a040c00b1792001c12b88ff176207cc5cb401f97be1694003800b179219fc3c391d9004a308caea8c1507660a7c6278445037205e400f893d0ff2277c05681db187214f41cd4035800e002c0c38bc8804b00d46028025172e002c5e48007113e128c6208081182a529caea8431001a2f7c08188a507e1020601a8c05000e002c5e484a318821ff444f8005176200945cb8101085a197c05c813b076a022419582eb122a246c48e8967116e03ec32d800d061648946278663089630e4139838d07121d943b48531016202bc18a88110b9204fc5f9403580162f240458006804b002c5e4800708ae009426c8c04804b002c5e480051762115c003889f2b32128c4e884311882198c5ef88e11871002e0038097172e002c0128bb1000613d40064025812e2e5c003800b0102009401a86630cc230e462088e101390096012800a806b001ca7f800b83aa4d2c6118097172e020419d800b006a2f7a04bc09703da308a04bc0070136313cacb80968137025c04d800d0102001c219809f110a529c60a81e50546310204fc007070a))) (q (ReplayFast.packedGroup 3 0x400783c9065e001c21b932906d2082c0048075004e09f400a82750156183c03840158022000c0078001000e015402b92d100fd0026000800f0792001c21b832f06d20024008804b0292098c0b180568027003c00180110016004c22e80568007003c0008007002e000a009c001001e0cbc1e48e9b000e3e9c0db84371d3e00ec98794dd00f20c840098009082e0a1c159816a802710dc792801c8023000400782e90015003e000800f002204dc02040118026000c02e800f03da0042009c00f2b66002a008c0691bc2002a007c05b001e22240428040801f0134007805b0016001c0008437002204741f0801b206e) (q (ReplayFast.packedGroup 2 0x4003800f00060f240088005104a06dc21b903d065e554499a88030042371402b400580b60004003800f134a01ac0088041065e10dc0db80030026019c32c888900121fe478789e313d225cc45c800500ea116c043400580ba0044020819d00ae063400293a90019002602d80110082222400980670006) (ReplayFast.packedGroup 1 0x2c001800511360002002c6ad0001000e2c98001801e001c0008437036e0f240018005207a0b14100803100f200249e480ef0d16029405080988013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41504 : (runProg 6 (evenMask 217) (s41504,get4 s41504 0) p41504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2975 124),Z6847,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z3975 u8 8) u72 72),Z7756,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1488 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6178,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3261,(R Z7139 u99 99),(R Z163 u8 8)⟩,⟨(R u29 Z1057 29),Z4136,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1655 u80 80),Z5148,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6374 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z471,Z3517,(R Z7503 u99 99),Z471⟩,⟨Z1199,(R Z4455 u56 56),Z1199,Z1199⟩,⟨Z1860,Z5658,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6506 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3725,Z7631,(R u16 Z571 16)⟩,⟨Z1374,(R (R Z4734 u8 8) u72 72),Z1374,Z1374⟩,⟨(R (R Z2051 u39 39) u56 56),Z6006,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2783,(R Z6640 u108 108),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3030 124),(R Z6867 u108 108),(R u65 Z27 65)⟩,⟨(R u84 Z925 84),(R (R Z4002 u8 8) u72 72),(R Z7784 u99 99),(R u84 Z925 84)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z4854 u8 8) u72 72),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2299 45),(R Z6208 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3310,(R Z7248 u99 99),(R u65 Z226 65)⟩,⟨Z1109,Z4207,Z1109,Z1109⟩,⟨Z1733,Z5418,Z1733,Z1733⟩,⟨Z2469,Z6408,Z2469,Z2469⟩⟩,⟨⟨Z499,Z3575,(R Z7531 u99 99),Z499⟩,⟨(R u84 Z1240 84),Z4527,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1925,(R Z5734 u56 56),Z1925,Z1925⟩,⟨(R u113 Z2603 113),(R Z6542 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z594,Z3765,(R Z7659 u99 99),Z594⟩,⟨Z1403,(R (R Z4755 u8 8) u72 72),Z1403,Z1403⟩,⟨(R u45 Z2084 45),Z6038,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,Z6676,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3087 124),Z6957,(R u1 Z44 1)⟩,⟨Z979,(R (R Z4027 u8 8) u72 72),Z7811,Z979⟩,⟨(R u29 Z1555 29),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2322 109),Z6246,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z291,Z3355,Z7312,Z291⟩,⟨Z1142,Z4319,Z1142,Z1142⟩,⟨Z1762,Z5464,Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6442,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z522,Z3620,(R Z7547 u108 108),Z522⟩,⟨Z1315,(R Z4574 u56 56),Z1315,Z1315⟩,⟨Z1956,(R Z5813 u56 56),Z1956,Z1956⟩,⟨(R u124 Z2665 124),(R Z6572 u99 99),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u16 Z682 16),Z3821,Z7691,(R u16 Z682 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4775 u8 8) u72 72),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z2873,Z6747,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u62 (R Z3179 u61 61) 62),Z7035,(R u1 Z92 1)⟩,⟨(R u84 Z1029 84),Z4075,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u93 Z1593 93),Z4984,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3458,Z7376,(R u103 Z344 103)⟩,⟨Z1169,Z4368,Z1169,Z1169⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6476,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z551,Z3672,Z7589,Z551⟩,⟨Z1349,(R Z4660 u56 56),Z1349,Z1349⟩,⟨Z1976,Z5976,Z1976,Z1976⟩,⟨Z2731,(R Z6604 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z773 u80 80),Z3875,(R Z7733 u99 99),(R Z773 u80 80)⟩,⟨(R u124 Z1455 124),(R (R Z4812 u8 8) u72 72),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2188 u108 108),Z6118,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2890,Z6817,Z2890,Z2890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z2988 124),(R Z6851 u99 99),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z3980 u8 8) u72 72),(R (R Z7769 u99 99) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1492 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,Z6185,Z2246,Z2246⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R u62 Z3268 62),(R Z7157 u108 108),(R (R Z167 u8 8) u20 20)⟩,⟨(R u93 Z1077 93),Z4148,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1659,(R Z5231 u56 56),Z1659,Z1659⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6382,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z482,Z3536,Z7507,Z482⟩,⟨(R (R Z1222 u8 8) u20 20),Z4471,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1867 u99 99),(R Z5668 u56 56),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2575,Z6516,Z2575,Z2575⟩⟩,⟨⟨Z575,Z3732,Z7638,Z575⟩,⟨Z1381,(R (R Z4739 u8 8) u72 72),Z1381,Z1381⟩,⟨(R u103 Z2057 103),Z6014,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2787,(R Z6650 u108 108),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3034 124),Z6882,(R u65 Z31 65)⟩,⟨Z936,(R (R Z4007 u8 8) u72 72),(R Z7793 u99 99),Z936⟩,⟨(R u29 Z1508 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z244,Z3319,(R Z7257 u99 99),Z244⟩,⟨Z1117,Z4219,Z1117,Z1117⟩,⟨Z1737,Z5432,Z1737,Z1737⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6416 u99 99),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z503,Z3582,(R Z7535 u99 99),Z503⟩,⟨Z1254,Z4536,Z1254,Z1254⟩,⟨Z1936,(R Z5749 u56 56),Z1936,Z1936⟩,⟨(R u113 Z2616 113),Z6550,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3774,(R Z7667 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1408,(R (R Z4759 u8 8) u72 72),Z1408,Z1408⟩,⟨(R u109 Z2116 109),Z6052,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6682,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3096 124),Z6981,(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),(R (R Z4031 u8 8) u72 72),(R Z7822 u108 108),(R u84 Z1017 84)⟩,⟨(R u29 Z1565 29),(R (R Z4893 u8 8) u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),Z6254,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3375,Z7319,(R Z295 u72 72)⟩,⟨Z1146,Z4330,Z1146,Z1146⟩,⟨(R Z1786 u39 39),Z5474,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2511 113),Z6452,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z536,Z3639,(R Z7551 u108 108),Z536⟩,⟨Z1323,Z4588,Z1323,Z1323⟩,⟨Z1963,Z5938,Z1963,Z1963⟩,⟨(R u84 Z2670 84),(R Z6578 u99 99),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z715,Z3843,(R Z7699 u99 99),Z715⟩,⟨(R u124 Z1443 124),(R (R (R Z4780 u8 8) u56 56) u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2161,Z6086,Z2161,Z2161⟩,⟨Z2877,Z6766,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u62 (R Z3183 u61 61) 62),Z7083,(R u1 Z102 1)⟩,⟨(R u84 Z1033 84),Z4094,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1606,Z5003,Z1606,Z1606⟩,⟨(R u109 Z2362 109),Z6350,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z406,Z3488,Z7390,Z406⟩,⟨Z1181,Z4384,Z1181,Z1181⟩,⟨Z1829,Z5608,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6484,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z559,Z3689,(R (R Z7598 u99 99) u108 108),Z559⟩,⟨Z1355,Z4676,Z1355,Z1355⟩,⟨(R u103 Z2012 103),Z5984,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u62 Z2751 62),Z6612,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u16 Z780 16),Z3879,(R Z7741 u108 108),(R u16 Z780 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z4816 u8 8) u72 72),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2199,Z6132,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6829,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3012,(R Z6855 u99 99),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),(R (R Z3990 u8 8) u72 72),(R Z7775 u99 99),(R Z905 u20 20)⟩,⟨(R u93 Z1496 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,Z6193,Z2253,Z2253⟩⟩,⟨⟨(R u84 Z181 84),(R u124 Z3296 124),Z7204,(R u84 Z181 84)⟩,⟨Z1095,(R Z4176 u56 56),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5261,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2444 16),Z6390,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z488,Z3547,(R Z7515 u108 108),Z488⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4495,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z579,Z3738,(R Z7645 u108 108),Z579⟩,⟨Z1385,(R (R Z4744 u8 8) u72 72),Z1385,Z1385⟩,⟨(R u103 Z2062 103),Z6022,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2813 u39 39),Z6658,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3042,Z6949,(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R (R Z4012 u8 8) u72 72),(R Z7799 u108 108),(R Z959 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z4867 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z265,Z3325,Z7271,Z265⟩,⟨Z1124,Z4232,Z1124,Z1124⟩,⟨Z1752,(R Z5439 u56 56),Z1752,Z1752⟩,⟨(R u49 Z2490 49),(R Z6424 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z507,Z3591,(R Z7539 u108 108),Z507⟩,⟨(R u93 Z1286 93),Z4552,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨(R (R Z2651 u20 20) u56 56),Z6558,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z618,Z3797,(R Z7672 u108 108),Z618⟩,⟨Z1413,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1413,Z1413⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R u103 Z2833 103),Z6700,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R Z3102 u108 108) 124),(R (R Z7002 u99 99) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7828 u108 108),(R u84 Z1021 84)⟩,⟨(R u29 Z1569 29),(R Z4917 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),Z6262,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z299 u72 72),Z3388,Z7343,(R Z299 u72 72)⟩,⟨Z1153,Z4343,Z1153,Z1153⟩,⟨(R Z1791 u39 39),Z5525,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6460 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z542,Z3645,Z7560,Z542⟩,⟨Z1332,Z4604,Z1332,Z1332⟩,⟨Z1967,Z5956,Z1967,Z1967⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6586 u99 99),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z3855,(R Z7712 u108 108),(R Z721 u80 80)⟩,⟨(R u84 Z1447 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2179,Z6094,Z2179,Z2179⟩,⟨Z2882,Z6796,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3233 u61 61),(R Z7088 u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1037 84),(R Z4107 u56 56),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u16 Z1625 16),Z5011,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u45 Z2386 45),Z6358,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3495,Z7493,(R u65 Z441 65)⟩,⟨Z1190,Z4420,Z1190,Z1190⟩,⟨Z1833,(R Z5613 u56 56),Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6492,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z563,Z3708,Z7607,Z563⟩,⟨Z1359,Z4692,Z1359,Z1359⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5992,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2763,Z6622,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z787 16),Z3883,Z7746,(R u16 Z787 16)⟩,⟨(R u29 Z1473 29),(R (R Z4821 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2211,(R Z6144 u108 108),Z2211,Z2211⟩,⟨(R u113 Z2933 113),(R Z6839 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3023 u60 60),(R Z6863 u108 108),(R u65 Z23 65)⟩,⟨(R u84 Z921 84),(R (R Z3996 u8 8) u72 72),(R (R Z7779 u99 99) u108 108),(R u84 Z921 84)⟩,⟨Z1500,(R (R Z4849 u8 8) u72 72),Z1500,Z1500⟩,⟨(R Z2265 u60 60),(R Z6200 u99 99),(R Z2265 u60 60),(R Z2265 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3300,Z7214,(R Z189 u72 72)⟩,⟨Z1102,Z4196,Z1102,Z1102⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u16 Z2453 16),Z6400,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z495,Z3566,(R Z7522 u99 99),Z495⟩,⟨(R u84 Z1232 84),Z4515,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1906 109),Z5716,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),(R Z6534 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3758,Z7651,(R u16 Z583 16)⟩,⟨Z1396,(R (R Z4750 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2070,Z6028,Z2070,Z2070⟩,⟨Z2818,Z6666,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3080 124),Z6953,(R u1 Z40 1)⟩,⟨(R u84 Z969 84),(R (R Z4022 u8 8) u72 72),Z7803,(R u84 Z969 84)⟩,⟨(R u93 Z1534 93),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3339,Z7285,(R Z270 u8 8)⟩,⟨Z1134,(R Z4240 u56 56),Z1134,Z1134⟩,⟨Z1756,(R Z5450 u56 56),Z1756,Z1756⟩,⟨(R u49 Z2496 49),Z6432,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z511,Z3613,Z7543,Z511⟩,⟨Z1304,Z4564,Z1304,Z1304⟩,⟨Z1949,(R Z5785 u56 56),Z1949,Z1949⟩,⟨(R u124 Z2659 124),Z6565,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3813,Z7686,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1425,(R (R Z4771 u8 8) u72 72),Z1425,Z1425⟩,⟨Z2150,(R Z6068 u99 99),Z2150,Z2150⟩,⟨Z2869,Z6712,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3150 93) 109),(R Z7016 u108 108),Z88⟩,⟨(R u84 Z1025 84),Z4052,Z7844,(R u84 Z1025 84)⟩,⟨(R u93 Z1583 93),Z4957,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6272,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z340,Z3430,(R Z7362 u99 99),Z340⟩,⟨Z1160,(R Z4354 u56 56),Z1160,Z1160⟩,⟨Z1821,Z5532,Z1821,Z1821⟩,⟨(R u113 Z2520 113),(R Z6468 u108 108),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z546,Z3665,Z7577,Z546⟩,⟨Z1342,Z4652,Z1342,Z1342⟩,⟨Z1972,Z5964,Z1972,Z1972⟩,⟨(R u49 Z2693 49),(R Z6596 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z750,Z3866,Z7725,Z750⟩,⟨Z1451,(R (R Z4806 u8 8) u72 72),Z1451,Z1451⟩,⟨(R Z2184 u108 108),Z6104,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2886,Z6805,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3242,(R Z7121 u108 108),(R u65 Z128 65)⟩,⟨(R u84 Z1041 84),Z4123,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1647,(R Z5069 u56 56),Z1647,Z1647⟩,⟨(R u109 Z2409 109),(R Z6366 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z459,Z3501,Z7499,Z459⟩,⟨Z1195,Z4430,Z1195,Z1195⟩,⟨Z1837,Z5653,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R Z6500 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z567,Z3718,(R Z7615 u108 108),Z567⟩,⟨Z1364,Z4707,Z1364,Z1364⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6000,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2773,(R Z6630 u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u16 Z796 16),Z3902,(R Z7750 u108 108),(R u16 Z796 16)⟩,⟨(R u93 Z1484 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6154,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z2946,Z6843,Z2946,Z2946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2976 124),(R Z6848 u99 99),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z3976 u8 8) u72 72),Z7758,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2241 u99 99),Z6180,(R Z2241 u99 99),(R Z2241 u99 99)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3263,(R Z7144 u99 99),(R (R Z164 u8 8) u20 20)⟩,⟨Z1065,Z4139,Z1065,Z1065⟩,⟨(R Z1656 u80 80),Z5152,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2420 109),(R Z6376 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z472,Z3527,Z7504,Z472⟩,⟨Z1200,(R Z4456 u56 56),Z1200,Z1200⟩,⟨Z1863,Z5665,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6508 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3726,Z7633,(R u16 Z572 16)⟩,⟨Z1375,(R (R Z4736 u8 8) u72 72),Z1375,Z1375⟩,⟨(R (R Z2052 u8 8) u39 39),Z6008,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2784 u126 126),(R Z6642 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3031 124),(R Z6868 u108 108),(R u65 Z28 65)⟩,⟨Z926,(R (R Z4003 u8 8) u72 72),(R Z7786 u99 99),Z926⟩,⟨(R u29 Z1505 29),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2301 45),Z6210,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3314 u126 126),(R Z7250 u108 108),(R u65 Z227 65)⟩,⟨Z1111,Z4211,Z1111,Z1111⟩,⟨Z1734,Z5420,Z1734,Z1734⟩,⟨Z2475,Z6410,Z2475,Z2475⟩⟩,⟨⟨Z500,Z3578,(R (R Z7532 u99 99) u108 108),Z500⟩,⟨Z1242,Z4528,Z1242,Z1242⟩,⟨Z1928,Z5742,Z1928,Z1928⟩,⟨(R u113 Z2605 113),(R Z6544 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z3767,(R Z7660 u108 108),Z599⟩,⟨Z1404,(R (R Z4756 u8 8) u72 72),Z1404,Z1404⟩,⟨(R u45 Z2090 45),Z6046,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2823 103),Z6678,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3089 124),Z6958,(R u1 Z45 1)⟩,⟨Z980,(R (R Z4028 u8 8) u72 72),Z7816,Z980⟩,⟨(R u29 Z1556 29),(R (R Z4888 u8 8) u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2323 109),Z6248,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z292,Z3357,(R Z7313 u108 108),Z292⟩,⟨Z1143,Z4320,Z1143,Z1143⟩,⟨Z1763,Z5466,Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6444,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z531,Z3632,(R Z7548 u108 108),Z531⟩,⟨Z1316,(R Z4575 u56 56),Z1316,Z1316⟩,⟨Z1957,(R Z5849 u56 56),Z1957,Z1957⟩,⟨(R u84 Z2667 84),(R (R Z6573 u99 99) u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z688,Z3823,Z7696,Z688⟩,⟨Z1440,(R (R Z4777 u8 8) u72 72),Z1440,Z1440⟩,⟨Z2157,Z6080,Z2157,Z2157⟩,⟨Z2874,Z6753,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u62 (R Z3180 u61 61) 62),Z7039,(R u1 Z99 1)⟩,⟨(R u84 Z1030 84),Z4079,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u93 Z1594 93),Z4991,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2357 109),Z6286,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3460,(R Z7377 u108 108),(R u103 Z345 103)⟩,⟨Z1170,Z4376,Z1170,Z1170⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6478,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z555,Z3674,(R Z7590 u108 108),Z555⟩,⟨Z1350,Z4671,Z1350,Z1350⟩,⟨(R u103 Z2006 103),Z5978,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2734,Z6606,Z2734,Z2734⟩⟩,⟨⟨(R Z774 u80 80),Z3876,(R (R Z7734 u99 99) u108 108),(R Z774 u80 80)⟩,⟨(R u84 Z1456 84),(R (R Z4813 u8 8) u72 72),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2189,Z6120,Z2189,Z2189⟩,⟨Z2891,Z6819,Z2891,Z2891⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2997 u126 126),(R Z6852 u99 99),(R u1 Z11 1)⟩,⟨Z883,(R (R Z3982 u8 8) u72 72),(R Z7770 u99 99),Z883⟩,⟨(R u93 Z1493 93),(R (R Z4839 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z6186,Z2247,Z2247⟩⟩,⟨⟨(R u84 Z175 84),Z3274,Z7165,(R u84 Z175 84)⟩,⟨(R u93 Z1082 93),Z4152,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5236,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6384,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z483,Z3540,Z7511,Z483⟩,⟨(R (R Z1223 u20 20) u56 56),Z4474,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5676 u56 56),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2576 49),Z6520,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3733,Z7642,(R u16 Z576 16)⟩,⟨Z1382,(R (R Z4740 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u103 Z2058 103),Z6016,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2802,(R Z6652 u108 108),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3035 124),Z6907,(R u65 Z32 65)⟩,⟨Z953,(R (R Z4008 u8 8) u72 72),(R Z7795 u99 99),Z953⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z4862 u8 8) u72 72),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2308 45),Z6218,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z247,Z3320,(R (R Z7258 u99 99) u108 108),Z247⟩,⟨Z1119,Z4220,Z1119,Z1119⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨(R Z2485 u80 80),Z6418,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z504,Z3585,(R Z7536 u99 99),Z504⟩,⟨(R u29 Z1255 29),(R Z4539 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨(R Z2626 u99 99),Z6552,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3793,(R Z7668 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1409,(R (R Z4761 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u109 Z2121 109),Z6054,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2830 103),Z6684,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 (R Z3099 u108 108) 124),Z6991,(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),(R (R Z4032 u8 8) u72 72),(R Z7824 u108 108),(R u84 Z1018 84)⟩,⟨(R u29 Z1566 29),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2328 109),Z6256,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3376,(R Z7323 u99 99),(R Z296 u72 72)⟩,⟨Z1147,Z4332,Z1147,Z1147⟩,⟨(R Z1787 u39 39),(R Z5505 u56 56),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z537,Z3641,Z7553,Z537⟩,⟨Z1327,Z4595,Z1327,Z1327⟩,⟨Z1964,Z5942,Z1964,Z1964⟩,⟨(R u124 Z2671 124),(R Z6580 u99 99),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z718 u80 80),Z3847,(R Z7704 u99 99),(R Z718 u80 80)⟩,⟨(R u84 Z1444 84),(R (R Z4783 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2162,Z6088,Z2162,Z2162⟩,⟨Z2878,Z6769,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3211,Z7084,(R u1 Z103 1)⟩,⟨(R u84 Z1034 84),Z4095,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1617,Z5005,Z1617,Z1617⟩,⟨(R u109 Z2364 109),Z6352,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3489,Z7490,(R u1 Z408 1)⟩,⟨Z1184,Z4386,Z1184,Z1184⟩,⟨Z1830,Z5610,Z1830,Z1830⟩,⟨(R u49 Z2529 49),Z6486,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z560,Z3691,(R Z7599 u99 99),Z560⟩,⟨Z1356,(R Z4679 u56 56),Z1356,Z1356⟩,⟨(R u103 Z2013 103),Z5986,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2752 62),Z6616,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u16 Z781 16),Z3880,Z7742,(R u16 Z781 16)⟩,⟨(R u29 Z1468 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2206,(R Z6134 u99 99),Z2206,Z2206⟩,⟨(R u113 Z2921 113),(R Z6830 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3017,(R Z6856 u108 108),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),(R (R Z3991 u8 8) u72 72),(R (R Z7776 u99 99) u108 108),(R Z906 u20 20)⟩,⟨(R u93 Z1497 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2255,Z6194,Z2255,Z2255⟩⟩,⟨⟨Z182,(R u124 Z3297 124),(R Z7206 u99 99),Z182⟩,⟨Z1096,Z4187,Z1096,Z1096⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2445 16),Z6392,(R u16 Z2445 16),(R u16 Z2445 16)⟩⟩,⟨⟨Z489,Z3550,Z7516,Z489⟩,⟨(R u84 Z1228 84),Z4496,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1894 u39 39),Z5710,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2586 49),Z6529,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z580,Z3739,Z7646,Z580⟩,⟨Z1386,(R (R Z4745 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u103 Z2064 103),Z6024,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2815,Z6660,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3044,(R Z6950 u99 99),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R (R Z4014 u8 8) u72 72),(R Z7800 u108 108),(R Z960 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z267,Z3328,(R Z7272 u108 108),Z267⟩,⟨Z1127,Z4235,Z1127,Z1127⟩,⟨Z1753,Z5442,Z1753,Z1753⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z508,Z3594,Z7540,Z508⟩,⟨(R u93 Z1287 93),Z4553,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,(R Z5770 u56 56),Z1945,Z1945⟩,⟨(R (R Z2652 u20 20) u60 60),Z6560,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3799,Z7679,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R (R Z4767 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2138,Z6062,Z2138,Z2138⟩,⟨Z2835,Z6704,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R Z3103 u108 108) 124),(R Z7003 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),(R (R Z4046 u8 8) u72 72),(R Z7829 u108 108),(R u84 Z1022 84)⟩,⟨(R u93 Z1580 93),Z4924,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6266 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z300,Z3417,(R Z7353 u99 99),Z300⟩,⟨Z1154,Z4347,Z1154,Z1154⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u113 Z2517 113),Z6462,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z543,Z3647,Z7565,Z543⟩,⟨Z1333,(R Z4608 u56 56),Z1333,Z1333⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨Z2681,(R Z6588 u99 99),Z2681,Z2681⟩⟩,⟨⟨Z722,Z3856,(R Z7713 u108 108),Z722⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z4802 u8 8) u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2180,Z6098,Z2180,Z2180⟩,⟨Z2883,(R Z6797 u99 99),Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3234 u61 61),Z7089,(R u65 Z117 65)⟩,⟨(R u84 Z1038 84),(R Z4108 u56 56),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u16 Z1626 16),Z5015,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u45 Z2394 45),Z6360,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3496,(R Z7494 u108 108),(R u65 Z446 65)⟩,⟨Z1191,Z4422,Z1191,Z1191⟩,⟨Z1834,Z5616,Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z6494,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z564,Z3710,Z7611,Z564⟩,⟨Z1360,(R Z4694 u56 56),Z1360,Z1360⟩,⟨(R u103 (R Z2025 u99 99) 103),(R Z5994 u99 99),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2764,Z6624,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z789 16),Z3884,Z7747,(R u16 Z789 16)⟩,⟨(R u29 Z1475 29),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2212,Z6146,Z2212,Z2212⟩,⟨(R u113 Z2934 113),Z6840,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3026 124),(R Z6864 u108 108),(R u65 Z24 65)⟩,⟨(R u84 Z922 84),(R (R Z3998 u8 8) u72 72),(R (R Z7780 u99 99) u108 108),(R u84 Z922 84)⟩,⟨(R u29 Z1501 29),(R (R Z4850 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2266 u60 60),Z6202,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3307 124),(R Z7231 u108 108),(R u1 Z195 1)⟩,⟨Z1106,Z4199,Z1106,Z1106⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨(R u16 Z2454 16),Z6402,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z496,Z3569,Z7523,Z496⟩,⟨(R u84 Z1234 84),Z4516,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5720,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),(R Z6536 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3759,(R Z7652 u99 99),(R u16 Z584 16)⟩,⟨Z1400,(R (R Z4751 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2073,Z6030,Z2073,Z2073⟩,⟨(R u103 Z2819 103),Z6668,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3082 124),Z6954,(R u1 Z41 1)⟩,⟨(R u84 Z970 84),(R (R Z4023 u8 8) u72 72),Z7807,(R u84 Z970 84)⟩,⟨(R Z1552 u126 126),(R (R Z4875 u8 8) u72 72),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2319 109),Z6240,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z281,Z3351,Z7291,Z281⟩,⟨Z1135,Z4251,Z1135,Z1135⟩,⟨Z1759,Z5454,Z1759,Z1759⟩,⟨(R u49 Z2499 49),Z6434,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z512,Z3614,Z7544,Z512⟩,⟨Z1307,Z4568,Z1307,Z1307⟩,⟨Z1950,(R Z5798 u56 56),Z1950,Z1950⟩,⟨Z2660,Z6566,Z2660,Z2660⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3816,(R Z7688 u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4772 u8 8) u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2151,Z6070,Z2151,Z2151⟩,⟨Z2870,Z6721,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u109 (R u93 Z3151 93) 109),(R Z7021 u108 108),(R u1 Z89 1)⟩,⟨(R u84 Z1026 84),Z4055,Z7846,(R u84 Z1026 84)⟩,⟨(R u93 Z1590 93),Z4968,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),Z6274,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3451,(R (R Z7363 u99 99) u108 108),(R u103 Z341 103)⟩,⟨Z1161,(R Z4355 u56 56),Z1161,Z1161⟩,⟨Z1822,(R Z5538 u56 56),Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z547,Z3668,(R Z7581 u108 108),Z547⟩,⟨Z1345,Z4655,Z1345,Z1345⟩,⟨Z1973,Z5966,Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6598 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z768,Z3868,Z7726,Z768⟩,⟨(R u124 Z1452 124),(R (R Z4807 u8 8) u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2185 u108 108),Z6106,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2887,Z6808,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3258,Z7127,(R Z139 u99 99)⟩,⟨Z1042,Z4124,Z1042,Z1042⟩,⟨Z1650,Z5089,Z1650,Z1650⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6368 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z460,Z3503,Z7500,Z460⟩,⟨Z1196,Z4432,Z1196,Z1196⟩,⟨Z1838,Z5654,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6502,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z568,Z3719,(R Z7617 u108 108),Z568⟩,⟨Z1368,Z4708,Z1368,Z1368⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z6001 u108 108),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2776,(R Z6632 u108 108),Z2776,Z2776⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z3922,(R Z7751 u108 108),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1485 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6156,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u62 Z2952 62),Z6844,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 Z2986 124),(R (R Z6849 u99 99) u108 108),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z3978 u8 8) u72 72),Z7761,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z6182,Z2243,Z2243⟩⟩,⟨⟨(R Z165 u20 20),Z3264,(R Z7152 u108 108),(R Z165 u20 20)⟩,⟨(R u93 Z1070 93),Z4143,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1657 u80 80),(R Z5179 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2421 109),Z6378,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z475,Z3528,(R Z7505 u108 108),Z475⟩,⟨Z1201,Z4467,Z1201,Z1201⟩,⟨(R (R Z1865 u99 99) u108 108),Z5666,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2558 113),Z6512,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z3729,(R Z7634 u99 99),Z573⟩,⟨Z1378,(R (R Z4737 u8 8) u72 72),Z1378,Z1378⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6010,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R Z2785 u126 126),(R Z6644 u108 108),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3032 124),Z6876,(R u65 Z29 65)⟩,⟨Z927,(R (R Z4004 u8 8) u72 72),(R Z7789 u99 99),Z927⟩,⟨(R u29 Z1506 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2303 45),Z6212,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,Z7251,(R u65 Z232 65)⟩,⟨Z1114,Z4212,Z1114,Z1114⟩,⟨Z1735,Z5421,Z1735,Z1735⟩,⟨(R Z2482 u108 108),Z6412,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z501,Z3579,(R Z7533 u99 99),Z501⟩,⟨(R u84 Z1245 84),Z4531,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1930,(R Z5743 u56 56),Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z6546,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z605,Z3769,Z7662,Z605⟩,⟨Z1406,(R (R Z4757 u8 8) u72 72),Z1406,Z1406⟩,⟨(R u109 Z2110 109),Z6048,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2827 103),Z6680,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3091 124),Z6974,(R u65 Z62 65)⟩,⟨Z988,(R (R Z4029 u8 8) u72 72),(R Z7818 u108 108),Z988⟩,⟨(R u29 Z1557 29),(R (R Z4889 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2324 109),Z6250,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z293,Z3359,Z7314,Z293⟩,⟨Z1144,Z4327,Z1144,Z1144⟩,⟨Z1773,(R Z5469 u56 56),Z1773,Z1773⟩,⟨(R u113 Z2509 113),Z6448,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z534,Z3633,(R Z7549 u108 108),Z534⟩,⟨Z1321,(R Z4576 u56 56),Z1321,Z1321⟩,⟨Z1961,Z5906,Z1961,Z1961⟩,⟨(R u124 Z2668 124),(R (R Z6574 u99 99) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z696,Z3825,(R Z7697 u99 99),Z696⟩,⟨(R u84 Z1441 84),(R (R Z4778 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2158,Z6082,Z2158,Z2158⟩,⟨Z2875,(R Z6757 u108 108),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u62 (R Z3181 u61 61) 62),Z7054,(R u1 Z100 1)⟩,⟨(R u84 Z1031 84),Z4080,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u93 Z1595 93),Z4996,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2359 109),Z6288,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3465,(R Z7380 u108 108),(R u103 Z346 103)⟩,⟨Z1172,Z4380,Z1172,Z1172⟩,⟨Z1827,Z5601,Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z556,Z3675,Z7596,Z556⟩,⟨Z1353,Z4672,Z1353,Z1353⟩,⟨(R u103 Z2007 103),Z5980,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2742 62),Z6608,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z776,Z3877,(R Z7735 u99 99),Z776⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z4814 u8 8) u72 72),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2197,Z6122,Z2197,Z2197⟩,⟨Z2892,(R Z6822 u108 108),Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2999,(R Z6853 u99 99),(R u1 Z12 1)⟩,⟨Z901,(R (R Z3983 u8 8) u72 72),(R Z7771 u99 99),Z901⟩,⟨(R u93 Z1494 93),(R (R Z4840 u8 8) u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2249,Z6188,Z2249,Z2249⟩⟩,⟨⟨Z176,(R u62 Z3280 62),Z7202,Z176⟩,⟨(R u93 Z1083 93),Z4156,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5247,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6386,Z2435,Z2435⟩⟩,⟨⟨Z485,Z3545,(R Z7513 u99 99),Z485⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4475,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5689 u56 56),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u49 Z2577 49),Z6524,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3735,(R Z7643 u99 99),(R u16 Z577 16)⟩,⟨Z1383,(R (R Z4741 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u103 Z2059 103),Z6018,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2805,Z6654,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3037,Z6946,(R u65 Z34 65)⟩,⟨Z954,(R (R Z4010 u8 8) u72 72),(R Z7797 u108 108),Z954⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z4863 u8 8) u72 72),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6220,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z255,Z3321,(R Z7259 u99 99),Z255⟩,⟨Z1120,Z4227,Z1120,Z1120⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,⟨(R (R Z2486 u80 80) u108 108),Z6420,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z505,Z3587,(R Z7537 u99 99),Z505⟩,⟨(R u29 Z1266 29),(R Z4540 u56 56),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1939,(R Z5757 u56 56),Z1939,Z1939⟩,⟨Z2628,Z6554,Z2628,Z2628⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z3794,(R Z7670 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1410,(R (R Z4762 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u109 Z2122 109),Z6056,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,Z6688,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3100 124),(R Z6992 u99 99),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z7825 u108 108),(R u84 Z1019 84)⟩,⟨(R u29 Z1567 29),(R (R Z4897 u8 8) u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2329,(R Z6258 u99 99),Z2329,Z2329⟩⟩,⟨⟨(R Z297 u72 72),Z3382,Z7338,(R Z297 u72 72)⟩,⟨Z1148,Z4334,Z1148,Z1148⟩,⟨(R Z1788 u39 39),Z5514,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2514 113),Z6456,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z539,Z3642,Z7555,Z539⟩,⟨Z1329,Z4599,Z1329,Z1329⟩,⟨Z1965,Z5946,Z1965,Z1965⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6582 u99 99),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z3850,(R Z7705 u108 108),(R Z719 u80 80)⟩,⟨Z1445,(R (R Z4799 u8 8) u72 72),Z1445,Z1445⟩,⟨Z2170,Z6090,Z2170,Z2170⟩,⟨Z2880,(R Z6770 u99 99),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3216,(R Z7086 u99 99),(R u1 Z104 1)⟩,⟨(R u84 Z1035 84),Z4096,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u16 Z1623 16),Z5006,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2383 45),Z6354,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3491,Z7491,(R u1 Z415 1)⟩,⟨Z1186,Z4388,Z1186,Z1186⟩,⟨Z1831,Z5611,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6488,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z561,Z3694,(R Z7604 u99 99),Z561⟩,⟨Z1357,(R Z4680 u56 56),Z1357,Z1357⟩,⟨(R u103 Z2019 103),Z5988,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 Z2754 62),Z6618,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u16 Z783 16),Z3881,Z7743,(R u16 Z783 16)⟩,⟨(R u29 Z1469 29),(R (R Z4819 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,(R Z6136 u99 99),Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6832 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3018,Z6858,(R u65 Z21 65)⟩,⟨(R Z907 u20 20),(R (R Z3992 u8 8) u72 72),(R (R Z7777 u99 99) u108 108),(R Z907 u20 20)⟩,⟨(R u93 Z1498 93),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2260,Z6196,Z2260,Z2260⟩⟩,⟨⟨(R u84 Z183 84),Z3298,Z7207,(R u84 Z183 84)⟩,⟨Z1098,Z4188,Z1098,Z1098⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5263,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2451 16),Z6396,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨Z491,Z3563,Z7517,Z491⟩,⟨Z1229,(R Z4498 u56 56),Z1229,Z1229⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5711,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2587 49),Z6530,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z581,Z3741,Z7649,Z581⟩,⟨Z1394,(R (R Z4746 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2067,Z6025,Z2067,Z2067⟩,⟨(R u103 Z2816 103),Z6662,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3051,Z6951,(R u1 Z38 1)⟩,⟨(R u84 Z967 84),(R (R Z4015 u8 8) u72 72),(R Z7801 u108 108),(R u84 Z967 84)⟩,⟨(R u93 Z1531 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6230,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3333,(R Z7275 u108 108),(R Z268 u8 8)⟩,⟨Z1132,Z4236,Z1132,Z1132⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R u49 Z2493 49),Z6428,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z509,Z3595,Z7541,Z509⟩,⟨(R u93 Z1292 93),Z4554,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,Z5773,Z1946,Z1946⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6562,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3800,Z7680,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1416,(R (R Z4769 u8 8) u72 72),Z1416,Z1416⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨Z2867,Z6705,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R Z3104 u108 108) 124),(R Z7008 u99 99),(R u65 Z70 65)⟩,⟨(R u84 Z1023 84),(R (R Z4047 u8 8) u72 72),(R Z7831 u108 108),(R u84 Z1023 84)⟩,⟨(R u93 Z1581 93),Z4931,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R Z6268 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3422,(R Z7355 u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨Z1155,Z4351,Z1155,Z1155⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u113 Z2518 113),Z6464,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z544,Z3649,Z7568,Z544⟩,⟨Z1336,Z4619,Z1336,Z1336⟩,⟨Z1969,Z5960,Z1969,Z1969⟩,⟨(R u49 Z2682 49),(R Z6590 u99 99),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z724,Z3857,(R Z7714 u108 108),Z724⟩,⟨(R u124 Z1449 124),(R (R Z4803 u8 8) u72 72),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2182,Z6100,Z2182,Z2182⟩,⟨Z2884,Z6798,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3235 u61 61),Z7094,(R u65 Z125 65)⟩,⟨(R u84 Z1039 84),Z4119,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1628,Z5016,Z1628,Z1628⟩,⟨(R u45 Z2395 45),Z6362,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3498,Z7495,(R u65 Z447 65)⟩,⟨Z1192,Z4427,Z1192,Z1192⟩,⟨Z1835,Z5624,Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z6496,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z565,Z3713,(R Z7612 u108 108),Z565⟩,⟨Z1362,(R Z4695 u56 56),Z1362,Z1362⟩,⟨(R u103 (R Z2026 u99 99) 103),(R Z5996 u99 99),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2770,Z6626,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z790 16),Z3885,(R Z7748 u108 108),(R u16 Z790 16)⟩,⟨(R u29 Z1477 29),(R (R Z4825 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2215,Z6148,Z2215,Z2215⟩,⟨(R u113 Z2939 113),(R Z6841 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3028 124),(R Z6865 u108 108),(R u65 Z25 65)⟩,⟨(R u84 Z923 84),(R (R Z3999 u8 8) u72 72),(R (R Z7781 u99 99) u108 108),(R u84 Z923 84)⟩,⟨(R u29 Z1502 29),(R (R Z4852 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2267 u60 60),Z6204,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R u124 Z3308 124),Z7233,(R u1 Z201 1)⟩,⟨Z1107,Z4200,Z1107,Z1107⟩,⟨Z1725,Z5284,Z1725,Z1725⟩,⟨(R u16 Z2455 16),Z6404,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z497,Z3572,(R Z7524 u108 108),Z497⟩,⟨Z1236,Z4519,Z1236,Z1236⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5724,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),Z6538,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z585,Z3762,(R (R Z7653 u99 99) u108 108),Z585⟩,⟨Z1401,(R (R Z4753 u8 8) u72 72),Z1401,Z1401⟩,⟨(R Z2082 u72 72),Z6034,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2820,Z6672,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3083 124),Z6955,(R u1 Z42 1)⟩,⟨(R u84 Z971 84),(R (R Z4024 u8 8) u72 72),Z7808,(R u84 Z971 84)⟩,⟨Z1553,(R (R Z4883 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6242,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z282,Z3352,Z7307,Z282⟩,⟨Z1137,Z4314,Z1137,Z1137⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z518,Z3615,Z7545,Z518⟩,⟨Z1309,Z4570,Z1309,Z1309⟩,⟨Z1951,Z5801,Z1951,Z1951⟩,⟨(R u124 Z2662 124),Z6568,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3818,Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z4773 u8 8) u72 72),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2152,(R Z6074 u108 108),Z2152,Z2152⟩,⟨Z2871,(R Z6724 u108 108),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u62 Z3169 62),Z7029,(R u1 Z90 1)⟩,⟨(R u84 Z1027 84),Z4056,Z7847,(R u84 Z1027 84)⟩,⟨(R u93 Z1591 93),Z4979,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6276,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u103 Z342 103),Z3452,(R Z7364 u99 99),(R u103 Z342 103)⟩,⟨Z1165,(R Z4356 u56 56),Z1165,Z1165⟩,⟨Z1823,Z5546,Z1823,Z1823⟩,⟨Z2522,Z6472,Z2522,Z2522⟩⟩,⟨⟨Z548,Z3670,Z7587,Z548⟩,⟨Z1347,Z4656,Z1347,Z1347⟩,⟨Z1974,Z5968,Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z6600 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z771 u80 80),Z3873,Z7729,(R Z771 u80 80)⟩,⟨(R u84 Z1453 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2186 u108 108),Z6114,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2888,(R Z6809 u99 99),Z2888,Z2888⟩⟩⟩,⟨⟨⟨Z141,Z3259,(R Z7130 u108 108),Z141⟩,⟨(R u29 Z1044 29),Z4132,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1653 u80 80),Z5092,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2411 109),Z6370,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z465,Z3505,Z7501,Z465⟩,⟨Z1197,Z4447,Z1197,Z1197⟩,⟨Z1856,Z5656,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6504,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z569,Z3722,Z7625,Z569⟩,⟨Z1369,(R Z4720 u56 56),Z1369,Z1369⟩,⟨Z2030,(R Z6002 u108 108),Z2030,Z2030⟩,⟨(R Z2781 u126 126),(R Z6634 u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z3973 u8 8) u72 72),(R Z7752 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1486 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),Z6168,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 Z2965 62),Z6845,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z2987 124),(R Z6850 u99 99),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z3979 u8 8) u72 72),Z7767,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,Z6184,Z2244,Z2244⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R u62 Z3267 62),(R Z7156 u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),Z4147,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1658 u80 80),Z5215,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6380,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z478,Z3531,Z7506,Z478⟩,⟨Z1203,Z4468,Z1203,Z1203⟩,⟨(R (R Z1866 u99 99) u108 108),Z5667,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2574,Z6514,Z2574,Z2574⟩⟩,⟨⟨Z574,Z3730,(R Z7636 u108 108),Z574⟩,⟨Z1380,(R (R Z4738 u8 8) u72 72),Z1380,Z1380⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6012,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R Z2786 u126 126),(R Z6648 u108 108),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3033 124),Z6877,(R u65 Z30 65)⟩,⟨Z934,(R (R Z4006 u8 8) u72 72),(R Z7790 u99 99),Z934⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z4859 u8 8) u72 72),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2305 45),Z6214,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,Z7256,(R u65 Z233 65)⟩,⟨Z1116,Z4215,Z1116,Z1116⟩,⟨Z1736,Z5422,Z1736,Z1736⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6414 u99 99),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z502,Z3581,(R Z7534 u99 99),Z502⟩,⟨(R Z1251 u72 72),Z4532,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1934,Z5746,Z1934,Z1934⟩,⟨(R u113 Z2614 113),Z6548,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3773,Z7666,(R Z612 u80 80)⟩,⟨Z1407,(R (R Z4758 u8 8) u72 72),Z1407,Z1407⟩,⟨(R u109 Z2115 109),Z6050,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2828,Z6681,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3093 124),(R Z6975 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),(R (R Z4030 u8 8) u72 72),(R Z7819 u108 108),(R u84 Z1016 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2325 109),Z6252,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3373,Z7318,(R Z294 u72 72)⟩,⟨Z1145,Z4328,Z1145,Z1145⟩,⟨Z1774,Z5472,Z1774,Z1774⟩,⟨(R u113 Z2510 113),Z6450,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z535,Z3635,(R Z7550 u108 108),Z535⟩,⟨Z1322,Z4587,Z1322,Z1322⟩,⟨Z1962,Z5930,Z1962,Z1962⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z6576 u99 99) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z714,Z3830,(R (R Z7698 u99 99) u108 108),Z714⟩,⟨Z1442,(R (R Z4779 u8 8) u72 72),Z1442,Z1442⟩,⟨Z2159,Z6084,Z2159,Z2159⟩,⟨Z2876,Z6763,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u62 (R Z3182 u61 61) 62),Z7082,(R u1 Z101 1)⟩,⟨(R u84 Z1032 84),Z4088,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1604,Z5002,Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z6292,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3471,(R Z7382 u108 108),(R Z347 u72 72)⟩,⟨Z1180,Z4382,Z1180,Z1180⟩,⟨Z1828,Z5603,Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6482,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z557,Z3677,(R Z7597 u99 99),Z557⟩,⟨Z1354,Z4675,Z1354,Z1354⟩,⟨(R u103 Z2011 103),Z5982,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u62 Z2743 62),Z6610,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z778 16),Z3878,(R Z7740 u99 99),(R u16 Z778 16)⟩,⟨(R u124 Z1458 124),(R (R Z4815 u8 8) u72 72),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2198,Z6130,Z2198,Z2198⟩,⟨Z2893,Z6828,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3011,(R Z6854 u99 99),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),(R (R Z3984 u8 8) u72 72),(R Z7773 u99 99),(R Z904 u20 20)⟩,⟨(R u93 Z1495 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2251,Z6192,Z2251,Z2251⟩⟩,⟨⟨(R u84 Z177 84),(R u124 Z3295 124),Z7203,(R u84 Z177 84)⟩,⟨Z1091,Z4172,Z1091,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2442 16),Z6388,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z486,Z3546,Z7514,Z486⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4476,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R Z1870 u108 108),(R Z5694 u56 56),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2578 49),Z6526,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z578 16),Z3737,Z7644,(R u16 Z578 16)⟩,⟨Z1384,(R (R Z4742 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u103 Z2061 103),Z6020,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6656,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨Z35,Z3038,Z6948,Z35⟩,⟨(R Z958 u20 20),(R (R Z4011 u8 8) u72 72),(R Z7798 u108 108),(R Z958 u20 20)⟩,⟨(R u93 Z1527 93),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z6222,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z256,Z3324,(R Z7264 u99 99),Z256⟩,⟨Z1122,Z4231,Z1122,Z1122⟩,⟨Z1751,Z5436,Z1751,Z1751⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6422 u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z506,Z3589,(R Z7538 u99 99),Z506⟩,⟨(R u93 Z1281 93),Z4551,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,Z5768,Z1940,Z1940⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6556,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z3795,(R Z7671 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1411,(R (R Z4763 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,⟨(R u103 Z2832 103),Z6692,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 (R Z3101 u108 108) 124),(R Z6994 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),(R (R (R Z4035 u8 8) u56 56) u72 72),(R Z7826 u108 108),(R u84 Z1020 84)⟩,⟨(R u29 Z1568 29),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2330 45),(R Z6260 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z298,Z3385,Z7342,Z298⟩,⟨Z1149,Z4336,Z1149,Z1149⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨(R u113 Z2515 113),(R Z6458 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z541,Z3644,Z7559,Z541⟩,⟨Z1330,Z4603,Z1330,Z1330⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u84 Z2673 84),(R Z6584 u99 99),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z720 u80 80),Z3854,Z7711,(R Z720 u80 80)⟩,⟨(R u124 Z1446 124),(R (R Z4800 u8 8) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2171,Z6092,Z2171,Z2171⟩,⟨Z2881,Z6778,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3232 u61 61),Z7087,(R u65 Z115 65)⟩,⟨(R u84 Z1036 84),Z4099,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1624,(R Z5008 u56 56),Z1624,Z1624⟩,⟨(R u45 Z2385 45),Z6356,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3493,(R Z7492 u99 99),(R u65 Z434 65)⟩,⟨Z1187,(R Z4408 u56 56),Z1187,Z1187⟩,⟨Z1832,Z5612,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6490,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z562,Z3707,(R Z7605 u108 108),Z562⟩,⟨Z1358,Z4691,Z1358,Z1358⟩,⟨(R u103 Z2023 103),Z5990,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2757 u56 56),Z6620,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z784 16),Z3882,Z7745,(R u16 Z784 16)⟩,⟨(R u29 Z1471 29),(R (R Z4820 u8 8) u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2210,Z6138,Z2210,Z2210⟩,⟨(R u113 Z2928 113),Z6838,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3021 u60 60),Z6862,(R u65 Z22 65)⟩,⟨(R u84 Z920 84),(R (R Z3994 u8 8) u72 72),(R (R Z7778 u99 99) u108 108),(R u84 Z920 84)⟩,⟨(R u93 Z1499 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2264,(R Z6198 u99 99),Z2264,Z2264⟩⟩,⟨⟨(R u84 Z187 84),Z3299,Z7210,(R u84 Z187 84)⟩,⟨Z1101,Z4195,Z1101,Z1101⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5264 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2452,Z6398,Z2452,Z2452⟩⟩,⟨⟨Z492,Z3564,Z7521,Z492⟩,⟨Z1231,(R Z4500 u56 56),Z1231,Z1231⟩,⟨(R u109 Z1905 109),Z5712,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2588 49),Z6532,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3756,Z7650,(R u16 Z582 16)⟩,⟨Z1395,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1395,Z1395⟩,⟨Z2068,Z6026,Z2068,Z2068⟩,⟨Z2817,Z6664,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3079 124),(R Z6952 u108 108),(R u1 Z39 1)⟩,⟨(R u84 Z968 84),(R (R Z4016 u8 8) u72 72),(R Z7802 u108 108),(R u84 Z968 84)⟩,⟨(R u93 Z1532 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z6232,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z269 u8 8),Z3337,(R Z7277 u108 108),(R Z269 u8 8)⟩,⟨Z1133,(R Z4239 u56 56),Z1133,Z1133⟩,⟨Z1755,Z5444,Z1755,Z1755⟩,⟨(R u49 Z2494 49),Z6430,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z510,Z3596,Z7542,Z510⟩,⟨(R u93 Z1293 93),Z4556,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,Z5774,Z1947,Z1947⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6564,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3811,Z7681,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,(R (R Z4770 u8 8) u72 72),Z1419,Z1419⟩,⟨Z2147,(R Z6066 u99 99),Z2147,Z2147⟩,⟨Z2868,Z6708,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),Z7011,(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),(R (R Z4048 u8 8) u72 72),Z7835,(R u84 Z1024 84)⟩,⟨(R u93 Z1582 93),Z4955,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),Z6270,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3427,Z7361,(R (R Z323 u8 8) u39 39)⟩,⟨Z1158,Z4352,Z1158,Z1158⟩,⟨Z1820,(R Z5528 u56 56),Z1820,Z1820⟩,⟨(R u113 Z2519 113),(R Z6466 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z545,Z3651,(R Z7571 u108 108),Z545⟩,⟨Z1341,Z4651,Z1341,Z1341⟩,⟨Z1971,Z5962,Z1971,Z1971⟩,⟨(R u49 Z2687 49),(R Z6592 u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u16 Z729 16),Z3861,(R Z7717 u108 108),(R u16 Z729 16)⟩,⟨(R u84 Z1450 84),(R (R Z4804 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2183 u108 108),Z6102,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2885,(R Z6799 u108 108),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3237 u61 61),Z7113,(R u65 Z126 65)⟩,⟨(R u84 Z1040 84),Z4120,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1641,Z5028,Z1641,Z1641⟩,⟨(R u45 Z2398 45),Z6364,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z455,Z3500,Z7498,Z455⟩,⟨Z1193,Z4428,Z1193,Z1193⟩,⟨Z1836,(R Z5643 u56 56),Z1836,Z1836⟩,⟨(R u113 Z2551 113),(R Z6498 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3716,(R Z7613 u108 108),(R u16 Z566 16)⟩,⟨Z1363,(R Z4696 u56 56),Z1363,Z1363⟩,⟨(R u103 Z2027 103),Z5998,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2772,Z6628,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z793 16),Z3886,(R Z7749 u108 108),(R u16 Z793 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z4826 u8 8) u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2234,Z6150,Z2234,Z2234⟩,⟨Z2942,Z6842,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3029 124),(R Z6866 u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z924 84),(R (R Z4000 u8 8) u72 72),(R Z7782 u99 99),(R u84 Z924 84)⟩,⟨(R u29 Z1503 29),(R (R Z4853 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2268 u60 60),(R Z6206 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3309 124),(R Z7241 u108 108),(R u65 Z221 65)⟩,⟨Z1108,Z4203,Z1108,Z1108⟩,⟨Z1727,Z5302,Z1727,Z1727⟩,⟨Z2456,Z6406,Z2456,Z2456⟩⟩,⟨⟨Z498,Z3574,Z7530,Z498⟩,⟨(R u84 Z1238 84),Z4520,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R u113 Z2602 113),Z6540,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z593,Z3763,(R Z7654 u99 99),Z593⟩,⟨Z1402,(R (R Z4754 u8 8) u72 72),Z1402,Z1402⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u103 Z2821 103),Z6674,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3085 124),Z6956,(R u1 Z43 1)⟩,⟨(R u84 Z972 84),(R (R Z4026 u8 8) u72 72),Z7810,(R u84 Z972 84)⟩,⟨(R u29 Z1554 29),(R (R Z4884 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2321 109),Z6244,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z290,Z3353,(R Z7311 u99 99),Z290⟩,⟨Z1140,Z4316,Z1140,Z1140⟩,⟨Z1761,(R Z5460 u56 56),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z519,Z3619,(R Z7546 u108 108),Z519⟩,⟨Z1311,(R Z4573 u56 56),Z1311,Z1311⟩,⟨Z1954,Z5806,Z1954,Z1954⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6570 u99 99),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z671,Z3820,(R Z7690 u108 108),Z671⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z4774 u8 8) u72 72),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2153,(R Z6076 u108 108),Z2153,Z2153⟩,⟨Z2872,Z6730,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u62 Z3176 62),Z7030,(R u1 Z91 1)⟩,⟨(R u84 Z1028 84),Z4072,Z7848,(R u84 Z1028 84)⟩,⟨(R u93 Z1592 93),Z4981,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6280,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z343,Z3456,(R Z7369 u99 99),Z343⟩,⟨Z1167,Z4367,Z1167,Z1167⟩,⟨Z1824,Z5571,Z1824,Z1824⟩,⟨(R u49 Z2523 49),Z6474,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z550,Z3671,(R Z7588 u99 99),Z550⟩,⟨Z1348,(R Z4659 u56 56),Z1348,Z1348⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z6602 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z772 u80 80),Z3874,Z7731,(R Z772 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2187,Z6116,Z2187,Z2187⟩,⟨Z2889,(R Z6811 u108 108),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3260,Z7136,(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1051 29),Z4134,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1654,Z5093,Z1654,Z1654⟩,⟨(R u109 Z2412 109),Z6372,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z466,Z3506,Z7502,Z466⟩,⟨Z1198,Z4451,Z1198,Z1198⟩,⟨Z1857,Z5657,Z1857,Z1857⟩,⟨(R u113 Z2555 113),(R Z6505 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3724,Z7626,(R u16 Z570 16)⟩,⟨Z1370,(R (R Z4733 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2041,(R Z6004 u108 108),Z2041,Z2041⟩,⟨(R Z2782 u126 126),(R Z6636 u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z3974 u8 8) u72 72),(R Z7753 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1487 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6172,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z2970 u60 60),Z6846,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41504 ok41504)
