import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s38304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 1044920335231418382) (lf 57349)) (node (lf 855780147877691534) (lf 864791188510081078) (lf 140747017977870) (lf 855780147877691534)) (node (lf 61029271330887) (lf 8264916051025648255006) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104127590605) (lf 1135002771931119662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3020136461) (lf 3391869) (lf 891820488761327684) (lf 3020136461)) (node (lf 16711688361) (lf 1144024267454660680) (lf 9002947947960004640806) (lf 16711688361)) (node (lf 135804653068487) (lf 9371909846634584522782) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205973) (lf 900819986267308086) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 237595) (lf 864780749256523806) (lf 1130537662727225452) (lf 237595)) (node (lf 17114325167) (lf 139654620758083) (lf 17114325167) (lf 17114325167)) (node (lf 193520556818520) (lf 7896125290236420390952) (lf 193520556818520) (lf 193520556818520)) (node (lf 1711436586065756268) (lf 7822338331533634011208) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 100617059377319) (lf 94563235029036) (lf 1107994367903711240) (lf 100617059377319)) (node (lf 48933166964745) (lf 7822239228152575868956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927719) (lf 7822338316140471222316) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 85221546491912) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3359067) (lf 138004682096660) (lf 1335435)) (node (lf 3691421747) (lf 1135007172595253302) (lf 8560181040999756775438) (lf 3691421747)) (node (lf 6510223437) (lf 7084360459103108497438) (lf 6510223437) (lf 6510223437)) (node (lf 17114718439) (lf 8264961099116549947444) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046286980775231620) (lf 711654507528044572) (lf 140754334285892) (lf 7527046286980775231620)) (node (lf 1564851) (lf 1135019264605519939) (lf 9076734940747651481668) (lf 1564851)) (node (lf 12765696389844098957338) (lf 8264916056523206393896) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 69826975031351) (lf 1117009268034928694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399830) (lf 1008895937332641822) (lf 936825693675814920) (lf 10551960982613777399830)) (node (lf 1728707) (lf 9371657643955939688476) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 9371909852132142661672) (lf 876611) (lf 876611)) (node (lf 141304358953199) (lf 1117010368754532424) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7046766631) (lf 819750800632234030) (lf 140753058463752) (lf 7046766631)) (node (lf 128107132035269) (lf 8265042150715703230492) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353597059760200) (lf 9298122878036193493036) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3178789) (lf 114359611817992) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 882795697320525860) (lf 13221798021)) (node (lf 134702322573477) (lf 954870336271843392) (lf 1044942872669356052) (lf 134702322573477)) (node (lf 1744981) (lf 864777995108745246) (lf 1744981) (lf 1744981)) (node (lf 1153052362330144976) (lf 1117002670830846004) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 783713206178758790) (lf 900827138327379996) (lf 114359611883600) (lf 783713206178758790)) (node (lf 4094074909) (lf 139651063988302) (lf 1044943972181147718) (lf 4094074909)) (node (lf 15101305045) (lf 7379508369780556333096) (lf 15101305045) (lf 15101305045)) (node (lf 135805995245751) (lf 1117002671636152384) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 123158188507292) (lf 878300894658461736) (lf 1071934784021839880) (lf 123158188507292)) (node (lf 125908377182341) (lf 6641602571436743295004) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 7527082324569524437036) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 1117015866581188684) (lf 17249050873) (lf 17249050873))) (node (node (lf 15772000427) (lf 136351120121902) (lf 882782497342144524) (lf 15772000427)) (node (lf 1679437) (lf 9298113862040845713436) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 7379517380278345973806) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522869) (lf 698136016963354636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 108862792384647) (lf 3211631) (lf 140754334023716) (lf 108862792384647)) (node (lf 12282405033) (lf 918844286085726280) (lf 1153012775078117412) (lf 12282405033)) (node (lf 1098999269653364932) (lf 1117004868377739294) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329415253) (lf 8265105214304626065460) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801122323) (lf 1135014318951071772) (lf 127553751547992) (lf 46732801122323)) (node (lf 4362592287) (lf 136353804476502) (lf 1108015258624950360) (lf 4362592287)) (node (lf 6376054863) (lf 7822284270745919422504) (lf 6376054863) (lf 6376054863)) (node (lf 16712130793) (lf 7896161332227578953792) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413531813) (lf 1134999476013858856) (lf 140748494503944) (lf 99517413531813)) (node (lf 118210990497927) (lf 7895990175650529263644) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 7527136367765052981292) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 1117015867118059604) (lf 3293443) (lf 3293443))) (node (node (lf 1062952877763674276) (lf 954870335466537012) (lf 891789697939456012) (lf 1062952877763674276)) (node (lf 121510062301325) (lf 7527028273677414498334) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 7527172397661583638574) (lf 68726792233005) (lf 68726792233005)) (node (lf 3260741) (lf 1130533258238197772) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 286739) (lf 3457359) (lf 1130534357884059662) (lf 286739)) (node (lf 1071961176664227982) (lf 918834384642531382) (lf 8781388847497343172622) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 6641611579735509680158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298226494919463764140) (lf 9371900848231422787630) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217805837) (lf 3506557) (lf 1130517868833275972) (lf 42334217805837)) (node (lf 516157) (lf 112163272900684) (lf 1153049059096592422) (lf 516157)) (node (lf 135254360342726) (lf 1135043456143425566) (lf 135254360342726) (lf 135254360342726)) (node (lf 9298276040563618513108) (lf 9298059833138968330294) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269907) (lf 900827138461597726) (lf 140754334613612) (lf 1269907)) (node (lf 1581247) (lf 1144052856904466556) (lf 1581247) (lf 1581247)) (node (lf 15101321425) (lf 9371864816135868874792) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719085) (lf 9371864833728054919240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100617059360903) (lf 963864884028997667) (lf 1062963868517138440) (lf 100617059360903)) (node (lf 44535120437257) (lf 7379562406379015110684) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 9371864818334892130348) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 10402037768) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3490139) (lf 108856348991510) (lf 1089541)) (node (lf 16308936883) (lf 900825489529700416) (lf 9002947934765865107470) (lf 16308936883)) (node (lf 15101206733) (lf 1116991674238009374) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452463) (lf 7379562419573154644020) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080497671) (lf 774704902311346204) (lf 108859906261062) (lf 2080497671)) (node (lf 1466539) (lf 116553870327875) (lf 1098986069003272260) (lf 1466539)) (node (lf 2056413) (lf 6715398561528040243240) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 9371909859828724056118) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966579343) (lf 136350045593630) (lf 1107962482066030600) (lf 14966579343)) (node (lf 46734412128261) (lf 6715371533333206204444) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1135043456814514216) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 9371954905720602493000) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57727112224777) (lf 900815593925050414) (lf 7231763265011608305676) (lf 57727112224777)) (node (lf 127556839325892) (lf 918820091125661724) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621353597059530792) (lf 9371954890327439704108) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3309861) (lf 16845045768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 936838892849070116) (lf 1543577607)) (node (lf 1499191) (lf 1008911880586788928) (lf 1108015258624950292) (lf 1499191)) (node (lf 64327403610181) (lf 1116998271307874334) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753462165712) (lf 7896125296833490157620) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 122889) (lf 954852741669879836) (lf 1130531063778312272) (lf 122889)) (node (lf 8389107741) (lf 1008922871206674499) (lf 1153055658313941062) (lf 8389107741)) (node (lf 14832804045) (lf 1116991674909098024) (lf 14832804045) (lf 14832804045)) (node (lf 135805189939383) (lf 7822338327135587500096) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 352291) (lf 878307491728326696) (lf 107756703088648) (lf 352291)) (node (lf 8412670170696942895236) (lf 774704903049543708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 8264952087519248678956) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 136353669611598) (lf 17249050817) (lf 17249050817))) (node (node (lf 8633859947400709554314) (lf 1135014320159031342) (lf 7674584201973245181964) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 9298122869240100470812) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 1116992774823395374) (lf 7449960523) (lf 7449960523)) (node (lf 3391803) (lf 85221546573836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3342703) (lf 936839992360697894) (lf 1006739467)) (node (lf 1581239) (lf 109956397858883) (lf 8560226089090658467876) (lf 1581239)) (node (lf 48934106587159) (lf 963857187447881758) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 1135043457619820596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981046450943836164) (lf 756694358199435294) (lf 138004682096728) (lf 10182981046450943836164)) (node (lf 8523341879) (lf 1135024762163740739) (lf 9076870070726705397868) (lf 8523341879)) (node (lf 6375989279) (lf 9298023796645367906344) (lf 6375989279) (lf 6375989279)) (node (lf 17249018089) (lf 9371900858127027437632) (lf 17249018089) (lf 17249018089))) (node (node (lf 125906229502117) (lf 878297596391964716) (lf 140748628738056) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 9371729701549977747484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 8265006130714777223212) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 1117015867252277334) (lf 3449251) (lf 3449251))) (node (node (lf 1062952877763625100) (lf 1008905279020490804) (lf 936825694213242892) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 8264898036627138740254) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484331) (lf 8265042160611307880494) (lf 16980484331) (lf 16980484331)) (node (lf 3211591) (lf 85221680775182) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 137999715434516) (lf 1204357)) (node (lf 385069) (lf 954870335600754742) (lf 8560036925811680657422) (lf 385069)) (node (lf 44535523156041) (lf 7527055295275178770462) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 9371909855430677545006) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95118293049477) (lf 3408255) (lf 1130531062973005892) (lf 95118293049477)) (node (lf 516123) (lf 954875284275494988) (lf 891820484265033796) (lf 516123)) (node (lf 48934106603593) (lf 6641602578033813061672) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298262528114529304756) (lf 7896125297933001785398) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1279055281468424212) (lf 89620801503262) (lf 140754334679156) (lf 1279055281468424212)) (node (lf 1597507) (lf 6641539521041959993372) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 1134999473396236328) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345000124) (lf 136352864256072) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486285992611741450374) (lf 136352529481772) (lf 140751447654408) (lf 8486285992611741450374)) (node (lf 57730333810761) (lf 7896071240443822080028) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577847527) (lf 136350985207852) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 90170355646472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 138004279394326) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 918839882200670272) (lf 1071934784022446094) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7379517371482252951582) (lf 5839167571) (lf 5839167571)) (node (lf 16040960209) (lf 7896071253637961613364) (lf 16040960209) (lf 16040960209))) (node (node (lf 43433863667727) (lf 878297595318222876) (lf 1130533262130511942) (lf 43433863667727)) (node (lf 2056347) (lf 123151745400899) (lf 1153052359644790852) (lf 2056347)) (node (lf 2056415) (lf 783718699374067752) (lf 2056415) (lf 2056415)) (node (lf 140204444672231) (lf 1135043457754038326) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15100797085) (lf 1135014319085289502) (lf 738668406630367240) (lf 15100797085)) (node (lf 117111747322053) (lf 756690504540028956) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 7379481350381815316524) (lf 1925351) (lf 1925351)) (node (lf 141304359002337) (lf 954875276826361932) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15637749927) (lf 95662746656814) (lf 8707502790911056789516) (lf 15637749927)) (node (lf 5302231115) (lf 9298077833243826683932) (lf 5302231115) (lf 5302231115)) (node (lf 15638257833) (lf 7084360467899201519662) (lf 15638257833) (lf 15638257833)) (node (lf 3260711) (lf 138004547862536) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 1130531060825522212) (lf 2617368583)) (node (lf 11437512784544503578662) (lf 136352327295040) (lf 114355115524118) (lf 11437512784544503578662)) (node (lf 12544308436063486623812) (lf 8265042151815214858270) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896691) (lf 9371864822732938641460) (lf 16577896691) (lf 16577896691))) (node (node (lf 663565) (lf 1008895937198424092) (lf 1130534362313244752) (lf 663565)) (node (lf 16980091061) (lf 136353669611587) (lf 1098992666073038928) (lf 16980091061)) (node (lf 14832738461) (lf 7527091329569755938856) (lf 14832738461) (lf 14832738461)) (node (lf 9150697582724241866934) (lf 9298077853035035983936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 92369916117032) (lf 114354578178056) (lf 1400995)) (node (lf 43435608825863) (lf 9297933718055750565916) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852630117) (lf 7084369473998944649260) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 136353803845710) (lf 17248821441) (lf 17248821441))) (node (node (lf 3020201997) (lf 878301994975412276) (lf 8560036924712169029644) (lf 3020201997)) (node (lf 12249124497688531386380) (lf 1144050655263965212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040943819) (lf 7527136368864564609070) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 1130511268005314572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476787339) (lf 3162487) (lf 1130531060959739942) (lf 11476787339)) (node (lf 2039991) (lf 963880284506996808) (lf 9076734923155465437220) (lf 2039991)) (node (lf 65426781003847) (lf 1144001175227056158) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641320661) (lf 7527136373262611120182) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 47832447049751) (lf 878296495940796446) (lf 17180876888) (lf 47832447049751)) (node (lf 12953575607) (lf 1135030262339436640) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 7822320299542938452008) (lf 15101321375) (lf 15101321375)) (node (lf 1040507) (lf 9371909865326282195008) (lf 1040507) (lf 1040507))) (node (node (lf 8412490009117514285188) (lf 878307491996762156) (lf 1044942872669356040) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 7527082315773431414812) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074085041038983332) (lf 7527172396562072010796) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 1144050659156279382) (lf 3383707) (lf 3383707))) (node (node (lf 7449468967) (lf 136351521988660) (lf 9076734909961325903884) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 6641602572536254922782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 918829986730311726) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 1130494775464869902) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 138002668584980) (lf 1204359)) (node (lf 4362444841) (lf 1008913531129298998) (lf 882783598196326414) (lf 4362444841)) (node (lf 5436465225) (lf 1116988375703076894) (lf 5436465225) (lf 5436465225)) (node (lf 13503584176538450182190) (lf 1135043457217167406) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 774704907278172292) (lf 3539327) (lf 1130537660042870852) (lf 774704907278172292)) (node (lf 1548467) (lf 1008918473160097859) (lf 936856480538820676) (lf 1548467)) (node (lf 1549291054346977352) (lf 7527046293573482151976) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826975260727) (lf 9371864823832450269238) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 990895282651873420) (lf 954849988058832926) (lf 76967290437640) (lf 990895282651873420)) (node (lf 680003) (lf 7822131141761518780444) (lf 680003) (lf 680003)) (node (lf 827459) (lf 9371900844932887904296) (lf 827459) (lf 827459)) (node (lf 14093884496544902529118) (lf 8265096218100487585864) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782949) (lf 1144008871808360492) (lf 134148203937800) (lf 2751782949)) (node (lf 99135164195684672269221896) (lf 9371810766343270563868) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 1117009267363840044) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 107762541953032) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 138005219033110) (lf 4630683653)) (node (lf 64324987297813) (lf 105558351306816) (lf 1153055654555844622) (lf 64324987297813)) (node (lf 16309215443) (lf 9297978755151535980574) (lf 16309215443) (lf 16309215443)) (node (lf 17248919785) (lf 9371810779537410097204) (lf 17248919785) (lf 17248919785))) (node (node (lf 86871016292486) (lf 864780749122306076) (lf 1130538759688732742) (lf 86871016292486)) (node (lf 4362575917) (lf 138549404860494) (lf 8707800060372300988486) (lf 4362575917)) (node (lf 1728667) (lf 1116988376374165544) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 900825483825446976) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1581213) (lf 774711505823563816) (lf 936826793187459080) (lf 1581213)) (node (lf 117111478853765) (lf 1116985077033926684) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 8264925065921484406828) (lf 1990891) (lf 1990891)) (node (lf 141304358969537) (lf 1144026463994495052) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3154485291) (lf 963865983540813870) (lf 882782497342128140) (lf 3154485291)) (node (lf 15772262603) (lf 136349911466012) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 8264952088618760306734) (lf 15638241449) (lf 15638241449)) (node (lf 3244331) (lf 138005219033096) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 1130538757407031332) (lf 4765048839)) (node (lf 16577388711) (lf 1135014321366990912) (lf 1108015258624950294) (lf 16577388711)) (node (lf 1098999269653364932) (lf 918821190637289502) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 1135006070466002996) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 136349911375900) (lf 1130538760359821392) (lf 1543675923)) (node (lf 9298023808193998979228) (lf 1144030864524427348) (lf 1153049061915164752) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 9371765736944066543656) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 1008911876090347584) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078338053) (lf 1008898686447255592) (lf 891802890870751240) (lf 29140078338053)) (node (lf 98530627489893313900199942) (lf 7084333436405832597532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 7822239236948668891180) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 138555109113934) (lf 3195139) (lf 3195139))) (node (node (lf 95119232770189) (lf 900827139937992756) (lf 882782498684698636) (lf 95119232770189)) (node (lf 130305886871749) (lf 6641584558137745408030) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 8265006131814288850990) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522881) (lf 85221547114508) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1946263563) (lf 3449251) (lf 1130537658029604902) (lf 1946263563)) (node (lf 1482921) (lf 136352864206915) (lf 1153049058962374692) (lf 1482921)) (node (lf 103367511432038939215151174) (lf 9371900839435329765406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706483601589) (lf 8265006136212335362102) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10256777044239291965458) (lf 810737553727979550) (lf 1130537662458789992) (lf 10256777044239291965458)) (node (lf 12819292335) (lf 138555109433468) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621446814) (lf 9298059825442386935848) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2089211) (lf 1135043458425126976) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 900827139401121836) (lf 936857579513495560) (lf 30239724216359)) (node (lf 48933703852103) (lf 9371756723147742019612) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 1117002670293975084) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 9372081019704308629600) (lf 3326217) (lf 3326217))) (node (node (lf 131403384971431) (lf 1144013272338382900) (lf 1153049057351761932) (lf 131403384971431)) (node (lf 44535523106831) (lf 7527046288075924013086) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676909) (lf 9371864819434403758126) (lf 15906676909) (lf 15906676909)) (node (lf 3293515) (lf 891790799799894030) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3539277) (lf 1130531059349127182) (lf 155653)) (node (lf 1071961176664260774) (lf 878307492667850806) (lf 936826793187524622) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 1116987276191432734) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1144009971320078382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5167620109) (lf 3416479) (lf 891820486613844036) (lf 5167620109)) (node (lf 2040001) (lf 1144024264971190339) (lf 1153035864956862502) (lf 2040001)) (node (lf 1108007568553951430) (lf 1117015863494180894) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 7896107283534492270646) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 864777994370547742) (lf 1108015261108060268) (lf 253979)) (node (lf 17114325151) (lf 139654621323390) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818512) (lf 8265060171711282511912) (lf 193520556818512) (lf 193520556818512)) (node (lf 14020088513050675347516) (lf 8265060189303468556360) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 96218610196615) (lf 107213927071788) (lf 140750776483848) (lf 96218610196615)) (node (lf 57729259986953) (lf 1116992773615435804) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 7896125292435443646508) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 137998104625160) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597579) (lf 3391835) (lf 138005084798996) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 1135007169977540662) (lf 9076689875064563744782) (lf 92487031301390908245950482)) (node (lf 6510223433) (lf 7379508364282998194206) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 1116992775226048564) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828892453707908) (lf 878288799225069596) (lf 936857584546742342) (lf 918828892453707908)) (node (lf 1564843) (lf 1144026466477916236) (lf 1153035866970128452) (lf 1564843)) (node (lf 1827037) (lf 1116987276862521384) (lf 1827037) (lf 1827037)) (node (lf 65427854778423) (lf 9298113876334496874550) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10551960982613777399822) (lf 1008893184392585246) (lf 76971719622664) (lf 10551960982613777399822)) (node (lf 1613893) (lf 6346436651858344083484) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1117015864165269544) (lf 942147) (lf 942147)) (node (lf 9445881521099734106334) (lf 9371909869724328706120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57727112241161) (lf 864786796906020910) (lf 1108015258624950280) (lf 57727112241161)) (node (lf 1044949476249747652) (lf 1117002669220233244) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059760168) (lf 9371909854331165917228) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3195173) (lf 138002668584968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 107763146522757) (lf 3309923) (lf 1130511269615927332) (lf 107763146522757)) (node (lf 12685058213) (lf 963875879145439267) (lf 140751447654420) (lf 12685058213)) (node (lf 48933972369429) (lf 7822284265248361283614) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753462198504) (lf 9298059832039456702516) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1006739465) (lf 918820090991370268) (lf 114357464399952) (lf 1006739465)) (node (lf 8389107765) (lf 963886874261880899) (lf 140750776631366) (lf 8389107765)) (node (lf 15101305037) (lf 810740297138339880) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323415) (lf 9298059838636526469184) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1335331) (lf 819747502097350696) (lf 1098956382188716040) (lf 1335331)) (node (lf 8412670172896167502018) (lf 6715389547731715719196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 810742496161595436) (lf 1597603) (lf 1597603)) (node (lf 141304224751841) (lf 1135043459230433356) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745452171) (lf 136352529498158) (lf 76971719704588) (lf 11745452171)) (node (lf 59928551710733) (lf 9371900838335818137628) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 7527091332868290822190) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359031) (lf 85221546557452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751537159) (lf 3244399) (lf 1130511269750145062) (lf 2751537159)) (node (lf 1499317) (lf 918844280247222339) (lf 7674728330355460833316) (lf 1499317)) (node (lf 134155184283844) (lf 9298077834343338311710) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727329415221) (lf 1117010367412355124) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465157) (lf 1144003926019784732) (lf 138004279394392) (lf 29139004465157)) (node (lf 8523358271) (lf 136353803845699) (lf 140753863868504) (lf 8523358271)) (node (lf 8523604055) (lf 7896071247040891846696) (lf 8523604055) (lf 8523604055)) (node (lf 141303956283625) (lf 8265096213702441074752) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95119098552453) (lf 1135014319756378152) (lf 936839987327189000) (lf 95119098552453)) (node (lf 127008023044231) (lf 8264925057125391384604) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 864785691690139692) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 1135043459767304276) (lf 3326211) (lf 3326211))) (node (node (lf 1062944631225090188) (lf 963869282075697204) (lf 8560181039900245147660) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 756691604051656734) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 900815588220796974) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3293509) (lf 1130534357749841932) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 1130537656418992142) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 100060793167926) (lf 1153011674090078222) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 6715398556030482104350) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8265105211006091182126) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 3539325) (lf 107762542116932) (lf 95118293049483)) (node (lf 499763) (lf 954875276826345507) (lf 9076861025044543668262) (lf 499763)) (node (lf 135254830145734) (lf 1144050655398182942) (lf 135254830145734) (lf 135254830145734)) (node (lf 9298276040563618513076) (lf 9371846809433940754486) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269899) (lf 918823944785068062) (lf 1130537662861443182) (lf 1269899)) (node (lf 17248559295) (lf 6198817663272125448220) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 963862685006020648) (lf 17248821471) (lf 17248821471)) (node (lf 139104664527037) (lf 954873077803106376) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005875364007) (lf 1008900885470511148) (lf 1071971067906097160) (lf 127005875364007)) (node (lf 57730333745221) (lf 7527136358968959959068) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 954857684640317484) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 16844488712) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539291) (lf 138001997414422) (lf 1409359877)) (node (lf 12282388627) (lf 900825483422752832) (lf 9076734911060837531662) (lf 12282388627)) (node (lf 15101206729) (lf 9297969747952281223198) (lf 15101206729) (lf 15101206729)) (node (lf 1144045712696983726) (lf 7527136372163099492404) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154370575) (lf 878296495806578716) (lf 138001997561926) (lf 3154370575)) (node (lf 2056371) (lf 117658683621454) (lf 140750642413636) (lf 2056371)) (node (lf 1810587) (lf 7084333443002902364200) (lf 1810587) (lf 1810587)) (node (lf 140204444672243) (lf 1117015865104793654) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 999903581552459918) (lf 136352529367070) (lf 140746883694600) (lf 999903581552459918)) (node (lf 97926681115943860034904130) (lf 7084306414808068325404) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1144050656069271592) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 1135043458961997896) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046766601) (lf 918829992434565166) (lf 7305550241306580729868) (lf 7046766601)) (node (lf 127557309112518) (lf 7822338307344378200092) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621353596925313064) (lf 1135043457082949676) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3326245) (lf 127553751547912) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 1130517866685792292) (lf 2617319431)) (node (lf 34638307581975) (lf 1008911876090257472) (lf 140753863868436) (lf 34638307581975)) (node (lf 48933972254741) (lf 9298023791147809767454) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753327947984) (lf 8265060178308352278580) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 663567) (lf 954848888547205148) (lf 1062963871671484496) (lf 663567)) (node (lf 12953559213) (lf 1008922877850550356) (lf 1044949469739286608) (lf 12953559213)) (node (lf 16980353237) (lf 9297969753449839362088) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968363734) (lf 7896125303430559924288) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 417827) (lf 900812295390167080) (lf 114354578161672) (lf 417827)) (node (lf 8412670172895966150788) (lf 7822194192156302082076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 1116991675177533484) (lf 7852597349) (lf 7852597349)) (node (lf 141304224555201) (lf 1135023662652096590) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1417261) (lf 1144009973803499566) (lf 7231871351402665394188) (lf 1417261)) (node (lf 59928551661581) (lf 9371909845535072895004) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 9297978763947629002798) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 1130493675819008012) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 1130517866820010022) (lf 5033287691)) (node (lf 16711688375) (lf 109964249645128) (lf 8707800041680603316260) (lf 16711688375)) (node (lf 65426915254343) (lf 1008893184392675358) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 1144050656874577972) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981059645083369476) (lf 878294296917508126) (lf 138005084799064) (lf 10182981059645083369476)) (node (lf 4228243487) (lf 1144031966183538774) (lf 1153056760375722092) (lf 4228243487)) (node (lf 8523603999) (lf 9371810772940340330536) (lf 8523603999) (lf 8523603999)) (node (lf 1153058410315284712) (lf 8265105220901695832128) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 125905692565637) (lf 810742501865848876) (lf 891820483057057800) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 6715425576528734748700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 1116998272247398444) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 9298167937122211463254) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 1008913530995081268) (lf 8560226075896518934540) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1116985077168144414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 1117002670428192814) (lf 15906726093) (lf 15906726093)) (node (lf 3227975) (lf 738675560569667598) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 137999849668628) (lf 1335429)) (node (lf 4362461225) (lf 963870381587324982) (lf 1153012773601722382) (lf 4362461225)) (node (lf 53331750412365) (lf 783713201815928862) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291503) (lf 1117015864567922734) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112710479093893) (lf 3441023) (lf 1062957274601717828) (lf 112710479093893)) (node (lf 1007679) (lf 963882476215304259) (lf 8560181070686570725444) (lf 1007679)) (node (lf 53332287348809) (lf 6715389554328785485864) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040562678857908) (lf 8265060179407863906358) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279055281468424204) (lf 86866653634590) (lf 140754334695542) (lf 1279055281468424204)) (node (lf 565315) (lf 6715326497336932417564) (lf 565315) (lf 565315)) (node (lf 1153045214564942032) (lf 1144006672785195048) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 1135017065582280776) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322021408760414342) (lf 1135001675037114412) (lf 127550328864776) (lf 8486322021408760414342)) (node (lf 48933703852041) (lf 8265006121918684200988) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1135001672419491884) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 137999715434504) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 129752774836246) (lf 2483134469)) (node (lf 1482805) (lf 918841539252813888) (lf 1098956382189322254) (lf 1482805)) (node (lf 14430150867) (lf 7527091324072197799966) (lf 14430150867) (lf 14430150867)) (node (lf 17248936169) (lf 8265006135112823734324) (lf 17248936169) (lf 17248936169))) (node (node (lf 96217938911371) (lf 819744752848519196) (lf 1071965573368102982) (lf 96217938911371)) (node (lf 9224227824150015983770) (lf 123158389325902) (lf 1153055658179723332) (lf 9224227824150015983770)) (node (lf 1826971) (lf 7822203205952626606120) (lf 1826971) (lf 1826971)) (node (lf 140204444672215) (lf 1144050657008795702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1581215) (lf 1144003926154002462) (lf 747675606019325960) (lf 1581215)) (node (lf 125907840344261) (lf 7822176177757792567324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7527055302971760164908) (lf 1990887) (lf 1990887)) (node (lf 141304359002305) (lf 963882476215320652) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15637749925) (lf 107214061289518) (lf 1152999579327774732) (lf 15637749925)) (node (lf 7181295691) (lf 9371864809538799108124) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 7379508373079091216430) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 130852286480392) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 1130533259848810532) (lf 4764852231)) (node (lf 11437512784544503578646) (lf 136352529645632) (lf 1098992666072973334) (lf 11437512784544503578646)) (node (lf 12544308436063486623764) (lf 1117002669354450974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662547) (lf 954862082686828596) (lf 16443662547) (lf 16443662547))) (node (node (lf 663561) (lf 1008892084880957468) (lf 1098992666072973339) (lf 663561)) (node (lf 12684992669) (lf 136353670520916) (lf 1107999865461997648) (lf 12684992669)) (node (lf 16980353181) (lf 7822239234749645635624) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957162926262) (lf 9371864829330008408128) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1466531) (lf 107213658636328) (lf 5905760264) (lf 1466531)) (node (lf 56630687948871) (lf 9371720694350722990108) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 7379517379178834346028) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171569856) (lf 1144031961552699470) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7315234853) (lf 864790095440904244) (lf 8707610877302113878028) (lf 7315234853)) (node (lf 12249124496039062568972) (lf 9372080982320913285148) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 864786791201767470) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 891797947766325260) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3228023) (lf 1062940781927301158) (lf 13624270987)) (node (lf 12953493673) (lf 1008916274136809539) (lf 1153035864822644772) (lf 12953493673)) (node (lf 47834326425623) (lf 8265096195010743402526) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320629) (lf 864791189248278582) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832446984199) (lf 783715955963707422) (lf 17181925464) (lf 47832446984199)) (node (lf 12953575599) (lf 1135030259721961539) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 7896107275837910876200) (lf 17114587351) (lf 17114587351)) (node (lf 1007731) (lf 1117015865775882304) (lf 1007731) (lf 1007731))) (node (node (lf 8412526037914533249156) (lf 900814488306286627) (lf 1098986069003108360) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 810733700068573212) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 900814488709169196) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 9372081014206750490710) (lf 3178761) (lf 3178761))) (node (node (lf 7449468943) (lf 1135006073083625524) (lf 1153035863212032012) (lf 7449468943)) (node (lf 8707854107422429315212) (lf 6715389548831227346974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 7822338317239982850094) (lf 130307900154029) (lf 130307900154029)) (node (lf 3457353) (lf 882790748645785614) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 16845045780) (lf 1335431)) (node (lf 368681) (lf 136351656099875) (lf 8560172033800502018062) (lf 368681)) (node (lf 6510223439) (lf 9297942726354516951070) (lf 6510223439) (lf 6510223439)) (node (lf 13503516619794991923246) (lf 1144050656471924782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 918820095354028164) (lf 107214463729699) (lf 1130538759554515012) (lf 918820095354028164)) (node (lf 1548459) (lf 1008918479804039244) (lf 8560226106682844512324) (lf 1548459)) (node (lf 1549291054346960968) (lf 774711500119310376) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 65428660084791) (lf 1008906378532208694) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1302559) (lf 954870333990141982) (lf 747674506507681800) (lf 1302559)) (node (lf 1614019) (lf 7895918118056491204636) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 8265105207707556298792) (lf 827427) (lf 827427)) (node (lf 14093884496544902398014) (lf 1117009269242888264) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 22542605918217) (lf 1144021519279570988) (lf 135247849783304) (lf 22542605918217)) (node (lf 114912455614661) (lf 7527172387765978988572) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 9371900847131911159852) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 138001863180296) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 17181925398) (lf 4630814725)) (node (lf 11363716799950764785700) (lf 107215269249088) (lf 1153056754067488782) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 9371765731446508404766) (lf 14430134419) (lf 14430134419)) (node (lf 15906709713) (lf 7527172400960118521908) (lf 15906709713) (lf 15906709713))) (node (node (lf 95667109314694) (lf 864776894858919964) (lf 140750777180230) (lf 95667109314694)) (node (lf 4362575901) (lf 138546787237955) (lf 9002947965552190685254) (lf 4362575901)) (node (lf 2056395) (lf 9297942731852075089960) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 7822320312737077985344) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843357) (lf 783718705078321192) (lf 78071231266824) (lf 1843357)) (node (lf 125907571875973) (lf 9297915703657241051164) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 1116988376642601004) (lf 1925315) (lf 1925315)) (node (lf 17249067233) (lf 1117009269511323724) (lf 17249067233) (lf 17249067233))) (node (node (lf 90068884478223274941366282) (lf 1008901984982138926) (lf 936825693675880460) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 1134992876326469660) (lf 13758980235) (lf 13758980235)) (node (lf 16712016073) (lf 1116991675311751214) (lf 16712016073) (lf 16712016073)) (node (lf 3195187) (lf 17181138952) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3309933) (lf 140748494503963) (lf 11208351879)) (node (lf 135801968418983) (lf 1144019866924613667) (lf 140753863868438) (lf 135801968418983)) (node (lf 120960574963908) (lf 7822338308443889827870) (lf 120960574963908) (lf 120960574963908)) (node (lf 16309182643) (lf 1144013269854961716) (lf 16309182643) (lf 16309182643))) (node (node (lf 115460667555987) (lf 136352529350684) (lf 140751448268880) (lf 115460667555987)) (node (lf 1564735) (lf 1144030862041055299) (lf 9076861048134287851600) (lf 1564735)) (node (lf 6510338127) (lf 7379562412976084877352) (lf 6510338127) (lf 6510338127)) (node (lf 16712130805) (lf 136352327385152) (lf 16712130805) (lf 16712130805))) (node (node (lf 88255274378863047984037892) (lf 136350716461091) (lf 936838887815544840) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 7527055294175667142684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 8264961094718503436332) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 139654620758094) (lf 3219847) (lf 3219847))) (node (node (lf 103915460010125) (lf 98966985883700) (lf 8560172032700990390284) (lf 103915460010125)) (node (lf 112713566560397) (lf 6715371534432717832222) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 1116998272381616174) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 137998105247756) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3020005387) (lf 3187075) (lf 1130538757541249062) (lf 3020005387)) (node (lf 16711590057) (lf 136352865214536) (lf 9076861023945032040484) (lf 16711590057)) (node (lf 103366625961301253300994070) (lf 8265105202209998159902) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 1116998272918487094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10256777044238822162438) (lf 810734798842003486) (lf 1130538761970434152) (lf 10256777044238822162438)) (node (lf 12819292319) (lf 138555109113923) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 9371846801737359360040) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 1144050657679884352) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952419553314) (lf 918828892922937388) (lf 108857557303304) (lf 88859811120685952419553314)) (node (lf 57729796874311) (lf 7084369465202851627036) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 9298059827641410191404) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 1144052860461236348) (lf 3375377) (lf 3375377))) (node (node (lf 131403384971407) (lf 1144013269854871604) (lf 9076861010750892507148) (lf 131403384971407)) (node (lf 61028331806735) (lf 774706002561171486) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484301) (lf 954858784151945262) (lf 16980484301) (lf 16980484301)) (node (lf 3375437) (lf 936833944174329870) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 1062934733740933134) (lf 286725)) (node (lf 1071952929991475342) (lf 900827140072210486) (lf 6125057700878335901710) (lf 1071952929991475342)) (node (lf 100949364644900102929465414) (lf 9297933719155262193694) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 1117009267498057774) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167751181) (lf 3441021) (lf 1130512371275055172) (lf 5167751181)) (node (lf 2039977) (lf 1144024269602144328) (lf 1044926379995103270) (lf 2039977)) (node (lf 122060220809414) (lf 9298167906335885885470) (lf 122060220809414) (lf 122060220809414)) (node (lf 139104664461493) (lf 8265042165009354391606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 878307491057238046) (lf 1130538762238869612) (lf 1286299)) (node (lf 1581121) (lf 1144052854756982908) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 1117004869048827944) (lf 193520556769360) (lf 193520556769360)) (node (lf 1711436586065756220) (lf 1117004871196311624) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 127005338443943) (lf 954857689941966892) (lf 114355115524104) (lf 127005338443943)) (node (lf 48933703852101) (lf 9297978754052024352796) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798631) (lf 8265060173910305767468) (lf 7986798631) (lf 7986798631)) (node (lf 3162391) (lf 85221680726024) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3440987) (lf 17181925396) (lf 1597587)) (node (lf 12282405043) (lf 1144014371850010678) (lf 936826793724870670) (lf 12282405043)) (node (lf 123709085556937) (lf 7527082316872943042590) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718383) (lf 9297978767246163886132) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1130517868967493702) (lf 1171471)) (node (lf 1564827) (lf 1144026463994478659) (lf 1044942872669519940) (lf 1564827)) (node (lf 1810643) (lf 9371720700947792756776) (lf 1810643) (lf 1810643)) (node (lf 13798732086116386390102) (lf 9371900852629469298742) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86441664369572064459407374) (lf 136350045331486) (lf 1044912086343319560) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 6420223628153316507676) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 9298167911833444024360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106302) (lf 1117015866312753224) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2751766537) (lf 864786790463569966) (lf 140753863868424) (lf 2751766537)) (node (lf 114362699792580) (lf 9298059818845317169180) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282128667113555558440) (lf 1117015864433705004) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227941) (lf 10402594824) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3342691) (lf 891802896575283236) (lf 1105927)) (node (lf 16443154597) (lf 963875879145463872) (lf 127550328864788) (lf 16443154597)) (node (lf 46734814781461) (lf 7896071241543333707806) (lf 46734814781461) (lf 46734814781461)) (node (lf 130857723298000) (lf 9371846808334429126708) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 122893) (lf 85767142006812) (lf 138002668650576) (lf 122893)) (node (lf 4094009373) (lf 963886881576763476) (lf 1153049061244076102) (lf 4094009373)) (node (lf 16980386013) (lf 7822230227550390878248) (lf 16980386013) (lf 16980386013)) (node (lf 140204310323383) (lf 9371846814931498893376) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 303139) (lf 878301994170105896) (lf 1107963581577674760) (lf 303139)) (node (lf 7822338331541218279556) (lf 7084324429206577840156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 7822230229749414133804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224751809) (lf 1144050658485190732) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15772016811) (lf 1135002774548742190) (lf 1044912086343401484) (lf 15772016811)) (node (lf 59928820162629) (lf 8265105201110486532124) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 819750794927980590) (lf 7449976939) (lf 7449976939)) (node (lf 3424567) (lf 76974068498444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3285391) (lf 891803996086911014) (lf 4899282953)) (node (lf 16711606453) (lf 918844288233209928) (lf 7674737337554715590692) (lf 16711606453)) (node (lf 1761367) (lf 9371864810638310735902) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 9298122882434240004148) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46732801187861) (lf 1144000075715338268) (lf 129752774836312) (lf 46732801187861)) (node (lf 4228309039) (lf 136353804738646) (lf 9076861061328427384936) (lf 4228309039)) (node (lf 6376054815) (lf 8265006128515753967656) (lf 6376054815) (lf 6376054815)) (node (lf 17249018101) (lf 1117009268706017344) (lf 17249018101) (lf 17249018101))) (node (node (lf 125905692598437) (lf 1144006675268616232) (lf 91265370996744) (lf 125905692598437)) (node (lf 1035945575462789314) (lf 1116988375568859164) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 7822284272944942678060) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 1144050659022061652) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763674252) (lf 963877534721294388) (lf 8707754992490189996044) (lf 1062952877763674252)) (node (lf 130306960629957) (lf 7822176178857304195102) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845393964) (lf 7822320302841473335342) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342661) (lf 1130537656284774412) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 140747891392526) (lf 1106053)) (node (lf 3154485289) (lf 954863187500105782) (lf 7674593210272011567118) (lf 3154485289)) (node (lf 100949364644899552838074382) (lf 7084333437505344225310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438324303) (lf 1117010367009701934) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093899) (lf 3359103) (lf 107760394633284) (lf 112710479093899)) (node (lf 499739) (lf 954875282128011340) (lf 1153055656166457382) (lf 499739)) (node (lf 1108007568553951430) (lf 9372080983420424912926) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040563618382004) (lf 918834384776822838) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286173) (lf 918821190502998046) (lf 1130538762373087342) (lf 1286173)) (node (lf 1581245) (lf 6346391615862070296604) (lf 1581245) (lf 1581245)) (node (lf 15101305041) (lf 1008898681950814248) (lf 15101305041) (lf 15101305041)) (node (lf 9445872513900345131228) (lf 963880277192065096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005338427527) (lf 1008900880973979692) (lf 1098992666072973320) (lf 127005338427527)) (node (lf 48933166948361) (lf 864776895597117468) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 963864884029276204) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 10402054152) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 138002668584982) (lf 2483101701)) (node (lf 16308953267) (lf 900827140743299136) (lf 1153035863346249742) (lf 16308953267)) (node (lf 123159329734856) (lf 9371756724247253647390) (lf 123159329734856) (lf 123159329734856)) (node (lf 16040960233) (lf 864790089736650804) (lf 16040960233) (lf 16040960233))) (node (node (lf 5301854223) (lf 783715955829489692) (lf 1130531063107223622) (lf 5301854223)) (node (lf 1400987) (lf 117653516173379) (lf 1153049061109858372) (lf 1400987)) (node (lf 1827027) (lf 7379481348182792060968) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 9298167919530025418806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302685) (lf 1134996726899245086) (lf 78066667864072) (lf 1302685)) (node (lf 97926681079912863791333380) (lf 7379454319987958022172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 9372080988917983051816) (lf 1876163) (lf 1876163)) (node (lf 141304359002361) (lf 1144050658216755272) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11342766245) (lf 918829986596020270) (lf 7674485122781442850828) (lf 11342766245)) (node (lf 127557309112516) (lf 7896125283639350624284) (lf 127557309112516) (lf 127557309112516)) (node (lf 16712016103) (lf 1144050656337707052) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 138004279394312) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 137999715860516) (lf 4764803079)) (node (lf 65424633159703) (lf 136352327270435) (lf 936838887815544854) (lf 65424633159703)) (node (lf 64327403610133) (lf 9371810767442782191646) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 1117004869854134324) (lf 1990771) (lf 1990771))) (node (node (lf 106505) (lf 963856087936163868) (lf 1130533262801600592) (lf 106505)) (node (lf 16980123837) (lf 136353669611555) (lf 1062963868517204048) (lf 16980123837)) (node (lf 14832803997) (lf 9371756729744811786280) (lf 14832803997) (lf 14832803997)) (node (lf 9372063017957968363702) (lf 8265060184905422045248) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1351843) (lf 900827139132686376) (lf 5905743880) (lf 1351843)) (node (lf 1630279) (lf 7895981168451274506268) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9297969755648862617644) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 1144030862041055310) (lf 17249018081) (lf 17249018081))) (node (node (lf 3020251173) (lf 1144021519413788718) (lf 7305658327697637818380) (lf 3020251173)) (node (lf 12249124497688531386436) (lf 1117015863359963164) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726091) (lf 9371765740242601426990) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 747682759690207244) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3195253) (lf 137999850078246) (lf 9597722763)) (node (lf 1499305) (lf 954873085252239432) (lf 8781587017975575740452) (lf 1499305)) (node (lf 48934106488855) (lf 136350045683742) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 9372080995515052818484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47830836371475) (lf 774708756708950046) (lf 138005219033176) (lf 47830836371475)) (node (lf 8523341871) (lf 136354475016259) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 7527172394363048755240) (lf 15101321431) (lf 15101321431)) (node (lf 2056315) (lf 1117010368217661504) (lf 2056315) (lf 2056315))) (node (node (lf 125906229436549) (lf 819749701120606252) (lf 936856480001851400) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 7084360458003596869660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9298023798844391161900) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 9371954913417183887446) (lf 3514795) (lf 3514795))) (node (node (lf 7449468971) (lf 136351521865763) (lf 8707800028486463782924) (lf 7449468971)) (node (lf 8117504253868195217548) (lf 9371702681051725103134) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 9298059828740921819182) (lf 15906726061) (lf 15906726061)) (node (lf 3260743) (lf 1130493675953225742) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 107762541953044) (lf 1597573)) (node (lf 385065) (lf 1008906383028650038) (lf 7305793436785970806798) (lf 385065)) (node (lf 5436465229) (lf 7822203200455068467230) (lf 5436465229) (lf 5436465229)) (node (lf 61029808201775) (lf 9298167915131978907694) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 112711552835717) (lf 3473791) (lf 1130533261996294212) (lf 112711552835717)) (node (lf 94905178124558540946620442) (lf 963882483530252364) (lf 9002902928456405270596) (lf 94905178124558540946620442)) (node (lf 53332287332425) (lf 7084324435803647606824) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 1117004869988352054) (lf 2023543) (lf 2023543))) (node (node (lf 10478020865789331144716) (lf 107212987547678) (lf 639588113840177160) (lf 10478020865789331144716)) (node (lf 581699) (lf 7084261378811794538524) (lf 581699) (lf 581699)) (node (lf 843877) (lf 8265096200508301541416) (lf 843877) (lf 843877)) (node (lf 9335178535360133824700) (lf 1144024264971239496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707295297670) (lf 1144008871808172067) (lf 129749620555784) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1116998271173656604) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1144008871808450604) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 91269867290632) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 138004547862550) (lf 4630618117)) (node (lf 64324987412517) (lf 105558351282211) (lf 140747018534926) (lf 64324987412517)) (node (lf 16309199059) (lf 8264961087021922041886) (lf 16309199059) (lf 16309199059)) (node (lf 16040927441) (lf 1116998272784269364) (lf 16040927441) (lf 16040927441))) (node (node (lf 96217938911367) (lf 819740898585133084) (lf 1130534361642156102) (lf 96217938911367)) (node (lf 1548349) (lf 16643637315) (lf 936857580050448454) (lf 1548349)) (node (lf 1728715) (lf 7895990182247599030312) (lf 1728715) (lf 1728715)) (node (lf 140204444672183) (lf 9372080996614564446262) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1843359) (lf 1144001175226966046) (lf 882783596853706760) (lf 1843359)) (node (lf 112713432342661) (lf 7895963154052764991516) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 7822203208151649861676) (lf 1892547) (lf 1892547)) (node (lf 17249067257) (lf 136353132691532) (lf 17249067257) (lf 17249067257))) (node (node (lf 127554691580068) (lf 954858789453594670) (lf 76967290503180) (lf 127554691580068)) (node (lf 5302214667) (lf 954848888547295260) (lf 5302214667) (lf 5302214667)) (node (lf 16712016101) (lf 7527082325669036064814) (lf 16712016101) (lf 16712016101)) (node (lf 3326247) (lf 138004682096648) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 1130534359360454692) (lf 2617434119)) (node (lf 12282388647) (lf 1135012670153392192) (lf 1107999865461932054) (lf 12282388647)) (node (lf 134704470319301) (lf 9298059819944828796958) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662515) (lf 963869282075787316) (lf 16443662515) (lf 16443662515))) (node (node (lf 1225023080049508360) (lf 1008913529384468508) (lf 1098992666543030352) (lf 1225023080049508360)) (node (lf 16980091053) (lf 1135023665269669972) (lf 140751447720016) (lf 16980091053)) (node (lf 9298167940976408625308) (lf 8264961092519480180776) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9372058511608756486326) (lf 954868679756595264) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1351717) (lf 954870334661230632) (lf 747687700647411720) (lf 1351717)) (node (lf 47834057990151) (lf 6641611578635998052380) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 7527091331768779194412) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 136354475016270) (lf 3162371) (lf 3162371))) (node (node (lf 7315234829) (lf 864790088998453300) (lf 7305793435686459179020) (lf 7315234829)) (node (lf 12249124497688531337228) (lf 6346436652957855711262) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224444023324234301610) (lf 7822284274044454305838) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 936833944040112140) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1130533259983028262) (lf 7453250302387237781643)) (node (lf 1581237) (lf 1008916280780783688) (lf 1044925280483475492) (lf 1581237)) (node (lf 65426781003799) (lf 1117009266424315934) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 7822284278442500816950) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256632915856606773254) (lf 783713201077731358) (lf 1130533264412213352) (lf 10256632915856606773254)) (node (lf 12953575583) (lf 1144037461594194016) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8265042157312772997160) (lf 14967038111) (lf 14967038111)) (node (lf 1007723) (lf 9298167925027583557696) (lf 1007723) (lf 1007723))) (node (node (lf 8412526040113556504708) (lf 900814494413422636) (lf 1107993268392067080) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 8264952078723155656732) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 7822320301741961707564) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 1135043460572610656) (lf 3211529) (lf 3211529))) (node (node (lf 61026049777679) (lf 1135006070465912884) (lf 1044912086343942156) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 7084324430306089467934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484325) (lf 7896125293534955274286) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 1130511268139532302) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 138004279394324) (lf 1597575)) (node (lf 532525) (lf 136351656992822) (lf 7674737325460087685134) (lf 532525)) (node (lf 53331750395977) (lf 9371729702649489375262) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 9372080992216517935150) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891447050372) (lf 16644333635) (lf 140750642962500) (lf 918828891447050372)) (node (lf 1548443) (lf 136353132675139) (lf 8707800059272789360708) (lf 1548443)) (node (lf 778315) (lf 7822194198753371848744) (lf 778315) (lf 778315)) (node (lf 69826975162455) (lf 136351656296502) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10551816850382935736334) (lf 963857187447791646) (lf 882782497342062600) (lf 10551816850382935736334)) (node (lf 1630403) (lf 1116979579475705884) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1117010366607048744) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 9298113886230101524552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241189) (lf 810743601377476654) (lf 17180590088) (lf 57727112241189)) (node (lf 128106595147973) (lf 900805692616146972) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 8265105209906579554348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 108862053597192) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 747687708499165220) (lf 11074117765)) (node (lf 11363716799950764785684) (lf 954868679756480547) (lf 936838887815544852) (lf 11363716799950764785684)) (node (lf 16309182611) (lf 7379562407478526738462) (lf 16309182611) (lf 16309182611)) (node (lf 17248919761) (lf 900818886755680308) (lf 17248919761) (lf 17248919761))) (node (node (lf 95668115988618) (lf 878307490923020316) (lf 140750776918086) (lf 95668115988618)) (node (lf 8389140541) (lf 138551552344142) (lf 9076734941847163109446) (lf 8389140541)) (node (lf 1663131) (lf 9371729708147047514152) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 7896107289032050409536) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15101075613) (lf 783718698635870248) (lf 1044913185854963720) (lf 15101075613)) (node (lf 125908377247941) (lf 9371702679952213475356) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 9371729710346070769708) (lf 1925283) (lf 1925283)) (node (lf 17249067201) (lf 9371900864724097204300) (lf 17249067201) (lf 17249067201))) (node (node (lf 11745468587) (lf 1008901980485607470) (lf 1044912086343385100) (lf 11745468587)) (node (lf 15772246155) (lf 1144000075715428380) (lf 15772246155) (lf 15772246155)) (node (lf 16712016041) (lf 9371756733043346669614) (lf 16712016041) (lf 16712016041)) (node (lf 3391797) (lf 17180876808) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3342701) (lf 140748495478820) (lf 13355835527)) (node (lf 135802505322663) (lf 1144019866924638272) (lf 7674593222366639472676) (lf 135802505322663)) (node (lf 134155184283858) (lf 7896125284738862252062) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056519836713138) (lf 1117009267900710964) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 140751448006736) (lf 29139004465171)) (node (lf 4362592311) (lf 1144030866671910996) (lf 1153056758496673872) (lf 4362592311)) (node (lf 8523620447) (lf 7527136365566029725736) (lf 8523620447) (lf 8523620447)) (node (lf 141303956300009) (lf 1135012667535769664) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88255274414891845003001860) (lf 136350717468712) (lf 90165859352584) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 783712102304301084) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 1116992774689177644) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 1144052852273938510) (lf 3260675) (lf 3260675))) (node (node (lf 130303739076749) (lf 107214463942708) (lf 1153029266142167052) (lf 130303739076749)) (node (lf 130306155323589) (lf 7084306415907579953182) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 9298023799943902789678) (lf 68726792429645) (lf 68726792429645)) (node (lf 3178821) (lf 1044920335097200652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42333143932939) (lf 3219847) (lf 140748628738075) (lf 42333143932939)) (node (lf 2039989) (lf 1135017065582231619) (lf 882796792335859750) (lf 2039989)) (node (lf 103367511432038389123694614) (lf 1117010365935960094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028053) (lf 9298023804341949300790) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10256777044239291965446) (lf 819744752982736926) (lf 140754334580840) (lf 10256777044239291965446)) (node (lf 17114325175) (lf 138555109695612) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 918826688195428392) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056427) (lf 9372081002112122585152) (lf 2056427) (lf 2056427))) (node (node (lf 88859811084653856798556166) (lf 918828887084392492) (lf 1044943972181000200) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 7379517370382741323804) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 9371846803936382615596) (lf 7986864231) (lf 7986864231)) (node (lf 3408145) (lf 85221681618958) (lf 3408145) (lf 3408145))) (node (node (lf 131404458746023) (lf 1144021519816441908) (lf 1153051256375050252) (lf 131404458746023)) (node (lf 61028197556295) (lf 7822194193255813709854) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484269) (lf 963865983540903982) (lf 16980484269) (lf 16980484269)) (node (lf 3391821) (lf 1130517865209397262) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 1071941932995690510) (lf 155655)) (node (lf 1071961176664260750) (lf 918834390481076278) (lf 7674584203072756809742) (lf 1071961176664260750)) (node (lf 100948774286038799349235726) (lf 9371720695450234617886) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 9298113871936450363438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42333143932933) (lf 3473789) (lf 936856485035114564) (lf 42333143932933)) (node (lf 1116998272919437480) (lf 112155421147203) (lf 1071947978161979430) (lf 1116998272919437480)) (node (lf 135254830145746) (lf 9371954882630858309662) (lf 135254830145746) (lf 135254830145746)) (node (lf 139104664330421) (lf 1117002670965063734) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 900806791725080606) (lf 140753327054956) (lf 1302683)) (node (lf 175926223028284) (lf 1144052852273938499) (lf 175926223028284) (lf 175926223028284)) (node (lf 141302345490641) (lf 9298077839840896450600) (lf 141302345490641) (lf 141302345490641)) (node (lf 1711436586065690684) (lf 9298077857433082495048) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 100616656707719) (lf 954857684640227372) (lf 1044949469739221000) (lf 100616656707719)) (node (lf 57729796874309) (lf 9371765730346996776988) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 1117004869317263404) (lf 6912794663) (lf 6912794663)) (node (lf 3277079) (lf 137998238859272) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 138001863180310) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 1144021519950659638) (lf 8560226076996030562318) (lf 12148170899)) (node (lf 14027432137) (lf 810734799580200990) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 9371765743541136310324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080497675) (lf 774708756574732316) (lf 108862053744710) (lf 2080497675)) (node (lf 2056383) (lf 1144026468625399884) (lf 1071964470836396100) (lf 2056383)) (node (lf 1810635) (lf 6641611585233067819048) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 8265105215404137693238) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12819095695) (lf 136350381883422) (lf 1098955282677071880) (lf 12819095695)) (node (lf 55531042086981) (lf 6641584557038233780252) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 9371954888128416448552) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 9298167929425630068808) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7046766629) (lf 878307492130979886) (lf 6051171644292049518604) (lf 7046766629)) (node (lf 1044949476249747652) (lf 9371846795140289593372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282128667113555558440) (lf 9298167914032467279916) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260709) (lf 8255111176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1130512369127571492) (lf 1006706695)) (node (lf 1098981675319574692) (lf 963877535526600768) (lf 17180590100) (lf 1098981675319574692)) (node (lf 64327135158293) (lf 8265006123018195828766) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753462198480) (lf 918833285265195060) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 5435940877) (lf 107212853329948) (lf 1044949473161969744) (lf 5435940877)) (node (lf 8389107757) (lf 1008922875703066708) (lf 9076861042636729712710) (lf 8389107757)) (node (lf 15101304989) (lf 8264952085320225423400) (lf 15101304989) (lf 15101304989)) (node (lf 140204310192311) (lf 918839882334961728) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 319523) (lf 864783498371137576) (lf 140747017928712) (lf 319523)) (node (lf 8412634141899923931268) (lf 7379472334386467536924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 7896017206044386557996) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 9372081008709192351820) (lf 17249050849) (lf 17249050849))) (node (node (lf 15771984011) (lf 1135002771931029550) (lf 6125057699778824273932) (lf 15771984011)) (node (lf 44535388872717) (lf 1117010365801742364) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 7822239238048180518958) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 137998104690700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152082650513412) (lf 3309935) (lf 1130512369261789222) (lf 9740205152082650513412)) (node (lf 12953510057) (lf 109962102161480) (lf 936838888352776228) (lf 12953510057)) (node (lf 65426915254355) (lf 954849988058923038) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329300533) (lf 1117015864970575924) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182836931262867980292) (lf 1144021518205829148) (lf 138004547862616) (lf 10182836931262867980292)) (node (lf 4228309023) (lf 1135024764781297750) (lf 1153055660595642472) (lf 4228309023)) (node (lf 8523604047) (lf 1116998271978962984) (lf 8523604047) (lf 8523604047)) (node (lf 16712114409) (lf 9298113881832055013440) (lf 16712114409) (lf 16712114409))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 1044926379994693640) (lf 99517413499013)) (node (lf 963880284776317062) (lf 9297942725255005323292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 7896071249239915102252) (lf 15906676933) (lf 15906676933)) (node (lf 3416479) (lf 9372081013107238862932) (lf 3416479) (lf 3416479))) (node (node (lf 8707709974640019669132) (lf 1008905283517022260) (lf 1153030365653811212) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 7895963155152276619294) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944442740780) (lf 7896107279136445759534) (lf 13429788191944442740780) (lf 13429788191944442740780)) (node (lf 3162439) (lf 140754333827084) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 140754333843470) (lf 1138821)) (node (lf 4362461229) (lf 954863182198366262) (lf 747675609374965774) (lf 4362461229)) (node (lf 1712209) (lf 7379481342685233922078) (lf 1712209) (lf 1712209)) (node (lf 69826438324271) (lf 9298122879135705120814) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835723) (lf 3383707) (lf 138001863344196) (lf 112711552835723)) (node (lf 1007677) (lf 954875276826345539) (lf 7674737355146901635140) (lf 1007677)) (node (lf 53332287348821) (lf 6420241649148895789096) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150688575524852891828) (lf 7822338321638029361206) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1279038238836817932) (lf 918841536971112478) (lf 140754334629998) (lf 1279038238836817932)) (node (lf 2105537) (lf 6420178592157042720796) (lf 2105537) (lf 2105537)) (node (lf 17248821469) (lf 136350716772392) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 1008916274136858696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8486322024707362447522) (lf 136350985904172) (lf 1107999865461932040) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 7822284264148849655836) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1008900880974069804) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 16844505096) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 16845045782) (lf 4630585349)) (node (lf 16308920467) (lf 918839888039215168) (lf 1044913185855569934) (lf 16308920467)) (node (lf 1728595) (lf 7084369466302363254814) (lf 1728595) (lf 1728595)) (node (lf 17248936173) (lf 7822284277342989189172) (lf 17248936173) (lf 17248936173))) (node (node (lf 5301985295) (lf 783712101566103580) (lf 1062958374113345606) (lf 5301985295)) (node (lf 2056363) (lf 117660831105102) (lf 9076861041537218084932) (lf 2056363)) (node (lf 1827019) (lf 7527055300772736909352) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 9371954895824997842998) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12953313437) (lf 1134993975838007326) (lf 78066802081800) (lf 12953313437)) (node (lf 97926681115941660810297348) (lf 7527028272577902870556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7084333445201925619756) (lf 1876131) (lf 1876131)) (node (lf 17249067261) (lf 9372081006510169096264) (lf 17249067261) (lf 17249067261))) (node (node (lf 128104447402149) (lf 95668451000366) (lf 639588118806249484) (lf 128104447402149)) (node (lf 1663051) (lf 1117004868243521564) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 9372080991117006307372) (lf 15638257865) (lf 15638257865)) (node (lf 3211559) (lf 129752774836232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1044925283906158628) (lf 1543626759)) (node (lf 11437260579116744491030) (lf 136352328081472) (lf 936857579513495574) (lf 11437260579116744491030)) (node (lf 64327135043605) (lf 7896107270340352737310) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 9298077846437966217268) (lf 7986913395) (lf 7986913395))) (node (node (lf 5435924489) (lf 963877533110681628) (lf 1071971070926241872) (lf 5435924489)) (node (lf 12685058221) (lf 136353670258772) (lf 1071971067906162768) (lf 12685058221)) (node (lf 16980353229) (lf 7084369471799921393704) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968232630) (lf 1117004870659440704) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368227) (lf 918841537642201128) (lf 127550328307720) (lf 1368227)) (node (lf 47834058006599) (lf 1116987276057215004) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258149) (lf 9371756731943835041836) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 1008923970718318670) (lf 17249018049) (lf 17249018049))) (node (node (lf 59926403964941) (lf 819754099167117364) (lf 7674593209172499939340) (lf 59926403964941)) (node (lf 12248998395249496195084) (lf 1135043456009207836) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726059) (lf 7379562416274619760686) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1130494775330652172) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3277173) (lf 1044926383417786406) (lf 13624254603)) (node (lf 16711606441) (lf 963880282359513160) (lf 9002947946860493013028) (lf 16711606441)) (node (lf 65426915254295) (lf 1134993975838097438) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028083) (lf 7379562420672666271798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47830836371463) (lf 774706001822973982) (lf 17181139032) (lf 47830836371463)) (node (lf 8523341855) (lf 136354475827296) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 900812289685913640) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 9298122889031309770816) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113757855906) (lf 864785697394393132) (lf 107758045659144) (lf 8412526040113757855906)) (node (lf 1646665) (lf 7379508363183486566428) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9371810775139363586092) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 1135043459901522006) (lf 3547567) (lf 3547567))) (node (node (lf 3154436111) (lf 136351522775092) (lf 9002947933666353479692) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 6420241643651337650206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 9371846805035894243374) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293511) (lf 747682759824424974) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 138001863180308) (lf 1138823)) (node (lf 532527) (lf 1008906378532118582) (lf 7674728318260832927758) (lf 532527)) (node (lf 53331750412361) (lf 7895990176750040891422) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438094895) (lf 9371954891426951331886) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112711552966797) (lf 3506559) (lf 1130534361507938372) (lf 112711552966797)) (node (lf 1564861) (lf 1008918477656555596) (lf 1153030369411907652) (lf 1564861)) (node (lf 1549287205854937160) (lf 7379472340983537303592) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 69826975260759) (lf 9298077847537477845046) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14832345229) (lf 954852741804097566) (lf 76967156219912) (lf 14832345229)) (node (lf 614467) (lf 711654508266242076) (lf 614467) (lf 614467)) (node (lf 876645) (lf 1117009267095404584) (lf 876645) (lf 876645)) (node (lf 2089087) (lf 7896161336625625464904) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 1144008874291871788) (lf 130849266401288) (lf 1384489)) (node (lf 57730333745161) (lf 9298023790048298139676) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 8265096202707324796972) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 137999849668616) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 138004682096662) (lf 2483200005)) (node (lf 64324987412501) (lf 105564055650368) (lf 9076861011850404134926) (lf 64324987412501)) (node (lf 14295916691) (lf 1116992773749653534) (lf 14295916691) (lf 14295916691)) (node (lf 17248936145) (lf 9298023803242437673012) (lf 17248936145) (lf 17248936145))) (node (node (lf 783713206178758790) (lf 878301993364799516) (lf 1130537660177088582) (lf 783713206178758790)) (node (lf 4362575925) (lf 16644595790) (lf 8560226107782356140102) (lf 4362575925)) (node (lf 2056403) (lf 8264925063722461151272) (lf 2056403) (lf 2056403)) (node (lf 136905775440087) (lf 7527172407557188288576) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15101075615) (lf 1144021518340046878) (lf 891790796242665480) (lf 15101075615)) (node (lf 125908377215173) (lf 8264898035527627112476) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 7895990184446622285868) (lf 1892515) (lf 1892515)) (node (lf 141304358969569) (lf 1135019264605536332) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1400875) (lf 954858784151855150) (lf 738667307118788620) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 963856087936253980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241481) (lf 810743595673223214) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 138005084798984) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 1130537657895387172) (lf 4764917767)) (node (lf 16577388723) (lf 1135012667535679552) (lf 140751447654422) (lf 16577388723)) (node (lf 134705007206597) (lf 9371846796239801221150) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 136351522078772) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 136350381867036) (lf 1130537660848177232) (lf 1204243)) (node (lf 16980091037) (lf 1135023662652096579) (lf 9076843033735778336848) (lf 16980091037)) (node (lf 1826911) (lf 1116992774420742184) (lf 1826911) (lf 1826911)) (node (lf 141303956300021) (lf 963875879145553984) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 29140078370853) (lf 963877533915988008) (lf 882795691481792520) (lf 29140078370853)) (node (lf 98531217821735768226848834) (lf 6715398554930970476572) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 819749695416352812) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 1144037459110920270) (lf 3187075) (lf 3187075))) (node (node (lf 59926403915789) (lf 878307492533633076) (lf 7674728317161321299980) (lf 59926403915789)) (node (lf 114912724082885) (lf 6420223629252828135454) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 7896071250339426730030) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 1130517865075179532) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3277175) (lf 1130534359494672422) (lf 1155085)) (node (lf 16711688373) (lf 136352864952392) (lf 140748494929956) (lf 16711688373)) (node (lf 65426780905495) (lf 9298113863140357341214) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 7896071254737473241142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777031044682629126) (lf 878297595452440606) (lf 1130534363923857512) (lf 10256777031044682629126)) (node (lf 17114341567) (lf 1144037459110920259) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1117002670025539624) (lf 17114587295) (lf 17114587295)) (node (lf 2072827) (lf 9371954901322555981888) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 900814488306475052) (lf 140750642249736) (lf 1368103)) (node (lf 40136939708425) (lf 1116991674103791644) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 8265042159511796252716) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 1144050659827368032) (lf 3293449) (lf 3293449))) (node (node (lf 96218744414351) (lf 1144013269854748707) (lf 140746884317196) (lf 96218744414351)) (node (lf 61028331806791) (lf 7379472335485979164702) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676941) (lf 1117004869451481134) (lf 15906676941) (lf 15906676941)) (node (lf 3244363) (lf 891797947900542990) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 138004547862548) (lf 1204363)) (node (lf 532521) (lf 136351656206390) (lf 891790797451083790) (lf 532521)) (node (lf 5436448841) (lf 6715425577628246376478) (lf 5436448841) (lf 5436448841)) (node (lf 16040943791) (lf 7084369478396991160372) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828892453707914) (lf 734173611149213724) (lf 140750642700356) (lf 918828892453707914)) (node (lf 2056381) (lf 136353133649996) (lf 9002947964452679057476) (lf 2056381)) (node (lf 680011) (lf 7895981175048344272936) (lf 680011) (lf 680011)) (node (lf 69826975162423) (lf 1144014369366589494) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960965571011592206) (lf 963877533244899358) (lf 891789696731021320) (lf 10551960965571011592206)) (node (lf 1663171) (lf 9297870667660967264284) (lf 1663171) (lf 1663171)) (node (lf 843843) (lf 9298122875837170237480) (lf 843843) (lf 843843)) (node (lf 115457101795695841518534718) (lf 9371900862525073948744) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 2751782921) (lf 878300895061114926) (lf 1108013059601661960) (lf 2751782921)) (node (lf 128107132035271) (lf 7822320292945868685340) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1117010366875484204) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 138001997414408) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 1130494776941264932) (lf 13221601413)) (node (lf 12148170917) (lf 954868679756505152) (lf 107758045659156) (lf 12148170917)) (node (lf 8929188018558074372242) (lf 7527136360068471586846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248886993) (lf 8265042163909842763828) (lf 17248886993) (lf 17248886993))) (node (node (lf 95668115988614) (lf 900805692213452828) (lf 140754334302278) (lf 95668115988614)) (node (lf 4094074925) (lf 139646433083459) (lf 1153035867104346182) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 7084360464600666636328) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 8265042170506912530496) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843393) (lf 810740302842593320) (lf 1062927584632881160) (lf 1843393)) (node (lf 117111747289221) (lf 6420241642551826022428) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7084360466799689891884) (lf 1990851) (lf 1990851)) (node (lf 141304358772929) (lf 9371909871923351961676) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11611234443) (lf 136351119163427) (lf 1071933684510261260) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1117009266290098204) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638012073) (lf 7084369475098456277038) (lf 15638012073) (lf 15638012073)) (node (lf 3424565) (lf 17181925384) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3162479) (lf 140748495216676) (lf 13356032135)) (node (lf 1107989974220161190) (lf 1144021520621748288) (lf 747687704002871332) (lf 1107989974220161190)) (node (lf 134154714497220) (lf 8265060166213724373022) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007157) (lf 9371900851529957670964) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 1134992876326379548) (lf 140754334384208) (lf 46731190509587)) (node (lf 4362592303) (lf 1008923970718318659) (lf 140753058463832) (lf 4362592303)) (node (lf 6510338079) (lf 864783492666884136) (lf 6510338079) (lf 6510338079)) (node (lf 17249018103) (lf 1144019866924728384) (lf 17249018103) (lf 17249018103))) (node (node (lf 88255274414894044026257412) (lf 136352529449000) (lf 1044925280483049480) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 7822203199355556839452) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 7379562415175108132908) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 1117010369559838804) (lf 3285391) (lf 3285391))) (node (node (lf 846771849111306380) (lf 954862087988478004) (lf 7674737324360576057356) (lf 846771849111306380)) (node (lf 114912724033677) (lf 7379454321087469649950) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 9371810776238875213870) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195205) (lf 1130531059214909452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1946263557) (lf 3375485) (lf 140754334040102) (lf 1946263557)) (node (lf 1581225) (lf 1135017070347386952) (lf 8560226090190170095654) (lf 1581225)) (node (lf 135804116164807) (lf 9298122870339612098590) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 9371810780636921724982) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 819741998096760862) (lf 1130534364192292972) (lf 1269787)) (node (lf 12819226783) (lf 139654621061246) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457315920) (lf 7822338313941447966760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2072701) (lf 918844280381472840) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120682653817520134) (lf 918841537910636588) (lf 1098987168514752520) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 819740899323330588) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 918828887218683948) (lf 7449927751) (lf 7449927751)) (node (lf 3457297) (lf 17181925403) (lf 3457297) (lf 3457297))) (node (node (lf 131403384938639) (lf 864791194952532022) (lf 1153055654421626892) (lf 131403384938639)) (node (lf 61028197556239) (lf 7895981169550786134046) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906480301) (lf 136351119425582) (lf 15906480301) (lf 15906480301)) (node (lf 3457357) (lf 85221681332238) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p38304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5196931855324e649aaa31c6ab0a890976026943a84b7096c12e82b2a8c321f441e8524a8bf053c0c9487190f621c29bad37524c551762c6839d0ac2170aa2dc7ef0c3620b44335459833e4972a2bc1f10c35515612c8192a8a70c4c017832ea89f18b4a2752738c7249caa28c77510fa1f7c3d5839d289a498aa27c1f124d95136189802f28970cbc225923ca8931ba493954478f161e5aa22d263073a0da29e2d3c50fbd510e0179428a883051c2c2824d02fd50fe0a3858702fd50f63f7943702f950ee18a858308d60d72a0fd41f0f6950e63f3887b0ee6019aa1bc82d0f6550d625783eaa86714e43155431a85a169aa17c5a706b650b69da8846a85707c40be54298626155c224832ea84f1b343138544891703249eb920689131224256848aa6bf017c9af54258866121aa11c6510ad61512a10c44b065d1eb618d87aca8270934a09541f8f9e21442d1540d862a0d7407b940d0fd950762c1847706b9506e9fe804d2833213c0339417905a1ddaa0ac55f0dce170aa09c14728214f260be93c900cd50462bd805502fd503e32886db0da10d9618e83648f631ec4a06c8650f0d502e02e8368a693017c9a4540989ea121aa03c4cd08b95016a018e37058e34faa01c2bd056e0ae46a654018952128c17e87268d271ad422b468d8d2614ac34653ff884a130c1fa53fd8af2169a9fdc56f02e94fe60368098a7ef194434553f58ca215ac34553f38c5619129f8c541004d4fbe3e78850a7db01b404e53eb8df21bdc3a953e9a6420acc32c82308da7194434746cf8d9e14cc36953e785e64d620f3c0bb037e01b40f3489386361304261834a8f9b0a543ed87cc90f3094c44987c590f21f129f2c5910e421b329f1c1e103d206fc04d53e1890a1b2a9efc06d01354f76085810501354f6e21a865ca7b31fa4436c87d10d94f5e03680b8a7ab05440df8026a7a7006c2a253d18b0e0d6e18a835aa79f0c5402c835ca79b1e9c437c86510dd4f2e0a785950a894f2605f8772a78f0a7425f53c590fa1dd29e1c5a5278305f49dfc0bf108d4ef63f3887b0ee54dfe00c937ea7770e541bd8f9ea77306f4100480d90f22032440c5450df6195c25f476791021d9c4188500a76f0aec183432d86260cb29dac87b0fcd056e0a2815a8e071bbc38153b3862615341c3832ca76315341c585a6a75f1a1c38853ad87620f3a9d5c4f50255028e27b83030e51027e04f800f01454ea6264833107d94e9e37c84f30d8e1c9a9d2c10305d602c409153a38b76109c32553a18d0619d42a2539f858e1784383473f906a20dc3eb47138df20bdc277873f0e4e164416684c50e26172c9c9539b89de4e6a9cec6f7099619f438a539b8df21cfc9ccc2f70e514e5e3b4879882230404280844d02214e562678712a7271bdc38887130ca215942a2475b8876009400c8487090a165c1b4475980161d6c3ac53918ba20efa9c7c6f90d561c9c256865ca71b140c38e938b911a20ba9c4c3010e554e1e2b08342a70b15d42d453838a9e056a22bc2fd0e49115622a8457097d4e0627d814083ef01c40fb80b6a6ff007c05c537d845a0aca40ec4c907e11d7e3af881d092d4bd697a8baf010a2d3a395c6f90e554dee18d814d0082009a9bcc433097d4dde2b383e506854dd61ce87aaa6e7159c1f2834aa6e34dbc2d347c1800e00043e0478190fa1e0242fc87b10bd40268049007097d4dbe3d18848a6db15bc02083468fc720b43f147c181d61f0424b47a390fa1e8a9b5c39f0f5716349b347658eca1eaa03ac10b00e94da6432881c902b01cc05c4795902a1e521b3c31d06cd4d9e18e8368a6cb164c2cd8202a6bf0c749af535ba6b61e529b1c60b040d4d8620388958ed61e6a3b8c7710f291c0637787009013225440441958df206542ca85990e554d7e2cd8368a6bb053c0ca4805900a4d6e447882ea6b306f410353578992116a9aac4db080e1dc4402436d863a0db29a9c31d0b360db29a8c14f0b3606529a2c5ff26894d3e44788048f0721943c1485790ea215a99dc6510d111f0699d87808edf1dbc3e0534d8dee1c4a9a5c87d0fbd4d262cd8192a68f20bc409c88f10254d1621383eea6871e2c418476b8ed620223b8c771105e140a9a0d30510612056447887e8ed31da440a5339a672313409c8b20a67304cc99c47a98fc620b43d4533f85964c7a99ec4970fbe4cee43e881a8f7f1efc43c878ca67304b45cc47258df21c9299bc5a7266b1f7c43e8848a667041c08580b8a6630b8c1768dce910b1efc43c8884a65f06f4101532d8a4e1b32995c76d11114ca603b85d7263d4c9e2c886cca64b0cfc231532384be0aa4105532182a2054c159531f837a079298ec6f705aa181c38a47058dde1c1298dd309060d4c663e9878b91061e2a3dec8830f794c5e18f8321097d4c5604a816703cd4c4e32f845ca6230894986530f857a0aec5d2530d837a0b3c159530b82020442984d3050fa520ee16f82dd1b811eb62b58348817f21ec3d640bd817a005c05f47d98ede1f623abc7571076149244ac86b11294c1e219845ca60b220c44053038fa24c064478794a5ff225c3cec8370f392236447888ca5fb01dc0f252fb859e078297cc88d111e1f4297bc4db09be31b23b6c76d0f214bd604080831b0d4bce26d8502a5e3040415d8110a5df040c26f82e102414bb62ea82ad097d) (ReplayFast.packedGroup 6 0x1f2a400c83710691f3e41b88008ec71f3c3b147b9905a1ee23b0c82d0ec1207e416881e8fdf20b43f747ff90d61ffa3f9c86b0fe51dfe435877e8f93220c3e447b791061eda3fec8830ff91fd644787f48f87223c3e1482790ca21da1dbc875076d06ee43a81ba844721f4111475d90fa1d723ddc87b0f751d5643d87548a4b2114292482590861492411c8410a49208641f8524894320ac25047f9904a12823fbc82709411fd641084a08f9720a425047c9904612821dbc7f7076d1eee3fa83b68f731fe41db42958f960a523dbc7c90529088e3dd822283771ee40dd475d8f6e06ea005c75d00151d563aa800a8ec31d8400547638ec6002aa1ec59306c91e160298784a8630164a1f425d87020972a05c31d28154fee0a693faa7b71bec9ed53d180b24f429d5c10727554e4618f9390a72b1bdc9ca53a589d24e929ccc6f927314dde18d9376a6e70c6c9b9538786364e1a0fbc05b03ed036e08480da8cbb1bec32e41c982a20722391c6f90e451c9e37c87268e531be43944191829e06420c7c14f031d0efe18f83be8233041408c4175829a05d20b9c14d02e505be0a6816e82e305340b8434586360d121a5c31b0695175637e85d48e231bdc388470f8dee1c3a386c6f70e190dae18e836a8463054c118443f864210fa095c10702551c5637b8714a8230b24382434786360d1a1a1c31b06854e9e17e93a681471be4051535180be4d429b6c31b26d94c76267931ca81b0f7c1a343578af20c54a188356a7df10cc24141e987164fba0bfc57b028e4dd40bf41e383c60a6c0f447b189420a54a0688288f0f01540a387870f625042a15c59726cd456e01c915aa78706849e154218b264d9a07ac56701e94c4617c93108f231e4414a940d906e1f2a3dac7cf0f694f060d08147270a07c49e053c3828e07c49e153fd89e64e229f7c03927624cd48ad5375a77e169a937c14f04b216640c7526d829e49ba933c451249b20c4405c8831015456e189854d28414126017806690a30c549ba47798b320964a07432f86260cba0fac1470f0a07d4a1e4003a2b6499c9268003072e06ac0249049000606ac1cb87790f9e214493685150b554f262a593fca71b00ac033537588da0d729a9c14728554d260a78259269149ce02e836ca4e315342ba85a4a4df1664a2a526d8b52000a935c05f26a549a62bb85a4a0974fbc3bc40038006456a3e3c48120950da618e836880071f1c001805d28d120f630d852510c221f441e526589921172931d40702810da61b7836880071f1c001836f0f5649a292ec4dd2719481e2e2861a90ab21f442a47c7a4ca000c3e3926690c721d443151c983aa154c1e580e68f8f0e048ad4777911e1f1c14a400380061ddc02e91c9240d48f622684968eef1ddc00147e7859e091a3bbc77724ba0114926915b24ca161c18a926708da0d743f3887b0ee648f4015819f00cd4726064915a8f0b15fc201835a8eef456c02d94688007000c8ad4463829e4d2222fc45f094a118a28dc6bb09110d2618d8348891712d4257848283270aa410040fb8072112c06c832f01f61f74004c87b0f09000e93480090006064c373926f0aa2155c9359263279251620c9c0090006122c0cb8192891749b428d85150916497402580670eee20b43d9817d289e49ac2a99374891706c40c9d45d28c90026a24800881eb0c6c01f9272801349940048197009a067c06480cd24ba481c8e4814f0b1e064c926825901ea49c2004d265009a000c2a385150192033490391c900da499c004925d029e163c0d8848b0b85002606691c90192481c036804d0a2a0024824448b874a493418d803f08da122c013811b01ae5032001d44900051f7e3ef844b10fa206c24d40038006516606691c881cf17142f1406380f2039a001c00300c65162a26c6590565511623286ce8f0f036407d40638b1e053c00181970326092403180c9240e0964926927101ea4994933944508de1f7443d878501f6036491e40f58b1e053c0cb81930492519c23b87ed10ca1e1c07e811b27ad000e07a800324ca5134936c58d063a49b2a34c0c9240d5136033800324ca1dd443e87df288b163418e9267289a5112004c1470eee20b43d98008a86f0c54126941d287e21a6a1b87ee8007000c938804d28ce1f9c43d877310d201340335467862a507492654518fbe21f4a25c77500cd4f2618e855d007e0e74939c3e9068d18660248066800749cc00143e787ce0f6c25f40038c32499418e858b000649b60179444a09711fc25f40038c324994933800324ba012ca2880668c33000c30c925ca09321a403346198192033490391c90c3221a6015923c8c33161c02581470c3207ac9e4461980da02ea004c17d03d602ea001c00324ca499c82590490192033490391c90012498c017944d0fbe21f43ba806701eb012492640098ac20e74a334003829e49ac2c58315009a512c0c881930492493400480670006499c23680fb0f0e21943f6835d0afe032493681ff240d00260f5804d062a162c3ba87790ee621f43e7887b107a1fc443487850192033490391c903fe49b42e2857f0c320d7438b846527ae1b2c08d864d01ea0024292544b809a0c5482590490192033490391c924ce16e42df946724c600bc033877510fa1f7ca25546780da053c18d803f068e0d2401383e707b610dc25f81290171)) (q (ReplayFast.packedGroup 6 0xf42a7bc7430cfe1c42a7ac60b0e3953ce2fc85ed0a8953c6171871aa9df0b0c3348704a9a30b54a6854ed837a0c0410354eb86461162a74c4af07e1539e9848704a9cb159c1a454e388ba538625a83f0a9bf0884a58c2c329621c12a6ec7c50f31534626294d0a9b715ac1a354d98b2a063aa6bc6250602080c02d8206a9ab223438e54d3886e036a408c793102153463a394c0a99f4c14382412589d202c409254cd83be532e2b48172a99310cc24254c782f20942a62c3b10811530e02d8026a98317f49a644fd9112200427e54bf912a1022a5ec2ef0e3652ee97f8122a973165c1b254af89ce0ec4a5754b78c2e1c72a5ac4e901e20d3c9b08124a963221411e54af8e3a202420454ab85460782a52c7cb112d52764068450a91f1a8438d4235846a1ddaa37d3bd079d50be15f8089022b039408a54198b1e063a9dec7ff0f1d1f3e3e78888a72315b40b752e5877e12fa963c8870ffe0f42957c181040149663b58406a493158c0b751a38efe1e6a2d4c04b0702161c03393bd06b903de92c80f686d3161c0be40f7a34652ac2d492c725ca03dc2c994af00ba0da48d1924900564e44a0b884f255d16a68d1942f0b514d7602d935c8b53468c97283832722505c42792e523460e0c2bc85a8a723527403391a2a71b153c2d252ed80ba5082975c6350749155e2278556a5d31dac3fb52e180b64bb2881c56f2205496692c80f6a5b70acc32a8230a55f468c0d58514a51700fc1a240338a9e00ca93dc56f00820d2a037c06f2721496631992ea8ba7174c0e452378a7214a434751fb8a9e15d49b880328b5352742d440f781ee52948fd510380820d2207bd10325ca468c07b839725c11e0e3c1815c81ef468ca55910325ca03dc93d854f291e4ba42ba949d2832468a07bd48f293a468c07b9237008e019c07b9237271a4b1c974910325ca15d4a4e8773282e217c42793af0b4a4abc28b854728de51541fd92da81ef00f40a6948f271a4b1c18e910325ca52748d1806d00ba009c06b93d7023652c40338773017e0024945846501ee4962a58d1a32957012492c528b80ba468c05d836d03d6166c945548fa71a4b1c88191a3005a00bc93d92af0ade1914a2ac39b10c95066a0c85a4a517520c94554518a9a52d2a17c02b24914e368d1804d25d2440c9728575293a4b84924938d29561dca882c57507ee50ba881d1a301a64b6c06691fb07424abc01794af073e4b1ca47949d220600f493d92490ab652c48d1802f291e0134a285103a346034c96d80cd23f60e84957802f295e0e7c963948f009a527403391a301a64b6c06691fb07424abc01794af073e4b1ca47804d00da5274974910522061dd43b9934b0f4602fc9a9928b00b606bc93d855b28a90e862b083a110cb00fc43254b5865e0cb421883d129671ffc3fb54b1a9224b82a45c559006506be0d7948aa9471584a5153538b024d4aa57d1a3019248daa56c55b06590e7e2c6839ea9574ed44289258a9530ee42ea47838f0603aa3d4c44b0f51523e8d1948f06ee00fc95754a780ba1eaaa52c0cd23450e7e1cf940aa9470e741a354a18b360642a47d1a306de0df41bb948ea93b468c0d594a125ca527496d54a181a6468aa4fc37b0b494cde99b832ca93b18fc9754033806607440ad549b8ada05caa4cc4a3090d525e2939366a92b0b3c98f54938ac605c2a48c44b065d523e96d92af0ac22192a46c46d06f20d723d4c55b02b61ea4197548b8b1e158ca44d45f032205cc9888170a90f15bc0b95485854607923d3c56f02e11d7e3af87ec8f071e0c3d3545582b60cb40e59454a90715ec0d1817c87eb012c0d1938c87df0fbc25383f4a64b161c02c81f107ee4c929f0c5ff0c894d760ff859526b94bb60ff92eca75b4f849d65481887a196406d485180ae2142a3fc64f28521aa441387e0a8fb20bc280547b8a021f244185479845a4f6aa3bc1c50a8951d636b862f0ae151ce99a8514a8e3036c013546f83e6186aa36d3350b414ece1e293b2a8d7131438654698a921682a33c59306d951963fa87888fbf1f7c3ed54598982116aa2ac3c101394eb601a93ac8aaf155c197544f852e097aa24c561068d50fe2c586e10b8550de0cb85148b57116c25a83ec8a2b16ac28a85a8a84f211c2d0542389ee04aaa0ec119028101d61dd8074a837411482384bea6470be4991540d8552097a9f0d335275d4f269d7854d007221249a5832ea78715e41ad53c180a207bc2bd817ca75f15342d2486990d250c29d6c3c727654c9699293d0a73f159c1a3520987f20fdc9045383895a1172992c7f10f6a05f2976c5950321002e3c1800aa2b7218c30d436b8b360daa447c58d06d5220e2c8942690fb16649f0487b8706506a43bc57b278521d62bd93c083eb15fc0fa4195829e0652435c6fd25d9219618d940c908b0dfc9e448438636508a420c059286d20fe18a941c906f05149c148358dde4e7a416c6f7275d1c4e389939a9057104c9d6482989924c9208ec1030239048e081812282bf05140af415d828a0572089c101022504560808114821f0404087432b86260caa092c103024904860818120823f040c08f435d862a0d720bec14702f905ee0a3817a8e3f1bc438f471b8de21c6a38cc6f10e310d6618a83588e0f1bbc383471d8de21c723edc38b22b51e7e3ed879e8f271f6c3c947cb906e) (q (ReplayFast.packedGroup 6 0x18b47d7440188023ebc023862d001a55c40648fee880310047d780471f1212f431d862d02ee0034ab880c91fee3fec9929006897b0034ab6803f0c7612f41bb8389214512f6840837d210d1006023800d26d603fe0238faf01a6436a023cfaf008a011c1b780f51f8603fa1f1c14d007a009a023c04701ff011408380ff001a03249eb900081ff3ebc0699005218d011e0228faf020a042c02380d301fe00a4017802d005642bc80a80a10f52077400140ff81a6011407f84bd07c6011402380d301fe12f418e84012ae600fc3f24401808a011c06980ff097a3ebc084810b0fca4dec3d48003219e41a42a784008fcb4ccc0648ff28f53159ca2a44bd9f5e42bc00693dc81ff034c02380451f5e03fc006805d200a1d9207fc0d301fe0f8e82793330ec903fe1f1854d266603247f780ff0803012c43b43e381a6011c02283e300be0ab4152933308010f8e18e9573007a017c42d84bd07c61d960648ffa87c73e247d7810507c6027c0e580c91fd61ea47ff44bd81923fa2200c2071f8209b49a840ff897a12cc25584b926664022060c57b0b49011e02280ff008e00a401780d321963eba023cf891f5e0414085804701a6026c80280990182072c0ee87e50802000a060c3c120ba42ba023cfaf1f12003406087650782011c9a5905d01a642ba060c03d001a3e240e580470f4620dc0649590808f512c0858107009a012c023906501823fda3b2c105013d10063b2883681ff01147d784bd096612ac25c80c901a6411407f9009219e4014196c00d266503fe2bc8f891f5e041407f90af27ba027c014803f007a072c820854f12fd03fe2bc804d00ee3e2407f8107005e49c42a68849108e4d2c9da832d06b60d741e0840107fa4f74a28800d27ae3df2822cf891f5e041485990a307c64014ace809f005200f484081cb208a49c49b78836a1974f74857c3e307d2421a849c3c120bb1534196504f8c623eba7ddc39b1f230f749b64f899f5e065c7dd8f91209e40ccab68f8900b64172827c1ab034a413a7c8cfbb032e01147d59033034e3e4282ecfbb035603248004fbb9f76065c0229033807a40ca7ddcfbb034a18e482e50738d8e097a819c56903ba05c2802c3e327b91e0e2ac82390f053ebe7d790932942432cace80449f5f565c819805b200a03247d750339f5e00bcaca90731f5e42bc81990e4ab2b3ebcacb805d2b2940ce0cf80e92065567601f83df27b9566e156829d020a042c04d809f007a0782accc37706b5565e7d793332b2b032480255738212042c0a7805f004d52860698faea0df13ac091503d8a92068c2d24fcd85921c1a7e4d303060d3f0e1c795729f83017ca504f8d820a041c0a04f89833e06ac8374f818f26222c38340eb83de323a005c00b01d516a6318820680f71acc2414045808a03140648f80808b55b40228f811f82017402d8fd31f9a3f240cf807b1fb203a623685a880f700ac7e14045819a3e140668fa5019a55b402e8f9d00b63e542c38147062a3e340688fa1008a0034156829d020a12cc25c846d090a3e2406c8031207a56543d787b30f021d643f7807900f60d740748b4d06de0dcc22081e529ca3e62acac10702fa07ac05e503d9f2a55b400682ad053a065c81e81a11f56524c31d81e4ab27305c0578c68ab234ccc7f5558f81063262ab8c2ad054a55c2ac6c57906f64eb286dc63921b5562e337865c9f7718e47dd5571840655c2ac4c7a31092168aac3c5390c1100ce0d38032ab0b3ecc3178fbaab0701341ae558183d23e22abfc5cb279555f618d831d075155ee243836ca7e30424085853f27e155e65a380831ae155b6ab68f81266603147c2556d819a55b242dc10b020e03060ff80c08fc7216c3f1832caaef137ca9b55758b1e0642ab9c397211555c60858107018155be1708306a07b40f40cc81a51f2940f681e819f1f210e761ce81b4915707444555371834e25fe9b88836915725fc04188aaaadb042c08380c901723f02416c4cb05a220b23afc46b0ebe50eaab5c24502dd55a60448112aacf17ac2fb8544aacb0c8418e8484a77b104c0448113277a0f42ab1c5670aca1162ab0d31b0e0d53f63a094fcaabf13d435d84868fab1d0416b84d32a524d3433786848f8b1f143ea555d8dfa17462e884beaab705440a78200aab3109c19a83acaaaf137437881010f915556219845aaaa70c6c18f83ea8d0b17d42f485448cef19dc3428544aaa3136426e8ef0aa9f14cc293868eaa9b0eb41d2858d06d9552e2fd83f2aa9354ccaa3d3430a01551620d84db2a8754ccaa0d3430a0554fe056841b02464d6c282553d8b5e0d7c1d1553b8ad60d240498118aa7312d42578486aa6f048ca9ad35b0a0154ce1628081022554c626e84df189954be1c48387234154b69519177072a4ab2a95c181040954a616b871080df01bc25f552789a653f2246c05d091954962b68174aa470c04104c6b309e61c9a102c20905460812a90c5fb07d5547e21887f4aa3b1ceca8dc62506021ca2a85c4c52a1554662cc818eaa2f10ec06d5515859a4d32a89c4a5090d544617784eb0e39543e2799398aa1b15a40b8550b8e964d329b1c0a526c554262b4816eaa0f1ad439355058de21bbc7974885910a08eaa81c56d0ad21c52a80c2e90e3553fe2f08702a9fb0b5c9a654b18cd252c2a7dc73529f3189434943d18762) (ReplayFast.packedGroup 6 0x9f410f8d22a96f139ca5b563985c256dab1bd5a3113158d69af8488ac670d842445631a5fe0482b17d1032c5b129425a83f2ac570bfc9d54da9843a36a2b14c5bd0c85589e11394d2abe3054caf85625837a0c043128ffb2bba166499756238c4a028ab10c2e326354d8ea88936320dd587e383932b2905587625194e8ac371bf40e082b2ab8f13acae355e7812e579ab0cc7350d25585e20c834f080d585632f96138866501ab08c0771039583e175812282130424113930cac1b0b24b04930aabeb02d4afa47cf906a1f3cad455e9abd235a2b05c0ab05d65662b04d32b2821581e21385ff0c8158160528fc2ac07109c9f0560182ce4f7a08bc3312aa901be08b809700dd5796af28796abff08746d255fd899256e2afdc33107dd57e63d3845ea6074c0c09155a98bc256a20cac19500b63f0aafbc2a905360ab4a3b55f58166009aaf9c2290cb94ff635993fcabe3089c01355ef859e4c3499082290a8957b626483312a961162af5cd69042237627c0c2c71f0254caaf4c21b19c9579e2688118abcb1e2ca9955e380e601b41f655e18cbe091aad5c6c52b55577e006836d0755577610195d5040d576e01f83aca8ef4c84a3b82b2abb3085c69cc21d1a71575e02d926cabab016ca2f55d3843e087465055d182c206d2ae7cdd9042a3392ae6c32d0a8a008c05d55cb84520acaae4c31b063a0e8aae3c0ab02450476078811cab8b14ac29386d08f4b215c3d255c385664c840e08544ab6b0b3cada55c1842e384aadfc3b1015e10542708408ab7b00fc1a555bb843e085c65b46578cae1512adcc33107d5072603881c8ab6f02b42748122ab6b0784ad9c23f056556c60b09528ab5f13dc181872aab5b18a42a255ab8d7e1512ad4c08507a310541e855a7838252a2ad2c2dd2635568e3ec8306ab435044acfc65f08bd56762df8644ab33139409155978f164002ac2c4d12b095656169809703c9564631394a8ab0b0b4c04b8118ab030b4c04b931eaae71894321557183821752ab5c0f109ca0482aa5c4b507d554fea8586428d730cc422f46af8d5e1ae42a2553b859e05a4a94c1bd03c1542e30f86230a8952d617394b4a8eb1b74a3a525d8de249729e3c4cf278d3e761cb8f9ca07b15ec81e54ff89b654fa9dec2c5277944161bd9104a93f15e4a4f53ad870e4eb23efc38b0fbd436e2b590daa9fb152c9344f7d8ab23df2a61c04d2b3152f620983d0a95b133caa554a189d652f21fac39707e947ee0d391faa91b015ca46549180725242111c14b044506ee0a481ba8ebb05243ae43b7862e0eda3dcc3170f711eee18b87baa91f0b14ab4536f89d64dba957c2e9255d41061689040a9070b240895463807652b21b4c05906d1514626994fca89715b4ab55443871a510a2abc0390aad4f0616394fea40f06849e0483f80ae20fa201c4030afe07cc90347a780821e9aa11c2cd2a154fee269952886d7017c1b553dd80824fea9e3c6f707ba0f5c9e3934ca7a72234275936f0d2a121a9bdc3010c5206149975375a6da03d40ef4187830e06d29b7c2ef0e354abe271948ea42313bc17e8726a1cb130c2148512a1b70d0c268953aa19f137428050cba166151437d8229261942ce0c28623265d42be39e9398a14f136428050a38c4a3f6e39a80a29fb33f6c7ec84bea1030a5c0f0400b80d200c400550698a0241969c5871aa0bb0be4957504f89ee0c0c393504587621282820c67f0e1d3ffe101820700da530a514c2f7060630f41808dcf1d724e943cb878b1ffe3afc514813b171208446af811329a20b247614a2980ee28a280ac5ff03c928a617b83011b9e0a8c14b82111abe07945148ec0a0132e240418eb69fff0c0c17b82db0602373c61e80ab09be048c980882f1ffd401e3039394a00b0b24800c08302253ffe75c841b0a053fee18086250e4928a62ff8735145228b42fc85ed1fd63fa461e8eb91d6e0ec420a80ad1fde13bc21684f31d7a13a408185fd1d861bbc1428cdb1ff61c9422b82db024e39bc091922b01e21e5c37a84710f913fee3128ff3842a373a7f7c4e90e4e1c8c16d860b297e048a7f5c6b128c53fa618184f701461c9c31094629f870c0ca1143e587b20f9425f4fb3805e153443d4127824e0c0405e46f589d24d8408f46f38de61bd43ab4faf8096520a7cec54d28da510a7cccf990356067c9084f99a266068489e4f95a26606648984f899972085c67343e38212042c1f14f7d847205724bfc00d26cd216e19883ac8f534dd40be45a9921202b453541f58cfa1c42023c04703ea3e8442d80cb1f0907d67d7885b055a0a942d48faf0c7607d40a7897f008e216c7c28fa5008a3e247d78fab209e3ecc0f985751efa3e743d495811f313df6084810b069a0dfc20189b31bc6009c01f83a883eb011c42d8f851f4a3e247d78f9500a23df47ce8fc31f560dfc0fa86311f653f0e31d8fae9efb3e5402287a90c623e647d98f7d0c763eaa7bec54d071621da4bfc0451f5e0034802485b808a3ebc999800d200a011c999805d1f3a3e9402d8f951f123ebc7d08379264a56123f2c7e5214e428c1c290808fcb1f948458379210d1f961b9837121811d9601d855b02b503fe2ff809a808f011c7d78045200a03fa25ec05b27ad10060698764865b00749e94047801a011c15682a50802163c25e832d040e06c40c844bd808e)))) (q (q (ReplayFast.packedGroup 6 0xb84bc1c50326b6048abc0cbdd04362fd2bbfcee5092a3b02bbec42117c1531e175957685cb0b94a63577b88423b2abbcc48f1dc954de26f82e12a6d5dde10e8217043e323abbac4d908f15dce29f85350da15dc6b699447a88e55aab63c6712d8d5be626596f8aedf0b8c1708c86aedb132c9d08710ae6b0b243c5930529061c1c03b9734aed710cc9e9576984425d1a12ac2b304aa0802bb3d37f2eb15d962b6868aaec71334aaa41f783ee096a9f4c1fb27d15d86266845aad270c0c08286f905ae4c84b4956f7801e5bdabafc00f001a02e2118c173003214ac1184657a62e195c25f46d38da61c9abaec6032eb719ec38757598cb208c2129c22105ce094aba2c4e7015e5d1208ac2c102295d5e265845890f303c443c5755899a0b4c048811880130ba400455c785da571a9c8d3912a121c3aba9c22104795d4616681f490d75574435574f857a1c1aba6c6950dd55d2e21c84beae931ab435b94f29103165c440574783720afc3db55958bfe5652ba2c6172e21401e29994328f8b0b54803425184420b74b6687c504a1590eb2195b6ae870b543378710aab7008400d955aae83182cb93573f85aa0acab31c5b92cc508f6160823d2da55cf698e86070e421b0cad393a0816f008400d80b6ae77007c00c80ba90bb1ed442e57398d665092b9bd3f508b95cd62eb81e2ae67195434557318d8e5092b97d3290fa55cb632d843b04615cae16a86072d8a4c72b6ec2f305965b72b94c18105f2596211dc22104755c9e0c0972585f24cbab50c2e32d4110f621e865cae475c5438e571dae3a0344069912aae4348b4b8fc0c923215c768f980cd23215a761189363803e004404d40fda60222349b140f989c6139c7a7400989c65a72003c853001203f400380f8ae3719f498e57198d2a1222b8bd6d3265653bab8ac2c92c6d212e42585e2ae274cac80241f5899607d2b88c3b1082a102211ec0e50479058e0b1809503c55c3e05d812aae1b17ec386570b8d2a5c2627a9424ae0f0b741718eaeae0b5bfc7f5570386360c7cb5b94acadff133cb7f57018ca21b32b7fc6012dfb19ec38645e785fa179ab7dc58d0a89216e2df885a82ab197c0aa56f98cfa1c32b2bc72d2cad5bde00680baadeb0bec9d556f38ca2553c366556984421e44ab456f19b4e087477a45d38e6a595a0fdc1fb0ba55bbe0e6877690f30ba43508879255d038e06e80e30ec55bb639e9622add7062410056e9837a4c7cb73c1e12dcb00f4b71c56302e55b86980906eadbf12f498f56dd837a4ca4448879726c55b6e2eb864a82ab055411d56d98ac6078aafdc4272bf55b5eb5284b527515b562c795d4ada70b04072930aa9630394a5856d18f165b3e3e996cd85ba0c1a994c2c90f164c14994536385de4d8aab5c2e72ad54ca6a4193290e0d5b2e30595dcad931e2c98554dd8082521a129c0f109ca094ca6e81208f7f157c345423d8f7e08f2b63c6810a891c0e164870329055b160f281e12d8700f4a4d56c18042004c04d56bf8e5e588ab5eceab1eee1a847b455ada88e523a313c6272b595aee3a08ef2ad7304a498b95f4ad6f008c00a8098ad6b13ac1778120ad670b4434384cb0e2941be177906ead630cfc9ab56af89920fcc25a8460ad5b0d7c1d556ab8c16029410256a98a7214c436856a788665a961989356ad4702b4a5056a1ac6e1c72a73d4e7060d5a7e0a8814f0405093ea6e824ea977544417784eb297512f610384bd0405556e05c955aad3b1a8438f5685ad0a1c72b4dc43309920cc422c5699ad0e0812b4bc2e72b6d572e37d95caad2b081c100859528bd4de626493788ba701c42e9569389a60414a9395cf0b96028a54bca971536009aaf5c87f0e0d541e17e9506abb35764af542958f3a0a52320c5bb0c815a4626785fb0e295a3e01f93f8a6134c24a08568d842235a2b45c4c907d55a262cb86ccad0f166436656858eda225ab04d6092a655a0e2de864a8e071e4c38141c983920acab40c1010f2159fe3108724ac9f1874b27567d896e12a422d567b8f120bb498095c6acf317f4a94567789ee4c5ab30c5892cc11e9698c830682bf1e940af484b90ae212a120c2a904820782ae7c6f7209e028c27b85912c8156eeadd95ceaceb1d242fe8642ace7020c087566f85924c2a339c4390d5a19ccaf9563b84ea58ecb375671abce0502b37c27d1de5579e16795e6acdb46840d39160acd71e5c0915669897212cc242565985de5962b33d16903424682b2ec0772cb9587e164961e8e07222c38140ff81fe077ab32c87f111a4abab31c5b10a8959862c5872aaca7594c8b4565f8b161b32b18c4e505de4abc0789630acbb1db4a415659837a080499780a50c165964837565b86de169ab2cd2ff2a21595e35a904ea61b0bfc986553b8bf254eab2ac2ff0c4a18a4aee485f90be214aa13c4cd02311a7e1e487068d331a6434f8757284d5466a8c93510911594e8b0819d23415786af09410a9c71324a7153cda79a19b20cac4f706060652b28c2bd0e09179e363872a8bcb1d049fd45178bce145c2f2564f8bd652a2b26c6950c161c7ab25c16103c5591e3a09646ac9316ec1d554018e5a1ad4a008710ac8f17f48204fe9814618747f45645825a3212b21d4472001590698b93928c530c0431482030b3256bab1fc21d1b4d4e562fd9394ac7b0aec800563b84f2) (q (ReplayFast.packedGroup 6 0x4d762a485a2a3fb438c1c18fa8a3cf42fc8f2d0a106ee3efa8f1d1e3211e0e1c86251e387160e4484451d388524fac32151cb8dfa1be48e551cda0d6016485251cb8b2618aa8e3c5910c5546c637e86fb029a0c6c2b78544a34f154422483c506552d1e87f927121291d2e2bc857b20cd1bce2a6854b2131099e881842524f507be166874a826f04dc214809f0c6e44aa028c051034207bc3d4413784ce10a404f86350c6218dc215840f026e1bcc8d3809f035601347d98b47238e085c64b91b1036a4db48e54b47835601347d991c71ae22d1c6b98d5f07620f3ca1188031af61e4c80251c7842246c48e991cb03a64db48e351b18f5215248fe51a7885218dc31a809f23f11bce1c19852826f10a404f8635085604dc379859328420d9400691a723ea0e344b991daa34f0e3c1cb91d912e70d141a3856b30491bce8f1839723c104de1338429013e18d431886370856032409b91e525da46c209bc0c9026e4bb48d94137819247348f191ab0342012c2a487a903d6084410b80bd026e357a133c429013e18dc215935f23ce10ac21486370c6218d404f985123f2103c8fe80c9070615e402683150c1615242d28847276a4f0cac186f3043a099c0d6813f19b51bce27085a5108e25cc6b88b470de60ec4b888101100e1e2c3fe87c92ce60f3c21893c884cf08740e98211234e4d740ff92e104ce373ac29c38123e961460d591f8b09f16242ca81b4b09b1b649fb47a98af61ea2c25c5ff0c8d6126056841b2f0953de16884c529ed611e3e987d70f164c1440081112821610e0178553065d5b0e12296c2b0836104c219182b08b6114c2392c306fa4b52c23c38107264afac22d19d23220de48c1583fb07e4afc94b83852585610e94b838d258548d60649234b08361048ce8377255561061b9838122ed60fec1f92ab06e24b52c1fc34d06f260fa24bc46d092d4f3e2c393ce8fc70f2c01a87e3239160fe9518373257d60f60e98764b077123c8535637ac6e53c2bc7c4dd2f1e53c28acc4c108b1455e8ab837322b160e625a84a708b160de27694c8b06b12b4289583385925504089583185d260be26e9064b05b132422c582b898650d42895829859a1c3ac13c74327f51d2e3a58710b04b1304983582389ba0af4c10c2e3303f140cad1d5a310715c162fd98168bdf1cb4b7c904f0bde5c12c0ec2cd0e924e52ba8c7452ea1606e1808724b03316341b258178e825be2c0ac5b30745604e2f794a88c0318043418714a97f02c4a5f581185824c2abedc2bb2fb55d7616a975c823b0b9c08e40f989ba03e2ac8c1c52b2152de17694b69efb00dc7be443d845e10f2c07c2ad008e175c14e81e49fff5a7c7ff40fb862603eac06cbad091e2eaac05c2e91b7d1e9615d87a4a4ff069c0cc927ea9ab1374a6a8500b01333ac667963117b9601e17182df05ba3732be3c31d029e5f1a943d7812f3e48c68b783872325483e943920f03e248c2c02c2c70e095f6e16297da985f30bc9578c4cb007600c538848f14d9600e249849515891e963d28112b003137426f84d91901531e05594c6a6574cac41a53b785c24edab07c0ab2c1d5ffe06480c501964482bfec8310a055fee06980d122295fe600b800d01315e5ebcb8502afef166c2a257f59dce123c77757f389be1e243c5930110625fc609180cb0a055fbe01f8346afd30bbc92e51afafd244ec06691aeab7b0fa4ade57ed838e1752bc6d78d2fda034c89d57edaf1a4892bf5d7812f9745bcbe59192af7f5efc8c981a122c95fa606280c922455f9e25a84a708b95e3ebc78896a0cb419428154d5a9aa20babf2c2111add5f8e26e94f09a7b085c10e8d3caf9f0534be75601859e0784b0081e4afc3134c38a57df874e0c6c1998544afbb0b8c92e57db859235b28fdc39523f55f661c79298afaf17f4b5957d58ee241babe9c03f06915f4615d8112af035e04952837725815f3e0a881e0af9b5e048b797cb86ea45eabc0c383071e4a425ead781043e2f52be4c5690c11089e21d82269a67085c6994b3faf922d1410b8b3eaf9308741088b58af8f166cab357c583a6000a8f6c1d303a247b2be1c42308423c12be0d79d0c895efe0cf81ab25095ef62b08348af771a8477657b99732020c76957b798ea123c63e4241859e0902bdac939043a251abd9cf71091e3d92834c4dd20d15ec626783eaab0f14acac357af8bea17ec1a5525fa4be45940cc915ca4bf06940cf925eaf5b13441f5411f89be1dc408f57ab843a085c4b34c5d97fe31fc2f08c5c8a7b14bc29e8608844f089c06d57a99ba240045ac57a788423ada7f9d7a7043e3fcabd3ccad042e336aae1c2cf2b855e9621c86bd090d5e8e7678d6b291e2e52bd0ce7d2ad63bbabcfd2b525960e0c8c2579d8ace0d0aadec5672b795e6e1508297048d5e6615d82b9057a2d42bcbd35b024154d626f953502414c0e1709302ab67090cad95275a4ea5e5c0ce81a922c95e5e8ae81a324bd49d693a919303364a12bc5c56b0d112fbe5f7978aaf2b0aa414d8246af270b3c0b4855f03c20aa41235779aef23bb2bc8c563287d2f5610e8bd4af1308446eb5777aeee5e22bc7c8010a055e3606480cb23095e2e5fa821118195e26bc4821504223252bc4cd2f043632aa943c1f303de4a1abc3d787042e087c5eb5787981a08545ee4bef843a085c5f7578589be) (ReplayFast.packedGroup 6 0x4d2c9b490152886405e91e9016a02b61749ae91e50d2a16ec2b191e704ba1fa49a587b3213240542259022a02b610c31d9014a6bb47942dd85630dfa1bec25886f9029a4d742c586cb2aca15129aec63f2225405625b84a908b212c41a6848322024254873901501ed479e37d86f72cfa1a228f2d85d23ce05ec2b186350f661bf415786fb054e053431f91e5129a15142c78203215641fa8f2c63f23ca163c8fec19f20fd47962b1817b0b86479413e96e4a3cf18d431f910ea3cb158c0bd86fd055e1bec14f814d0a8a18ec00a81e502e142ae0f88caca02b11242358f5e8f670dbc855901526da1ecc85b863f23c942de85b837d06ee422285bcfa306e23e6a3d9c36f202a4db43d990ab1f3e61848425015a1561ecc1b79015220642dc8e9c17b097612a41f6903307d54056855817b095212dc80a96e5048a11728add15b1f460de47d4515b86fa0e0486250b78c7e479a80ac17b097612a480a87a707da18ec1f95015855e0a7c80a50aba1561ecc7d690ad070247f2855c7b30b023eee1c191d28b0316047cf4873a7763e8c1c190a49097212c43990ab06e24312439c38506e64292425d08521120de484747b38f6651149f6884b21224fb4c33484ba88a0dbc1ca8397216e06ac42548558d5217148ad887290970d340bd814d211e1e9c2b791b126da072c80985730b260f0442590e9236215cc2d1804b26da0f040bd87a7039621244238855017e039c1a698531f76439a425d85920ee1714425935ca16f51141a68549216e422484a863d214142de0bd94dd048a42da3d9d4451f360dbc9f68fad0f663e8c0bd87a70ade0abc14f8fbb10ca0792a22d445071e0e2c7d440e381c61492a22d3ed30de3eb2a1bc38521c54fb60a685632df5474e1cb90aaa39718dc85f51c78092615283cc06d28e140de9e58644a0271bf437d831d2fed3fc631b8fbe800b1764002946090f7165437e86f907f218ac0ff8f868b030dfc7d443f58c6e43f20bdc1ad02f616047cb83f520c6065c2ce8fb320cd1676836831d071e1bf425d82b1096212a40a6859d20f622042b6907928e6510a2cec57703d2404a1fac17b1f2e06cc157829f0ade46c41fa90670b26034c8358fbb073651549b681e527ba09ec13991d287eb05ec7cb83f501a641aa1fac17b1f2e0fd4015901287eb05ec0cb85811f2e010406680c91f9e3fc41ef93ed03ba41d42a4887a82f70a140cb85810af60fd42ce8847017e05ec12493b510923e447db854b1f52472c7cf903706de0e2c8e38f9aa06f3edc12493851f72193c18e8fa92696051c37e86fb09521bdc25b814d206e46c42a28f9b08b215a418984491f6251847b185d9065540de12493851f720abc153859304063ed481b81f106be37aa9c2c6fb0df25a228e5c6f900b20dfca1d93cf288a3ee281bc2af054e1be41018fb503e2386c3508e0c82f705eca1881eb03e23e7c8e58fb49f231bec37b90368b3b16040cb851507ea16747cd85810af6065c1b785a30a923ec47c88fa30f670e447d4459d8b0215ec0cb854d0b450fd62c0859d017e211c1fa8383286e16021fac59d017e211c3d994170f5e4d2c2c0857b032e1bec37b987330d20c8cc3a82452eca1b941fa90c530ae0e549c243f587ea4092c3ac5a3216e0e5428a5873b0e661a6c3a86f330d161d637d86f7048a15b4348976508821b9485094538a9a0e3ca295873b0d2152428a836f072e3e4487358698af6168a8e3c4a9096e1174881459d809616040cb859d072e0e3c1c191c6b0a7481c9a990d1214a4bb47fe50b78a92152c88090d71f7642da8e3d35330ad16762c081970df61bdc2ce91c7048a5d9437290a1005e41228e3c197009616042ce9853109e505cc2a804b032e16042ce93531f5e07ac8e39413204d471e84b86fd0df2471c84d58538de6065c06050498a9a1bec37b82450ada1a44220832f266a030281ec05d01751676025819726a6167481e80d321a140f62c081970b3a46c42c8903d2826034c816503d81a6436281bc2452ec916760cb804b26a616048d8857b0b3a211c06690370b26164481e90b9282640aa81ed1b1032e16042bd804b26a6167442380cd206e16449da903d21da504c817503d8af6214412e9038a06f4ed42b78fe328aa43a485a8851206d16760cb804b26a646c42b7831b0b0206cc37e84bb0df60ac425884a90dee053481e859d0b22220487f90b507ba43a430488452ba2442c36d97648b3b40f40259353236216742c990488b3b46c42ce8fbb21fd41268d8859d0c6e18c481e91088b0306cc0cb907130d2160482491b10b26164485690fb108240c2824c1b3212261a41428fad032e09e4017907100961bec37b976521f2614c0334581b0e661a40d98fad20e2012c0cb90f726a61ecca0b8581209242422c0d071009643dc9a987b3019a3f7c3f785810ade515487190ad10a240c2c39c1b330cb61947d658718b2642b2c34c1b31f5a61a4848986f871a438ac36c6fd055e0a9c37c859325da0804315586983663eb4c349867215961ae13c93dcb0d306cc7d6838121c5619e2b780cd1fbe5154c32c0d32191618e28890c4b0c30e24852985f8c7e42fa434c869279d617631f8fbeadf71bf437d831d2df5616e18e8880b0b341ac83190671f7641d2c2bd0ab211e43a42c991b0b0ab0e3c82458538eea6146871934b2885))) (q (ReplayFast.packedGroup 6 0x42c431e90be805305ec9f6802921ea40cc7ef80cd1f5900a618e86fd0df6053401485930a8a15a431b910885634d7cc364057a8524cd49d84029829a00a401a90130ad21f0201ac1a1080500a6158803502f600a487f90331fc603347da40298f6649c4424934b0052015c0178fb080af00a43d9817b00ae05c42b691012852439a02bc03d1f6203347f040298f6605eca8680570052424a158c7b3029a425484b85692026418c43a804b1f3500d618e87b302f61bf425d82b1096212a40a6835b168e49c481985691fc6404c440803520ee443482494fd22150d6e424934b06b643a43ed902086b715d418e86fd09761bec15884b1095205341ad8597110253cc2b691011f623e74873435b908e02fc1ad84b1096e166c02f957a86b70d6c31e907503e23ebc7d8435ba0fe07c47d78fbe8657014c85293ed219207a486b90890a9a1ecc0bd832b20d6118c1248259205a436432785770b42211c43886a908de4312195c053214a07a486b908927da43242bd854d0f661fb480c41e98df61bdc80a40578dfa1bdcbe4405380ae0cac0f48053219206ac7d140538656015c80e856300ae07a419586fd0df6053402985450b1e41ac0cf8fa280a705ec00a949300ae0cac02982af053e12a425b81e521be1ba4b61901908c2435c2278ad280af07a40bd805706b618cc065900f25c247f47df435b80ae07a40bd835b0196400c9709071033e3eb21adc05703d20d6c06581ab1f0d0d6e0f4817b25c20d6c201c1ab1f2d0d6e0d081e880af015c0698fb480af0cac8e9805300ae0d6c029817b20660fe40f48403078e06ac7c1440387ee0cac8e9834d0f660e8c77f43f981a23f7a1adc32b23a6014c322805787ee1ecc37e86fb029a158c02b854514d616ec55b405787ee163c2b187b30dfa0abc37d82a7029a16bc1ac83c5078e015c83a820303e2378a02bc17b1fcd014e335909100a6425431c90a080a70cac8448053212e0fdc02990970afe1ecc1fc88670fde0d6c02b902680a7014c0bd92e120c607a40cf8f9a87f319ac84885630656474c3d9817b0dfa1bec0a6835907f215cc2c4858f212e418c2e2945687f31bf437d86f70a8a0cb455e85d9214218cc84b857f0c3607ac0f8957520c50d6677f8a89129d014e33590910ac60cac84487b31fea0fe402984030fd5014e02986fd0df61be49e8835b06b21e1483185730b06119484b93cb213629ac2dd86ca8807218c20190970c664282335d02303d116ce02983f9278507a619581e9211205ec2d99095206603447e845b3865607a48e987b302f61bf437d86f70df205342eb85b3212215e42a485a5108e1bcc4a68cf919da178464b86450cd63e449e5909b0d36418a335c7b302f612a437b84b70ada05a4230866b21311bce2d98f8a8d374ed405f8315028e50c49e7869b0d421d5c69685d91a1116ce0f4832b0f6605ec0a685630b66422437e86fb129a15142c4909707ee33ba2d9d0890dfa1bec2d790a10a8a18cc84b83f712a507a619591d30f6605ec37e86fb029a07a437985630b661bcc2b187e106561ecc0bd814d0fd259f437d86f70d121a4436c8233218a4364225875e8fd31bf437d84a9096e118486b9031089e25544a746f383d2154c3f0803906561ecc37985790b4a4f24424844b26964ecc86246f383d20cac8e9834d0f6605ec86483c5074e33b20f4c7e106561ecc0f490cd203a43242bc93c9089643120f4c7e106560d343d9817b0dfa1bec0a6967d0fd215b481781e91f66112c67889550de53ece37e86fb21c616b42dd894d0a8907a60bd84bb096212a425b857903d2563487390331fb11fa63f0967d06560d343d9817b0fd2167c1d18cf10896113c87547e98fc259f419591d3069a1ecc0bd87e923ca113c678895507463ecc0bd86fd0df605348198569129e3f7a3f4c17b078e33fc22791010fd218b487c51e582f644048198fe48b670f142d98cec929f16bc2a245b3929e16ca818ccf10892431280fc5bb0745407631c90de9fcf40cc31c8fe69f67158c3d9817b0dfa1bec0a691011f6615142c7858920ea4c9487f4fb392aa11248734f8b86560d341d147e9a2160fdc67e45b38a8a16cc68247e18656474c1a687b302f640643f083a519d91f860bd83c5078e407c8198fc68de760542a244978b765722195c6fb0dee40547c58579092e0cac3d986f30fc2169c42393b510a2409a3f0c32b096e12a422c8f8b092e1fa41a687b302f63ecc3f084491f6d3e2e3f49091092e0cac1a687b302f659f480e844b0fc30ea467844978df61bdc80a87e91f1642447d6832b0f6643e422494430fc24da424b9030a05f15b48f34f8b9f16408e0d58f9a9f171bec37b8f8b202b15b4122967d0d213e2e2bc854d0f6606ac7db87ed1f151f060d58fb08ebf11ac3e0875e9f234ed405f86fd0df61be44a68cfb0a8a16642c89063212e4f4430b8368907f1bec37c859904b21b32195c32b0fd2438c87685791f2243ac84790e30f6620fc80d4f918db63e4241fc54d0fdb51b42ab466b99f233c43348cc086571fa41a683a90fd900162a6864f0b4221249a5886d28a60cbc195866b000a3ec23f6c6950fd20d343d9817b096212dc87184831f5240bc23b81ab19e51fa68f285630f664d742dd91e70fd2423c875901b0aae1f749da883f205d1fa69ae985d0f6611ac12e87e90fda) (q (ReplayFast.packedGroup 6 0xf0c3f5894f0f661bcc3cb850701062a5454d93170f0a13c45538a89121e2ace056906e9537430428890ee952b618c879494f802a043401185a507da026c3d487eb1522020c2158fd523e63f5c28593168a0f0c7c1908fd923d2141c8fb47a98f521f842d2831d06362bbc48fc5bb0751220618d832126ad01ee18e832100f51f863f58881123e1f842d2831b10621e2c98294831f9a01dc2eb842707dd247e1e1891f10621e2c982948307963f3248fc7eb1103140c26b84d909b60c74190888090ef135c43b4875863a0c8448f807b126d1f863f58875153e140c26b87e090eb0f0c18d88310f662a6a3f0c31d0642140c26c84dd152a01ec55343c390ea1fac35482c9004a007400a831b00460f0c4a78b470fc220c46788ab3152e0ec48008f8f810651ba5a3c94f168e0f0c43a87eb0d520b245658a9110ee140c7c5d597106133c643b8502929f253c21385a48b830c7418d85c107512d1e4a785a5084e11041e188750fd61aa408686ff063613545a388770a0620c43c593052cde5044226908f21164c5a1e1c94f0fd60404377831f0636128c26b8b470a0620bc418878b260a59bca4194111f9a01dc2eb83f319e2111c22687f507862a2418e831b25564a441fe8637254d33c618f831b09ae1fac2518b470a0620c49828fcd0bae1e2ca41807707e61f840418a90968f1fac354831b06422104b8b845b1595253e43a84970b4921de18e832109b2136c26e8aaf00f62b0243ac7eb0d522bbc43b94830f1620c443a850290ef01dc43b87eb0d522bbc041894e95371f84548494f86362a7c55b83ef09b6175c28193411f9921de43b87eb0d522bbc18e832129061e2c418850309ae136426d8881890a2aba43bc0830b4a109c54f46a990ee144428686a890ef0c6c9519089210e1fb21f6c42507d91fae3f585a48cd72b2c3358a9a90eb136c55b484d85c60c1a1f6c4c307d92106b1d89ea8fdb142c28793168fd7103c3f4c31b063a0e923f1c41b08422a223f0d3052b411f0627a84848d37106c48a45a58d3629d42d2875f883629aa2d2c69b14ea0c743af85050a06169426b84d914da5324538475f863620c498294110cbe117c536875f14f50f1e1e383c52c3d1ece3c593052cde113ca0847a986360c84a2c469b86360c843d48a6509860fb4288869b26ae29b234dc4c307da1aa437990ef21e61a6a3d4c2c9021a005418d80230782020c800809b0f26222ca08865f0f5229b453d874d23ba1bcc8fb47a986360c848ac47858df213bc98b475fae2e09f44ec45a588821694c0188310a06135cab243ed863e0c6caa983ed0bae1c0e03b961e8de71124225960c8d530c6c84e90a10d37142498b466b863e0c6c19084c908b25a2c1f6865f0bae01dc38145a5a60a1e2c18d94112cde197c226845f14d9168618e831b07260e0494743f5a5d6170a197c6d70aca1c249fb41ef88b6536c22e417b80760cba029c4c503dd00a62cb8842800b014c01490c502f60014a6e823323621e9c3d984a9096e091486b845d203249ec22685a12192152c9f085930b2a164485291cd07ea43622d0c17b000a537412284a9096e117488185af23611676236903a805305ec0148005048a5372014c17b000a1e9c25484b708ba49ec1ef83dd0051160e164931b1f99100e85a910d08d643a21fac64f28764f64336405381a6014c0bd8fb1206603447c14053881e00148d885d701a6100c0298f9f000a1ecc8d880d308063eb42b9834d0b063e5c1fa81a10b223ee44208f8e8b07100c00285d7081e15bc18d86fd0df640da201c00501a646c42b987b327da16242c783f59f3e3ed47cb85c507ee07c4a2d93d083d3121436740538b261912014c2af053e0792002c02901a60012014c05303d2014c0148f9e86b715d42d04029800a05ec0a6802906b63ec47cd90330ad2100c7c190130aea0fd47cb4403863a00140bd86fd0df605348198569202615142b985931fc641dc1fac1a127590d6e014800502f643d481983f88657469c9a5884928d100a6014831d000a1ecc0bd86fd0df605347d68fb51f36164c2a2856d1f6e0caca3488492696469c7d4432b9f5a15ec2bb8f9726923ee2014c5d70c1600142078644800b014c00280291f5a07a69f68f9e805300141958053005242b4029985e805300141ad93ed005243dc84881e9080643e4838804b26a661443d7435ba7da067c2019070805300149f683f50655001619580050052425c31b90a08053001419580291fe23ed2014c005065600a402991cb216900a6002832b005215240bd81e906b6442c2ce90770af6160a2cec46304b244342bb85839f3a43a21adc6fd0df2164c31581eb080606ac3d9859d00961ea2002c32b06b615d401485490f6605340028f9b03561694423884d017e4da42ab90630b36017c809836d0ada119484c9017211d155e0f88fae880705ec25884b70b36118c02f82592af50016195835b0aea00a42a485d70f6605ec3f184031f065b0c7db946d062615d43d9817b1f521124a14800500023ee443b93491f2d100e3d985490fc60c742ba85d702f60aac25b814d035649c4424934b080600f4b6180c90aae402c02e90788aaf1ecc7ce85572035100e3d9817b055e0a7c0f2944b1fca155c7e3435b80a61ecc842835b24e2213ca0b8f9f238e40aa1adc05303563e7a014c0530052) (ReplayFast.packedGroup 6 0x549c2fe82d7272a134c00a8023013a04624a9c1911262254c08284d120062adcc24892a92a72a7c4a98ab693230c047e349538826136c0c8895315fa24acbc28503014a02c441889c3260a189441a94ed1321254e0968930929b1f14b8149498826140a498c5a103220c1427d90150281231e46383c7157923de181820891d724c445143f58ed620cc27f4191803a008c5169019017225240c888eb07ea085447b41918046007405c83f5032226cc10a89528323007401180b9015a00741fa831d0636141c0c8894d050609a4abe83a50c6a404a1fac73d0c4a3fec9368204832314d4296831d003a0c6c0c8828304d2404c1fa8f9892934064011801d017228b44a48215134e18944a494ed043625c280cc1330b5128b613f8a2d14a5405e2fd9526a02b007401184f706065afcb874a2d8b8209fc2838a2c8f5323043d48a7ea0271cf417b90af0e4a13ccbb9500f8836231a806c41b147524c61e38930a0170014a4450038df259da7fac5fd28a13fc62fd945086430c7419087c095df0b542fe870e94eb0b54a60491f923e2bba286c4cf0a19247e18e831b0a0e247c53a4811ada620442294941863e0c6c2ff89409fcf14b429f868b0d1e3f562658fd18e9217f4a8a4fc78c4a081a7d9c74910593ebe18d83212ec13e7616b81189f23132c22d4cf18dee04142699316968f4c649854acb8b76192a562c8c114ca02244bc4a9b88362af250cc0832359253eb88934f0f11233e28389e5129e141c46a89e5027228b245bc8b711ce4abc46749e5863a0c6c48f49458bc24ef246ac27d11a92506268809707e5235646a850713b2170410f894091ab25144f282bd078e2354b668271116d2516012850706360c8453a83c710822304bb0894514da27ae418930529dd279615e88d513ca210418d83210b825d8410f895712aa1364a7793411409279601296cd04e2286246ac27d004a0c6c19087d3260a23544f289eb2ec253bc56549e591aa1f5c40087d3260a09f442083212ca2197ca038a0509b22b14a7789e4940b140454d850291ab1f5c4008841078e0094283831d0636230446a88cf09b228142814a9bb0062a5e18e831b140b103c80f487589ae137426f84d910e925165389803214d2106283831d0a36210450285c1043e2512420c07b057a0f1c18d832110822a5c473976115ba5b343e9930529de09f44fe4841857a0f1c012831b06422354bb08acb2d9a1f4c98294ef10812a5e26e82bd063a5b343e88a95911a5c64a784a91905e2786210850293bb1a54bf1499f825a24122d4c507145a0c7418d891f14a5168646d83c715f90096012842b0fd1143618f831b2a41131e26284ef0e62144a1e1caa7106a266a012c507098e009428685a10dee29fc1e1813b1181143608385a8804b141c26380250a2240340128511201e1682012c50d0a86009400e80150046267c46080bb266602e4b5c86f7078e29fa4cfc01d004604c405c44c78a0e131c09d88c1078629fca6887470a2613c44848979118229ac00e802301725adc05680812365131e26284c714fe253e1e388c0913713b4242488185e64ee23f5c4c50de713b4289450786360c7437987e10fd6141a3f6c9fd2da6239a3f5c63f30811f86bc08381072e0e3494946f38a0e1fac31f86f30fc11fae18d831d30811f9627984be8de70c7418d86f30f0b0dcc1bf91708cd719f43c245078a0e19aa3f0c31d06365f2a3c2c31b06425d5a03dc4f300f51bce8b586a9871645f22d0c31f06421682335c31d063619ac8b7917b06e24612335c31d06361bcc18e831b25320ddc95a45a589be0b9cbcb43c78b4a0c441e3831d06361aa433587e5081e144454d837321751aa61e3831d0636212c2078511152a0dcc85f466b863a0c7c18d83210fda60fc2d0c50d0a1212fa1e3c31d063e0c6c19086a9081e60fc287850b10961f9425f431186220f1c2d285078b420c7418d87e0878f16943f584230f0a1fac1e383110a0e19aa3f5c7850622169418e92b506ee46123c2c31106364a6418e831b252216941be87848fc31ecc8b5837922d91ece1c2837322f11e1618d916e8de70e241be92908b430e342d0431186221bcc56582c9004a007400a80230f0a197ca0888890eda22048008a968f0b0c6c22f4755a656523a379c311081e0c6c379875510621e2c982948328223f3403b865f0bae5abc3c28955050a2b4a3c2c40f06221bcc3aa88310f16520c03b93051f9a175c18d94110cbe5abc2d2819700ca2b4c00a85a50f164c14a08966f0a5a0c7418d827d13c205cc11c915722b91d562d285050a06124c26b84dd11022b4c562807b15b91bce2d2836f08590ed67c7900486a305240a587b686230c44b8b89dd04fa2ada188c40f0b4a141c24a850510621e2cb3793052822111c33280df290600c47e688330fe620bc379971702021bbc18884db0fea0ec41d983b50f0a1ecc44d95490bc6214c3aa80cd06a20e623d9d3051f9a175c3c5948300ee525413e954913211e16b8b8785133e09f44e147858b4a141c24a86f30a8614ec29a852d0a7e573418d80af24311bceb8b840f0f661bcc4188505108116963f087a907862b2c283d71710810fb622287f4878716941f687a907861fac08680150046026c28387850de62a44041842b0a1e47ca3c2c50d0a1e4b52283c015021a008c2d283ed0136))))) (q (q (q (ReplayFast.packedGroup 6 0x5f8c00a82e308de53fc55b43c7802a01ec4954015878e00544178025123e01ec4d98a970a050f1e00a882f0a0e009448f83c300f626cc1e388c11f5e140c502840f1082105c2868a7e878f005441787890786009448f807b13660aec089832181a2140a00ac31d0786009448f831b111a5f8c34a93010642122403d8015119e13e41e38cf102810f1e5598abc8643141c03d89e512110c6e1e1807b126e009448f9849158101ee096807b0636236c467866b11c10c6e03d85070786087c18d832114f616fcabe4321821a19ac2e087a886370f1c4af866b12c501ee1e18135123e0c8403d9803092e170410f8957091e255203dc12d026a01ec190831b123e433c417888d0b4222dc13888da8b4304b409a807b06420c6c48f852d0785150e3ec81708637247c5758add091e247c18d9343214d0c6e473891f07860aec18d811280f704d403d43c3802a16a218fc74127290c6e03b810d063e0c6c04e89c9295a0f0a296d0cf06231cfc0b8407b80f6247a0c8c4ef0e4505c615d884c804706947da401d85fa1ca200ac01d002a04fc48f809d026604e447589c90322571c3ce8897296e231a00ec17106220074011890527cd00560b882cb062214b400a81392cea17f4c0e874915de09d47f385bd02e64f8a29fc4dd13c114d6399939886b3594c0cd81a9251105c60b8813f123e04e409988f11146551448a4171826604e40b8840f027e247c1ac809d0a7d0d660b8840f027e247c26f850310621e2c4179301027209fcae38359260241bc05283110a6a0074102826928bd14fe4cd893711ce137caa1449795a6123c572435992d254cc458417182e204e41ac981d092d14ee2dd864886b3141c09f891f013a05c4c0e831f063625e45428a7f09ba0b1c1e388c12f5a175c383888910021d7c2814171827e247c0b8841706b10e8ead6906e86b305c418885350a5a0e8c29d83590b861d3c323435986360d6429d929d063a4ae40b8828123120ddc53d453b874605c431c81390a0e005401180a1158a47ca1acc5d702e20c4432387490a0e23520b8c3a30a761d2409c801506b214b42df81710006005401180a1115647ca29dc139062214ec29686090b421d3c32043a3862214ec29686490c8a1d24304435986de04fc48f831d06360e8c2a1853b0a5a14fc20d842106b11126002904d2086112482b4905826602e246aca6512f2178453f48bd8ece1c1a43bc0052f891fb61578a2c8fc706940cc81a722cd102600281de87872a9c04188e686230c44012891e8623182c1e184092fba182c18883c308121f8c3f68a33117a137492e850305123e2a3f6c7e308120f0c30589708fc710241e183110c16235220bc4171512107453544178826105c532440986221f8a1e1c09d0fda0f0c20486332b911fb62838a84881302741888aa70812104c56044098c1602741888aa715820ec43f68503105e4d3c20483c32e3d1fb604e87ec8787027448283c30fdb136c56043c3813a0c44482887714be1fb431b8631081e182c487883110721e2c98287d907860b3c48d82e105be0b7449b89cd144e041c0de8a2d2621246e52f891b2a4e270c4c1c2bd060d246e4e4904116050f0e55383c313362c24a47952711cd243e2078502920b103c30597e909ba1bc443b8311081e182cbee925d0a0628cc482829105d220bc4188a03111a4d3c38c8a3b0762102420287c9014a11c4b7a8a4690ef09d43f6c09d0fda2c0c3058311081e21dc46ac1330272243a43bc7ed081e02743058a532fba2c0a43ad279034249823f6c6310c6e103c188809d0c1621dc3f6887502722724099890e90eb233c52c47edaa4e5be446a887527161fb246aca410266246a3f6c87510621e2c3f688d52a22260a43ac50309ba21d40998a5e91ab1fb492e828905d24c2c46a80e5148209ac50848d593ae09ac4e84877813a21dc4cf88d51611267e207860b2fb921de3188637081e182ca9396f92fba103c04e88e713fa2b74b69878b106221dc281494d85d249724a0c17303c10c464a68941062204e404e860b12e2266c10e8a5e92e3497417182ef133d25364b8850d0c6e25324b8c09d13920c44305897124ba0b8c1778983917a04cc451497193920f1c92e89c305de04cc475469b8a9a00ec0d3933686230c7c18d840f0a1a0c44bd68a9b078e403a24bc4970b410c4618885ff0bae103c286809d15fa2a6c34d8891260a1c1c163841b13051a6e30595110d350c46207850d0bae17fc188900f025e2a7c54d89710e0d2a7e188900f025e027443f888d153e2bf620d8ac0953f182c26e871d05c640324b8c2bd058e25c2188c62d081e143427d8311021a103c18e831b153e0e8c53f4a9f882e231a538d40f0e4d29b626d84fe945b00140f049d9aa5e54b24e4cb09078e239a48dcadd2fd2246a4e1ca592fba2c224d9c4dd09be24da4d3c005055e0a7c0f0490f89ba4974281828905de20c44519597121d064645883c7139102764d9807b813a01ec39a8191025a279428388cf14fe19ac4a689a6936706444d9809d0e6a008c00e80b900f60c1427d81411f5e141c46784fb13ca600c53f8a6b05ae4e5420d80ad085a48924d9c09d13ca141c48449a791820aecc018a7114d629b453284d9082613fc418878b02265b4c562964713b11ea628387a892a713fc498c7ff1065027649889530e5e) (ReplayFast.packedGroup 6 0x1e8c0bd815d088208cc34640f78aee15ec07b883f20e9019e00a90f5000a1bf437d85712202019c2b9857b0a8a053c83a4067800a414c01d805721cd008e00a8049000a1bf415784bb0df60a7c25486e900ce053c2c781b1107e151431c94150ac218cc31f81e107d6008caea8249031e06740ea90ff20a6440407b90350afa439c23781a883ab00140ea8003078a3c120eac1d3192e35c40d283c51f4506760029043212a074c6bc418f831e42dc9af9084831f005437d86fd029e15142a3883f031e433486b90d90c9e43440028003028a0c4c2e2857d0eae1e84c1e81a51f45063e1c483851f5103ee0ea8fca80470054033858f0362012437482af0c660a9c103818f049218fc9af84b1025618e437d86fd029e15142b09415107e0abc15382070df2212c011978d01f606740d28f9f1f6e3ee42bf846b1f3606a601d947e833b212c25b84a908b2001425d84b12836000c22492091e1503ee5ef8cfb195a0c6c67740678092019c319863f0b1a1ba41268639282a517415782a70406001414f81e1033a008c07d81a9218a0e247d441a9871a0e147d140fb83520aac0e980fb215641d2155c4b709521164002903f089207c46f241a9896e12a422c8c971aea03ec2244023800a0abc14f81e120aa008c7da90e921a206a41c98c96849b0014157829f054e18e410181e105563ed487490d103520e4c4ba824c85570cb4002800320d60aac866432d800a034c7cb8f931f620aae0f881d312ce09362dc96fa833b42240adc0d31f3503ee0cc81a51f2d019e02486330092019c07d815b055e0a9c1018015096e12c424186fd0df61be431f85b10b72456c2a28a6f1502299c4d486170805056e25b84b109060014157829f054e18cc31c863f040607840ad906b20da41ec83b837907ee11ac786415b82b606740d481f1195a32c41a78cb48353001482a81d321fd06760028199041a4134001905908d60de46f3415b800a056c0cc904d20aa416423581f11a6d056e64d8c97069e327a07dc005055e0a7c153904720ce03ec3198639040642d40f090b103e2074c0cc8c8e81f7001482381971f3e00b40258639216215540e9815b0f4202fc9a986332169019e37484b1096e0672024c049217e019c87e80fb21e640940029061035242842ad837329221f749da8fbf000a41840cd825d20fe444c370883e8353005402490bf00ce43f407d81970ac250fc889800520c21bf437d84b1096e43cc241846b035229bc2a2858f033241fa0cec485033903ee07d81a9809242fc7df838121e5067637d86f902ff162c36540fb80ce43f402490bf01f606a40bf907f036233da0bfc015009242fc03390fd01f606a437e86fb033a443c2c4817f0b7229dc2a241a98dc2444c23590f282ff005403390fd033a443c2c480fb08ca012485f800520c21bf437d86f70df2252c67c8cfb282a151488885470ac242840bf87af2862092435086d5222506760ce860b02ee0abc15382032155067600a860b02ee019c87e86fd055e1bec153820303e226a4b3140fb809203ec25884b7090905fe01d934b0f4605ec334815c81f7019c87e8049217e33cc0d8907f1f7e01649e787f10f6a4d4c88780d30c6a437a033c049217e0c540029061028a12c437c84b70a9e43cc1bf80fb221e019c889848308d63c8c790817f19e60d5c137860d0d323a0a0bfc005034e4182033c00520c2019c0d48fbe80cf012485f90f306fe1be40bf883f20fe019c36782490b3a21a2033c049217e43cc1bf857908ca019c9e7417f86fe15e400290610a9e1b6c2d3911110921e8c7be902481f7012485f90f306fe15e400290610df612c437c84b701f641fc2ca817f10fa096436d86d51f7e444423281a92b0650b4422417f802a1bec37e8049217e43cc07d907f279616540a7837f0b3e12c425b9113090611ac79086eb2d8e15ac78b90a10896409207dc37f000a41842a7819d00b203ec8899269285a50ea07dc059000a41840ce837f0af2153c060817f108e09249da835c80cf001483087ef109e4e32024c00520c2012403390fd033a0f1a033c049204a065c0029061053e12a415584b70b1a505488882470472019c8508461089e277cb7d85b51cb9019e00a9025000a4184888823905560a7c12386fd0df612a425b85610a8a43cc22e844d13bd01268798049222612c415382ab096e019c850903b090e11bc1b5907f04be0934741838d1f7d019e02480670b36163488990fd20fe40ec237824d0f0e4092033c0492226001483084b1096e019c87e854f01f649a442380bf2076121ca09836b20fd03ee03390fd072e3efa033c6fd0df61584196936680931bec37c85972076012487e86e1107e0f0c365907f08ca015403380fb04da517207dc24921e6001483090a10ab603ec8124067809243f4879859728561bf437d832d1f7e15841c690a080933efc879903b000a41840168397035201240339417109e153c06083c7a6be41fa1e1c6fb0df2597a1aec5910df61be499386d508ca0d741bf86e121f90c7620d92f2813b0b8415d97f3022501ee2198458808301043d39495290d009600a83e32ad90056012891f013a01ec00a850714f50c6ea5b92ff274901ee3f48025123e0f0c18d807b13660c742078503105e4c044468a950786009448f83c725de105cc248aae882f0f0c012891f0636)) (q (ReplayFast.packedGroup 6 0x19ae37787c88c83253c800463d89c210641a7840a8c4f0aec44888970f161e7408980c520dd07160e298128c33134c08c45ef8926108c28245c1876210543ff876b079e101c191834d075116ce2af933a8b532acc2d3d35b0639168e2aa87268b4301dc06a459f8d861af40ad459d89be583a2c2c6072b01160626e876729dd114e92684528aff0aec5a381708af313cc39145778cfa60922bad30526261c122b9c4ef098a1c9c2aa8728834752fc9d240c181ca2042025c54d0096068cc2a904b0181155e16a97432eba4d342f8815a8aab16449a685cb0309154e35a92108a9f06f4840932e82f7156c02693c502f5152e02e83668a8b172c2c9815a8a1b0fbc9ee80028a0f16ec37544f983ea605c14c8297271e1c9431081e8801759bc0059482896302b41d884150de9125e01f95bd069615ac38a4015802a17ba230c0152b85116600a95f0889f0054bb64449802a5b1a20bc0152e79100e00a974887f3005431343f7802a57d21f1c0152bdd0f1e00a9476878b0054afb43c3802a3fa21c3c0152b550dae00a8ffe86bb00548654357802a3faa196c0152afd0cae00a94f285570054a85425d802a54fa126c0150d5d07fe00a87d483d3005434241d5802a559a0e8c0150ced06ce00a8882836300549ea41a9802a4e820cec0150e25061600a939282b700542a24027802a009a0a2c1b32f2103de9b38531077d03ae27986b30e45019e26e88bc80af336c10e8c96809b00b430c40499a562facb188cd6807312c437c84b7270a07a201ac6d70d1a4fd422d40338dc61efa011cf2f174e3914b8b8f1e800300cc011804900023eb401a806721f64d7c85690e3009a001482881a5005a09741c09438806b41c402b86e50dbe43e487d90e30c9e161431b800520a21564838804b036a06940a282af054e080c87b81f126a632b449e87af071a1e8ca309091291617147ef80f521e900ce000804900ae03dc019803500921b9436f803901d60e5c7dd90ed20da0ac42bb90e9283e155a075c04901ee001401181b5006a000437b86f919f2056c67d403381ee0004011804900660ac415782a7040600d4002829f1f2e06d47da81f10c7a07840ce8c8e8067160407b80010046012402b874b006a1b9436f80390066211c9da80eb21da42e4428903881d712dc2588483000a06d40758f9f1f5211ac67940f781ee0004024828500ad03de37c8049000203ac9af80f71f7633ec37b8cf902b7103c187851119ea608c66d40f781d60014157829f1f3e18f47d481e1033a0dfc64b40eb800a069c0d58f9280cf1b7c41f4057861e14449f54039800a153c2a59056806703042d3857720f5000601c803b00460124002805700ce00cc000800320a2414c7c99047072a15240d5949f192e191442381b5276a16cc0758fec80030014c328873034e153c64b81b501ee212442387a3276a20dc000802d1f463e7c88293c310f63ed207bc1a70a2900ce033803b0dfa1bdc2b380f50c1218bc01983f9219100ce00a80f7000a1bec37c8873034e25d46be8c971ae6559c0da8573030a4e3469888490c2e1e8c0198fe281ef00140ad4067800a03dc07a806702b7000c7c980cf1f95019e0e880671fad03de07b80d3033903ae37e86f90b2a07fc31540578072008c024805701d6056c0cec0051f26074c7d8415b8092008c01c805701d6034c07bc877219903ae1a6800530ca03ac0018fa3034e153c01688370f421e8c05f884902b6168c2bb80f681d7015c07592ed0c8903aec328005007606747c981a726be3e1c00282af054e06d410080eb1f2d067600283950356325c0c7d35f036903ee002818f01f6414a0c7c1d303a23f820adc04b30a5015e01d80050dfa1bec37b856701ea182431797c7036a619402b8fa3019a3f5a02bc2af054e080c0ad81a100ad056e0028f97207e41dc8fd8fce80af001402b815b1f2603347e5415b83a2019e0698f8280af325c647839503e23ed201dc005055e0a7c0ef80f50fd900e601198650072012400286fd0dee019c00190890076069c31790d10aea056c8f1869b078218242b290d700ae43120adc0050006069c844803b039620dc3d1884923c649c207bd0d90dbe0672033c0490072056c1c380d300ce18bc7da4067800a3e4c0d3803b0dfa1bdc2ba92710d3621241e087a30eca072c30485651f6e015c7d440398046012400282af053e078401c9043212a074c03385710dca35e48f1909080cf42448f180152122001482181a7212a074c157829f03c21bf437d8975192e1914c278544807312a425d83eb0046012400280670aa600e42b8818f035203dc00188770076069cac4883681ef06a4002838701ee415c195904c8353005400282af053e078437e86fb20a243240e983c51ae225ec1b8864530e215120c7c015095212ec1f58005055e0a7c0f086fd0df615cc2a2818f20a243240e983c512f5063e0a7857b23c641ac1e28a60807301240118067095212ec1f58005055e0a7c0f086e5031e00e42bb857b23c606741e28d7103a6416441f903e833b436441f906a831f0014157829f03c2008c82890c903a60f14a1b8d70807312a425d83eb000a0abc14f81e123c6154c00280f700060f146b8821b000a4cdc01c901081ef154c01d81d326e1019e00286f7219a414c87a803b0ab6069c1c380670dca03dc9d788492696) (q (ReplayFast.packedGroup 6 0x7cc25d874b0f4907ce09a81f28f232c144b0830d04262712376c52f0a821a2cc12853d95f22b3cb8b89ee82871cdc1044069828601a417a86ed026a0c3429e814d0e8a1e4448889af2c162aaa3c8c2172b6e23ca3a2d7350f2d1bb6034830d2f5514f617082df026a23ca25dc153029a1f9a0a1c1430f422be2060c4310181050e573806905ea050c16780fb125a12ec3c493012ad6098c51044bb857605440a6811300ee077a0a1c0691326083c18689c480d301a4071c27d0f4101a617a84bb15fe2b842718af9113a0b8c15d8143026a249cab786850b0609dc2bf87a50fa203bc2a89301111a098c091936f2a2227bc034869d0d2e171407144bb85ea2bfc0a68af915c2287495786a111221fa43c59533131d0a062778280861b13bca8e430b8fa24c04446823485f71d3487242f591ae087c14288a485e30af4ad2870485031cec8724277a6120c1a07dc10701f508d683796ab2a21083617d814f02a641ca0f9c2e105ba23f20f6c6250405028614280a083a7136c4ed40fb8df20c0c99040a1931e087405040b7883629b2050c013149d00862698f9c8027004c13b80fb016e0bcc4e0895d041a263a009c0130dde028407d82f305ee0bd416d81d30042265c4b588ed12ce0b0c110810309d61c1443f888d0eee07b438e402180260b1c0e980b7014203ec1798021133a24ec1108157110a6012010c20d03a602dc07d82f511d2008449f41d3816e03ec17982f112da26841068942816f03ec179828113820a04108898e8043028400981030dde0b0c07d82db044206e43e6888b3009004e07d82f500260bcc47988ed11f206e415f82f111fa0b6c11082f712661bc409c889f02021e44a99401381f60bcc17b8013132e08444e5401381f6040c17882db0026008405b81d32b8e088437887972e8e263a010c103002603ec1788139016e00840e9c21112d902de108896a80431bc40818221061a03ec17882db016e5d1cba886ec802703ec17980210de20bc416d8013029a259c4e2899d13420afc11081d32ea204e44da88ad013254cc04080e5106d074e17989c0816f28844c9976913e5028607d82f305e20bdc17a82db014202dc4c98b0513e624b451084bb138902de11a80fb05e60bc417b82db0dde074c08180b713f2265c51289cb058606e411087b70f2e167205bc1d3046a03ec17982db016e259c09c88ad2fe654ca05bc1d3061603ec17982f5029e14f4a8880b703e607c4909453d83a6225c3ce95c683a70c2c11a86ef01f60bcc17882f705ea0b6c0a7814d11da23e449988fd11e60b1c26e8221037214f443f87070e8a1c74448974703a6416a3a2c617122114f644687770e3a07c483e430b861603ea11ac0a10a7a1e8407d82f305e20bdc17a82db13162bd44908a151376279c57881b904420b0c08186f10eee1e24a99813911a1028632f853d0e8a4fec009802101f60a5c38884cf01425d4417982f105ee0bd416d86ed046a27e4512893313962a8c4718ad9057e088408181b9285e022407287891f8a1dda11ac2350422267211ac6f1057e08d4485891711fa23cc44f942f044206e4b404235857e1bc40818235119226d45068a8d037255a211ac103057e1bc40a6883f1342281c45981b9285e02240728789046a46da41fc103057e1bc40a68221097622b44d596d301ca022441bc7892dde46da376c0fb05e60bdc17a899712d623b44b38985114e59ecb69453d931e03ec17b82f105e60bd416d89ef15fe249c50e89c109771bc408182212e8e0c363cb95c6839b109cadc40fb89760c340e686ed0026008409c809901f6175c7c088d689770c3413a81cd0dda000409c852f0a821bdc34584bb0026008404c88dd01f6020429e8fe5084e4ea441b46ed931e07361868281061e07343768938839b0c341878275050209ac0e686ed829e053483f819920c1073637686f70df2053449f896112ca250c161822105d23dfc83081cd03a61ddcaf5430d82a2006c0a9830d05660414ab680130042026241bcaf913de19a456740ff8596004c0a8814d004203fcbe747f189da5daa3f6c2850506251a36dc4ed0db51e863f687a1057a053409d828504e2087410f8939114a20444a146db898210cc98386db090d1e863f687a1050a087c4b047ed8f421fb409f8a548fdb04fc4e982c3027604d413888b9120227fc17387f10e9a1fb2408d7352d9d1fc625184af0a1228dcadb96430f2e28bc3c594832a6601dc4b787ef8bfe0fc23f6d0e5145e590c51b453b885614ea3f4c4e329e25cd444847dd844252c23dfc4c10a251e8609d87a08f67109428947a1826a04fc3d08901050a087c47447a18f420a143df8743002600843ee809b0f6605440a682d503bd1f763e287b28fab131487284290bf653a23d9c21f0f651efe09f874311720b041428271128e27fc1738a372c8628bc3e287b5843625ba3d9c21d12711ea633e93068f4304fc4e9821d29a225aa3c3c92d05fe27123b3c4f32e711d7e26f84eb09d23d5a3a5c8d70102263a395c6b10d5607a4c0b44a78bd2129c39484a3095e4d3414d85d4894f0a5c151934d094e175222bc38708ad1c4e36185788deb189439546d7affe5fec89c80cd23590cb6103832d04011b2e34c96948d6b1f8494387b30d5f1e148b5469b840e5a7c1fb4699802e003404d46859f92048233bc0830f49) (ReplayFast.packedGroup 6 0x56dc505481789ca040c18c831715f61bbc40b8a1f09421e4c09d88d9200a520c54e807704c61094b6b89f12da62b42473cafb0dde040c2d548e38276236240bc4e506320c54078847b102e1e7cab548e1827e295a46ec13b027e22ea461c13b11851fe6a4e87f891b72ab421586f291af13d4a6448d585a219fca00488f99d208546ee412b87ee04aa420c1bd053208ac0f0931f007a009a3d8c84116211e8e29f8775a68602823b9c1bd055658a4b6247658e5e549a2d5c31706321f222c3c3312ec222b421a81d50b5e0eb22adc4c928222224b2e85aa86d316ec21383ac84970ec409187970f361ff43bf876b079e03541bb840682bb0174447404d9cce3d843348f74805f161c2ad802f02f601343ba877326961e8c05f93b528c61d940ae943106d2560ca6182bf0372088412587b087bb0f74bce48d18a06137426f8c8a919f0bb420d861724b923262ff933e8a6b0bdc16684cf0a69231eb1d8e3e91831cdc0c8485da6a621748e448bd84724f340ae48498aca17340ad40138026212227cc01309f114d600985348ae7004c2b945838026160a22bc01308ad151600985448b3f004c2cf4555802615522abc0130aad006e009801a8053004c01440158026005245cc0132fbd195e0098656889f004c22744498026112245bc01330b5105e00984168807004c20143f980260fe21fbc01307ed0f0e00983c2870f004c1c3478780261e1a1aec01306b90d5e00983568657004c19542ab80260aaa12ec01304b90936009824c83ff004c0ff41e9802607a20eac01303a9074600981d08367004c0d948438026210a0d4c01303510676009819c830b004c0c2415b8026056a013c013004d22ce02a944091630a64385865c915b073425a96a49157133cb8648a7834a45a2452c19f22c1228e7ca819f034a481244fc4ed06d922762eb961e89670a94259872890eb54b44ec92d9071e46421acc35910e9221627682fa8e7f1cfc18e4883898210ac28944fd89fa53ba43ed3010b3921ee0b2952890ef3d1c8008bd28b9719242e5864a90e71d0ca35445982ce1162434c22b2a2d1ec621884e107621ec2428c39b2815212e9c185129093132c33e8741302e17d42f487110dd60a642d693db02b5211616b97e090832c7ca778b18907f0b8c26e9722906f078ca6e83ee8e9713cc359872d06021c9a2bfc0e50afd1cae279973089f31cb4395867d09f1094615b825081f703ec3a541cd8992073229dc74d0a75141e3a685068fab1d1c3ea4811820e4c323c2c3810f091fb61c291a6835f00140d746f389821bca253c72f094d1ea626587a88deb0c0437a407b898201ea300c4cf0c011fa62af984c878b0a8c1e245538e6e154a3d0c5f32b4d1e1e37b964086bb54ec1ae425585f20952037c10500dd105e20b87c48e97041cae747318aba5e4a380c4e12c2d168e00295b2878b0abc1e243c38e6a0f0a2c1c4f30b3e1c9a2b9c4f3059a0bdc29a454f845a197229ac7330b4614d22a0c67d2c2514f639681f48a6f19f42f242f585ae07b6397939482a7087465141518cfa0b5c9ce86b908be03d4010414f85ee1ce4104414d837a565207fd5a30a01006e39885728027004c07f801b0026053cbe782d505a605344d18a4f042a1fb20a6c21705ea05340a989c4829f006c009814f02a20b6c2eb85fd03d912ee37b973e82a3175c2fe85ff02a1054e03489a104e227020a8c151042e26aa0a8c04702a2054c25d82b305a60bd410b89c50a5f020cb0f44bb8df212ec0f6c217138a073e15e9560829f073c009401b8026006c0a78151029a1d2c52a81cf2f9e4bec16988b92e6a20c452787a114920c7451b41cf8e9629540a8814d0bae17fc51781cf03be01dc0f6853d110d07b60a9814d0e0e1c04161865f048e274a0e7c74b14aa0ad416987072e2622e20a7c01301ff04e407f401b8036004a094c3010565006e10f8787003501a615d88108037053c0a8814d0f2207b403485830bfe153cbe781e325f6182c14b955b0402006c4b2895912a2106cbee401b839e01a418285370a5e150413682850d9a1d4c3458537003604a4a1286b908be0db41ef984514ed160e0a6879105ea07b40a781512d82078c0ef85d7052e080c31681b512c2259417185828f0f087c0a68787057a0adc3c8896104f227ca3c3c14d05a65f3c2eb879103da1e1c0a7956f06161f4c58287e7a60a5d3a3c3c1ed0bae1f9c1718787060e139c3e993052e9e2ae23f3c12d12651e1e0f5814f02a20b8c18387d10fa62234982871d0c16080cba7878686170c2cab747cd844221e23dac4dd2a8107b60a7815103d91e4616a96788e97004c16a85fd2f9d1bb639785fd2a4d028616090008027028400997b5043e1ed229ec7ff07a228da25dc2e305be272a21fc43f25c90836247953483db0c040f641d385920c1a0e7c1cf0a7a0bd20e7c2f5057612ec0e78ad513e65b4c3c587d3106260ec573820d060d073e0e789df04e2273c16e82bb060e074cc2341cfae2e1bbc15d8101029a09c450682dd2d9a08842c187a50fa21ddc0e78811130912ee03482f515e2279cb8b8ac6841b0b8417182dd125a2c141068a2083e7197cc1240e3aa26144a034c06905ea14dc2a080e30dda098c13c81f30976609432f86890d9a1c5c15d82770f211a262769424897714bc07185410d120bd403486ed04c6)))) (q (q (ReplayFast.packedGroup 6 0x109418689a48823104429188dc825f04bc48e4411827e148c09a890305de10442918a4509c604043788319062e201a476c313062e020c1e7442585d61092208c52311ba04fc2918411020204d4481880d9472107e18c8315062e23c405684e9052623b2208c13f0a46107c52e8411050228c2208c13f0a46006c51584111471107e09f8523129628c43788523003628ac46e81351206107c275880c9297148c09f84ed05f62942406c31306320c5c080808310190ed618983170769250e1dc815a924f04cc49a41f3a60a07cca08482d8e8e20b2485d7f906cd23ce013833f08b5238e33782aa917f00fc3d645238036148c45f8a79026a251a45fc01b0e9a238c261842905020bec25784d709e222fc2fd97052dfe250c3ea48bf8036242c17088f3124e29f4a82813b057a031c45f48f385c223cc49b8419157523ce17082bd11e624b496a894b155923ce3778419018e23ca4a5c6ef05c224b449988f30c4e1e363c6893b88de4dba485c01b062a241c489891d08324afc96a94b91275238e00d890b14c604d4543890d118710644964523921613b409a88c311c6148c4a5874d05f6243455084c50a262a1c207892c92972a7457d874721c9238e485813511c62a741408b0091c713b4485801b0e9a0bec531890d154a0b84a8d89ad150e106421248c389da238c17d88c28a470b8c15e86ef121604d4276852305f624a427580c7127d148e08082bd0dde0c6418b890d09d6148a4a3cab5083224fa4a1d7d307d524fe494892d1569249e483892d14d1246e1b283670a4e00341a3490b826a04ec49384ef0e76546c00d890a92131cec1b294b91211242e490890b1236107c45088f11189242e534890b117d23ae260874711d524f633e845c92774b742379256927308744774937925e23c455d4933926a2afc496c2e111e124ae2cb940a924f04d449348f1815a23c2493c92702760c6437883171256040c27587f50f921e5c3c4963d15662312495c01b1142246c483492780362a0c09d891b11c9248616f82e111e9247e34a84789237107c48249098c420642470c4eb0fe91c0e1a1979d0ad61c32212c0b111e1006e215801b084a242400d8703084a238426284f112231d1c28948e1925e04c446f44258e06006c18c8317020204d449784c5098e24d43788425121a1d1c28987c509ae23844774425884a006c488491786725552487c6c72e11242e20a89048e071bbc212801b12161c0c080890f043a16ec3a68917123604d4486491b81065b6cb0f49178e9a16ec21282e300360c6418b82fb09ae13c43e488ef112253d4b03490f92161c0c4878425122e2a944828415157d245e212801b026a0c3448ac21711e924464388904921f130c474801b026a24d2381c1350e05242e00d813512511c0e00d89088ab70cc42ad865f2bda60e42eb87032751242609d88a091f31ffc1e948db8cbe1c1c2eb95ec90e310544894425827e006c08bc1351205006e215811710e2006c26388da8037045c47c84c7081e109448480ad01562a1c4d889050602231416b801a92130b844788a8711e6241618983171f1e58f2478c315062e13a447848f990e223e455f48fd8bae211247cc2e109d223e44388117015a56dc3cb879b0f161dac40b8aa50e8e43949ca85fb0faa12bc16b82d12bfa01dc47289fb022a2b6a47cc871062a0c5c20788fd157e02b4478d3612b6d23ae33e884a91cf1a54009487189d61bc408b810306320c5ca688871015a260447988e1a8ca54ca438c4eb0de2040c83785ab0f2d205e18a8317082a101a406d4b3079d1e360818319062e12843cf81208cd74c04adb8aba824f0af4ab74117822e1e34093866b0d4b0af4377810306320c5c291c7c91019049e27484eb157e139427584e906de13ec291851f0e762ad424c881910e21a9455682090d660c0409389b1015648ea335c6ef02060c6418b813f11ba19ac52e84ef102e23843fa8789200a28c43d9c4c30f65205e09f866b102d23862748a388cd7040c18c831705de13ac33587972b6e28e246dc13f14b9205e39d8a5c900f201c51c480d8fa655ba3c6cabb02060c6418b84e90f1a13bc58386f105de201a3c6c4e902060c6418b813b027e237c52b80ad05c20aec09196430f2e2a843e484c3084a1bc4289873b160d141e15d9642822f045c47081170a0e2aea063c10306320c5c250879f0f26048c06381128a0f0b8408184e9027623ac3c64117822e2374170810306320c5c09d88c52b6e13a43358796822f205c28388f109821bbc0818319062e0b844068901155a045c3c487f509d62afc39b88da822f58f408b8a86900f23e42504507902e201c1708507101b2ad427488e70f1b1e5cadb450792022aa455684ed0dde040c1898319062e0bec54390050f121e343fa880d09d6114455f865f0d66141a480c10306320c5c37784e909420b8447cc79f2b6d201e0818319062a0c5c47c813f14a228e405684e90cd61e5c40393a5156610344d28a5d0c164ff247ec4e909d62afa47cc13f148923ce09d88c491e323c409f86ef02060c6418b8a45147212843cf8ab32d2e29743958a0091e313a409f8a3891db49643fb48e989de1cdc2894817902e1394081813b11d223ae3c5831306320c5418b87c90dde0a3c854908d11be044c1cd90c3019e3e9a474c13f0f2e55ac1388a0105c2) (q (ReplayFast.packedGroup 6 0x255cb28865f24c612b439a951b1229255e4448801063a244a477c12d027223bc26f86ef020616ac3cb831706321fd441789691297137c17097f091df24d448186a5115224a242fc4db12251e36571848f15a1161e515851f884e161a28cc319062e040ca52878c851b04b428f812f10be0a3424985190206241c09c890311de197c35c890d11f71084c11451989ba1bbc18c83170f9222443c681390a32240a3c6c2ef0f190a3628f84dd0dde0c6418b891d02060bbc3fa87c9105e22443cb85030e3a0a34837485f8d4a040c09c85190a411a9648e848f12311486522848f147d147e09c812d11f6147c51f89030206294413e86a48a3f1464081894b3045146615e82e309ba1bbc18c851f0a32148418b87f50f9220bc43f8891042e14fc18e87070e3a087430d885f01cd23eeb09865f09ba1bbc18c831711de240c08187f5105e25a2477c4dd0dde0c6418b965110fe23ec10e87f52b0a040c47748fb89ba1bbc18c831710fe22243fa8801020614fc48646a589ba1bbc18c83170fea21fca7789d50d4a23ea291c42114610a361fd8aac825f0a3409789570a4604e4096890305de25b2146c957051a04ba4b8c42314d10a3626e828c92af04bc4ab85228d4b13ac3524957803604e4525963b13d20adc096892305de0c1c3e8930111772acc558441989ce2ac21fad5bd108904be2918419003604bc45d83f515e62b7c57b801b09a615cc52584f30dda1cbca8d898d041e26f21fac523025e22ec4ab8afb16020b5c279812d1252137c4aa872f153a549c2f485f50b3e1c8c55a860b07e925be310871292db53fc51c496b8e5e5a4a4aec72f274d255e20c812f15c522ee45d895712b925a618e8a3892bb04b449448bb80362bb2407c6c70de90f3643f895d0fe904be291841900360f3440788bb12ce04bc56f814f149504be3778969148a205c09749698dde0c6418a831709e61acc0a787352a3603ac8278a39134a182c48184db0162040c974840c92cf2ba40a78a56917722ec490cae9112b1acc279801b15e60c5418b87352a3603ac8278abb138e2484305892f09b602c42068895024525762748ab087eb104c1fa48f58d66257a45dc95d12ae22ec47a496589b62ab24afc735209d257600d8adf09e61cd4496d51b11b923d639a891d2c46085c4dc48bb92ae22a610b88a8880b0c5418b84db080922a635984f30dea1cd482788f4901f106429183cd101e2c1a40bc319062e040c26f947a901f006c57b8957025a24d21e6c741079a549c40785fb1549203e1e6880f202e2a4a407c2d703ea4feca93880f03da125a407c66f0aca0c4c18a80eb0a8a4a421e6c3c100360c4c18c831728a214dc2f281ff0e82175c24b865f1152114440787ff079a205c56f866b15ed22a6561866b15b5205e207841d08262ab4335953d150519ae31080ea8a4719ac29188ba8cd7006c469892d09ba0b8c33588a1219e5354417860b269e087410b88a9115e06f417f8207118a029420d87f88a47148c08188168a47006c469892d09ba148a496c01b11a60c6418b88e5125a228408184df12ba22ec4af88df12c71ccc4b0d0f128f5257e472801b11a624b44ab88a092bb006c46988e5125a228420c88cd09e6255c46f872f2a3622bc462801b11a602c4a9b495789be257a496c8c5125a006c20d88d2925b1064466801b11a61414417934f125a253e18193aa925b029446287f9862a0c5c212c4db080d106620c842511761fe440bc13311411fe620c801b11a6136408187f911ca045ca3e47f98206106421288bb0036234c26c8319062a0c5c280947b105e1bbc40988df2eea1ccc34a8419084a22ec17b801b11a61364392860b118a106c1fa466b8de2253a212c419003624e446944198cd6109420c801b15321fe49a78ab109c2205c05689588ff3134c00d8313062e1fec4ab83d30bae549c3a08aec883319ac20c812d121a04e451887f9125a2a1a3fcc41b150d106633584d9084a1084189831708320082212c42502721fe426c86ef127228c42108319062e04b427f8903105e040c3fa493989b20a323fcc42500362a6400d812d127258ec49189570206139426687f89273006c377831306320c5c0968923020613943fb87ff12720f3a4abc01b00ee021408c82d3131924e600d84151561109600d8af3025a109449747f980362b243fc89e88cd7255c4ae84d90cd6257c335811b0272257452b893785c223c655d841b126d19aeac28139025a24e4481442582061364212829311e219ac41748f191e213fa4afc103062e0c64377947a92bb006c09c9585149608744c647f98dde0c4c18c83170cd21fe24abc1390036255c7f88aec92b304b4491495792ae3fc4528495789b2255c16b83130632405cb4887410cbe2b44933850092af0544096895705c624a4a7f8ab492af0b5c096895705c253fc17a8abe92af07b449a43f5862a0c5c1fa8404884b1364212494f86320c5c081947a851b0c6418b8501129e20bc147828d0fe925560f68b0092a7282480b8a2292a3197c98e494f86320c5c07f8291052651ea4a5c41b122523c620d8aba91bb085c4de48078c4a5c9a24bc2d709a6125c01045238de2109618c831728f5106603b8953079d104618c83152eea4d1c853411786320c5c37884e30fe9006e291813f022e148c09f841114ba006c5158a390832) (ReplayFast.packedGroup 6 0x133c20f8421150d1fe61fd841f157d1a4e09787f90d26107c4b34693915e1a4c1fd8b010996023415d82c114a227c434385188d2722bc09784df02360fec046810d00361a4c03b81130f1620c4281814108420b344aa8a9c8d2722bc09787f915c6124c53c84df116a20e434948b5915e04bc3fc8ae3092629e426f808d02020c6418b879f0d2620bc3fa8293024602b455a4693825e140c20796d70d262a72457c11b11435d44046810d003605023fcc08d025e205c14784df0a0220c43c5811305260314abb441f811a04bc080841b083d1fde09989288c3304cc48e43fb8fee186409784dd011a0c6418b95571062140c3cb8891026624a4a88906f07f62ad23fbc2830c3304bc0468319062e555c418831d025e13740468319062e555c41885030c321e4c51c80d12fa102260468313062e175c2fe80888f0f16dc3254739899606a4386469388262ad230cc08d025e040418c83170de21374250441986da01747e1408993320224a4788f90f1d0a3656d8b072df2004c2fa85e9041f1adc356815a825f006c1078317063204bc57b86f1011a04043fa87d1051a05c4525428d80360c5c18c812f15ee1bc40468101041e12843cf81331176248a107c01b025e106457b412f803604bc52586931592083c56f808d15da04cc491963b13d25dc41388a16825f006c576801b0c32248c170820f15be13943498ac9025e2bcc046872d0e72285c46a89e915625b4c3c4930102424e9414689bc8e73006c1078adf0c32248c3498ac9011a5dc413e89e88c33006c30c4693803604bc57984f915d9186646e801b025e5afc5794519859a1ccc388448b857603c4272868487a70b843d2420f803604bc579872f07a613cc00d87270af20bdc1808a4b137a083c30e848a841f006c0978af3041e2bbc4c6448b8036122c564808d07a64e9c50b8579025e2bcc32f975313d218840e8448b80360f4c2798727054a0a5c2bc812f15e61be421984cb0e224d3425f86830cea1514245440d8df21ca425982970f0e12fc2e6934c87eb187425343d380361acc57643cd886613dc243412f803604bc39a8aec825f006c0978a4b079a13dc49643cd8036248c558801b025e2404525428d8602006c1048adf01e253e450b412f811a1bbc080801b06320c5c576814f0e722b7c097892309ca1f243cb8ab12ad64e9450b94f9137904be00d8aed029e2b7c39c80a30c162ac404686ef02020c6418a831709c21fdc3b5960508190236046801b15da006c046828d159204bc57986ef07ea248c0818319062e0f4c4f483cd29dd0f4e00d808d2c7504be046801b11a63fc400d808d07ea248c081828d11a60c4c18c8315062e2a6424b861915be13940978af70e5a4feca9383d30cde19ec98087f521061514349956b142d04be00d808d025e186456f83f51246139437885188c331d04046801b15320fd449188d307a6186457b866b03fd18660818319062e1bc447043d3aa4e175c18983170ff60f4c202c07700410fd600d808d025a234a146c01b011a234c14689588523138cb50428d811a006c558808d051a023400d88d30272292c461851f14e50a36081801b1532105420f41bf838206fc97240eba72e11f2046c08d118a106c075411786620da2075c08d11b2136c281882f269e1014305808d022e233414688e50e6a03aa146c4db0a0620bc9a787f9014a22340468319062e1bc4a5b87f5115e040cb1588a0822f136c281882f269e101430587f9014a2234046812f062a119424788cb022e0a4408188a11fb62394a5b92af0e3622bc45a869508de4c8c0c5818906da40a208bc831105e0c6418b87c9022e1bbc47284f911bd0236097828d11de023449f84dd0de218643c688d1091e241c09683f50d49241e2108ff11525234626e86f11586146409686a48c3304bc14688ef011a24fc26e86f10c3223440968933120e0fd608183f4920f246424a8906926710842118ff114c5234626e87170de204e40968a511252612408185ab106225c446846198c3204e40968a511252612455a4619851a023449f861911de0234146893f1fe216ec24b83a88c330d7c0ff408d811a04e40968a5d157e106c499408d825e0a34477894712ae0c4c04686190f1a1cb4b4993fb2a4e1a942b2866f0206137c2a2869312ce25a4209909f2562254c2d583fb05ce59aa4b4c103083d259e556848f15511d9621c84868c331d94279872f0bd217d49fd859f0af21514329848687eb140c2d58830811b0b5c24b83f50736259ca93872d0f1a13cc1b0808d07b61862046c4d30dee04141f884bf087602324b3d5bd00410fd616b90db07ea00824abc2d703da125c18983150e5e4a5a049c5650d1d02360468093004d251e583893795ae123c57d8ae9112b22544b348ef851a23bc29b813914ae04b449b892e922b24c441548ef851a2454477893f8272295c171812d11e123be097828d127e245426e8139025a5d8c528802100ee23bc54e8331128e29e249fc91509ba1bc4571812d0a3224a248ac13915f604b45288915153a108449f491585ae2552477c313062e10841e7880d9262140a2c3cfc311ae017403983f70175148e39a830304122ab2146c28d025e04e447789150206255c40684230b0e148a4abc4df0dde040c2d58797062e0c643fa882f12952456477812d0272006c49a89031252))) (q (ReplayFast.packedGroup 6 0x5842f6952885cb08841724555ae8a2024a5b40cfa652033a29ac41b08423cca291c40f0ab5148628184dd1ea512ce46d8704883f005416382ef0a0649744178831260222349828ab326de6014383864f0afa15442ed883c813b027406280d12f09106610e978888234ca4418440d982e08445ff43fb842a2f9a1dac5ff27450c661958840862f134c7e841918d62064218ac2ab040d0c4e20986172fb907de0de83010c4a3fec99784bd0cb21664195931e825f18942598301265e53b47fd86f9059609fc0fb9624818f197c932408d85de1e92044c33f2d5d006e3978a74802b005455a808d00360224181812f062a0c5c1da93aa811b0c6400a812f0f1a2b8c26c849314f2023454e840d0662031c57d428d8b2e1062063c08900360c4c18a872f0146413c1469296811b005455a812f018e2944046841312090c6600a8089011a04bc0808319062e2ad426d947b07f61bbc3978afa87f702340978319062e04044b043c98872056a1dac0a508364d52146c5910831022620f801587f60234097810106320c5c00a8abf09b60a340448b070dde1fd44178949081a2a92044c28d002a0fecb82981701122a92146c01507f62b6c0978abf011a09f44fd96d302231e2c067c8310639005600d88f5002a031c0978111051a1a541e480cf147e0ed452243c9825e283c1da8a12819f023415d80cf2d990ed62478410851b257c00d41118ba6006a00ac111051a005439a808d018e295c15d80cf003613dca8396cd14450056067801b018e14f4b2b8015056a2824b668a30851b006c09783c9011a040418c8317051a1fd41478f8b13c204ba146ca91025d04463b383b502220a321dac12f076a103604682c90dde04bc0808319062e1fd43c4882f10fe520c28194110e0e01dc207865f0bae538a146c6ef00360234097810106320c5c54984d928f61fd4249887f14c6504432f845f066e0f0a067c7d710021f4c3c587d10036031c046812f02020c6418b828d081a148c39688f70a6a136485387f50a061484be880cf1f7914d600d872d11ee023456196d304fa278a291c0c7025e295c56b983b124110363e8801b011a04bc0808319062e1bbc3fa83c989b2136c291428d8fa20234097810106320c5c3b384f9051a1bbc3fa83b589b22592146c7d710021f4c3c580c7011a04bc52b8ae905765f4426c85ef00ee140c53e840f2dae4004550401b80360234097810106320c5c14683b5123a1a9426c892907921f443fa86ef114224ba1e4c01b011a031c48182bb07925b3447f43c9803609c449443b5803624a41fd801b126a031c4548902851b023400d812f02020c6418b83b5123a0a3449786ef10be51ea1dac01b018e240c49c812e851b006c1fd89350e5e006c097828d10be1402146c01b018e240c1fd8935274e23fc16e808d03af0aecad140c7803604bc04681d7051a04cc49783b5079213cc29a890d10e21414063883087930ed40eb828d003604cc497808d025e040418c8317123a13644b143b5851a006c099892f03ae04bc1da814f2ea21a921dac01b0fed0a36099812f011a0c6418b86ef02020a34a3d84db0036244a146c1d700360a34099814f12510a36146801b0c310a3604682c90dde04bc0808319062e1364247849309421f2c2d58793111220c4a4187070a0601dc20783c905062b4454e96d714f1075e00d83fb124d0446046812f08420ed2063c7fd11d9006e00d812f018e205c3778293023623c2063c7f9025e137c046810106320c5c063828d0dde0b2425087cb0b561e7c3c988891062044ca0887070a0601dc34f81110bae075c2078a8f147e587439e8aa92a364e944db428d818e1fe400d8937025d031e00d80c70dde0a3457d801b15d222543fc428d818e0a3c377801b025e137c046849314fa0a343cb93010f1620bc089850300ee103cb6b840c851b031c377801b0aa9031e00d812f09be02340808319062e12843e5879f1112031c32f9411051a1556ab58afb04e2288a146c08d02020c5c18c812f09be1f2c44480c70cbe50443fc801b15d21d9c57d40c7811a006c06382bb05820b2452b827513e9031e22f808d02020c5c18c812f09be1f2c444801b018e175c7e6828d15420cc49328a7d0866124c574428d811a040418b8319025e137c3e588890bae3f342d5883100360a32063c08d025e137c18b8319020212843c9811300ee5f9c2d588310a06103c3e58889003620740638fcd081b2a84146c9491575031e046812f09be0c5c18c810109421e4c08980770b5620c428183c903ae28c406382eb135a4cfca99897c818f023409784df020216ac41880c70a05075e0468101062e0c6409784df0b5620c4250879f1295006e349801b0866132c0eb828d09e61744ab188b50e2219d42aa85790e2610322aac5550a8a120a45ac4f3052e0a74394955d0b051746279843309961bdc386934d0d060a5c14e85830ba21ca2146c1d707f62c041fd801b08821a4c37f828c8037006c0ebc7410e5e107a00dc12f003643c440b401b825e137c046810103ae16ac418801b0a0522be16a87c506865e742b5870e83af04bc26f808d06260c54147909f217a006c28190dd10620e6c3c583dd2206044c883905f03ae22bc16a87c50e1e15ac1a148af825e261c24a8976883f0fec580401b8d26046c097808d021a006c0a087f90ae6) (q (ReplayFast.packedGroup 6 0x180c2f8815a819f033c26b83211b42086c36a432189ae04fc06784d7114209d473281bd05e63dac0978f7309ba04e40998bc918fe0b0407e82ef2fe6044c4178320825f5bb409748a19c1e085436ac27f1a3d135e0678eef043e347c1428f6e83b74dec31283010b7a1cd4ab987250d560caa067c0cf03b604fc36a84d7050a1e367768745843a367a36ac21f0436359a26bcc9f043a338a20cc5990da9103620c892283b7033c09f80cf081a076c3a284d7061a31f43c68841a6021fe63e881268e8b3bb40edc40d019e1fe410f82bd0e9a0c3409a8823027621041428be71a1656dcb2187970e8a340499484290bfe076c020982a912b10a42ff8894913b189c9b74841850a2cd23fcc0cf081a3b5c1868ef1026a31141778ab302761e5c5c8878b0592590ca418ecb00ee10a42ff961d05f51a4e3fc875710c2214c30d96430bc510362068eed042e383226bc135019d1036142840d19c6085c65a440d843e08546eb43fb9de2085c70841f79722085c5b040cf819e1a4c7b440cf819e07dc1fd81390266135c349884111ca10342078423178e55247c0889d0b563dc244ecc5d2f6e156c62748418c4a1cf4472840f08360344323889d176d1a4e14180ce881b2d345ff85ab1b450fee1fd8d9d0422382a1fdc133050610320fbc0cf03ee0fec34988ed1c151a4e10a827f1a350fee0fb80cf05960fec099828309ae237c46e43fb83ee033c099827f07f6210406781f7026609fc1fd84df0d2602f439e8283178e451c06980cd3065210645082151081228659a85ab1a410fee1fd8c1690832d8470885ab89be0bbcbf9948301a20314bea441f9c1a085468e41f78272033e0678141019e16ac0f581f711423bac5218d67188a3b5c42098010836107c77848a1843a2ffc6ce98491b1921067758c4511a63bb20fbc0cf10820af40fb8c7b05c23d3c7e495b683ef210415e82d30b56053408280cf03ee208cc008535303d07de0de86f90602264415980a503ee1cd429a978518f921062d5814d019e3bac6228ecb09be10842818eed105e234c98088c48b57106449180cf0b56085c7058c17309237f22d5c0cf1dd6375c622859d260220bc7758c4509be5614bbd8502819f04b448e80cf0b5608745a68d9d131221046d182e31242363420d831d24ba20bc41886110c1a223498297e32ca25d3c327855111dd21068518d9e8b573bac6b38b9101f3551476b40cf85fe228410f8927019e2f1468d8f6d05c603e4b8a871d0c164cbcb938ea7035a01a2067c1bd05fe041c49480cf0b5617fc496816310823d4418e8831260a4ca4b9a96510532059432f88e104da534c367869b27b60aaa496cd211a160c4418e48418b560af42de892d063a20e43ec826d10820c1a496cf53107e182c9f0840f304516ae29a8521106220e43c587d9200a05c479f40cf84660b3c06785aa92530af45db8bcb063a0b8cad1492785fe1894997817704b60b3c27b86f50d2a249c7308d1b04a209b4753492785fe18949978177037a096c16784f70dea1a5431490a3178e249c49485ff1a3a06f417f826d02c61b44a40869a92533924680825104da3a42493c1111ea122867758b911dae0c74418878b200a3b2c4508eec923b106448e89239a6e085c6b3491d923a085c10f8cb5050a383248eceeb1bae2e4410a8ce3123a3bc44678ed6924340149a1853e923b3bac76b831d10625cd40b283c31dd90446088900492330b040894913863a4d0cb1e490d8b3a4c0441784df13c1241e34c93d6920b175cb16490397fe02b46c6490188525872470c8e11cc523fe19596de91f3368c5e595451ea523c619e80772d5d23be00a80e691db04cc5e28c7b025e5b747b6412f8e7a04ba472c13309ae140c418878b178e54cc6cf48e18cd23d7a46fc41b1ea123765e384110a05135e26b98010e7a546a45ac4df1169236e3dc880891b31d8440448d58c4a0c040de84bd2929234e31296191cee3b5c468c31d26b65a5a450d0a31dae554420d831d106223446b395431141234698282ff029a17fc0848b912e6a4ca4718941103b60a64b8b865f1dc25abca699265067a0cfc1fb843505564d62465c503268220d2462cef110fb2acc76b440d9c1a103446288cb10f922ee3ca94ee881b04e45db88bb081923364678f509197106c2068d8d2bca1672462c4df081921f62819543105e21f45ff48c38846550a45dc5a70b3922d626d8c68837706ec40b46938d26564a454c8a9010a020c5a648a99b0602045d6477189be1dc42ce48a1825a2e4244ac74d2d051c4e980871290e331f41708c7d2b6e3d42389c71317fd218e2ee885f8c36218c40b485789ce5a82420c2e305ba3aa241ec6fb26f9209e58d95b7176d092e05684150495209638e860b0a75208e17182e119011fde41387f69043178c00ac857102d002e00a800a8ec700543b14817802a2082404c01510491fe600a94608a4b005429247f7802a208a3abc0150ead1d8600a87608eb300543ac47cb8672117a3c6cf5115663dc2389cda315663632352c4e9015a190234fc42b1595042617f81070bfe0b3c0de953b292a572c4d380950556042434d4693815602b46fe4619a346035230bc5112555148618e852084b706f417f81070df213dc85186f50c4a18a4159932f0cb2096c36845d1aba209840ca45ab9caa342c1aec2cf06ba) (ReplayFast.packedGroup 6 0x3bf2497c14d025a3134a988ed30842140c4179301269e239676f80ad07625a5c2038e7f069a146a454c015062622a4472892f12a7085c6de492f842e38247fa892f1c3923960a688e4925f244ca7748e59152612400a83131cb6612426f88e4922721fc44493011002252a472cf4d1e7210847fa850313d63d72454c015062604b463c8c2d025a31c418e8831260a53bc47243139df604b464598491eb5005600a88a9025a0b4c1899763099a5614191811900ee244c2d48947037a16a426e88ef2fba5e14281860b014a20e410387d905f224fa489cc6d12263182189c015115204b4189892f0b5205344a3c2171bfd24be0a688df042e304a189c3130b522154417883926021f642ce8127127e3d644978dfe927f395c4968e9c86270c4c636831d10721f6446f8c89125e30a461b892d856e5b3246fc8cf18310c4e18988390fb223e2189c31d10a9005600a95852c26197c3d488a9025a0c4c4a982b7128e24b4b2880cb119b5b8443f4313862624fc63788fb18b10c4e46688df18de0c4c60d48d39e96233c70340159152234cac2801512a716a47238421125a3fd472c401583960adc00a89479fea0b8c2d48f372b4614fa00ac92d08420052470c5a9042e37c42108ff5125a3802469d585115204b4469893f184e319c62c853f106220e498287d929de238249fc41b063a20e43ec982311c1234e09688d2915322a449a89398b523b6a49bc1191143022c4504935825a3122497c2d3020a06f417c883d125d24c6301868e925f17f43c888450ada1a3a46ec5fd263d22a6454892f2b0a584c3d4865f11fe13742d485031c5a237476e492f925e22a42d48e2d1daa16a42c08ff51db924be45485a9125e38b42d484dd12623b52499d4ef1db924c60a68ff11ba63b7445d960e925f22a42d48e2d115216a417784dd11fe3b54281925d092a20bc418860b1d724c0444693050b3a41bc9b794ef1ba6029434a8edd2c6600840458091004e10ec06d82a126b122a60968c2111525614b098c3f0f52197c29f8c4b11bb20c416194ce915304b462188a91882233c18e8c0d10624c142c294ef189522a645488dc90ab14fc79a40e78afa5944ba7864f10a90056065906f29421e5c3ce9305112e5944ba794ef2a22193c33385c501ce2a2c2be8014925b137c28188390fb2049a453cddd1b6237544538dd092533b4476494ef1c55249e43d82aa924705843c8491d8bfa211248acc711227245418e4903837a077a47fc41b08423b1a47cc2e3130523be20d84211e6923b66dd88cf1cad238647085211855238617182b7060d234e46988dd042e2382472cff5191923867fa8c1a91bf3fd463148dd9fea312a469c8d31842085c60448d391a6313410b8c1c91a722a4466c217118b23ec60848a9988630fc453d4ef268214fa43ecccd194e233c66148718cd230a2413c1bd09e60c0431286f50d7a1b0c47f48238c4a4ff22aace2b1b62155471647d5914e498220fc713019e03e416685fd15de208c20f931f2d861e4220fc8230faa107a411c27f01f11f5614180f88f1b0b9c3b9c2c12c851d1609980f88e27033c3a480f88a6b04e407c4273861209cc96d440d870e3fea1d1d5e5156503e606780f907461034a68878c8a0f0aac323440d8e8e17ec21496ff2e0a1f54c15803f27460d221d1c0cf01f25344389840d0a6a0e8c10e88231b062d345ff85071b190e8e6228ed7015a3b2c6b38b91188a0e8c778440d819e03e4a68830d08191c4e09d80f88dab06249914535826a03e607c8eeb019e085c705963b1ed2148410e8d9c8a431d0416a85fd15de5d743378772894f1894253951b09463fec35886ab0daa07a4b7e41af835e08121fdd75d06ad07de24a832509fe24c41ea40f983ee05040fb83fb01f214d438b82e3043a36345a6841b0576568c290453583ee0fec06788f92d7e10320fbc3fb03ee03e40678ff10e890fee06781f70a6a0fec222c64102810fee3e28741088a0b540f683fa8c834c743c8856d05aa17ec98f803d037a041c08482ff293612ec859865505561e840ad45358f8a1d0416a81ed029a11141fd41f781f219040fb853511521c4c29f8831043a1e2cbe88b4c8a6b04b429a4713843a360a29ac5350e2e1484417821d0e2507de07c864105c61c5c06782d50bfa21c429a85212fba20bc418860b26021e2c0fb8791037a4c7c01e807727be5f4410382ff104d07de10b81f72c7a37d2438c0cf1fea04b429a87170a4220bc98088708c8303e4067864110fa103447c96bf028121f63208535025a08745ff89032f091b561ab981a8c83033c16a85fd0c8214d443e8791037a4c7c01e93df13221b5243ec0cf0c82085c0fb8df5122637f2320c6ed1ea661243204445919a383207cc0cf10fa2e442228ecb01f2231477885fb05aa3b5c467831d1bae20bc418931f26021e2c03b8ab30226311416081091c61231639787c501f11116222887d819e21f47f88eec90fb033c76588c51ace234c778853f105e4c04096887d1889234e04284210e5e25aca938c450bae137c28188310ffa52f476b48c59fea3bb2450c091004d1b5679f8bcb2c7a1e2c4188520888b2e4406784451dad19060968c8089af0b043204445863a20bc418878b0ffa136c080808320020284b3994bd10560ec41478e310bae1fd4b5984451dc103e607c8d668643)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15540478095004e09c426e89670e361a54244935f00ba0a143728719092a263444797bf0cd232fa38cc9b11ba91a463ad85ff11ea1a441e487188eb717fc27a82ff275624ac3ad8555012a04aa1e4c5b50b5a1b8431a94090f420f2238cc643050a182cbee896c8d2323d44ed85ff09ea1b7421d8555012a04ac13886908dbb1b7ca04469180ee20dcc0388d30f4a2f0a2aad62f03c50cde47a85550e8214844578a7515de1294a0486950db221d419b4555802a1a4436e80150d2223d44d784dd0a0620bc44693ab1256129425a8555037a229c244851b050a1a5438c4555935e13742818831260a5bdc2aa85ff07d60d242b085270a524fca36ec8f5135e13742818831260a0b6c17f925d0aaa182c4a093e08d2323d400a86dd13b61a449d58989114e6112348c4f50dba1a4447a82ff135a182c32346dd802a13d44ef892b087210ec4c482ff0256229c24484030dba19140b182ab02d6271ca3a4989802a23d44c489da93bf23d44ed93ab05fe26264c48837892a141441c87d9062620da4c4c98911a7608c46949418bfe0a8c14b85bd0b6a058c4a049db80464c3c26e982093b33aec5c496d31c5124c616a84a508721c44498934c925713d4a04892b090923de39688f693af3b3c0418b94936716e4322499f933e39044cc89b32e2e3caa4eac03d27bd274e6da963d16a92386bbf88e10a0a20c43c58e35139e2e524a9c9530a0a27462108f44939f0284c0880e51d9127367698e3901422e624e5c50510621e2cb698999842e2d924a9c8310f1626644a989c9ada62f424d0d7c3133e268426e850310621e2c10b8de116ca02846d949c7a516078a4e2c9b90846270e28288310f164c144ce89c11cd25b4c5e749c1842e53bc6dd49b9a61e20ec18387d30f164c144dc8f1b29de39024dac5fd302d26b600a89c109ba0b8c92e871d29aa108c448888d136a4c144d6844d042e59446f649c19312008c211849525a926f60bc825093770aec5e949b99e0e2e940508e42936f3aec5c48e292e2e3b0a4dac4231367085c6f249af9dd238e44d78b989363085467049afae2e3bf2189c285062520de142896c82c702540b18836935b1e2443f92f1174a2dbca778b9e93570ce41d449a9929e5bd436649a5852e52124d1c2b72da25b4a19bc33713433b1410b8dee93333ba44c4c2171c110cde26e933120c905ee7228ba701ca3c7a03ac075011e009a094c6f9037a04a200ac015066e1d9c0bd493789be5e0a0bdc989066e005435984f305a613ec2448979090e24dc9af8439001a0d8cac28119126610b41a2828504fa266437496e525aa495c951924323224a0c001844b071a066c0bd49998e6a0cac3254989866e00543599633126f1acc27982d312f2121c21d893692f71224ad792ed1f850cde00a86ed066d17c68c280cd23d1169e2f8923710890cde00a84f30b4e1334baa95852ec6584c4bb8337284a53249fb836112f5169e00a82d32b0a04b44138989017a169c4cc92f7132723bc28145a78d1a13cc6248edb130a23fc2d380ad2452179c31b93a69313005413182d3025a209c4c485a798923b6c2d38992933f12544cec2171c0921c64388c74933320bc98089991337085c60c49998b3a265ec248dfe932716746e996971b7d263e8fb80cd233926368cc80c92465262e0b092fa931309e410f82172f0e61246584987a46a4672302d2e10c0912360f281e302d2059c0ad81b1275610e424649859c6a3be43348ee493070c0c2f685f90b3e160c4c0c62f2b5d25f630e85d492ef25dcbb1497b85a6089c49b4979894a52624bbd4db2c251816112825e8be718142f9815a80eb01d40134975829a02f24b8d6e329ba0ea233fc67f263925b610f8217197925ae76f80af1bbd25a602e848892cf0bb4c0549658836108479c46918bf2100c243843906561a442d686ea82570bfc09549638dee13d4219970911ae19d425f85970d9a06a4b7a83bd20792396b8488e52739258607b84be92b30c7476f40c3a32248b406191f292af55743d0493588661124107833d305901d60d880749267108c20d84211dfd239630185f1041d238621197a68e331adcb658718914f4d7c976932e90ab13d4059885507ed15564538555119e22a64998ed48cbb10e432e485588764b92189c2e3043e0c1c15b82bd1995005609680152bce0c4c42a84df11523b4c2108503105e4c049a788e506263bec454c01504f204b418988553092087c6894855989a09e4406c21f17d90c4e00a95e7062620342d4885511c24c042ce8dd290ab005442a8313101a16a4af3827911522386417853f1d8d22a61328235a60222349b78695046a122242ac015062624e4406c27d12690c4e00a95e70626215447085a904f2203429f821f19f9203613284dd105e4c04446880c846b118c11a485591520c4c2d480152bce215441793010b3a37fa454c3130b520054af388a910aa16a441c87d9024e3d62454c3130b520054af388a9105e2152454c1050dee4c4413c888d26021374406c23508c62a52189c01504fa04b413c821f17d5005600a812d05a60c4cbb184cd2b0a0c8c08c80771152137c4ab8ed311fe3b7c406882a92af137cc248f391cb6255621082b7125f140c48ac8390fb255ba454c91518c90c4e00a812d062622a4a988c4d1c723ba44978ddf2c1e1e5c98294ef1fea) (ReplayFast.packedGroup 6 0x229c4b18714926b10cca048695063a20bc44697e317a124c600a894f014a001c4708433088e136c073893113061f041a68407075e0ec40e68bae92631dac419831c91c3238422380e7002a24d44988bd1119e229c5b24931802a039c27a844711c224d40838007129e0c0cb5f872f2e765bdc8278931274e5d6424284bb06c206c249ac31d10624c145df94ef179d2386073801516ed234e1a68424888f039c189c0151771039e003801501ce103c20d84210626111c04e8c2718b21b7463797172d4e319a223cb73162e2ea415b86dd1776244c25994ef17690c4e210841b081e0c4c22386dd0842106c2908557842e37c2223c5570842106c20788d308661d9c470844705c63cdcb8a88e593ba5022470c40f088e2592469c8d32e2e5b4c3c588f50fa605c47ae48d39e623d2c47a85ff1e9a0b8c41f97150c165f8c3d08695091225e4a04953906be10e41f5833302b5155e210841b081e391c2dd88f51cb6137417180d127c25f44305968486272dcc5d48447176a1b741898bba888f17fc27a8107086657b419884c912ae54f422443138cd20bc45bf821f04de2cc2073c01509f60504223800711a6039c28d8313063a20c441c878b0fb209c4b1e96d3125a1b74747451b85aa2392189c31309ba1e8c28188310f165b4c36e8f30862723dc7a696d30f161f4c4968e9f0d76146c4bc835f0e82155a073c0e709b60c74417883110724d3c3c587d92c7a24b418984332d4e557c46f81711d310c4e18e88310f1620e43ec892d2da620bc9a784db11be0c4c1388ea481cf119447084dd05c649743d18503042e20bc4188839111a1e2c98287d92fc65b4c49680e71e965a9c79b48e191c210ccaaf87671eba3a7c16e82f10cbe19dcb4d8f3891c323d47ae97171e99234e00a844711a60c7441c87d9125a238447b8271170e233c2908b5691c30c7441c87d909b60adc4708935109a2f4a49ac31d10721f644968831260a53bc49a84332abe608c5c34935970209bc10f8b3291c320bc9a788de91a7234c5dd82170a422d72469c8f530462ef2223c01509f60504469801511c20c74418878b2c7a111c47b86dd1ca2233c29089d2888f2384469831d10621e2cb1e882f269e223427a84db000e005446f844708665094b5286952fc63942223c31d10621e2cb1e84db088e393c2ea82e324ba182c2dd9602888f1e2cbe8807725e258f498281010dde085cb28974f3046175c7288e5f1b7a111c3e483af0b76109c9a283f10666580c4bc861f041d237e4a780a511bd2386469801511c223dc5bc88cf0a422d52470c31d10721f64417934f09b6085c5aa82ff2756029446f831316f1237e35995af08171224305834d0815234e003801516e6027461388d31062140c26e88f51cb5234e469809d184e1e2cb1e8e470dba23d41898e5a91a7027461387d30fae1e2c98288012c7a4bc428285031c8e137472d88f71cb2594432f844d2d36394a457c4f3101d21f663688df191521c66218c212da62c5241bd2f70a051d6e4388c88800f005427d80070281168662185a91da9145e0558dd2800f041c27a80070866145c20d8933084613244ab8f11066f0cdcb844517800e10cc27a81070002005427d875b0a2e24aca0488d7129e5bd42cb875326ce5c0400b800d0b4220da28bc015000e10cc27a81071256502446b86b726ce005c0068517106f13ec216809b0dad1d6e08385fd09960b544da8a750e2a1cbc45389628b431324c1684bf07ce0f5c06145178992255c19bc6b71269001e19b80070836108c78843c99dd238e4b698b9884933b6c4678dda800f005443e83372efe1414418878b13b220cc3bf83c905aa17f408d875b11c24c74aa79237000e1f1431f88af10865bcc36089a9014a24aca0585550fc21682003c3c10dfe072c2329251259a20dc28b8249000d21f600a83c910fa229e16a82ff0c821e4446e89d5275521f627d8015066e0f243ad82d50bfa229c216931d115e5bcc136821f042e2c9443e8cb30afe32f2457d54f2812122421c940b0d1e4eac2b694aa914f005419b83c90eb60b542fe88a72dea24ac25284390e2a1a3caa792370abe4fca453c837134214144a98831107226743c587d9139624fc46789d2906f4c7426796f32a725ec445f83f08eb7253c3978931125517567368f672da62f4a2b8ce6b13923d921e4c015066e1a3427d85712efe26144db92e325a20f243a94571802a0cdc27d85d5085a1d6c4cf89c2879310b42ff894f12f60f24495847f0ae215541ef98408ae317fc31f86370aaa1e841ef859f0ae2059414345d5866e13ec457883705fe4eac49588a7096a1224c2285d50ea520de4578015066e20dc4c1894f12f60f2449596f7094a12d446983eb06921584325872127c1234e4e2849513323d8c7a481111e7522be00a88af05fe4eac49588a7096a122434a85d52f1e008a2eac1bd13060f2431296550baa26cc2cf48af802a0cdc41b8983129e0f2449589b91076129425a83f100ee1e944cc483789f61d4c4cf92d487931b1c4bd4337802a0cdc20d893308462e7471e8f0b2e2e1b74789433789f60cdc21683c90dbb1d043e24691a206078a1e4c01509f60cdc21685ff11ea1d6c34889af07921b74138896724ba182c32146dd802a23d419b84fb085a1a444d784dd0a0620bc44689b707921d6c2ff86dd0876)) (q (ReplayFast.packedGroup 6 0x52540f096010c861a640b381ae8f83192432385ad06551ed6252954a8a3725e4a9c85ff084e58cc1f8851b044e0b3c9d5807505464c52363c1c12c9d19fe21383330b6e0eb229cc98312f625e4a9c9633084e0fc428dc08f01750e6e003801509f6089c0a0894f2b5e5bdc9ef8621073513560a086f908c3260c7c68141059e253c18186bd0d865bdcb0093e3055205a4230448d8b2e162c1d5439b93060c0c27a82cf2b5e1874246428f802a13ec1478029073506ee39081ba80531324219802902810e6e00a84fb0282001c1478433059e005408384f5073606f4a9d82ff2b960aac10382032c02120e19585990b36120a1cdc28f07da030e00397d70866005427d940911ae111c3a980c304c6165c16786cd2e0214e4114824708be18ac0b394a307361922061d4090b2e13ec216893312564d9c34c80c2888f10cca0488d70b2e089c167894f13061af4b7b805d03ce06c42c3816912fa056a014c10709ea255c219940926ae499401488d6851f005427d828f02810cb617182dd18750a3e1478007059e005427d8107088e0c74418878b2fa201dc28d81bd05fe572c084953b263e237448185ed065a1354002816710a9116622c81de8a370a3c223831d042e20c43c597d100ee58f4003851b1bee17fcb25821f1971146e1478447063a20e43ec82bb000e099428d9807060d146e18e882f269e136c20d88de888f001c00a844705fe06f416781072b9654ec15582030212081cb00832b0b3612562cc8488888f0fb44a3432185ba0b7c6e2428f802a13ec0a08447051e001c00a81091332042420d867f11ea0c82223c01509f605041f6828f002a0c744189305000e0b3c0838447037a0bfca9d95cb0556081cb0085d70bfa5d3c5e74447802a0fb44cc440b843e2cea1f6c27d000d0c8619088cf07910a3e00a8bb9051e0fb4003867f10624c1400a82cf1776085cba7821f16ba175cad88b3087db005427d8141000e005447a964717522ef447d8bba8793608c5b34321842e2da2189c42117510a3e18984fb002a05040038015051e2ea4084821716b90a3e29f88f5177908de5d18495177d06ee3d0859e8137136c1d88413080d001e003801501360a3c0dd823706420f2418e882f10624c043c580a12d4e30fc2d496971da61cac73843c9962a2e5418e882f26022acc3b38b98864331045c684df06421e2c41885032d4e23fa190c0a12d4e3b1a11bc007037610cc147809b002a08dc20d84db06420b0418e882f106222349a7878b0142044cb5389d728121a54aaf88df1ce254044e64321846e001c0dd828f013600545ca84db083613d4219851b2abe2e5c5bd831d058620bc418888d269e4c14382865f2d362e2c1d888f51732233c174894d16b21c6c30581bd05fe1a541038483014a234a11bc1bb051e026c00380151db62e34b538ec70f4623d476f41bb851e026c00a81bb046e136c20d83c9063a20bc4189301269e1e2cb6988710b4202b4b4b8ee9064239d21e4c4db08362c5405685a9063a24dc5cc882f05ce13cc9a7840b16f508de76a8c41171a5c5cb698edd0f124c042ce8dd30a423b6a0ddc28f013600541f681bb046e0c74418878b2da63b9211bc1bb002a026c5ca41bb802a026c14783ed09b6106c0e5844702020b0418e882f10624d3c3c5930530225b4c4e78113147a01e446f86dd07923b9c46787050cc6199c11b81bb0bcf09c473a41bb8de20ba44a687770c1a18440dd4447802a026c14783ed171e0c74418930529de2e5c47b8b99119e14845ac43ed9daa2e34b8b8edd1db623dc76f87a30dba3b1a147c09b1c6a026c716841b002a2db426d850310621e2c003828f07da26d471b43edad4e4014715428f813638b420d801509b6140c418878b105e4d3c9808e2f051e308405696971566387c1e4832189e6102a147c09b1c5a00545b6841b09b6140c41788310f161ff40738e2b260a4d3c00388df1c72233c6d8864109ea38dc7e694830bae01dc213931f02c60a64a8b812a81cf040426d900101060ec4b39828f07da20aa04dc01501ce026c20d8bb9064202746364321802a001c073809b08362ee419084472d4e23ba223c41b11de24c432089468643039c04d841b1cad07b616a81ec8137005427d814101ce001c223809b063a20bc418888d0f1658f419084332d4e179c4728f448bcf111c04d831d10721f6407388310f1658f419080072d4e3934496890f1d290c86223809b063a20c441c87d901ce0c842f3878b2da605c47b245e7863a20e43ec88310f165b4c27a892d1d42085c36386f51c090c86223809b063a20c43c5963d260a039c00380150642179c73588a711d9179e97884fb0ea639747348e4d2ca2113420bc42725a90c86223809b063a20c43c580e706420b54b1e81ed1c990c8618e883110721f64982832088171b1c20585e6864313d472e8e6913820c844078e2286430aecb66409b888e041c0738007002a238404d8321127e0c847ac8f5b12425a9c79a43219e923d6c3da96d2813713d40838007002a1be44a7893505aa250421984cb097e01cc3e094090b2e0d8420b86bd01760c84aaa833901364c7a4a0c93511c2111c073895d1e92268c74e493591c2111c07380071262243c74e96a705ba19dc79a49319e925c5c7ac48e181ce395a223c0e7002a111c4708931126924fe16a84cb0bfa) (q (ReplayFast.packedGroup 6 0x812012c181281a4172002c00500491f8e15e82bb163d06be39781ae8f07136c6ca472d8b5e1922393c4cb122d1c3e26d894889170b9c24544138dde41120b5c41302d506ee39781ba87f71cb41fd43b58e9e0ed2058c2b701610cb6170832c8db30b5446e4521ac8e1482253c72d094d107e003841e8cd71cd433546c7837a41722d9c6d90b6509de15d82768d0b0b8434241d385ba074a34dc2ff0d3500de01b87828be70b542fe87148bc30b7c17182e11839021e39783f5010d0b4615e80fe810f0b4404381d1094a1c3c2fa81e90b3e57ca2eed48f1ac5021e16881d10e2101f6a08864f29063f34043807d0bb2177446c45d186520c9c46c45a19cfa20d46a8459589b6137c6204547919620d42f0849d258d135e5ab892d16a913561088d6a89070ce40214461afca377a1f0c2111ac50ef616e82df1b950c661de97ec82eb05d401e8020861f5e64058940486135f6c089404b871e012a012c1bd004908c61189694808f011c18c980e846f3f04937848883cf545c4504051a6da4dd40f04007800e1354028830903ce23241f0813327ae017411b41e78612001c187805109aa234c23084830272079a25bc1ab033e4a22241c1af05e606f4165888104d2118c2448039289a5a1a0d2c1ab034a49e211bc2cb04d209d417981bd091200e49bf823687c30bcc0de82cb27ce22042ca84b904ea09a4b4a84630912006411bd7592cd20aca0f3d75f120e09d425b40978c3a056a028c461017a01442308309061e1f1426a80070736237c04b83e107be109c13484832aaa237c207883710624c143c5882f26020e6c03b82750b42261ca8c859d046e079c48c80ad1b6d120e46f840f0d8d0c2613f800680a313544778007061e1354028950f026617ca0f3d147033e484a0eccf451ef640145e841c1a7ea55520d8c5d10911030e0618dff015a30620b5c4db29890146241805081b716e40ad4051861e014431a88de80a3001c13484d511a6014443e8309200e09d41658269027212242c9862b06560704b0d969d03c90146003827509f60c3c165826904fe536446984f305ee1c9c310861d0d7a167c195864b085a01442428061075210ec0f3833b0361014627d800705960c3c13484f305ee1c9c35e86210656192c216836f0c3a167c2a381390df2135413f94d90266234c305847f06c2036c9b19759056607640b58f990fc603248aa805122bd05ae97b8d0f17d62ce46828cc9015a135a06dc24903c605ac06d48e1934e56d243ed3270b2250ca2f9c87d0ee217ca46fd72101a6032c8a347618152029c3b0422da69a1c3c265954e804b06241168025056515a60de82cb0ad1234e02380450633175cacd422d845a062c18c48b983122202453c0af17c51f9637c87e490e310cc7c848698aba5b6242ac35f0b161222413c4a32869036e15480db0361203e21c83e48f6314ac99645f39bfe16a42f9476f8836108c67746cda30e032491346c799721dc45f545f399161dc470d45d188721b322d0c7b129062464615454f8872153a2c1c36100c115e643488a08a9f1b042a74035806a11722b4d33f13aa07822aad73b275514e6b7381e489ab0a0c00344b98df617cc4d344b7837a0b2ca66933e890702f4230c133000d111e25c81e6861f0c3c003441786be12221f6c6e10c95068689281a122350e6e1cd9147019a46ca1cdc0c9018a44aa147d1630342461a124c1e50ad2077a0f3c4b72e5a0aca0ddc3f50b3e056c3108578818702bc0558c6c81630b0c1608b96805b0e5c1c5916c80531dbc41c4015876202c47f740078376005427d8029002a13ec0a081bb086600b400382cf002a041c27a80c3037a54ec17f95cb0556059c241932e81870fb406181bb802a13ec0a081bb07da0a3c00381090492001c0dd81090bfe0fb4016828f059e1b1c051904f129e0c0c2c186210d7a05a40f3805d0736105c207815f0b6e22e220bc3030d8e160c20b8169014604242ff92d50c6a17440f192df1fe60f7cbe6439b8cfe5dfa0ddc01509f6050414788ff002a0fb40168007059e041c0dd81bd2a7606bc17f95cb0556059c2fe8efb09ba140c4188ef926522e520ddc28f002a0fb41cd802d000e005427d84d5209d039e9a19004805b001c00a84fb005a039ca9d97d707da1d4c27986f5037606f41678827088e2642073c02d000e005427d80e702120502073c02d08c206f41478007059e005427d83ed27d61d4c3c888dd0bfa058434c959b2c024c44b4a82db05fe54c447f8503105e20c4980878b0ffa215476d85a12b6e2c540738c3e8a3713d40954461805a06f400382cf002a13cca9d86f5104e26440dd844793065802016c007005a5f5c27d844704fa1d4a223c007005a005427d8447028100b614783ed005a09261248efa87373b6c18e882f10621e2c3fe880f119e3bea016c015000e13ec1cd802d0282146c33f81ba805b0a3c0af83ed2efe0e6c0038263002a13ec0a0894f032a0294495853908fe1c840dd854702d200b20afc41b08463ae2016c5ff078208cc0e5850510661dfc016863f04f2155493a807707be336c3f080d4805b4b3400192cf230a17142f1802d02bd0e6e27d83ed27d613ec0038015028211841cd48559dd22e6476980e71dbd203e6e98dd516b2039c6e84517901e145c620480f815a02bc60641af89e6546a0b3c1bd059e) (ReplayFast.packedGroup 6 0xffc099881687ff106c68743b78266205c1db83fe8827589c209851a93ab3b4c9578e709387270c47f49d3b07610c493349c38842106c10e8d7e902f086c10f8d6a87ff140c18e89c2876f20c43c58ca32a660874595406b82061404417930110620bbca6a906920de5ad41a885c50afa1a5c23a881728f60ffc03583b6939f03c421185a4916b136c5fd47e18f4e5e52087d547021d1c8626c88b4878b0c0439086bd07891e16264982d30720fac21a81d48d5f5b2441846a9afd61abc3f087850d510fb636f83ec939b0df496049cba336454c23b917a8f0f1294a7043c5878a57720d2c1a52cd912de25b96668a0f109c0c681d50f0e141a302c6052d2927269288477256906063118180938f060c03049c5818a032488f49c389ba344a0d8c1b10909104e21996b0824b104c09249c18c1600223b1c2750ec5084e1098d1093734d44242476384fa1a8c10b8762936f3b5418d8ee88ec71a8c20f84d48d471a8c0278763050636c23b1c111009e3024c248db68d4736ec027c27d009d1496247843101be19840b487632eea1a8c29249b382222fba0fbc41d03ed013e13a89b28017013c005930a9367044460c89971bb526c6c248dfa935b13cc4ab41618836374a088c11102c226b40998db0935b04cc13e8dda822304cc08881611c6a04440b08285042a32fa4d4c6a11c45268604180811a8113feaa28e5a87c30a34a3395ae822304cc08841d1906260ea088c16107c2268407c89a903a209f409689ad09fe267c76d8b951df2044476785ff115926be10a8b2a89ff074426c8edb172a3be420d80af022213fc767882f0bfe4d3c40988ad1d82247e1a7863d0e02182c24f891e935b04b413e89a101f25de40e884d91db62e5477c841b022213fc76788310bfe1e2ca4180772c960854673491f923e56ba4d4c13302c209f426a49a3ad5e0d3c1918398934323d4099800709a92416a418fcd00ee24123c3c4270f0d267e77684931d810f860b0827d02660f8477d48f9869e1c0424f977487c323e417683e1000e107c4cf82631269267e834982f2ef2124c20784212fae3b04767855b1df12676247954887c3233c1f048f9826623e24c6c48f177d23e613e812d172920861088b448b431684738481d891e124c75d480b884e156a402c551104111462478e5c87e701dc40e41d3976e123c5da4161842e20146dd8217100a05840e9841f1bfe04b45b2831d10621e2c405963d2fa237dc03b84cf263a181c32f86871c0a123c218845106460fcc1d7955703a2386a0e9cd3b1bfe55144c64161842e201470c8dff063a20c441c878b0fb2267447c8e1b131a05840e98dc8933b34eca99898d825a2d92189c41b06251e0e26e87829313364ca998bba930f36aca998bce93072d4c9578b42900b085c13e8285043e329a05bc0b7100a18f24bec31d1d3d23ce36286bf03aa2072092c2eb0249093e26488f2834306840cf81ab23a105e611081792ad603c412749438bae584240ec3ef103a0cf44a148d7805a235a4bdc299289d25be16c82b2805b25bc016891692df0e141c8839322e125b68c3979f06fe45e246bd23123092306b9b845a8b1316242e1470d8d9e5c042cb88d682ab055444846d3899619d42f941e583c607942b682a30da50d5e26787410bf61c343379395052e5bfc1fa83572cfe056a39cc8c126cd164611594d2844b1cbc1fa904f0146164439c420f8bd217d40f4820f106d052e39783f5044a052a012c2ef2602223483780a52a565934012430b856e0c2a3dbccc7044233521f8c4330fc9097e1f783f1067e0eec013402585f200920c9c19304bd05d616b84d32a0605d20dbc4eb2d4105563de87b7036e05524b3c3f51ff6546c25181848e4f1c9c01341a9876213820a5c3f50e5e1ce40d485f5029607a2043c72f12de021a0aac2d502a9258e3ca956a82970e1ca3c41498292052c3bb4835acca20d2270c4e12a3d25762d6832b0a71255e39a950692930b3c4a44953898211724a4d72f024d0026004956a91c316d42fc864a8aeb0b242ba45698c160072209c79f0825152e35080f884e7152c1b241918e7618840c84255837a0bcc16586f7062e1d247e885fd0db22bbc255856911c24d8cb62825504e52506242848908724f94b4c424184825b1248bd29b25960e348c348d985aa180c43d454b8a962302357d7eb0fc21aba460c59326be0812005c0d9001522f608282d30251156639b952288af1acc46043538ab222f2112c5270c42115a0b4c35306aa23620b0c22502c20b3c0b4481188363cc2302c1c3004d0fee1fa8a7515de5d741fd84a30c0917762ee8b8c8e2b245cb7c40098f3a225c004440d87ea1cbc20685f5269905560f081550e29181633787230c42056a0edc7350c4a076cb0c962485130a2480042fd8fea0ec46b141d18e5e2bbc1fa904f014616440e84169a60a57820b0c161059e0bf411281072c3605a41c395af0c0a3f0a204c2cf037a1024408493f96d62d54b938b26926b5eec73d4931a55e2c4a48bc0130bea17a4126490f9bb63beca5b8eda91ef0b8c16e8e9891db106c79b48e59b12551479c471f8c16187c38f48cb8c16190c46586468e3f1c7c224974c91bb0c8c1d248cb8b7610b2440c2ef2602223483780a527ce220430584632e321c7a41bc4392b151cb621088ca831b188c3964181831a)))) (q (q (ReplayFast.packedGroup 6 0x25162ad815e91a3106c4ef44ff89fe1364aa18811843a2e523a5cb950e7f1d8c5c144ff89b2550c10e8503105e22343e5826f04362caa26ac21d1731104e0058d610f4634fa121cb53177a2ecc3e78bd283f74954969846d2579071674a8b831aba3a744a28eb0813704b404d416f8842204204dc09b02de07140998d64838b026c0b78133038a2e3a0b7c4ff0137026c0b781330486104c0fd88f509aa376a0fdc133129e002c0fd8edb2a8a35aa209c24302de026c209811111ea5b4c3c58831042e111e18e8dfe8827090c0b7809b129e002c0fd84132da61e2c418831d043a3642209c00b043a352a0fdc1330e960b640fd424382662cfc099800b04862db404d8b8d0e7e0c72121c16f0136087447a8b4e83f70c0c13893fd0d6607ec223940882df05bc209874509b260ec418878b2da6090a410c1331689104e0998b3f02de026c099800b082603e4c1d873f90624c14a7796bf172d104e0998b6c82df026c005830501f21364247983b10621e2c0b796d32a92352c851811082df0c1459f830501f260ec4189305013605bca77821d2d7e2d420b7c00b11a1026e099816f0136104c27fc00b043a35146c5831d1072087c3ec8c9d125a09b46ac44139aca0716aa28ed482df026c0b78133171d05be04d821d1695026e04d81c502de137420996d32e2e1e2c4188503081e04cc47f815f063a3b7476d87410bf62b2a209c00b026634fcaa28e2c848704cc00580f9133a34fa0b7c00b02de1e2c418813312b1071604d81c5048615fc005821d043e09b46484243801605bc3c58831063a08746ca41c5838a15fc005821d1a96087c1428c90838b002c0b7878b0fa620c40e2892d12f9071600584ff1a9d05beb6995331a9d026e0b7809b026620845ac416f81360c1459f409b8266260c07c809b02de2d14136821b082505be099898301f227e404dc00b026627ec17f93ab016a029408d873f16f64ce45c682e9063a106c92e982f105e20c43058695269e4c145ca94ef281212245cb8439069a1d0404d8b8b038a17ecb7f962902b605bc12184130b5a0d6239fc21d16862d2439f892c93fb106c5de4983826660ec417888d130627f41388b9493fb04ccc1d882f111a260c4fcc21d13f127ee4688b6c9307260c10e87ca93f32d3c4d9c26f0b41234610e8b408f972e649578b7a8ec74abc97c892c8eab106c5b944fd891e13f235ec03f2c3908363508b8282db3bf4b188e7c809f083473a400b84fa08cc0b6811100161f2c4d9800b0d7a08cc0b687630222013c58e8c890eaa318426c89f88f9704e45f7404f846627f4005c00b046605b43b18a0111a226cc35e84d908ca013c4fd8217126d002e119816d0ec62344027800b0f96085c5ca400b846605b43b18a01092626cc02782eb0d7a110426c89ff001523464d986bd046605b43b18a01009e098c46847958f2a582a005cdab169e0b24005941091a304e417588d10f960edc5dc48d1892623444ffcd790cbe243435c8d86936708cc0b6804f042226cc119816d009e27ee10b8d6a93673ecc35ec6bd13fe08cc0b689b28d7b08cc0b6811113fe1af44fd49ff93fe08cc0b6876308ca013c50082172ef12806119816d298e013a4ffc23302da013c3b186bd027211944f394c693fb05b40888c028f975794b0546bd846605b43b184d908ca044435e97b72a92300a35ec23302da013c3b186bd021a1f2ca6346bd88ca1af4a6349fb82722c724fcd5490243124c644880b18a5002e43f888926021db409093010dde040c0918149001527d66b68b45200a35824f9c493174527c661c8c8d255e31fa4f7c7352a350836173963101e2083477449e99dfa1cb476949e7931a2f1a0b6c27d02d927966b785a91ac5278e10e8b9693bf08745c6498791b6555a4b1cb1d2a8a31b20b6c27902d91af635e8d9e926f04e44cf851f1df21cb476748d1969e36ac6ae89632821205e41887e1863a2fea3e5c48f131a1dbeaa28f488da3357417383b71b211af62478d988b67087c10e8c9a8b43087c10e8b22892b2decaa28e72890735444688d6288273254595954519bd05b613a881702d90f16b188efa876f106c0568936875303c4342416d84ea05b45f58ce73092343a15cc2b9199e55ac5ee42b997aa55bcab582b919250cee231945f0b1e0eaa122c00323da328a121c463092a517a11fd5772a6e0b9c2d0416d82da428c1db422790621e2c9828705130d05b609683b72d7e0edc7e1827902660edc4ed826305fe575c0b6962707ee089c11f84130866027c241892a847f13dcae2828d00ae5984a1f940f0f95015e07c89ab00ae49d4249899f043a35e202bc9ab09f61dbc02b84930d525e7c19f842c844f0914afc416d84f20edc4ed82630df20ea411386bd0d8605b411f85b30da108fe1db86f90752089c09989db0d7a1b0c0b680b504f2098c11f9367102e015c35486c32c4659541e2856b2f2908fe4ed86c32c46556404f804306760f120b6c2ff020e090c11f816d078d0ea61db9623016a09e44ed82632b8a4cec1d4943f0c7e55343f0965487530edc4ed82632b8a4cec13c83a90da35e54b2a43a982660edc4ed828d04f21e9c35483a900ae087c76046298c521b424eec9330a09276e27b86f4876f04b41db451b894611721dbc27d076d0ffe75192af1ecd0ede13c83b6844f089c28d43b7876e) (q (ReplayFast.packedGroup 6 0x9c473f422581ae05447f882251df63fc449c422581ae3fc401b8c4902a3035c10e822502a2095c26f830f0a3e0942187c32f105d095e0a8821d006e300a0a8c0d7044a08741878257061e08940a8821d105e4c04b1c876701f255ac1388d56861f087401b87e1043a00dc0058bf104bf20e43ec892d04e22fca128cd790846140a0a8c15101ae089410e825104af147c26f831d0a06108c6b94251806e301c26e85030846147c5fb4151843a00dc417930102a20c3c6014151844a087406b803702a2095c005940310721f644268c06844b08741288225006e1f8412f87d1065f4c04187d6391b21097e12f892d043e328c1368d5c84bf002c6a54225806e087412887e100160894c24894b0f2e4c141878d9284a3087406b8037105e094412f8256861f350ca778d8a84bf4c04b1c821d044a364212bc8390fb2002ca01956e84a320c4982800b17e22ff460194ef1fe23012122ce5729de3d22121d3010fa224b2113c9eb307508967f880d683930b8c07f41c784e2302a0e2cefd1dd25c5c71c419785de0bac6ef41778d465b4c6ea410b970a53bc5c040fb89be037621084fe80e722443cb883100e6140206bc037270102ee6ff84f91c0102d608580dc81374c04446807392765ad202bc69502ee0942021cb152da6310a01bc133025a00dc039830309ee1be404d81070016010c4a7872b086612142aa96f7079a01742c3975901761f9403884cb12dd010e01b805700e6002c02182d901ae0724b9d80b511dd035e02b80730e8a010c00582d909b200dc08881c92e7602d428188310f162cfc05095331b0d02d624a895e808701cc27b86f90136041c26583f50e5e0894051904f01f61c2c2fa86212fce195a01bc12d00ae270c02181c9013610cc495807309ee121437a86c30e56428c05a80b3038e015c04f844100160a1c0cb81c50cbe117c9ee88510672000c01380d7006e452c06691ba838b002c18781c50a06136c12182270fa61e2c98287051311090e5c68edd2c12358a113d6cd043a355a0e2c00b061e089a021c0730392026c0058043016a0f8485180b3038a55341d583390b7e009c2c88286838b428cb1184f70dea18fc4d5802729a6164411782a90c51010e27d8057085a01cc3a290a309ee1bd40e4809b038e002c16c809f06061be408381c50b221b1435f825707ee0f1c1a0845f2eca010a0e2c4d90a0620e43ec88310f16002c187809f2d52571430493f708be4f7400191ed13ea5b340e241c99f8601ca0e3d6bf00e5061e2ee8ec680af04cc04d8073025a015c121894e80af01cc18184f70136002c1dd8057081e108c20d832f1e220cc445685f7030e0eb49fb96610f09061e4c0904e80af002c1dd82d900e60c0c37c809b020e015c19782451f865cecb7b93f903921b1435f81d509aa01cc04d96f727f223cc00593dd067a0e1cb27861d038e028c05d863f030e5dda122c32f0992413cad786370c5e18cc7e1973b2dee4fe412f83ef0a1a016c9ee927f036a0912197c3c30d020cf422f405780160eec03984f70136276c14689ef2c463f0c1eb87e90ca24fd49fb9765065e571413684d527f21de402b44d5ac5a4d5a24ac3030df2041c13893e91fb50726b54975903910f5e264845d08be10dc19f812a877701cc04d85fb0449037626484bf0776093a039c1330136037407c84f5284a04b41eb807313861a5426e85032f1e125441886bb0f165e8a24ad78f305e0ba424a8d508487090c21984f5090a1324495805d01760cc421395e2848710cc17f84d5275501ce09983d701ba03e404d8965025a1c543ba824309ea50942198485020e1bdc26587c70e1a5bd42c8892b00ba01cc393470d89ea509421984cb0e1a117238ac7830e2a2d4a3bac3d712ca04b43ba82438486551404088e50a8e3d723bac0dd01f21ea404d43d78266026c06e80f908660f5cb7a84d5ad4a24aa1ebc09b01ba03e427a94250866121426a84c9020e1c3401c969b305a1f1c49583e707ae1b5a26ac745066f132408384f508660cdc2f583b910d5037609680dc86131334a03845b0d025fba06ec0dd06121354210841b1afd135618480dd09aa5514210821d02663b1a26ac0dd06260c22209c42117650c2609984d50612037426c800b0e2a104c6a587a31b0d104e04d800b0eea104c3d187631aaa087c1378c988eeb350469f89212f1e239c6a64715801636246a784ff8eea140a26ac30916a604cc0058b41168a1d8c5a789b316850c2626c95430266204426c95430266037426c809b0612278c396821d17150c2600987410d2a1c5426a821d30622dea06ec09b09fe208406e840f0846106c1848d932e0a17ec4568d788613156c6b940dd8266208426c850310721f6427f800b01ba352c1608dad109a35aa06ec82109b2140c41c87d910661fcc41893050f1620bc08084ff013613241e0844100165c141878309261601dc03c807f11a21bbc7e687050aea175c2a8865f085e12b421b962d115a20a43fa83230b8e178c42988590f7621bc4ac80dd0cc625f44678171025634ba4bec9951afa05a42498399819a0e624accd4f1a7e19b4327978e91a3136428188390fb236bc4268d6c904313fc5a9882108362d22410c09b10422d3cb82982316a113fe099809b09fe103c21188d1043a256476088ad0ab617ec77c49598836103c04d97051dba) (ReplayFast.packedGroup 6 0x4c0411d8021006e06bc601956b04d2357211fc1af004204e411d8b4e846b607401041af84ae08fc11d81af09be08d212bc23f022a095c11d8021303a109c2ad825e85eb1ae4b5284350d150b1e482857484af08fc12b823b2a8a3c4212bc1af047e137c461423f804209fc11d80210272086c59c41af804204e411f4115806e06bc08a8bfd058e095c6cd42c79b16106c1db877105ce34d46ac94fb1b31095e08a81af006e2ff42d48d8a822b06bc0108115027208ec1634115804204e40d782570042607426f82f504764bd46c38b4f022a0bf6210954085eb008400582831a950b1e0058d4b1b565c5c5a740d78582035a12bc1af004204e401b800b17e22c34b69878b102d06be0108139047606bc3b78bbe835f008409c823b04ae06bca7788890eda2004a9982b9863a2ee20d7c1af04762f3c12fd5451eb1095e0058b772a8a395a0d7c02102720084c0e823f09be095c11d81af046b23bcaa141af89be60744f38baf121a10845b2850304fe06bc4178269046a2f4212bc021303a027c3a4898e847f00dc11d896281af039406b423b85060082112d33912622c6a0fbcb11121a2dc20d2cbc1091e2f22091c05b0675035e26f86af0a01013e07e947c804308940108d6b03ee137c02784210a0620c43fe882f0e5a021406b82250042048c26680371df20b5c0d241f78042089401b8c48834b069407c9763064620ac76d41a5a602312426f872d03ee3be2091c021044a048c01b823b18923b3c26f9779121a1cb46ed8ef9035e069211dc2250246008401b800b009e08ec3468985010a10842a38505189620c4982821b19d209b48cc80c9047d08ee027800b006e035c11280210b2a140441887fd1892021448681a505ae1cbca9393fb0bae553ca5e89671ba507de624956b121a39ec6ed840d034b24e477d404f824608940108ece804b15943454021844a048c06b8037001600846b08bf51a7e040c26f84210a0620bc4189305004a35b437782c329de1c146b2865f280e10bc17e4025844a00dc0108bf5024635844868d2f094e2792010c225024608ec01088ff010a151a010c0210476089409180371896137c2108503105e4c0410d8ce9004a39f4b4b8edc804b137c2108503105e24346ee94fb004a27a2014c4d909be3112010c23b044a035c01b800b009e03e42a0945103fe17942ca85d70cd6197c1428271004201dc0ba8029083a07dc2818e2f19c239d441887bd02ad00a67378ec51c52336c0ab80290a7d05d635b8416809f08ec11280d7006e14dca2885d704ae05d44868dd5094e09c4027417581ae07fc2d68741001605d401b983b105e20e498087d9050a09c40d282b884af310c042983b10621ff41e88c4084770894091823b04a309c4738423b8246089401b8c3f05ce0edc7634157857e055c11d4225844a094426f895504ad0896112821d0246361a112c21d04a2048c12f84df13c2002c1129403122a094212fd8491afd089612b8251044a0adc26f8421125d089606b825f01f2150412f80f90246095c15b800b01ae05d4112825084bf0874091825109be095c15b83a904e2355212bc251043a002cc248d4284a3087401b8c03043a00dc45a821d024600dc5fc842100162fc412f8502839313740e44225892e13ec3a081ff0b5a1adc142956f0fae1224400835f26be10b44ee802d06b233b20afc41b18b1056616b853c82a3123c79d4123806e0544091815917ea057c07c84f31ad6255c241415f82b205440af8d6d001634fc01b8bf501ae089c6b28d6b0a3e09c46af89cf1aa1057e09182f501ad05660918151006e05640af831d09e6165476d850313de08440b0415f81ae05640a880f902be147c2f7831d1d71057e19780f882b3048c0a880d7006e002c417883126024c1417a8159044a057c27982f50df20414b09976326f21d9c9fa953882bf137cb0784f30016057c4c28edb300a5a5c6ee88af1cf9057e4ab89ef02be3754a778ddc844b308462582bf29de1c14b0a8c4282b303e4417930102b255ac0058151024620c498280d705ea1364409934f0e2e1344112827104a2147c49b8e35149a3be476d8ec1057e1c1c38280ad069e18f438085df0bb6198c24f97750afa1fdc353425182a2048c06b82f501f2002c417930110624c140ac84d1044a09c44c298051df10896ab584d92c1e39f40af8dbf058e1c14113865f1cea39ec9c189ee82b3035c09182f510624c140a880370016308462582bf044e1c146218c490cbe198c28f873508be30f49ee849324ee491c0ab815906a5057e71696971c3d048e0a8812302be20bc18e8d6282bf054401b812317ea35bc17793012b6e358a091c03702a254c406b800b044a09440af800b006e035c0a89531044a094412b831d0a023b6c08183c11dbe1bc41778e2d1dba3b54a77866910fe4c04446960f02464dbca8880a70afa0c3c3fa82710886537c739415f8a3e057c281432f863a60ec76a4257863a3102128d531078220bc4189301111a4c1412882572c1e41bc559936f2a22029c2be830f065e0ce4b09865f300a3b7219cc88d26025ad49b781030de203e423a87c8865f4c144548e2c861f172430d87b910cd095e4189305105e22346108c4b29de6014621865f1892584c6228271185d09464189305105e4c046268e391dfa53bcc028ee90cbe3becb0980f92ad6))) (q (ReplayFast.packedGroup 6 0x28c01482b70752085cc2481db04e23712014c12d0a1a06a40518159004256140ed82f7005223fc2818831260a20bc98080a3046602f413887350a2e037490082c30e0a197c11c828508be537490541a98aca155401082f704661434014816b10624c14494882f01f2028c47f81a9044e310c0ed87711ba906a69808c4b1dce3b7408181a92b6d05ae28680f93076140c2108ec881bb5e8462540a38bb6028a057c50d01f213645ca80dd1d9d028e051802103da02ba051c2f70bba177c2b9802105ee143407c84d9015e1cbcb5f88ef01462bbc281860b0cbe20bc7e182e5269e029410b816b1bed177e5ca8ee500425b4c20f81d18f1607422eec12d0ae5176e01080af0996006a2cacb5905825ea22c3cb7b014239c21eac65f11fa0f522b9c021015e1bb428f456589a6006c0104555ab0a008228fc2f7270114360038020849f0b0497e811282570c747a440af85ee008400380f90a1a089c05781bd025604b428f814d0aaa3cec63a8421049e5e122aac021015e04ac169812d284e0e1e0de8301070d147e169812d037a0c0417b800701f2089c7729427070f189425e412b815e143417b8021000e03e426c851f02560e1c5d784210a0620e43ec892d1706201c2a3c21f16710e1e07388ef0a060d4c16e821f1d2a201c682412b8a3e02bc28682f70042001c07c82270586151c5df8bb9063a61244188839163a4c143ec84f713b61c1c382892d0bae197c5c195910b220e1c095833d012a5aba2a3c51f015e143417b8021000e03e411385471e920c741a982dd043e3a844038d168a8f008405781bd0a1a0bdc00380f90586151c29188310f164c1408987070e0a01dc2eb865f2d5e4ca419f829929a6189434d452389b20c742f785030a463c422a3c09d18da0c741a982dd043e30dc4038bea8a3f143417b8021000e03e411384d9058608cc7728b9501ce3b3c76d841b063a20c4419878b260a1fcc08982f50e0e1c1403b8ec1133e175c32f834f2d5e0c8c1cc40af8a3e04b4057850d05ee008400380f909b2151c10b8b6501ce37da2a3c0af0a1a0bdc010800701f2085c5b28dff0a7b089c70282c30466106c18e883110661e2c98287f302260bd4383870500ee03346f585d70cbe124c4d1444786a6111a28fc0af042e265c60c40af85ee00846ed80af172a561409685199d9e243462440af85ee143401080071db60bdc07c82271dca13640738ecf0a323124119831d105e20c49a788130f160bd4760899f015d1466a6387710a46267a286c02105ee001c07c82330a1a146410b8e19025a276c7ac8bcf0d2a0c744178831269e204c3c596d301423d8c7a182f51f863cac052849311f10226a6983f7012a022228cc50d191261247ac450d85ee3be2057c0af123d13fe6449329163913d620f802088832e140508e9685ef04e4141827508820bdc010444182661104097802088831104351827f09ea08545ec44f585d60edc72b4441817a1cf4010800704fe09a406787210736237c03b840f0a0620c43c5891908822d92092c10302490bde13482f689a35a5cb1c8e7e892b02b430c9696890b01dc46440c197320304774420d841a2f1a23bd22b240611dc90e44838466537422f446188423a3217bc00705ed0b965dc80c11e9102de24980b682ef14a4293882f10621f0c3c582e516b205dc089844911e1083e21088ec83530a4c0d44209a50a49f41c7916483cb545c01341bb80ee07920a5c66b04120a8414b814b041e5d6c0dd4443895a22c2220cb39163a05e45c140c1891e03020bcc2eb02f1095e12b8efa851b0a34827441d8d6259fa106c20d17a10bde17b8749059a3f442fe8aef094608b453844178d465c5c6ea43fb8d463824b8b8e1c87c326d401043cd90620d4c3c582dd2da6371a1e3ceb909263b5a1ddc5e106a70b04ad1434d869a237211ac2d50bfa1cbc1168234809f137402743399bda0c6c789432f82e23122163ced51d9239d477083b129690aa63598486849f02944c840b5816a093a12fc48f13a50906154824084af119449a41a389d2068a12acd3d08c108fe260884a846b1cbc4b3419785c2065a118d81d04a906be3a083fa82971ab441b41158d4636e207dc1cb035d00de1548230805f0ddc0174021835e008401b8139022a052c07d823509be08fc073c42101ce140a11dc283169d08d60058bf104ae2c3207dc00b16a2301407d8d4c829706bc11a80210506361a03ec78b260a01f208ac115099608d40108139035e002c12f85730296360c5a68d47047636320a5c021059a0454265825f0e664d3428c867505ee0b1c0d7800b065e052c0f486210b5e1c942cc827f27220ce420786488673137c281882f26020d64ab58c92865f008416681150996097c399934d0a3219d417b823509f610b40f486210e4a162c324425f858e008408a9751035e097a163c021046a04e401b81af00162fc45868bf904af2fec11dc2c11f161c3a11ac32f09be08d411f8115099206bc005825706620ce4418878b260a08ec17a82c71a990bd6198891900ee0bd435c856509a9095e1978257035e35cc1db82e71af209c46a94341881e140c418878b260a0b1a19cc503063a103c2ad8d92865f08d412b823f022a00dc0d78c0510162fda12bc115006e06bc11d8257046a033c601825f0e561b4212fcd910b5236b212bc5ef105e) (q (ReplayFast.packedGroup 6 0x233c10b8c4082bf31840738b1c81c3035c01480e1042e0a0c62640e181ae00a464540dd842e312a06bc0e101ba035c26f8021083e057c351816905de58c40b782c30b5201cc0a4878b260a14fc2f78503081e06bc2598de2835f1a8c5ad8df71b860274135859482df58c45b38dcb013a37741358e1882d300a40b482831c35057e010841f01c2037406b84df02060bac2ce890d01561e5c980879d105e225c2f7815f0de20c6cb1894a10e3a1a7434b860f02de085ca6384670f920ebc0dd81af0bfe07344f98b7d04d62e220d7c10305d624342ce87970de20c6c010841f0156528434e86970f3a225c26f871d0c1e531c23387c90376085c0eb81ae83774c143c582c9290650447e683510375075e1418b8a835f24342d58bae82df05bc7ac8117067105be7a18e97176209ac04e8ed082bf1674980882f0bde0bac014816f063a1dc4207815f177a156c78a415f921a00a47a2828302bd05be01483b71eb901ce26f807281c303740b786a3005200842aa8139083e065c07083b7035e58c40e381490a7e09c46e1414985861bc426f8103105e20c4446809b02924c1438e871b00ce1c1434e86970b8a199c42f41c784e2372a0d7c02902721a8c26f8e1d1bbe0b0c1d482711b9905be27a8021027256140b7890d02be58c410b825082df243410b8ece82bf243401482171da5037606b80dd02be0f840b781959faa00820b7cb65013a376a0b4c02916d202746ef415f8042035c7ea89b50b3a1e7444b82170052243a06ec0d70a6e0374070c0210272107c07096311bb603ce6e4821f04da3e22070c0291c35037606b85370aaa04e410b851881af03740af80e101e6035c5af8e07013a105c010841f2c6205bc1358dc681af13d435180d700fd03ce01483fb16d1038606e815f298e05a448694c70ee2108c2ce87970f1606543ce889709be0bac38e860f015652842be860b01c21bc4982840f076e040c010841f0bfe1a5c23387c9035e03cc323874f131a2b34a4194111f9a06ee03c855111b503ce10b96310bce03ca0d7cbc11ec602741418ee6832b00a45e18f3d1e3e0274a998ee91b36001c1da97b282d3123c27a415f81ba06540b485a9004204e420f815f1362374a0cac59d260220bc01480210272107cc1d8217136d05a601481690d463874704816b844e13d20b4c59d260220bc01480210272107cc1d82171dd1057e351848f044e011c6ee40e18a1a033cb1882ef09be16744868169298e4c04247882f1d1e085c135816a81bb13ec06e981d01c20502079c59d260220bcc1d80f31dc903862aa80dd81ba13ec010841f02be03840b7c6a316ca035c702415f8042107c28684df0b3a2434a639301301a0544417809d050605aa070c28302810376286853509a6137c081802900420c5c7fa85f3032e197c0af86f102d21a8c7028df7137e376c247843104be037421095372f1e5354a3d83270652038434e86970b921d844044169921a02ac0a8957682bf143401497b3298e386a06fc2c905da233c26e850324ba60bc41886130c1e1a5c3c593050aea044ca08842f00f2199c4c3408985de1bc426f8103091e10c42d490692aee5354a3d869d014e0c3a03fc6a316ce089c5af4047856e0722014c02900fe002c1678007008e096c088404780fe002c17b82cf0df213ec04483010c4a2354a9d81bd265e17fc2f684bd008e0f8c2cc86f509465072044c0290d46085c03f800b05ee13ecb3880290d4601fc17b827d0a3101fe0b7802902be044427b86f50d2a18944f78021025a107c00394ed04b6136414c82b5032a1bbc0d785ff16ee27b472b831d020220bc41888130f164c14089966f2e9e594403f80790cbe154404484511cba10c427080df0cc211e41d98168835f008420f84d9025a2ddc0738e4c832b00a40af81112d7e13dc4f78e6882df00a417b815f022213dc4f78e3482bf00a4010816f03b606540af8c29013a2dda0afc19502de008431294ed014a076c0af841f09b200a41698387263e509c2eb84510a0254dc41887e7185506560b7802103b600a417b8e3482ef0b4c450931e82df00a4351821700520bdc61082eb076e38b20afc41f09b200a4376872f07ea06bc00d85fd15de0b543e2822d089e08d422884a30d4614040fb882f10624c043c5815f03765f420afc02905ee167461040f3b0923d2205dc4db091e10c4292835501e611ea051c4d909f900a60af83030052028c17b8021000e107c26c87350786174c851841d035e413c146852b0bf202c41428177017606540b781c70a060c7420783212c921e941f98932838f0d4c10b821f05ba32a20b7c22709b2071c28185ef063a05bc33f8f0a832b008420f822709b208cc0ca81d70fa61f5c98288010a0617bc18e840f062612cc5ce41d7842e135a0cac21716bd02ee34a80290042028c0d7841f032a07b41de81d7063a084c05d41ed838e60ec18e8f4a838f085c1e64195970a2cec4de8b6682ef028c1e180212146174c0ca82850e6a413c34a802905ee06bc05885f90b6a107c26c81c7111e089c07381770d02117c241833d06b233720bbced519c239d476481770639071e4d78b5883530d4c18e40d7891e035a0afc0290a3d0376c1d8431091e114a014c12d004200a4051958503b6107c26c80dd02b2140c41c87d9125a085c0e341598842057a06ec41f09b2) (ReplayFast.packedGroup 6 0x52401081bd105e223495793050052056417982690596042c07e932902c304cc4f841598a1a033c0a48073018206ec1138b96829301cc01485d5044e0742087c10f008e044208fc0210db2148403b89190e7d0446010807f00e608c429080ae821f01cc03f802109ea136428088390fb202a4087892d01f61b643c8803d043e4f7c36380e081f701cc0148b8703763a92070c07300522cf40dd8d1881530084118807e814f181c99f407380fe008403980a7029a02a4010812d09ea038407d8111023e10846128279043e5df208fc2e309b201fc0de982f0a061a844188c1f18724c14ba7821f0bae262c5ed411181f602a4171807f004204b41318c250842087c92e974117b103ee05484f5004204b4070876301f630e447d8c3281f70b8c03f81bd05a6041417c815924ba182cb93932f000a12f40c4818b001e240c124900a81c300847fa80fb01c202a4171812d022210846304111825a13d4c1786a1186e09f460f40fb81c2134c37b80a905c601fc010812d05a604149888c2508424974079c60b0145038605484f500fe0084096876301c2148461b40e18466134c010807f0f2217cc36c803d04da526a054c555025a13d40548139005230fc617938b0a7d02a6096813904e23122053c073025a00a4053855518c9029e03984f509b201fc010812d037a0b4c01484210a0620c441c93050fb204e462680a7191a5d3cb2885d70cbe4c7c04581e1015230b44c5880c815301fc010812d05a613d40828029125a089c61d8c7901e615bc22f40a7805201cc03f8021025a13d426c84210a0604e462688390fb20b4c08284d30f2217cc36c856d0116087c0798bed1876248c4968c2c80e701fc010814d020613d426c807f01f607ac07086f105de58c42d4811f02c201cc05481492fba5e3cbc28503022215f434b80a7105e4c04b5a80ed08ea1fd42e4861b10c2088c3ae8777057a09f47124149823e13d407085a92c621182088c4f509b2140c417809b008d02a60398161023e13d407082ef0b5258c403f81eb1d2a3ac429f8149043e388c13c8cd680e7058408f84f501c201cc3fe96310de2040c26c80211fea3a54210853f2fba5e3cbc2882f0afa1a5c05480a72602026cb5a80ed08ea1fd42e480470221058608f802100fe13d407082ef0b5258c40f5802902c206a409c8e7102da14fc0a4827d1c3d06a627a82ef0b5258c403f81eb1d2a3ac473d853f04ea052471141619fea08c473d411f804201fc07085a9037a0be407e882f0a7e09c479a411189ea008448e8e951436388c3438ea10ba210141ea825e81c301fc01081bd09ea00a4070811f02c204440d480f10b4a108410f8e5104f234220d4c0291d6a389c15e89130e0e175c10f898b19b1044603f802101c2058427a84d900520adc1d48111043e0a1466c4161b09200a44b29785043e02943638d12823f0384c24802109ea00a47fa811f01e227442d2411f80fe041401082d30db2022c3c884d30be615b407980291d3d044626c8029056e0ea475940f3837a0be441e82ab000b06f417c883d265e062c002832b03c10386070810309ea00a41db841b015a0c74149811f105e03cc1d881391da503ce9a784d90fea11cc21240e1805204e476f40df80fe035e2908020816f0624b2c40a38bfa17cc0de97272d8901fe27a80d70266028c03f80e101ae136405b811101be0b8c3b1816101e606a40d781c706a60c7428185ef081e156c6f141c7816e071a0d7c0b701ae111c08841a9816e2d745b3816f8836608a079c0b707c203ca0b0c0d702220b8c01080b702c226d40b787a3035237c20b7c0b706260f220b0c0b701ae04445b287a31bed037e05180b71ba60c74417888d255e36fc1388dda814701fc07080d7016e04440148ddf16d2380c18e883110721e2c3ec80a1125a37e46e680a31c3a09c429e40a3816e00a41f08e1a80ff038406b80b70222037c010816102de01fc05181bb05c606a46fd416f816e035c08886dd16ca06ec702416181be02dc06b811102c206bc0dd807f0bfa05ba0d7cb5f0f4637ca0b7c2e301ae044405b84fb0376123c5b294d50e82232a0b0cb590f463742051c1611bba028c6ea40df816e035c08880291c1206ec5b440b7835e038405b80d70222085c010841f119e2e3451a87a303763b1c76a8edb09925c1476e80df081e2512060cec90f462e3a05bc0d70266085c06b81110182008420f822709b203ec0b783c105861bbc07080291732296c7748101099217fc76f896b063a20c498285750e0a1c1c21784b50cc6199c3e481cd0b8e3b142f180b710a618543ab41ed80521bfc28680cf09b23d140738bd083a300a437f850d019e136479e80e717850306070816f042e035c060813303a1075e01489190f1620c418e8f5a83a300840148efd2e363bea060c0d7022206bc010841f00523bf44a880c082df085c0b741bb83a25b4a0b7c0e102dd06be09980d682df008420f84d901ae0444099816980522e64bdc8ed305fa2462087c4d900522e6477497b901ca123c08740e1825a035e07080d7005230743518021083e30640b48b0f02de20bc44692af0776302c1358c0c82df035c070831d182505a606b80e102d2306c0148c1d027215544628c0c82d3008406b80e1183200a460e86a31fea1b7458787a31821038606b80e1119e05a41418c6c82d3))))) (q (q (q (ReplayFast.packedGroup 6 0xbf443b404f808613d42498067008e013c03a80950506026c0398117171205bc5ce409b80e6045c5d2409580ea13d4249848f0042001c03981a5173e02541da8b8e812b01ccc11841b03a501d627a8493091e01cc0148ba7022e2f0a027c04300ce011c03a8283009e13d426c807300520c4c2819823105e223413887ca80eb13d40278073176214fc4178831111a026c3c592af163e11040998b9704de102a027c07309ea136401484130a0620e43ec8283173224b4027826d170d019e0338047008601fc01084f50596136424980750112029c05480af2dba4ca44488831255e140c207855b0002314c74385ff012902be79582f50f12026c0998c88815301fc01082cb00ea022427a84d900e602a4b6e813302bd02a63d18f42814f010c27a848f004201fc0238f632dba04cc63a408989ea124c26c8021000e01fc01497b31e5a02247bd855b2652103cbfe407580e613d4010807f00522f4415c82cb105e20c404d813309fd019e03a8067008e01cc0588043004213d40038493014e02a40578523106220e43c587d905ea21344cf40af804217fc27a8493115a3caa054c4f509b201cc05782e306a6264a053c0291e5a3dec405808980e600a40f68f7a80eb0384014807309ea2f4439f826d0a8d019e02180670052008427a8007091e5de4bd982e306a604aa033c073131a13d2023c0a900ce011c03a807f004213d4290876300e601fc39f87a3013a3a543208c3680eb037c039807f09f6008422280ae80cf01fc0108521008613d401082d500ce011c03f80750112132c2f986d301461a0c1554089891e1e8c04e81510c8231d203ac02100e601fc2ef80a7015d019e27a807f0042148416a8043008e01cc03f8b95131a132c0538baf084203ccbee404780ea019c023807500fe0084290802919163acc77d82dd0cee19047a2406780fe035c033407580e601fc01480210a422f42023c4f501be010c232804700fe00a4bd9802103ae029c0418f4480cf00a404e8efa808f01cc014827117a1010e021804700ce01fc014802109ea001c0de8075214e20bc446808901f60bcc03580fd02c103ee27a8075214e20bc4468089255e20c43c5930500e601fc27d80fb282214b432f810b0b0d03ee27a8075214e20bc4468089255e14b473e408980ea13d4853882f111a4c040108007005202240358eb52ad60582044c07509ea429c418878b10721f6498282c109b201cc03f84fb0112504432f900101f6042e93284ad07ae050207dc073005205a44968e98811300a477e892d1d6901d627a84d900fe00840de807300ea02241798501105e223407e92af02662c4a044c07509ea1364039802901621404417888d03921f2a03ac4f509b201cc0148b870a0220bc41c93010fb255ac496933880d701fc20f82cb0822429a033c26904e2022407d852d01f6022402180470f4613d485388310f16246403b88390fb24c1403f8021037a164426e86f100e602c417c810b00ce50442eb80af0cbe199cb57806b067e0cbc1fb96eb00e9042e0238ef881f70224023827109ba01cc07082e305a22f3a070c073172902260218047011201cc058807f0052008427a90a710621e2c48c807701c203ec43b85ff03c61354137804081f74c14a0897350cbe09bc24140e180523bec10f826d1a550226014807317322f44137804f80e600a410f8b3c808f010c0ca8047011201fc01084f5009e008427a807300fe14843a540a785aa132c053408980420b5402184cb00fe0224053d31d0c0219d415580a28113008402380430996044417182d500fe03cca6a4047808e01fc01084f5009f429c418878b123201dc36c4047808601cc01484f5009e20bc41c8047260222343ec8b87125a55ac3e581331641013e039802913fa1412023c047004201cc03f8029043e2cf446c97270da60aaa023c02100e600a47ea8b98808701fc0148043008e013c26e8501105e20c441c888d0f161f6404482c109ea2464b6992af00ee0ffc01080670bae05c499f8e74811301cc021804f09ba14044189305105e2234023810b255e13d2027c0470086022401484f5014e03ec0e240478086038426e850110621e2c02396d30582013c0e4810e809f01fc01081bd09ba140441882f90596013c994813318ed043e03982710bbd011e0708043008d025608382f9037a0b2c99f82b3012a023c11583f71172009a023c04700e6043c1348b8e821f01cc2c08269172d038602180730052022427a80a7214e0714418878b043e15c413780e0814f022403f8029004213d416581bb214e10447b3408980e600a45e1816b17a5010e0878159008613d4039807f0112433c418878b023d022603f80890376429c4178831111a1e2c95789191cea01dc053802081130524044882e829301ccc1d981d171d022603f8021037a11940398029111a1f2c17980fd02660892021c4f502b2043c021802100fe06f417194d50c165c9cb95404382b21374087807f00420b540de86070a0220c43c5824f02b21374039807f021e052428088310f1600841e081eb171e1904044804281ff01cc9c040fb856e136407d82dd01fd056627a810f00420b5403984d90a0220c43c58029063e15c20a4c2cd004206f498e860704da5b12087c50d021e033c26c850110621e2c0a4804700fe043c039850d019e136428088310f16) (ReplayFast.packedGroup 6 0x8746c74005800e0014035802305863aac0968c8309ca0ea2002c00700d6008c37f8075009a57fc003859100160be4169812d000a509c6418f77016e228203ac06b00ea087404ac0071b4901d6003806b00460b0c09680052ede539a035c0070046002c01480751ad201ac73c80951d9a04b462384e501e2028c32f86691dc6045ca038ebf085e12b44f78ef70d423b64056834f01d60472051c00700d639e401480751ad204b46238ed9015a047404dc7970f7a055c1428ce4812b001c73c80950cbe19a47719407095a27bc41a8ef6812b001c044d3c1110e1ffcad48ed880eb001c014800b025a311c0ed8ef700d61f3473c406b84e200a2002c00b0c4a041416981bd025a22f44038005070e08aca6b8177001e532c4814023800e01ac04a802300ea3ab43e6964480eb001c10f826d1a49008e04a806b0046022404d812d050a2f5400387cd00e902761d480748137002c2908022812b04b400380891cf2311cb18806a811309c4011406b800e008c005806b01123de4b228007056e1394a7d83a91d5902260058007094e14846d4406b800e3bd42538ef6804704b40358079000e008c039d5ff0051008e00384e30e2e1194039802301120adcbb796368113001c73c87cd188d01e60038f7480e70b4c082800b05f206f441e84d3097624742fe8791014609040b282aa80d704b4003806b00e636a477b4073800e01cc7ba8007001600a403c807f843a300203cc0070e5e3fec34a825300eb08746ad4073800e01ccb78406b800e3ddc003806b1ee901ce16b84d3081a002a035c235001704ec003800b00e604e4003800b2c7601aa039d63b022901ae00382171c65019e003963a809f001c733400b825a002a017c19b005d002e09d800a808f0a14add400b800e002c0278047043e0a1465b404f842e002a023c13b000e5704005c13b0015010e1088d60801704e40054023800e5af2005c0070016311c01480071bb25a340038dd90156139416980231dc6561413894271d9a39e403b960b02f2010c3cd8ce5085e16f418485c11db1010e00384e501e2049476c4023800e008c6ec4029800e3bca011c79529dd002e09d80070046002c70a8e131fea34e2011c217001704e400540218d4230da005c00702763bd46ec84d3001629d4b46400bad76001e03f8073000e002c16781bd09ea1364010810705fe572ca9d810905564cbc103805b2c0202cc2eb85fd0052008c02180772c3e5f441079540808706f416784590811008e014802300e6001c010807f001604240de82ff020e0b3cae5953b0556081cb0085fd0bae098c27a84d906265e3c28186a110621f9c5c24029804601cc003802100fe002c08481bd05fe041c16795cb2a760aac10396010bfa098c27a84d904ea00a447f8503105e223495789d50f96248473e402380e6001c010807f001604240de82ff020e0b3cae5953b0556081cb0085fd0bae13d426c802912ca140c418930500465d3c4dd80748047001c27a84d900e6008403f800b021206f417f8107059e572ca9d82ab040e58042fe802912ca140c417888d04c609d45cc89d501ce3bf2010c00704ea03fa003c00700e601fc01084f509b2008c02182310506011c099804f00d65b74228812102bd013e0038e68808f010c03f802105960a0c1188023000e00a4736808900d5010e01184f5000e010c023804f043e019c20d82851985019e26c83110a05013e27a80071c5a0c74417888d255e09c470f4047804213d4021807f000e011c72b821f08363324bee978f0c165c9c4d44047800e38d2021c02300fe008427a8007005238e472d841b063a20bc41888330f164c143f997d125e258f403b803100f2394436c85ff1cda504432f80431cbe57ecb578e450646124c1a7839880874c147e694110aa21bbc4098007005227dc08084f509c239ac2e380bb04e2389a011c00700e6008c1418b768047001c0398b6d043e1d540398029000e2de427a802100fe07acbee978f0c161a8449f400780ce0a0c021804700ce013c011809509ea136403f8021037a001c04d85ff013a0b8c41f971506a61c6c30585030d2a1e84207864702c64f842de85ad0b6a1b8c29c96e302b60a5c0f1843d06d50276010807f0086011c04d84f5092606f404e84c9014e02c461e82ff01520f1a058c5a9078d027601084f5091e20742dd842727c2182c76a841b129a179a04dc4f50926123c04d8763013a045c744826f015f087c67c409d84e23a8a04dd7f5022e3b0a04ac0670506013c01187a300ce13d404a82e30ec60d4c18e82711d1902560108043008e019c02780230f46025416084f5091e13640398029018223fc281882f10622234982973513aa1c1413694dd2b3d025614184f50f463b443b18e9704da087c683402380ce0a0c04d8095009e010c27a849300fe00840de8029004613240538ec5013a315c17f8f1501530c74418878b260a15d44828437086a0cfc19e83f70629029e26484f509b2029a011c09b012a013c02184f50926123c0108067008e01cc01480231dd216ec2138f4d063a20c41a983ad2e6a0b74a6e826d1d49029e19883410ab5026e04a804309ea124c2478067008e00a47b381171e5d025602782c109ea1364033804700e601d404a828302d1025627a84d901ce00a44b2850306a6087c47b826d1a1101d603980291e8e)) (q (ReplayFast.packedGroup 6 0x3ee17182df01f508ee2d685b501450216041808503fd03fe37886ef01fd074e22581d2847305c40a8819b2e2e060a059c4ed016508d6117837b232508be115822d07220de48be422d872a0e4c4e6422b92da5e7c1cb8381256d089e93d8246844b02ec09041bf855a06fa111c2e32c6d084e01f9448841f24d412b8ef0840f5e7434841ff969e08ec5a2821f050a2c8a0fbcce9197e3384b8b8b2a83db1b3caf9405b80b602e20f3c06700e907962b085670c95075e20187650655074e1c5933d0fb5001e00387b6809b001c02641d1800e231a0e6c0072e0d072600387de838f001c7a041c5800e12620ddc007093506e60038e20836f001c74241af800e39e20d6c0071d5506a60038f18834b001c639419b800e3b8a0cac0071ed1062e0038c508313001c6414183800e3bd20bcc0071d9905de0038ebe82eb001c6a44173800e392a0b8c0071c6505be0038d5a82db001c600416b800e363a0b4c0071b0905960038cc682c7001c6504161800e2fa20afc00719a905660038ce482af001c6924151800e2e4a0a6c007174105260038b748257001c5e64129800e349a092c0071a2904860038b36823f001c681411d800e33d208cc0071db104560038d0c8223001c5b1410f800e3762085c0071ea904260038f26820b001c77b40ff800e3de207ec0071eed03ee0038e1681e7001c79440eb800e3c3a074c0071e05039e0038de881c3001c6bb40df83e622449b786950d11035e2e2869281832e5c0418ed081770b8c3d240b78e764e9a059c4c50e86144a051c6fb0dfa056a04dd447200902260448b23010a2cba044c0812b1d01fe2fd88ab104e22fcb0e4075800e04b409d80a90056001429a807f1ad238cc62380752c261d9c32f8ef704e23b64559809b1cf101d6096813b00fe01d401580a9000a14d40038ee3188e38cc0448823135a02ca044c0071db23bd477b88bb156501fe003812d027602a4015827100fe001c10e8d491b1e356c121963880eb00dc7f880a8806f04b409d80a90056001429a80372c261504003865f00ea35a477a80891d9901d6a01865f014602dc03a8704816f001cb1f40a3800e01fa01bc037025a04ec0158007014635a47198ee31dea3b3433480888147001c0518075043a35246d394ef1b2d00de24b80b7027602a401585e50dce0a1421680b1006d02de0028535015205d40ff40a9827602a2051c00701463212059c0071ad238cc6238ef51cf23b646ec82bf0372040c17386ef04420a54b4b40b1800e574a016c8d7005a02c448b8389254902c61ca97d8815300ac039c00700e5029e00395e8813b001caec4047800e011c75f4091800e3c92015c1390055022e0038d2280df001cadd4037800e3afc0538ce48057001429a802b05a604ec096803700de06f4045840312ea4c7c0f0809127ae017414289710161022e01b812d000a14d44b482d312f24f5c08c4047842e37a201bc02b05a6001429a809d0d761ab4201804700de06f498f817703c20244a8b82a1006e21ec18a40478056001429a809d0276011c35d8403011604b4169810500325d6403781bd029a0a1498f89a700ee0acc16d80a8816310b41f640a9800e02c410f8be91a0634340548cf4813b022c0028535013a01bc39c8488813b011c045812d0276001429a802b05a60034244836300be56144bb8345085a01bc0de828504020814bc686d705420b6c3058077016202cc295865d02e65054372809c8167001c4ae802d1c7e3ca462882b7036d02c60038ecd188e3b6475f80a98ebe092a023c007000a14d401582710d6613cc09d84872e5a22f402340a780ca235a04ec00710ea0d6467a408b80560b4c002853500de06f404586bb013a100c98f817703c20244a8b82a1050a00da04ec1bd001a0d844e3897108060782045c0050a6a58cc03781bd025a0b4c244897906be04642bc81e711420a84117832b097a249cb4a406f800e00ac09d804680c355c40ad402b8276001c0028535013a04b4030806f0ea60534014808b2c26013410f92e32496496c8d280c9019a00ac91c91ff27ae017402d92c901d24a32045c2d30d1a5d54a13976312ee022c9fa856b2c665ccc0f2406f813a04b416980050a6a041409484f3115e189437a976729d90186003809d0b0a001429a812d037a0b4c014806f123a17f43c886d92d8a00f42b6808b014e1b4cbb18977055616fc25e8645054251540d681e50912018434a80a5190652847bb40a7800e04b4347865503ca060c7338c8306163dda037c09d000a14d4279806f0b4e029c42286030b3e4e243b283f8814f134c08282d3025229d438480a680df001429a84f306021bdc09681bd05a610cca13806f0979029e32a868f11b2090204ec023005101ae0038e128047001cae04005800e001409d963a80173aec76a80ad058d001609d8007000a04e47198007000a002c10f8285198d002e0038e67000b04e400380a7000a01ac011800b015204b40a6807f000e002c011806b000a029c054814d013902a605480b1016604b40038c351802317c41a8c868167428c05140b1800e027616184e5013902a6003812d03b602a46438763186902a600381db05861bbc08184e507523a4c7578e9b07621054b1c80ad0f2e1e6ca5087c90ed611c420340a784e20012051c0071802317c3e78c6a80eb001c43f93012c72) (q (ReplayFast.packedGroup 6 0x2aca097c0e3043a3b02072c0d701ca04dc08740e581ca314c048813d025e3b0209bc0e51e0a314c048812f1d824e6c0ce860b1e560b243528f1081cb0a0404840e3827e024206bc1350121026e15d90010f161f4c426408581e604d479680851d8a3c8c002810f18ae035c15d82e101e6002c3a68f2f01363c2426190e5095e3c54b1c87970f16520ca9980770fde35f206bc2bb05c203cc21480b39e12026eb218f14810b04fc079407f9d6e026c61e405386860d2435e90e480971294c1a401389da038a005c6ff0e8209c400d84c502c60a1400585ad0dc2505443987110c7607a4221851280170a1403f81630dfe09c400d94d129ee04ec04f800b08ca15dc06b801302921aa49af804b0296014c0ff808504362cba029c0e51341012e025805323b60e34892405383a60e5c88e404ba24647d48ec804b0411004e37f82710036058c03f800b0aee035c029846529a204ec04f874102aa47dc0e2881f109e004c8dc91bf237a15341ad4013a3f2071440f884f03a614540d5911c80171bfc138801b00fe534409d809f050a0a0c0b1813501f204dc05081550016035c0a680f1238a47048e181c92369002e13886ff003653dc14180f9026a058c3a0813b026e002c14280b300fe53440aa809f098a004c49e84350832068209bc7410dfe09c400d8283050a01fca68813b013e01140b18135026e19f40fa96f908be0a5c14d939f001a5d7cb4a9776826f131437b80d7005a1aa428483650a6614c409b40d786865e7406b4169abba5dda03fc1630dfe09c400d87412e0a10a403f90e482c71bfc138801b00a614ea0b0d12908de44620a5c085175602046c041498292052c1cb838d2481052e8a7838b22910526922914d071e48fa09bc367002e006421f40b3814233ec66087cd17bd014e37f814b02c617a42fd85f502c204dc3a080b329a2182c0b488eb287a014c0a4813f050a5dda029c22b098a144c27884c7016653dcc1380530dd6027c0aa80f9049a0a14050816b02f600240a6416ba22e034c8dd416982c617d40b081370e8202cc1d583ad28ce1514006866f047e5eba0b1c161026e1d043254161a9a216f4316887328460524bbb414d97be30f410c8bf6826f18c4a2886ff04e2006c21494d1085604dc0aa87412df2053433d83432846052482086350d524d7ca10800d2a4a06d4bbb4155848655e20a6c6310dfe21cc0a5c2710035052633d88e282631d3421585bb0a760634470864b0e3e0eb4aef85ff069504be1708f05025e043c15d96431e2104be09d8090825b04ec0874115821e045410b8c0e822b0a0408a82171bc104562a9883b0576590c10b8de282233c1c62a96431e25002e087819d00160c346e7821d29a234c2005c135098e103ca7b819d0aa602841ab814b09f203e410b8e29187a5dc4005410f821e2e2409f814c821f087c5968285174502a61d881a281430284737813f036d02860878c3101520284745410f826a06da06bc67b10e502a60db8217061a3702050ce81036e0b8cadb93010fa208746a994d1024e3a2204ec7ad0ad6210c22a83b9068d00ae04e802b025e0a0c035402b813a02a41418067005609a400d81330312013c03580fd04fe13ac3e6819511021e240509483090a071a054c269050606b204ec27f05060854045402b80ce00ac141812a80f31d1c3f5403d81ae00f44c282e100f219a40548bcf2da61e2498095b71eb101e6026807901ae26147b18f49108258e201ec0d7007a013404e813116ed00f63ad803d01522dda06bc13f00990276026803d00f304d43ad403d930a0b847348e5d0cca198415e89ed009a087410b8dbb061a39acb108627113a54447e6857d01ad008e2758684803701e400d802300ce02742fe802b007a1d247ea82313052197c141810f00d608540b28007047a0492087c121042a044201ec0790036008c033809d005601bc29086d90f2201dc34c9363007a4f7c30282db00521e9412840fb81f605c415d814881f70adc1608150813b029c033809d02d205d409c81ff02de04cc0b682e70ee605aa04ec21b00ce058c08f81cb027204840af8165026605841738773022900de09c8074804701e4c0e81e700f2006c011981d0281008ec0e80a7303a1904037401b80f200dc0c181730036190404a821d303a05cc014401b825a60740b985fb099e027400d80fb00ce008c0d7811902a2041408781710442040416086f102aa52da04ed81d013905ce0b9981d0dba02720c1c079006e607411641738bf61d042de96ff115619bc12e403780ce05cc09c803682e705cc13f814082e701e4142813302e608cc0548029030607340958677038d060eb5f802282e704cc03381b902e605c405482dd0cee05220abc42710b5015e18181bd13b6189402b820280f3055c142807882af055c03c8283043e060a058c8e105561f02053c0b1014d08b6033822c849f04cc138802904e2093c403821f0115094610f8120849f09b40584239876210541e742358306079c0a882c9046a13240bc808320021e3c3c987ff11161c1432f8119076210541e7832308bd08d60338238845b01d40a0422b845608bc116823522f5092e1258d28833312dc92487d503322292125cd170cd233220c9c2f90325072e0e5821d014d090e0e5808501022e6a120d3872f81036e2d880da81f703ec08782ed0209) (ReplayFast.packedGroup 6 0x9c4053801b000e087c08c8151020a06bc11a817109ce0884a58804100ea01a40bc40758202020c80083b10f121e3c3fa87ff085e08e4191845a80d306f417f8337022e03e4086810900ca1a848c086df2305001e00d8067018e001c0ac815f0242059408f8077296201a42ff812529ba1352020c28304fa01d4138809504320894670871904363594141819b061a3ba4174874d04fa01d40058221008202c409a81f310f2033c27681368083066c5c784291daa3b243b981350081089610e8217043e049464e8cb316661d34b128d19017601dc041971d085233fa10cce2f043e331204accd3043e39d2045c08b043e086c014802b01290826379804b09da0f94bce420789da4de20fac04b113506962158078813732bc20a8cb08083010404d8c428083069409d8b19034a087410b8bfd182a01041868c7883e72f9404d821f1885026e09f81a480830694a6880410136316a020c2e303e601042a1889883e717fc63b81a500ee085c10f9483182a2f943c981bd112a222c4c5875b282101060d284290bfe0fbc0f18c67220652dc2738c150e3a0104305959c83df168ca6e41e9912623a20f3c65f304a092a0edc083015a105406a877b0efa4c043c581d3851256da0e8c1d1171a5a8c5cc41d183a21f4410f81271675074698093d32c722ef20e6c2052eed072e26081ee839313b40a494c8823f0564090815f05ba19dc08f41bb86de06ea0e3c36f0a2900261c68008838b0e3c00441bf87160022032c065001106e61c48008836f0e4c00441a9892200220d0c383001106761c08008832b0dfc004418b86fa00220c4c3790011060e1bb800882f70dd4004417786e600220bac371001105ce1cb800882df0e54004416d872200220b5cab309a104369b2810c82c70abc0df4155a516081a0a7c82d00cd05360518656829313042768689086660942cb845b26ce003404e414381f2067406740b38292050c15182970ab2115c39b827d029e1acc05986350c620a1437596c52eed052e1c28008829323d40a7814104fa053c03a413d80124a2c01f83df0692158411741398e2603e4a8a80ce826f1ab43b2412f825e229c5eb412f815602b4658412d8c7a002202fc59b00be227a094c0cb225d04768a580d1222d045610e8d328223043c64c821d19b9043e10d821f1ac100b601683ad001104369359273040104261a78008820f3d943348e6a81e736b43508d5c81d717dc0ea80a32e9503a62df80a081cb203c0ea40e38082078a063c159044a04a2050c3ab04560022048c3a70d6a0022042c6a900110206192800880ff0cac4d2404789920b243c593050aea044c7e684b512850026040804702ee0024762807f1d7a28a40a1809080ff0204023817700123b14277807f0e7615a40638085021e020402380e51d860b248008789269e00247628177061a3ae4adf8dce80ff028406383c1010a043c040804701ca3b0c071807e818f011c0408eb702ee00241408ec48013020402380e9018e197c0048081008e05dc0488eb901d60bec256926481d7139c042810f018e197c023808102ee002426086f102023adc804900507621e3c3c984a10ffe10bca758238818f011c04080c701d3039476140e789da10cc37993c710e1031e0408047010a043ca08887f2602038c06340098102011c0bb8009026a30f2071c047010204d40bb40098122020402380091d7a021408d817701c63b0ca7b89d90f124c0406340e3808e02040bb82ef01c6221475b40e3810a043c16480470102038a004c081008e046c0048797018f031c75c40098102011c75d80090142021402380810f16098c4ec40e18bfe10a4c154009886213ac042810f0102011c37881010d4255ac07880090f2e1e643e4876908fa0ff475c40af81060f42040c13f010a043c0578081058a03843cb878b29064004084981d01d1038609f80e1023a04cc0c580eb2d2e09b405040e1827e086c05740d785ce590a063c047156630f2057c02b01c1021609d80d7008f024404280f3008e02bc09a811481671cdc277804b055102be023830d010b011c09680af01ce315c04882bb05c202bc0598047015e221404240af81ce031c057821d1ae604dc5fb40c781ca02bc10e8d7a815f024407280c7020e3154079930f021e02bc72182e3008e0c1413280a12c6203e427682fb0221041e07280c7020e02bc7218217043e37b467c82ff06b9031e023812d015e011c04880c7112a09ec09740c7815e04e406380a1012204340238305059e087c7f9953b26521d3444892af01f213b433982fb055633b4469852f0bae059a063c263018e02bc09cc21f198104be04d8e3a818f09840578047042e36cc09a9729184502be023813b021e02bc04880c705c60244b8b8047060a1d8c496867701f21f4c27681f305f63c02057c0e5015e039c62a40af81ca011c09d810f042e37b409780a12e5202ba097c0e5008e0c14245892d0afe03e43e887f11e3903ce09d804681cf04d4023c30500ce01d410e8047021203960058090808f011c16e82e305be0b8405080f301ce093c0c54047821e02440708047018f09c4050404781220c1406380f901ca076c02340e583a21d8c07940c783a21f740d484330cee0bc406380e881c7590c75c40d7827205da048c0e31d820394796809101ae314c0978d7929a23cac78881379082)))) (q (q (ReplayFast.packedGroup 6 0x4dc0584031810602b420a81db033e46b409191ce805311dc07c4019806200a400c808b00d6001c36b80630be20144029806522f205dc8b685610b86162c8c7846b01f213b49f7975f2f790196a5386d680a70334004819d23ae51748ef4051803200a4035803100c617c436b80450e9a08ec02980cd001206748eb91df02ba4bb40284053806216d4035874d003200a403185f10dae001c032862d25da45e40bb916d00a61efc480975f068d0196018823b00d61d3400c802900c617c4022808b0c8e01948bc817722da082408240658b5a502c36b40638dae011406980d122463e0c0c4814b223e4474a2e815d25da1d34028c2090c8d00c6014801900d6014436b80a125da19243a6803100b2034c891816d224901668f4912102e647aa018c08b01a203348b1828f2316051c1439151023a08cc02a80d900624d4c3d7878100c61d62028c0290077118c0504029800e01ac045813b003200ec032842900a218d431d863f00e201d4062802900f602f4b6a80c722f645bc8b29197232a01641e5885d021e269499740c7a2ee05dc8c1402988c60e7c1029141226a44cc0f8802880eb01c40868463073e081407f911480e303340648071001203f41cf91a880e303348d791d9073e031a028c03b00ea033408c807100a10466004817323b501d601d80750a22045e8d081bf22ed03f60668009033a4752063c18323c101d6288898e80e303340e291d880a347d40669192807710a401d805717aa014406384c50e8e01d4381403b80e210a4022803b03c60554318863b273e17b4007800d2ebe0efc8d7850908aa609407c8367022e03fc07e912f08da44da08bc903052e4d62038c42926d90196032801900e201ee03d80c9235e01ec0ce80cd2355037e214806a80f746bc08680c5226e05dc89a407180ca103c00c806b011604ec003846300e25ddc07f842929a20294219890930323e6403d40a5a8b201aa038c463008a09cc10282b10291019603584c100320114003806508c64bb402e80bd06ce02e440a84ed086601c425f82a704050196052840f003201ac045813b000e10a405e975f061a01d403d821f00ca037c08680832f7230fc7388ecf28b209f42198e2b0f9a03e2086d11d223e05dc89140df827610a41868b1517322e345c581030de213ac83783b10f3e128421781ca80f7038406f8b0b167a2ca459d82bd2c62588438280f90cbe01ea06fc32d021a2f846688d091a0e227406f854a821b0aecb1e80830f121e3c980934f0efe1ffc06a810d17c62fb41d8823909ce060c203410dac8641bc68940e199be2cac5ee8ce9199e337416480d6818f2f540638cdf1656333c66e97db01ad031e10e832d0b661684bcc9643193101d60a794d117aa014403a80c7043a0cb42d985a10ee63262063ccdf1656333c3c68cdc80a3087c10d810f00ca358c0ed81fe803301ac09d800700a2241c02880072ebe0062023c63900590066035842900a201ac09d93f90032612c035805102764fe400393d700ba028400c8047017a18b4c1580b12f7a19c411f40478bfe038432385610b110066028800700d64f5c00c805d017a022c09d93f9037a0284319836b06020b6c05280770dd20a1ca68953b287e122407c810d0082602405d80c7008e5ef205dcb0b01762fb2023d59929421e5c59e80471a59043607c821f00ca083c4e5918f03124602085cedb015a3122079c30d09da22144a090e4810346748d08195230500a601480811ba2087c657405181e6032c064806b011604ec00380ff00a2003434c97f9009a060421485ff09723e84bc6810b06ca118c27682050402439414b863303c200b488183db040d042e2148fa122f205dc8b6810b0279014607f80cb01921ce40288fa12f1a3e8c050917902ee45b401f813d0ac20d1c085c3db040e041607c846d22a1014621488d3013e06f40289695052e042c8b7917b02f614440829192821710a40858177032a45c42888104821710a48b58511037e45f4082c6350c76059cb7440ff825e087c28b40f380d604ec07980d301f610a434c80ff02030404004819d02e648543d5921a820348640e28183245e1eac90f40ff87422194293936701fa48bc0d0921e81fb06740b9922081f74894004819d02e6485c90e9227007e528ca2e8885303103ce035813b000e03cc89d4051837a0f7c0288699052e5a52079cf871f0a03cc89c8189029605b489b9135227a00fca5183db2f7a081cc0c40f380ee103c28884290d3203ec89a8177037e44dc3d580f281f70e8407a913d0c860654a109136811704fc035c0fb011609fc03540fb850601aa002c0050a6903ce89e9125230e10a4483401b803603e2063c0c701a645d40ba9180818f4a8495e8183231d025601e875a80e745fc0ba918c809f013c0398ce729a2054a03accbf043a53446484073809e087c10d806fa9a235aa035c007045901a604f971c80af0c34bbb404f8496087c4c2404d838606f404c40298e32085c10f8cb2800f04d40998029000e0a140374029800e01ac09982170051001e09a80068083335c3508d2a8037083c10e80f2800f04cc003804100e604cc136802900ce00dc099801b009a06b402b804e809b1bfc0338029035a042c09580fd009e0b8c13b876309ce5c5438d804d2e1603e2020c08b000f428c00580ff00ce00dc09980fb050a) (q (ReplayFast.packedGroup 6 0x58e43cb878b016658f44cc401580d602dc0458429012200546e88b591b7e377417380870ee636c200ac08b00d610a400a8ed129a2010a00ad3a50f361dac3cb87fd015a13a4045806b09de10a439d8047081e0ec40548015080e182c3618729052e026c262808c81370ec45cb80c103b6060c1e74091815a13a403580b70116046c05e84ef08521cec0818047081e1bbc04d8b5917164e941d8821101521e5c3cd87c903fe182c3fe876b085e1ca420389b90122483c03b8177079d026e03580b7011610a4164809b1ba2035c6df409b80d602cc045842905d6590c767409189de1cec14b82a3134a09242f686310b3e1c8a046c3f5030901ee05684c1274a068c3cd83af0ed60fc4096814280e7193c029406780f64aac039919c8087045402140378276019c01b406d80da4a7a03ac07b00e902068d28009256501ee063819d00124a5a03ad19d0c2e01ce0c192c280e301c494c916d033a4a3a038c0710012060c95a4071a2f205dc8c2406da31a002496840658a4e019400b9366805f43040b790e0800701b400190d524a6463495d90d3250200bc94f406d80da4a540c5917280db06e403940658a520cf41df406380c6129426084cd00ae0502031d38700c3018495592d503724672030c061254606dc8bb4061829600248c8405792565bd202ad303276d01460508511010201440ce81a125bd014ea088fcd2a662012028d183258a05cc961404986560182023c42b00d5010622a978a806300ec0038bd5014e015c020821b0061010601d801904e235aa01dc21d043e00641388ca2806333ac09d8b2b0746337a014c4c10382609200dc1fb139211bc235924e8033001c01480bd00d60c34014806b0276001c00c803b008200a4018806b00321b3c2768047000e006a023c6cf00ba12340d8404180d610ac00c401ba7ae006a018c04100c60064035842b0082006c003830d006200a49eb805d014216bc024402980d600642158028806301ac00c842b005201ac00c842b00260634020801b0276001c03689072ebe49cc04c804d006101060358019085600a400c806b0276001c01dc01b00f6241a018c019074a0cc4ade80a100d6001c14392fb2d8601c2014c0290dae01dc01880cb00d6001c00c80530e9a16ec34f80cb0d9a1b5c8198003034e00a4050802d08c603d402381c7277e481a018c03100521b5c035801902765e342dd85af008201d446f8633040a018a018c03b00521b5c89e80a108c6011c2bd800700d6006409d802d00820154018828700a21cec3a380650c8a44fc2a4965b108e02fc459817d228a07ac43e40658bae18bc8a0820503e232acbc38cbb032e073a028c6490c96012c0f295bd0a8a19e44a94031805a00c403d874d0d3e14ec31186990b9656f41b68449304900ee028806b027600ec01480412f1a006403591390dae16bc03a88a32d8601948a1407588c65064a2f91372ff21a6423694d101e6033a028c02922721b5c028803b0b761ba4bc68647029603d489a403b80763e62028c0291f0a01447cc913d08c653640d3809103f207f40f7913080a318cc46f4047a266032c8b1404182524542014c06b0dae032406980fb0052022c020830d000e04ec04f869900ea534419d82db040a4834305819f01c201445f18bed295e2f82020c08b0dae032406980fb00c600c63a685bb0a76576c050802d0b96164c0f2815b03d2401a014c8df0dae032406980fb00f60a042618ffd08021d4428580470276018c018803f07ce0f6c199804d0052028491386450356164c30f82ab029a194c32d865d2456010407c402980620ccc31985af28ba0814a54833b029a58cc0144031874a00b42318030808f0fa4023407b8e9a0da41f4869e80eb027c0de86ca80e3018c2d7830d0092012c283889b03d9012628581b101f2012410f8e7b078a3122032c0d30116018c102862d227e1544bc68019050e44b4119844d0376206c40c934b10da4ed43f6866d226a1474326864f28ba1584a4681b32445018e7c4821f042a376a029c053043e3b6c73d84951891014e66b8d0f092a2faa018c6330409006e003806b011604ec00c842b0036018c140803100a62f540328cdf16563254af2816a80cb087419685b30b4232942748ca30c4e2092031c21b043e006c003806b0116006421582810062014c5ea8d6f1aa235ac442853b138203e2029c5ff01c64ffa018c007017a1b5a00dc00700d6022c09d80190856006cbbb978729a2014c10f82151ba22d640188dd280a703fc05e80e1042e026c6578a191649006e003806b011604ec00c842b061a006c10f832d00a22c2c5f18be1082a020c5f5874d23e5014610f821d00a22cf459881ff1566534498087f91675014610f805119fa3424274816b0f3a341444b882480a30aec10f80832c860234689401b80d6001c045813b00320c34215805300a2038466f8cdd1656002c0d294d1082a020c00d86cf23e1014e5ea8b15188230fca6880831896520c3c787ff015e31242eb874d15950146035808b02760064186805116f62e645c68b8b2d2e13ac056879b0ed65c44305853b17290146035808b02760064186842b00a23b4c0888ec709d60bbc55994d10f2e1e74768878b112e520c4eb874d02621a7c0c684ed03ad014610d8083006239cc6b194d11dba520c3c493012ad603e476d84ed0e9a) (ReplayFast.packedGroup 6 0x26c01784bf00ca0d1c006804480c34e1c1a183450a4e25fc050404f80e2013c038806122de05d48bd4085811603e2030c071031606e49484013810a163400982790b85004e2dc85630abe02142c6800300c21ec4bca979b002618cc398816880c315840498060810b021404980fe810b098c04e84890b1606c2036c0db003101a601280b1086603ec060809300f20274a1285972e02098c9fa4045813603cc017800f12c101066c8821d1db500d605787fb10064c043c981d28053587c7e680c51199009621980a48023022c01b809d00f200d40828011004a18e42ae85bf01aa0384009933b00520cac034402980260274070854f2b0e196414382cf048e0774b8e4025806a041404e802d0142159c1b080a3004a55640ea93f101c9009601a8105005a159c05180a1002201e4003808b006e0274012827904c6118c014809f2b0e18243d380450a8a17342e7804101625e6c1a5975f04165dda014c09d06560b3c21c810f0452121cb8080b1044d00960168567006a00440828079000e00dc04e8025065610e424380292b7a0d2c025d75f0dad0096016856700f2561c01280b106965d7c04f86d6802300d40828079000e022c01b809d003a0324b2480bf04e209f414281370b76075c042801305b25424231802d095212ac9b985670022056cbac85cf05660b6c34a809d009602cc1ac808903ee02ec3d281d0806b001c045809d000601b40168035019202fcbce4035805e02840168079013a03ac04d80d7086602c40608039006a165c33c884908a903ae016802f01420274a7291032f3a4ddc00685ff07b203ac2cd81b52ebe1ce4bbb406d813a18e431680c101520904030401780da005c8cc81b92551043e04e97a4821b0a1400c410590aa5ab2035c06b23de03348c6406b81a603448934033806601aa080d83700d503fe0fa806a80df01bc03540fd834a01aa07dc89b00d503ce0e5806a805300a4035405f80be01aa073c1c900d5038e4a9806a81c31ecc035404b809601aa06cc97300d501e603c806a8027004c03540d78d1201aa06ac88300d5032617d806a818f0a0403540c18de601aa05fc6db00d502de263806a8163609403540a9a1ca01aa053d4d100d50276276806a8137130403540938e7601aa048c4ef00d502363a8806a810b144c03540818a2201aa03fc50f00d501ee285806a80eb13140354063898601aa004c06b0a22002202ecf7b0d423ac2028c05100d5008e15e802280af0034a244043808e2b2a019c4c5122100ae6648d2916725c5c68b401d8e9a01aa00bc04300d9000e03580170a22000a00bc01d00d6005cc12401d80d600ac09a8003002e09c4131826d0066015c004805104ce0f7400e942126ce0d64a35975f0d92092c99180c32471015e9b5848900ea1584a1f403384b258d2015c00d006e000c00b827104c609b400e80332dc610a431d869903c651ac03a802b26be06640f34033801a0074004c0330012185c0e292de801305cc00492ac8067045c8ce402b81024b8a00ec26707ba5ef4a35805126be0d6412592e3234a05cc97340038006022c03584ed002607d428986c909864d9c031800d12e600b2001c2710056122436480a10066000c0388561003900ce01580170866146ca64400384e200ac24480a1002e098c1368259287e05142b080030066497c027c1b70312052c8b5403384961d1c035402b80d600ac019802d026a1a2439d804f0a4e0d24baf803f0dad013e344935f28164d9c006834929ca14a432281930c5500ce01b802b04da09a4a9c897904e218cc3d5858d0b86517431c805d0daa0fac34c88692eed00ae364848108fe502c9b3802b005e00b400080370dae0f9c34c402b88fe015c364936728164d7c01986d7006e050401597f88067143c1388633002e081422e8033001a5ef409f85b92eee1cc4027806d2f1a010e0db814b22e500ce138801d84da170a00bc017000201ac2768511003a1a2413194c90d821b249b3800d00861d1c0194043805a0274017c02f0086431c0b98fa0808706dc0b68faa805f00bc7d2401d802e01ac3a3827104c61a3200bc06b04e213b400b942529921b249b3800d086613b4a1284c104c6230407381ca802f09c4131826d246e553ca0a80170912210c04240178d1a1314aa7923709da4d7c00b848712f610e4049934c802f4d9c00b84c50dee13b40c2829d0f8e43941df400b80160056186806a801701ac09d808b023601ac05e8103008e103c00a890901f2139402180ad02123fe490f800b076212c4203846925d1002e00e80470116005407c8043021201ac48480ad023602f490f81a91fee13bc214873b081e2e2c6e88ecf1d92582c005819100f61e5c768860b0f1654cca4187290e46358403b86ab00fd0076045801501f2011c0218109015a139403584ef08521cec20796390f361e643b58769025a101c305849f07621c8c00e869508fa03c410b8dc28087022c00a80f900d610a4021855700d610a4045801501f2010c10b8b5d2c7a1e24980956b1b8a154c6ff40439ba63b1c5c6960b0f2e08443c58d63200a534476e40158116046c03580bd0852011c20780b3002a251c6e985171d8e2e3404182111ac6534476e90050f121e3c980877f0ffe583c06a849d079e0c8c00481010d3246ba00ac06b016610a400a8043010f085c6fb4043802a))) (q (ReplayFast.packedGroup 6 0x31c04580371bba2e5c76880ab000a583a005c003002a031c04580370016004c5ca89d71bb6520c175800e8027003400584e502061bbc00080030122024c06a8015018e00dc0098baf16ca2efcb0784310f3e41145dc4013857a002c0018015018e021c008c2e10006005400680832fa2590c3c493012c1637fa005c003002a001c00540058f2e1e6c3c587fd0ed6003404184e50002022c02380051dba10541d88239069a101a002d001056a022c01b8075014e4d340c385d70069000e00180070002022c01b804718923bec5ca82ef000a3be4164800f200a044c76780772dae3b940248eda801f022c0038c49001a1e24980810b2b310016045800d006e2e540038c4900de042caf295988007022c00180a70076000402380030066001402f85bf005a029c008839c80130aec15e8bce8007001c0068037043e000c5f5826d0025000e0048263043e00241368003006e00aa004c00d0006022c01b801904f2003c00f80010b7e011c01682790d1a003401e806b2b7a0024322400f8006022c006801904f20b84272803700360af4083868504ee03c45c34003800e000400680370006003c0ab826d04f2004c00b801d003f0a2c15d82b710f22daa00ec01d00ba3ac41298e68803b13940938023044658c43e980ef01da083434e8a1b00fa3a5200bc0170025006e02e8eb504a639b200bceb3288e0762009c7e31916138c0108222801f087c0038beb043e34ac000800d043e011c009800f1a51004e01b8546801f0af4170821f042e2274014855b0c4e1a7434b8d052a22256c2ec964310c5003600180848013182c14840058002011c07440018002000c004863b00e2000400480df002651240078007001a02e49b6863b0742078c0019819000a022c01885bd25ea005c0848040802f27148d540138006000400498190c7e019a004c0030002037c028891b0011002e045899b18910006000801d0006002cc0c80628017000400e800301460282000c0030016606400080a2802361ac3d3400180060004045800b3032004403d807f01f2004c017802d002e159c1ec85eb116e034406980ae8027000c000808b00166064008807b00fe00bc01680f900b2005c2f8856707b217ac45b806508de03348a84011808a005a005c0630006022c07c80010126002c050804f000e1b5c068975f00225ef2005c00b0026477c0ce9120802706dc0c4911e801747a48f0818b2245000600080030016013c02b80f502720094063803f01425ef40098011803602940bf40018006002c0278025007e0284bde8007000a004404686330002007c04787a1004e02f402d804d097a5c94152807b07ce10d403640278016009a00fc0030016028401280110c660004046804f01ea00fcbde8561000a5fe4b478099003e0c6401c815b086a01ec05a40398b1e16c40e64027af1a034c0658189226d009602782130141004e00e801180c6002e00180051216000c002800b0d320d9a005c5ff000650f4c0c86448007027401380030086004c00580df015202340349103002200fcbde8051031e0062008c0250026009c00580df008601a4881801103c50096013800b01be001c0088043002600dc0348025018e1e1c0258003013a0d243d88486804b00fcbfc97bd0692525c028400b806e002a00bc64525da1b5a005c0270026002c00b808100c1005e01380010026234c04481008017010c00b802525ea002a012c4330026009c071809d0866026c0b180c126da15ac43281df053a0a7c073400b802e022c0608007013e02c4012801500162fba012c013004e10cc0218003013a035c01c80f3001e026cb8085310b2e162c1df84551fb23f4c0ca8fdc802f009c00983430a4e0d140069367004e004c9c380508027009c00b80090025005e00980270c7e019c009803701be4dac34c839f0c7e0e6a009c0250086009c03c802d0116001c009868d012a005a021c02700060a0c0864027808e004402a8043008e022c0598105002200dc07e8073004e025c02940738116001c0138c4880ab022c02380b3000e00dc07e801d0126009c62480539dca3be476d8b951df6012616480ad0dde040c1778ab32976590c3cb86110c1a1e2c98283510e0a19840294027808e00dc03c8007011602cc0138015009201cc05d80ad09d201545e740bb85c2004401b809d17723d749db83d30cee1f4403b8f350f0e4f4a039c2e1024e1f443e99301260a56dc5dc824512920102024cc89191631b415e82e310ae139c30683070c22088c58e89250fa609dc33b878b260a01ca013c0071336001c05e808b008e02cc00880370186009c91680d3228d009e04e8093042e009c24386952942386a013c0470dae024c082843b0092028401683610c8a182c31595db297614a40138255011e0d2a024c439087612d402381050b6e16fc319815b046e1b5c02483190b06027c01383350f69025e0878093008e192c32385b7012d02ce05f8068815f058489140a5886a194407140a3a87a1922044c91b013a0364007800d26ce03dc293834308aa02c2038c0cf00ea04e2032c06525ae05cc8c7406582da06dc8cf406380c64b548ce818b2585018e03181b7033a4afa031d1830312464202bc09b00c64a2a022c0450c720142022c08100ae0114016405781020044c0c4045808a015c3d5404580c2246c0008433013a) (q (ReplayFast.packedGroup 1 0x22c0238003002a02dc005800501ba306a002c00b0002011c00180b7018e00dc0028bcf1e8600240084005801a139400580010006024c02380b7002a) (ReplayFast.packedGroup 0 0x3000209c4045801880070a14000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38304 : (runProg 6 (evenMask 217) (s38304,get4 s38304 0) p38304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h46 h60 h64 h76 h80 h92 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,Z6146,(R u1 Z3 1)⟩,⟨(R Z1195 u88 88),Z4471,(R (R Z7052 u64 64) u74 74),(R Z1195 u88 88)⟩,⟨Z1994,Z5217,Z1994,Z1994⟩,⟨Z2777,(R Z5564 u103 103),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z261 8),Z3874,Z6534,(R u8 Z261 8)⟩,⟨(R u92 Z1457 92),Z4586,Z7609,(R u92 Z1457 92)⟩,⟨Z2232,Z5302,Z2232,Z2232⟩,⟨Z2986,(R Z5664 u103 103),Z2986,Z2986⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4210,Z6680,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),(R Z4727 u60 60),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z5384,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),Z5754,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z967,(R Z4339 u103 103),(R Z6854 u68 68),Z967⟩,⟨Z1827,Z5131,Z1827,Z1827⟩,⟨(R u49 Z2588 49),Z5474,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3413,(R Z5954 u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z6220 u74 74),(R u65 Z29 65)⟩,⟨(R u29 Z1255 29),Z4506,Z7139,(R u29 Z1255 29)⟩,⟨(R u8 Z2045 8),Z5236,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 Z2818 120),Z5593,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z298,Z4123,(R Z6568 u64 64),Z298⟩,⟨(R u93 Z1489 93),Z4615,Z7746,(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5322,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3018,(R Z5690 u60 60),Z3018,Z3018⟩⟩,⟨⟨(R Z747 u16 16),Z4234,(R Z6723 u68 68),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),Z5407,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3242,(R Z5776 u60 60),Z3242,Z3242⟩⟩,⟨⟨(R u24 Z996 24),Z4374,(R (R Z6873 u64 64) u68 68),(R u24 Z996 24)⟩,⟨Z1856,Z5152,Z1856,Z1856⟩,⟨(R (R Z2649 u56 56) u60 60),Z5497,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3488,(R Z5998 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,Z6362,(R u65 Z71 65)⟩,⟨Z1342,Z4528,(R Z7251 u74 74),Z1342⟩,⟨Z2136,(R Z5260 u103 103),Z2136,Z2136⟩,⟨(R u120 Z2887 120),(R Z5614 u60 60),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4152,(R Z6602 u108 108),(R Z352 u103 103)⟩,⟨(R u29 Z1506 29),(R Z4648 u103 103),(R Z7776 u108 108),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z5342,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3041,(R Z5714 u60 60),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4264,(R Z6744 u68 68),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1758,Z5089,Z1758,Z1758⟩,⟨(R u113 Z2519 113),Z5434,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u120 Z3301 120),(R Z5808 u60 60),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4410 u60 60),(R Z6922 u75 75),(R u93 Z1077 93)⟩,⟨Z1924,Z5176,Z1924,Z1924⟩,⟨Z2674,Z5522,Z2674,Z2674⟩,⟨Z3570,Z6030,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3820,(R Z6400 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨(R u92 Z1441 92),Z4554,(R Z7500 u64 64),(R u92 Z1441 92)⟩,⟨(R Z2187 u74 74),(R Z5282 u60 60),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2952,Z5638,Z2952,Z2952⟩⟩,⟨⟨Z469,Z4184,(R Z6630 u108 108),Z469⟩,⟨(R u29 Z1556 29),(R Z4682 u60 60),(R Z7825 u108 108),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z5366,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u92 Z3087 92),Z5732,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨Z920,Z4306,(R (R Z6805 u64 64) u68 68),Z920⟩,⟨Z1800,Z5109,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z5455,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3325,(R Z5844 u60 60),Z3325,Z3325⟩⟩,⟨⟨(R Z1143 u88 88),Z4444,(R Z7002 u108 108),(R Z1143 u88 88)⟩,⟨Z1965,Z5199,Z1965,Z1965⟩,⟨Z2754,Z5542,Z2754,Z2754⟩,⟨Z3637,Z6084,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3684,Z6156,(R u1 Z15 1)⟩,⟨(R Z1199 u88 88),Z4479,Z7091,(R Z1199 u88 88)⟩,⟨Z2001,Z5222,Z2001,Z2001⟩,⟨Z2785,Z5571,Z2785,Z2785⟩⟩,⟨⟨Z267,Z3878,Z6540,Z267⟩,⟨(R u29 Z1468 29),(R Z4592 u103 103),(R Z7622 u64 64),(R u29 Z1468 29)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5310 u60 60),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2993,Z5670,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4216,(R Z6688 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z4732,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u80 Z2470 80),Z5389,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3195,Z5760,Z3195,Z3195⟩⟩,⟨⟨Z979,Z4345,(R Z6858 u68 68),Z979⟩,⟨Z1831,Z5138,Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z5480,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R Z5962 u68 68) u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3739,(R Z6257 u75 75),Z35⟩,⟨(R u93 Z1287 93),Z4514,Z7149,(R u93 Z1287 93)⟩,⟨(R u120 Z2070 120),(R Z5244 u60 60),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2831,Z5598,Z2831,Z2831⟩⟩,⟨⟨(R u8 Z305 8),Z4131,(R Z6575 u108 108),(R u8 Z305 8)⟩,⟨(R u93 Z1493 93),(R Z4623 u103 103),(R Z7751 u108 108),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z5328,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z5697,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4243 u60 60),(R Z6729 u68 68),(R u80 Z759 80)⟩,⟨Z1730,Z5076,Z1730,Z1730⟩,⟨(R u113 Z2507 113),(R Z5415 u60 60),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,Z5782,Z3261,Z3261⟩⟩,⟨⟨Z1005,Z4382,Z6891,Z1005⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5157 u103 103),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2653 u56 56) u60 60),Z5502,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3495,(R (R Z6004 u68 68) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,Z6370,(R u1 Z90 1)⟩,⟨Z1360,Z4534,(R Z7285 u74 74),Z1360⟩,⟨Z2150,(R Z5265 u60 60),Z2150,Z2150⟩,⟨(R u120 (R Z2891 u88 88) 120),Z5619,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4162,Z6608,(R u24 (R u8 Z359 8) 24)⟩,⟨(R u29 Z1510 29),Z4655,(R Z7795 u64 64),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),(R Z5349 u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3045,Z5718,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4272,(R (R Z6754 u68 68) u74 74),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1762,(R Z5094 u103 103),Z1762,Z1762⟩,⟨(R u49 Z2523 49),Z5438,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u120 Z3305 120),(R (R Z5820 u60 60) u103 103),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z1091,Z4416,Z6951,Z1091⟩,⟨Z1940,Z5181,Z1940,Z1940⟩,⟨(R u49 Z2693 49),(R Z5529 u60 60),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3591,(R Z6038 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3825,Z6418,(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z4559 u103 103),Z7540,(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2193,(R Z5286 u103 103),Z2193,Z2193⟩,⟨Z2965,(R Z5650 u60 60),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u12 12),Z4190,(R Z6640 u108 108),(R Z481 u12 12)⟩,⟨(R u29 Z1566 29),Z4687,Z7844,(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),Z5371,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u92 Z3096 92),Z5737,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨Z927,Z4316,(R (R Z6817 u64 64) u68 68),Z927⟩,⟨(R Z1814 u103 103),Z5114,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z5459,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3333,(R Z5854 u60 60),Z3333,Z3333⟩⟩,⟨⟨(R Z1147 u88 88),Z4451,(R Z7009 u108 108),(R Z1147 u88 88)⟩,⟨Z1969,Z5203,Z1969,Z1969⟩,⟨(R u120 Z2762 120),Z5546,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3644,(R Z6102 u74 74),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R Z6180 u74 74),(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4488,Z7101,(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2031,Z5226,Z2031,Z2031⟩,⟨Z2804,Z5576,Z2804,Z2804⟩⟩,⟨⟨Z290,Z3882,Z6548,Z290⟩,⟨(R u29 Z1475 29),Z4596,(R Z7734 u108 108),(R u29 Z1475 29)⟩,⟨Z2244,Z5314,Z2244,Z2244⟩,⟨Z2997,Z5674,Z2997,Z2997⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4222 u103 103),(R Z6708 u64 64),(R (R Z694 u16 16) u46 46)⟩,⟨Z1659,Z5060,Z1659,Z1659⟩,⟨(R u80 Z2481 80),(R Z5395 u103 103),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3207,(R (R Z5765 u60 60) u103 103),Z3207,Z3207⟩⟩,⟨⟨Z985,(R Z4360 u60 60),(R (R Z6862 u64 64) u68 68),Z985⟩,⟨Z1835,Z5142,Z1835,Z1835⟩,⟨(R u113 Z2612 113),(R (R Z5485 u60 60) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,(R Z5974 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R Z6272 u75 75),(R u1 Z40 1)⟩,⟨Z1304,Z4519,(R Z7154 u108 108),Z1304⟩,⟨(R u45 Z2084 45),Z5248,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2869 120),Z5602,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z320,Z4136,Z6584,Z320⟩,⟨(R u93 Z1498 93),(R Z4631 u103 103),(R Z7765 u64 64),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),(R Z5332 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3030,(R Z5705 u60 60),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z807 80),Z4248,(R Z6734 u68 68),(R u80 Z807 80)⟩,⟨Z1749,(R Z5080 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z5421,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3293,(R Z5789 u103 103),Z3293,Z3293⟩⟩,⟨⟨(R u92 Z1024 92),(R Z4391 u103 103),Z6896,(R u92 Z1024 92)⟩,⟨(R u45 Z1873 45),Z5163,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2661 120),Z5510,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3503,(R Z6012 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,Z6380,(R u1 Z100 1)⟩,⟨(R Z1382 u28 28),(R Z4543 u60 60),(R (R Z7370 u75 75) u108 108),(R Z1382 u28 28)⟩,⟨(R Z2157 u46 46),Z5272,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u113 Z2921 113),Z5624,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4170,Z6616,(R u24 (R u8 Z369 8) 24)⟩,⟨(R u93 Z1533 93),(R Z4663 u60 60),(R Z7800 u108 108),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z5354,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3049,Z5723,Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4282 u103 103),(R (R Z6771 u68 68) u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z5100,Z1772,Z1772⟩,⟨(R u49 Z2527 49),Z5443,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u120 Z3310 120),(R (R Z5825 u60 60) u103 103),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u24 Z1107 24),Z4424,Z6965,(R u24 Z1107 24)⟩,⟨(R Z1948 u46 46),(R Z5191 u60 60),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2719 113),Z5533,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,Z6064,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3850,Z6428,(R u65 Z232 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),Z4568,Z7544,(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2203,(R Z5291 u103 103),Z2203,Z2203⟩,⟨Z2975,Z5654,Z2975,Z2975⟩⟩,⟨⟨Z531,Z4196,(R (R Z6651 u64 64) u108 108),Z531⟩,⟨(R u93 Z1580 93),Z4702,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z5375,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z5742,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z932,Z4328,(R Z6842 u68 68),Z932⟩,⟨Z1819,Z5118,Z1819,Z1819⟩,⟨Z2574,Z5464,Z2574,Z2574⟩,⟨Z3341,(R Z5861 u60 60),Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1155 24),(R Z4459 u60 60),Z7014,(R u24 Z1155 24)⟩,⟨Z1974,Z5209,Z1974,Z1974⟩,⟨Z2769,(R Z5551 u103 103),Z2769,Z2769⟩,⟨Z3651,Z6120,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R Z6204 u74 74),(R u65 Z25 65)⟩,⟨(R u24 Z1212 24),Z4496,(R Z7130 u108 108),(R u24 Z1212 24)⟩,⟨(R u8 Z2037 8),(R Z5232 u60 60),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R Z2809 u56 56),(R Z5584 u60 60),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z294 u72 72),Z3886,Z6560,(R Z294 u72 72)⟩,⟨(R u93 Z1485 93),Z4603,(R Z7741 u108 108),(R u93 Z1485 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5318,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3012,Z5679,Z3012,Z3012⟩⟩,⟨⟨(R Z722 u74 74),Z4227,(R (R Z6715 u68 68) u75 75),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5066,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z5402,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3232 u64 64),Z5769,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z990 24),Z4367,(R (R Z6866 u68 68) u108 108),(R u24 Z990 24)⟩,⟨Z1840,Z5147,Z1840,Z1840⟩,⟨(R u113 Z2616 113),(R Z5491 u60 60),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R Z5990 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R Z6288 u75 75),(R u1 Z44 1)⟩,⟨Z1327,(R Z4523 u103 103),(R Z7171 u64 64),Z1327⟩,⟨(R u109 Z2121 109),Z5256,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2877 120),Z5607,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4146,Z6596,(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1502 29),(R Z4642 u103 103),Z7771,(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z5337 u60 60),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z5709 u103 103),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4254,(R Z6740 u68 68),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1753,(R Z5085 u60 60),Z1753,Z1753⟩,⟨(R u113 Z2515 113),Z5426,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3297,(R Z5795 u103 103),Z3297,Z3297⟩⟩,⟨⟨(R u29 Z1044 29),Z4399,(R Z6907 u74 74),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R (R Z5169 u60 60) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2667 120),Z5516,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3521,(R Z6024 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,Z6396,(R u1 Z104 1)⟩,⟨(R u92 Z1395 92),Z4548,(R Z7390 u75 75),(R u92 Z1395 92)⟩,⟨(R Z2183 u108 108),(R Z5277 u103 103),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R Z5630 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4179 u60 60),Z6624,(R u1 Z408 1)⟩,⟨Z1552,Z4670,(R Z7807 u64 64),Z1552⟩,⟨(R u45 Z2383 45),Z5362,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,(R Z5727 u103 103),Z3080,Z3080⟩⟩,⟨⟨Z900,Z4294,(R Z6797 u68 68),Z900⟩,⟨Z1787,Z5104,Z1787,Z1787⟩,⟨(R u49 Z2531 49),Z5447,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3319,(R (R Z5835 u60 60) u103 103),Z3319,Z3319⟩⟩,⟨⟨Z1127,Z4432,(R Z6994 u108 108),Z1127⟩,⟨Z1956,Z5195,Z1956,Z1956⟩,⟨Z2742,Z5537,Z2742,Z2742⟩,⟨Z3619,(R Z6074 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),Z3861,Z6440,(R u8 Z249 8)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z4579 u60 60),(R Z7556 u64 64),(R u92 (R u76 Z1453 76) 92)⟩,⟨Z2210,Z5297,Z2210,Z2210⟩,⟨Z2982,Z5658,Z2982,Z2982⟩⟩,⟨⟨(R Z535 u12 12),Z4202,Z6664,(R Z535 u12 12)⟩,⟨(R u93 Z1590 93),(R Z4722 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2433 u103 103),Z5380,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5750 u60 60),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z941,Z4332,(R Z6848 u68 68),Z941⟩,⟨Z1823,Z5126,Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R Z5470 u60 60),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3359,Z5868,Z3359,Z3359⟩⟩,⟨⟨Z1187,Z4466,(R Z7026 u64 64),Z1187⟩,⟨Z1984,Z5213,Z1984,Z1984⟩,⟨(R u120 Z2773 120),Z5558,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3668,Z6135,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3679,Z6148,(R u1 Z5 1)⟩,⟨(R Z1196 u88 88),Z4472,(R Z7060 u75 75),(R Z1196 u88 88)⟩,⟨Z1996,(R Z5219 u60 60),Z1996,Z1996⟩,⟨Z2778,(R Z5565 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z262 8),Z3875,Z6535,(R u8 Z262 8)⟩,⟨(R u92 (R u76 Z1458 76) 92),Z4587,(R Z7611 u64 64),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R Z2236 u108 108),(R Z5304 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2989,Z5666,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4211,Z6682,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R Z4728 u60 60),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5385,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3180 u64 64),Z5756,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z968,(R Z4340 u103 103),(R (R Z6855 u64 64) u68 68),Z968⟩,⟨Z1828,(R Z5135 u60 60),Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z5475,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3417,(R Z5956 u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z6224 u74 74),(R u65 Z30 65)⟩,⟨Z1278,Z4507,Z7143,Z1278⟩,⟨(R u8 Z2048 8),Z5237,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 Z2820 120),(R Z5595 u60 60),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z299 u72 72),Z4124,Z6570,(R Z299 u72 72)⟩,⟨(R u93 Z1490 93),Z4618,(R Z7747 u64 64),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R Z5324 u60 60),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3019,Z5691,Z3019,Z3019⟩⟩,⟨⟨(R Z748 u16 16),Z4235,(R (R Z6724 u68 68) u108 108),(R Z748 u16 16)⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R Z5409 u60 60),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3258,Z5778,Z3258,Z3258⟩⟩,⟨⟨Z999,Z4378,(R Z6876 u68 68),Z999⟩,⟨(R Z1865 u108 108),(R Z5154 u60 60),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2650 u56 56) u60 60),Z5498,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3489,(R Z6000 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3773,Z6364,(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 Z1344 92),Z4529,(R (R Z7271 u64 64) u74 74),(R u92 Z1344 92)⟩,⟨Z2140,Z5261,Z2140,Z2140⟩,⟨(R u120 (R Z2888 u88 88) 120),Z5615,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4155,(R Z6603 u108 108),(R u8 Z354 8)⟩,⟨(R u29 Z1507 29),Z4651,(R (R Z7781 u64 64) u108 108),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R Z5344 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3042,Z5715,Z3042,Z3042⟩⟩,⟨⟨Z830,Z4266,(R Z6745 u68 68),Z830⟩,⟨Z1759,Z5090,Z1759,Z1759⟩,⟨(R u113 Z2520 113),(R Z5435 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3302,(R Z5814 u60 60),Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4412 u60 60),(R (R Z6925 u75 75) u108 108),(R u93 Z1082 93)⟩,⟨Z1934,Z5177,Z1934,Z1934⟩,⟨Z2678,Z5523,Z2678,Z2678⟩,⟨Z3572,(R Z6034 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3821,Z6412,(R u8 Z147 8)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z4555,Z7523,(R u92 (R u76 Z1442 76) 92)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5283,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2953,(R Z5640 u60 60),Z2953,Z2953⟩⟩,⟨⟨Z476,Z4186,(R Z6632 u108 108),Z476⟩,⟨(R u29 Z1557 29),(R Z4683 u60 60),(R (R Z7831 u64 64) u108 108),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z5367,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3089,Z5733,Z3089,Z3089⟩⟩,⟨⟨Z921,Z4308,(R Z6810 u68 68),Z921⟩,⟨Z1811,Z5110,Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z5456 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3327,(R Z5850 u60 60),Z3327,Z3327⟩⟩,⟨⟨(R Z1144 u88 88),Z4447,Z7003,(R Z1144 u88 88)⟩,⟨Z1966,(R Z5200 u103 103),Z1966,Z1966⟩,⟨(R Z2757 u56 56),(R Z5543 u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3639,Z6088,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,Z6160,(R u1 Z18 1)⟩,⟨Z1200,(R Z4483 u103 103),(R Z7094 u64 64),Z1200⟩,⟨Z2002,Z5223,Z2002,Z2002⟩,⟨Z2787,Z5572,Z2787,Z2787⟩⟩,⟨⟨Z281,Z3879,(R Z6542 u108 108),Z281⟩,⟨(R u29 Z1469 29),Z4593,Z7625,(R u29 Z1469 29)⟩,⟨(R (R Z2240 u75 75) u108 108),(R Z5311 u60 60),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z2994,Z5671,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4218,Z6692,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1642 80),Z5057,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2471 80),(R Z5391 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3202,(R Z5761 u103 103),Z3202,Z3202⟩⟩,⟨⟨Z980,Z4350,(R Z6859 u68 68),Z980⟩,⟨Z1832,Z5139,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z5481 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R (R Z5964 u68 68) u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R Z6260 u75 75),(R u1 Z37 1)⟩,⟨(R u93 Z1292 93),Z4515,Z7150,(R u93 Z1292 93)⟩,⟨(R u120 Z2073 120),Z5245,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2839 u103 103),Z5599,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z308 8),Z4132,(R Z6576 u108 108),(R u8 Z308 8)⟩,⟨(R u93 Z1495 93),(R Z4626 u103 103),(R (R Z7753 u64 64) u108 108),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z5329,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3026,(R Z5699 u60 60),Z3026,Z3026⟩⟩,⟨⟨(R Z776 u75 75),(R Z4244 u60 60),(R (R Z6730 u64 64) u68 68),(R Z776 u75 75)⟩,⟨Z1733,Z5077,Z1733,Z1733⟩,⟨(R u113 Z2508 113),(R Z5416 u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,(R Z5786 u60 60),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1008 24),Z4386,Z6892,(R u24 Z1008 24)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5158,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z5506 u60 60),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3496,(R Z6006 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,Z6372,(R u1 Z91 1)⟩,⟨Z1377,Z4535,(R (R Z7291 u64 64) u74 74),Z1377⟩,⟨Z2151,Z5266,Z2151,Z2151⟩,⟨(R u120 (R Z2892 u88 88) 120),Z5620,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4163,Z6610,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u93 Z1528 93),Z4656,(R Z7797 u108 108),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),Z5350,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3046,Z5719,Z3046,Z3046⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4274,(R (R Z6756 u68 68) u74 74),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1763,Z5095,Z1763,Z1763⟩,⟨(R u49 Z2524 49),(R Z5440 u60 60),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3306,(R Z5821 u103 103),Z3306,Z3306⟩⟩,⟨⟨Z1095,Z4418,Z6961,Z1095⟩,⟨Z1943,Z5182,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z5530,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3595,Z6048,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,Z6420,(R u1 Z207 1)⟩,⟨(R u92 Z1446 92),(R Z4560 u103 103),Z7541,(R u92 Z1446 92)⟩,⟨Z2197,(R Z5287 u103 103),Z2197,Z2197⟩,⟨(R Z2967 u60 60),(R Z5651 u60 60),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4192,(R Z6644 u108 108),(R Z483 u12 12)⟩,⟨(R u29 Z1567 29),Z4692,(R Z7848 u64 64),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z5372,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3099 u108 108),Z5738,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z928,Z4318,(R Z6839 u68 68),Z928⟩,⟨Z1815,Z5115,Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R Z5461 u60 60),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,Z5855,Z3335,Z3335⟩⟩,⟨⟨Z1148,Z4452,Z7010,Z1148⟩,⟨Z1971,(R Z5205 u60 60),Z1971,Z1971⟩,⟨(R u120 Z2763 120),(R Z5548 u60 60),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3645,Z6114,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R Z6184 u74 74),(R u65 Z22 65)⟩,⟨(R u24 Z1206 24),Z4491,(R Z7106 u64 64),(R u24 Z1206 24)⟩,⟨Z2032,(R Z5227 u103 103),Z2032,Z2032⟩,⟨Z2805,(R Z5578 u60 60),Z2805,Z2805⟩⟩,⟨⟨Z291,Z3883,Z6550,Z291⟩,⟨(R u29 Z1476 29),Z4599,Z7735,(R u29 Z1476 29)⟩,⟨Z2247,Z5315,Z2247,Z2247⟩,⟨Z2998,Z5675,Z2998,Z2998⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4223 u103 103),(R Z6712 u64 64),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5061,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2482 u108 108),(R Z5396 u103 103),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3208,(R Z5766 u103 103),Z3208,Z3208⟩⟩,⟨⟨Z986,Z4362,(R (R Z6863 u68 68) u108 108),Z986⟩,⟨Z1836,Z5143,Z1836,Z1836⟩,⟨(R u113 Z2613 113),(R Z5486 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R Z5976 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R Z6274 u75 75),(R u1 Z41 1)⟩,⟨Z1307,Z4520,(R Z7155 u108 108),Z1307⟩,⟨(R u109 Z2110 109),Z5249,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2871 120),Z5603,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z340,Z4142,Z6586,Z340⟩,⟨(R u93 Z1499 93),(R Z4632 u103 103),(R Z7767 u64 64),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z5333,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3031,(R Z5706 u60 60),Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4250,(R Z6735 u68 68),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1750,Z5081,Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z5422,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3294,(R Z5790 u103 103),Z3294,Z3294⟩⟩,⟨⟨(R u92 Z1030 92),(R Z4392 u103 103),(R Z6900 u64 64),(R u92 Z1030 92)⟩,⟨(R u45 Z1885 45),Z5164,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2662,Z5511,Z2662,Z2662⟩,⟨Z3505,(R Z6014 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z6384,(R u1 Z101 1)⟩,⟨(R Z1383 u28 28),(R Z4544 u60 60),(R Z7374 u75 75),(R Z1383 u28 28)⟩,⟨(R Z2159 u46 46),(R Z5274 u60 60),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u113 Z2927 113),(R Z5625 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4171,Z6617,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u93 Z1534 93),(R Z4664 u60 60),(R Z7801 u108 108),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z5356,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3050,Z5724,Z3050,Z3050⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4284 u103 103),(R (R (R Z6772 u68 68) u75 75) u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z5101,Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z5444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3313,(R Z5827 u103 103),Z3313,Z3313⟩⟩,⟨⟨(R u24 Z1108 24),Z4426,Z6966,(R u24 Z1108 24)⟩,⟨(R Z1949 u46 46),Z5192,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u113 Z2720 113),(R Z5534 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3615,Z6066,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3853,Z6430,(R u65 Z233 65)⟩,⟨(R u92 Z1450 92),Z4571,(R Z7545 u64 64),(R u92 Z1450 92)⟩,⟨Z2204,Z5293,Z2204,Z2204⟩,⟨Z2976,(R Z5655 u103 103),Z2976,Z2976⟩⟩,⟨⟨Z532,Z4198,(R (R Z6652 u64 64) u108 108),Z532⟩,⟨(R u93 Z1581 93),Z4703,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z5376,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5744 u60 60),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z933,Z4329,(R Z6845 u68 68),Z933⟩,⟨Z1820,(R Z5119 u103 103),Z1820,Z1820⟩,⟨Z2575,(R Z5465 u103 103),Z2575,Z2575⟩,⟨Z3351,Z5862,Z3351,Z3351⟩⟩,⟨⟨(R u24 Z1158 24),Z4462,(R Z7015 u64 64),(R u24 Z1158 24)⟩,⟨Z1975,Z5210,Z1975,Z1975⟩,⟨Z2770,Z5552,Z2770,Z2770⟩,⟨Z3656,Z6130,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R (R Z6208 u74 74) u108 108),(R u65 Z26 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4501 u60 60),Z7131,(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u8 Z2039 8),Z5233,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2810 u56 56),(R Z5585 u60 60),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z295 u72 72),Z3922,Z6564,(R Z295 u72 72)⟩,⟨(R u93 Z1486 93),Z4604,Z7742,(R u93 Z1486 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5319 u103 103),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3015,(R Z5682 u103 103),Z3015,Z3015⟩⟩,⟨⟨Z724,Z4228,(R Z6718 u68 68),Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5067,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),Z5403,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3234 u64 64),(R Z5771 u60 60),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z992,Z4368,(R (R Z6867 u68 68) u108 108),Z992⟩,⟨Z1845,Z5148,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z5493,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R Z5992 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R (R Z6292 u64 64) u75 75),(R u1 Z45 1)⟩,⟨(R Z1329 u28 28),(R Z4524 u103 103),(R Z7172 u64 64),(R Z1329 u28 28)⟩,⟨(R u109 Z2122 109),Z5257,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2878 120),Z5608,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4147,(R Z6598 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1503 29),(R Z4643 u103 103),Z7773,(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z5338,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,Z5710,Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4258,(R (R Z6741 u68 68) u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1754,Z5086,Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z5428 u60 60),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u120 Z3298 120),(R Z5799 u60 60),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z1065,Z4402,(R Z6909 u74 74),Z1065⟩,⟨(R u109 Z1906 109),(R Z5170 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2671 120),(R Z5518 u60 60),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3555,(R (R Z6026 u64 64) u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R Z6397 u64 64),(R u65 Z126 65)⟩,⟨Z1401,Z4549,(R (R Z7396 u64 64) u75 75),Z1401⟩,⟨(R (R Z2184 u74 74) u108 108),Z5278,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2939 113),(R Z5631 u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4180 u60 60),(R Z6626 u64 64),(R (R Z455 u74 74) u75 75)⟩,⟨Z1553,Z4671,Z7810,Z1553⟩,⟨(R u45 Z2384 45),Z5363,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u92 Z3082 92),(R (R Z5729 u60 60) u103 103),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨Z906,(R Z4301 u60 60),(R Z6798 u68 68),Z906⟩,⟨Z1788,Z5106,Z1788,Z1788⟩,⟨(R u49 Z2532 49),Z5449,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3320,(R (R Z5836 u60 60) u103 103),Z3320,Z3320⟩⟩,⟨⟨Z1138,(R Z4438 u103 103),Z6995,Z1138⟩,⟨Z1957,Z5196,Z1957,Z1957⟩,⟨Z2743,(R Z5539 u60 60),Z2743,Z2743⟩,⟨Z3620,(R Z6076 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z250 8),Z3866,Z6444,(R u8 Z250 8)⟩,⟨(R u92 Z1454 92),(R Z4580 u60 60),Z7559,(R u92 Z1454 92)⟩,⟨Z2211,Z5298,Z2211,Z2211⟩,⟨Z2983,(R Z5660 u60 60),Z2983,Z2983⟩⟩,⟨⟨(R Z536 u12 12),Z4203,Z6668,(R Z536 u12 12)⟩,⟨(R u93 Z1591 93),(R Z4723 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z5381,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5751 u60 60),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z958,Z4334,(R (R Z6849 u68 68) u108 108),Z958⟩,⟨Z1824,Z5127,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z5471,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3392,(R Z5872 u60 60),Z3392,Z3392⟩⟩,⟨⟨Z1190,Z4467,Z7029,Z1190⟩,⟨Z1987,(R Z5214 u103 103),Z1987,Z1987⟩,⟨(R u120 Z2774 120),(R Z5559 u103 103),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3671,Z6138,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,Z6150,(R u1 Z6 1)⟩,⟨(R Z1197 u88 88),Z4476,Z7082,(R Z1197 u88 88)⟩,⟨Z1998,Z5220,Z1998,Z1998⟩,⟨Z2779,(R Z5569 u60 60),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z263 8),Z3876,Z6536,(R u8 Z263 8)⟩,⟨(R u92 (R u76 Z1459 76) 92),Z4588,(R Z7612 u108 108),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5305,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2990,Z5667,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4212,Z6684,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z4730,Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R Z5387 u60 60),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z5758 u60 60),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z969,Z4342,(R (R Z6856 u68 68) u108 108),Z969⟩,⟨Z1829,Z5136,Z1829,Z1829⟩,⟨(R u49 Z2590 49),Z5476,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3422,(R Z5958 u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R (R Z6232 u64 64) u74 74),(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),Z4510,(R Z7145 u108 108),(R u93 Z1281 93)⟩,⟨Z2067,Z5238,Z2067,Z2067⟩,⟨(R u120 Z2822 120),Z5596,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z300,Z4126,Z6572,Z300⟩,⟨(R u93 Z1491 93),Z4619,(R Z7748 u108 108),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z5326,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3020 u60 60),Z5692,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z750,(R Z4241 u60 60),(R Z6725 u68 68),Z750⟩,⟨Z1723,Z5074,Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z5410,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3259,(R Z5780 u60 60),Z3259,Z3259⟩⟩,⟨⟨(R u24 Z1001 24),Z4379,(R (R Z6882 u64 64) u68 68),(R u24 Z1001 24)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5155,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2651 u56 56),(R Z5500 u60 60),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3491,(R (R Z6002 u68 68) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z6366,Z88⟩,⟨(R u92 Z1348 92),Z4531,(R (R Z7272 u74 74) u108 108),(R u92 Z1348 92)⟩,⟨Z2145,Z5262,Z2145,Z2145⟩,⟨(R u120 (R Z2889 u88 88) 120),Z5616,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4159 u103 103),(R Z6604 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u29 Z1508 29),Z4652,(R Z7786 u64 64),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z5345,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3043,Z5716,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4268,(R Z6746 u68 68),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1760,Z5091,Z1760,Z1760⟩,⟨(R u113 Z2521 113),Z5436,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3303,(R Z5815 u60 60),Z3303,Z3303⟩⟩,⟨⟨(R u93 Z1083 93),Z4414,(R Z6926 u75 75),(R u93 Z1083 93)⟩,⟨Z1936,Z5178,Z1936,Z1936⟩,⟨(R u49 Z2682 49),(R Z5524 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3575,(R Z6035 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3823,Z6414,(R u8 Z160 8)⟩,⟨(R u92 Z1443 92),Z4556,Z7531,(R u92 Z1443 92)⟩,⟨Z2189,Z5284,Z2189,Z2189⟩,⟨Z2963,Z5641,Z2963,Z2963⟩⟩,⟨⟨Z478,Z4187,(R Z6634 u108 108),Z478⟩,⟨(R u29 Z1564 29),(R Z4684 u60 60),Z7835,(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5368,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u92 Z3091 92),(R Z5735 u60 60),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z922,Z4310,(R (R Z6811 u68 68) u108 108),Z922⟩,⟨(R Z1812 u103 103),(R Z5112 u60 60),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z5457,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3328,(R Z5851 u60 60),Z3328,Z3328⟩⟩,⟨⟨(R Z1145 u88 88),Z4448,Z7004,(R Z1145 u88 88)⟩,⟨Z1967,Z5201,Z1967,Z1967⟩,⟨(R Z2758 u56 56),Z5544,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3641,Z6092,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R Z6166 u64 64),(R u65 Z19 65)⟩,⟨(R u24 Z1202 24),Z4486,Z7099,(R u24 Z1202 24)⟩,⟨Z2003,Z5224,Z2003,Z2003⟩,⟨Z2801,(R Z5574 u60 60),Z2801,Z2801⟩⟩,⟨⟨Z282,Z3880,(R Z6543 u108 108),Z282⟩,⟨(R u29 Z1471 29),Z4594,(R Z7631 u64 64),(R u29 Z1471 29)⟩,⟨(R Z2241 u75 75),Z5312,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2995,(R Z5672 u103 103),Z2995,Z2995⟩⟩,⟨⟨Z671,Z4219,Z6696,Z671⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5058,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u80 Z2476 80),(R Z5392 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3205,(R Z5762 u103 103),Z3205,Z3205⟩⟩,⟨⟨Z981,Z4351,(R Z6860 u68 68),Z981⟩,⟨Z1833,(R Z5140 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2604 113),(R Z5482 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R (R Z5966 u68 68) u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z6264 u75 75),(R u1 Z38 1)⟩,⟨(R u93 Z1293 93),Z4516,(R Z7151 u64 64),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5246,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2867 120),(R Z5600 u103 103),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u8 Z309 8),Z4134,Z6580,(R u8 Z309 8)⟩,⟨(R u93 Z1496 93),(R Z4627 u103 103),(R Z7758 u64 64),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z5330,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,Z5700,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4246,(R (R Z6731 u68 68) u74 74),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1735,Z5078,Z1735,Z1735⟩,⟨(R u113 Z2509 113),Z5417,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3291,(R Z5787 u60 60),Z3291,Z3291⟩⟩,⟨⟨(R u92 Z1017 92),Z4387,Z6893,(R u92 Z1017 92)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5159,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u120 Z2659 120),(R Z5507 u60 60),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3498,(R Z6008 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z6376 u108 108),(R u1 Z92 1)⟩,⟨Z1380,(R Z4541 u60 60),(R Z7312 u75 75),Z1380⟩,⟨Z2152,Z5267,Z2152,Z2152⟩,⟨Z2893,(R Z5622 u60 60),Z2893,Z2893⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4167,Z6612,(R u24 (R u8 Z365 8) 24)⟩,⟨(R u93 Z1530 93),(R Z4661 u60 60),(R Z7798 u108 108),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z5351,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3047,Z5720,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4276,(R (R (R Z6757 u68 68) u74 74) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5096,Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z5441,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u120 Z3307 120),(R Z5822 u103 103),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u24 Z1096 24),Z4420,Z6962,(R u24 Z1096 24)⟩,⟨(R Z1945 u46 46),(R Z5184 u60 60),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2713 113),Z5531,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3596,Z6050,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3843,(R Z6424 u108 108),(R u65 Z221 65)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z4564,Z7542,(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2198,(R (R Z5289 u60 60) u103 103),Z2198,Z2198⟩,⟨(R Z2970 u60 60),Z5652,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z525,Z4194,(R Z6648 u108 108),Z525⟩,⟨(R u29 Z1568 29),(R Z4699 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z5373,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3105,(R Z5740 u60 60),Z3105,Z3105⟩⟩,⟨⟨Z929,Z4322,(R Z6840 u68 68),Z929⟩,⟨(R Z1817 u103 103),Z5116,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z5462,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,Z5856,Z3337,Z3337⟩⟩,⟨⟨(R u24 Z1152 24),(R Z4457 u60 60),Z7011,(R u24 Z1152 24)⟩,⟨Z1972,Z5207,Z1972,Z1972⟩,⟨(R u120 Z2764 120),Z5549,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3647,Z6116,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z6194 u74 74),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4494,Z7128,(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2034 8),Z5228,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2806,Z5579,Z2806,Z2806⟩⟩,⟨⟨Z292,Z3884,Z6552,Z292⟩,⟨(R u29 Z1483 29),Z4600,Z7738,(R u29 Z1483 29)⟩,⟨Z2253,Z5316,Z2253,Z2253⟩,⟨Z2999,(R Z5677 u60 60),Z2999,Z2999⟩⟩,⟨⟨(R Z696 u46 46),(R Z4224 u103 103),(R Z6713 u68 68),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z5398,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3209,(R Z5767 u103 103),Z3209,Z3209⟩⟩,⟨⟨Z988,Z4365,(R (R Z6864 u68 68) u108 108),Z988⟩,⟨Z1837,(R Z5145 u60 60),Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z5487 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R Z5978 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R Z6276 u75 75),(R u1 Z42 1)⟩,⟨Z1316,(R Z4521 u103 103),(R (R Z7157 u64 64) u108 108),Z1316⟩,⟨(R u109 Z2115 109),Z5253,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2872 120),(R Z5605 u60 60),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z343,Z4143,Z6588,Z343⟩,⟨Z1500,(R (R Z4639 u60 60) u103 103),(R Z7769 u108 108),Z1500⟩,⟨(R u109 Z2322 109),Z5334,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3032,Z5707,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4251,(R Z6738 u68 68),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1751,Z5082,Z1751,Z1751⟩,⟨(R u113 Z2513 113),Z5424,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u120 Z3295 120),(R (R Z5793 u60 60) u103 103),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4394,(R (R Z6901 u74 74) u75 75),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u45 Z1886 45),(R Z5165 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u120 Z2665 120),Z5512,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3506,(R Z6016 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,Z6388,(R u1 Z102 1)⟩,⟨(R u92 Z1388 92),Z4546,(R Z7375 u75 75),(R u92 Z1388 92)⟩,⟨Z2170,Z5275,Z2170,Z2170⟩,⟨(R u113 Z2928 113),(R Z5626 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4172,Z6619,(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1535 93),Z4666,(R (R Z7802 u64 64) u108 108),(R u93 Z1535 93)⟩,⟨Z2381,Z5358,Z2381,Z2381⟩,⟨Z3051,(R Z5725 u103 103),Z3051,Z3051⟩⟩,⟨⟨Z883,Z4288,(R Z6793 u68 68),Z883⟩,⟨Z1783,Z5102,Z1783,Z1783⟩,⟨(R u49 Z2529 49),Z5445,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,(R (R Z5829 u60 60) u103 103),Z3317,Z3317⟩⟩,⟨⟨(R u24 Z1111 24),Z4427,Z6992,(R u24 Z1111 24)⟩,⟨(R Z1950 u46 46),Z5193,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2731,Z5535,Z2731,Z2731⟩,⟨Z3616,Z6070,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z244,Z3854,Z6432,Z244⟩,⟨(R u92 (R u76 Z1451 76) 92),Z4572,(R Z7546 u108 108),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2205,(R Z5295 u60 60),Z2205,Z2205⟩,⟨Z2978,Z5656,Z2978,Z2978⟩⟩,⟨⟨(R Z533 u12 12),Z4199,Z6656,(R Z533 u12 12)⟩,⟨(R u93 Z1582 93),Z4706,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5377,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z5745,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z934,Z4330,(R Z6846 u68 68),Z934⟩,⟨Z1821,Z5122,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z5466,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R Z5866 u60 60),Z3352,Z3352⟩⟩,⟨⟨Z1167,Z4463,(R Z7016 u108 108),Z1167⟩,⟨Z1976,Z5211,Z1976,Z1976⟩,⟨(R u120 Z2771 120),Z5553,(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3661,Z6132,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R Z6212 u74 74),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z4502 u60 60),Z7137,(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2041,Z5234,Z2041,Z2041⟩,⟨(R u120 Z2815 120),Z5586,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3963 u60 60),(R Z6566 u64 64),(R Z296 u72 72)⟩,⟨(R u93 Z1487 93),(R Z4611 u60 60),Z7743,(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z5320,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3016,(R (R Z5684 u60 60) u103 103),Z3016,Z3016⟩⟩,⟨⟨(R Z745 u16 16),Z4231,(R Z6721 u68 68),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5070 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5405 u60 60),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),Z5772,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z993,Z4370,(R (R (R Z6868 u64 64) u68 68) u108 108),Z993⟩,⟨Z1847,(R Z5149 u103 103),Z1847,Z1847⟩,⟨Z2626,Z5494,Z2626,Z2626⟩,⟨Z3465,(R Z5994 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z6350,(R u65 Z67 65)⟩,⟨(R Z1330 u28 28),Z4525,(R Z7207 u74 74),(R Z1330 u28 28)⟩,⟨(R u109 Z2128 109),Z5258,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2880 120),(R Z5609 u103 103),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4148,(R Z6599 u64 64),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1504 29),(R Z4644 u103 103),Z7774,(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z5339,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,Z5711,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z819 80),Z4259,(R Z6742 u68 68),(R u80 Z819 80)⟩,⟨Z1755,Z5087,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z5430,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u120 Z3299 120),Z5801,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u93 Z1070 93),Z4403,(R Z6911 u74 74),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R Z5171 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2672 120),Z5520,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3564,(R (R Z6027 u64 64) u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R Z6398 u64 64),(R u65 Z127 65)⟩,⟨Z1404,Z4551,Z7493,Z1404⟩,⟨(R (R Z2185 u74 74) u108 108),Z5279,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2942,(R Z5635 u60 60),Z2942,Z2942⟩⟩,⟨⟨Z465,Z4182,(R Z6627 u64 64),Z465⟩,⟨(R u29 Z1554 29),Z4672,(R Z7817 u64 64),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z5364,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3083,(R Z5730 u103 103),Z3083,Z3083⟩⟩,⟨⟨Z907,(R Z4302 u60 60),(R (R Z6799 u68 68) u108 108),Z907⟩,⟨Z1789,(R Z5107 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R Z5451 u60 60),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3323,(R Z5837 u103 103),Z3323,Z3323⟩⟩,⟨⟨Z1140,(R Z4440 u103 103),(R Z7000 u64 64),Z1140⟩,⟨Z1962,Z5197,Z1962,Z1962⟩,⟨Z2751,Z5540,Z2751,Z2751⟩,⟨Z3632,Z6078,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z256,Z3868,(R Z6445 u64 64),Z256⟩,⟨(R u92 (R u76 Z1455 76) 92),Z4583,(R Z7590 u108 108),(R u92 (R u76 Z1455 76) 92)⟩,⟨Z2215,(R Z5300 u60 60),Z2215,Z2215⟩,⟨Z2984,Z5661,Z2984,Z2984⟩⟩,⟨⟨(R Z537 u12 12),Z4206,(R Z6672 u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1592 93),(R Z4724 u60 60),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z5382 u103 103),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z5752,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z959,Z4335,(R Z6850 u68 68),Z959⟩,⟨Z1825,Z5128,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z5472,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3393,Z5883,Z3393,Z3393⟩⟩,⟨⟨Z1192,Z4468,(R Z7030 u64 64),Z1192⟩,⟨Z1989,Z5215,Z1989,Z1989⟩,⟨(R u120 Z2775 120),(R Z5560 u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3672,Z6140,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z6154,(R u1 Z9 1)⟩,⟨(R Z1198 u88 88),Z4478,Z7087,(R Z1198 u88 88)⟩,⟨Z1999,Z5221,Z1999,Z1999⟩,⟨Z2780,Z5570,Z2780,Z2780⟩⟩,⟨⟨Z265,Z3877,Z6538,Z265⟩,⟨(R u92 Z1461 92),(R Z4591 u103 103),(R Z7614 u108 108),(R u92 Z1461 92)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5306,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2991,(R Z5669 u60 60),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,(R Z6687 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z4731,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2469,Z5388,Z2469,Z2469⟩,⟨(R (R Z3182 u46 46) u64 64),Z5759,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z970,Z4343,(R Z6857 u68 68),Z970⟩,⟨Z1830,Z5137,Z1830,Z1830⟩,⟨(R u49 Z2591 49),(R Z5478 u60 60),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3427,(R Z5960 u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R Z6256 u75 75),(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),Z4512,Z7146,(R u93 Z1286 93)⟩,⟨(R u120 Z2068 120),(R Z5239 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2828,Z5597,Z2828,Z2828⟩⟩,⟨⟨(R u8 Z302 8),Z4130,(R Z6574 u108 108),(R u8 Z302 8)⟩,⟨(R u93 Z1492 93),Z4620,(R Z7750 u108 108),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z5327,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),Z5693,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4242 u60 60),(R Z6728 u68 68),(R u80 Z758 80)⟩,⟨Z1729,Z5075,Z1729,Z1729⟩,⟨(R u113 Z2506 113),Z5411,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,Z5781,Z3260,Z3260⟩⟩,⟨⟨(R u24 Z1002 24),Z4380,Z6887,(R u24 Z1002 24)⟩,⟨(R Z1867 u68 68),Z5156,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2652 u60 60),Z5501,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3493,(R (R Z6003 u68 68) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z6368,(R u1 Z89 1)⟩,⟨(R Z1358 u74 74),Z4532,(R (R (R Z7277 u64 64) u74 74) u108 108),(R Z1358 u74 74)⟩,⟨Z2146,Z5263,Z2146,Z2146⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z5617 u103 103),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4160 u103 103),Z6606,(R u8 Z357 8)⟩,⟨(R u29 Z1509 29),Z4654,Z7789,(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z5347,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3044,(R Z5717 u103 103),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4270,(R (R Z6747 u64 64) u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,Z5092,Z1761,Z1761⟩,⟨Z2522,Z5437,Z2522,Z2522⟩,⟨(R u120 Z3304 120),Z5816,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u93 Z1088 93),Z4415,Z6946,(R u93 Z1088 93)⟩,⟨Z1937,(R Z5180 u60 60),Z1937,Z1937⟩,⟨(R u49 Z2687 49),Z5525,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3589,(R Z6036 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3824,Z6416,(R Z165 u12 12)⟩,⟨(R u92 Z1444 92),(R Z4558 u103 103),(R Z7539 u108 108),(R u92 Z1444 92)⟩,⟨Z2192,(R Z5285 u103 103),Z2192,Z2192⟩,⟨Z2964,(R Z5644 u60 60),Z2964,Z2964⟩⟩,⟨⟨(R Z480 u12 12),Z4188,(R Z6636 u108 108),(R Z480 u12 12)⟩,⟨(R u29 Z1565 29),Z4686,(R Z7841 u64 64),(R u29 Z1565 29)⟩,⟨(R u45 Z2396 45),(R Z5370 u60 60),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u92 Z3093 92),Z5736,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z926,Z4314,(R Z6812 u68 68),Z926⟩,⟨(R Z1813 u103 103),Z5113,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5458,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3331,Z5852,Z3331,Z3331⟩⟩,⟨⟨Z1146,Z4450,(R Z7008 u64 64),Z1146⟩,⟨Z1968,Z5202,Z1968,Z1968⟩,⟨(R Z2760 u56 56),Z5545,(R Z2760 u56 56),(R Z2760 u56 56)⟩,⟨Z3642,(R Z6100 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R Z6168 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1203 24),Z4487,(R Z7100 u108 108),(R u24 Z1203 24)⟩,⟨Z2030,Z5225,Z2030,Z2030⟩,⟨Z2802,Z5575,Z2802,Z2802⟩⟩,⟨⟨Z283,Z3881,(R Z6544 u108 108),Z283⟩,⟨(R u29 Z1472 29),Z4595,Z7733,(R u29 Z1472 29)⟩,⟨Z2243,Z5313,Z2243,Z2243⟩,⟨Z2996,Z5673,Z2996,Z2996⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4220,(R Z6700 u64 64),(R (R Z693 u16 16) u46 46)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5059,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u80 Z2477 80),(R (R Z5394 u60 60) u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3206,(R Z5763 u103 103),Z3206,Z3206⟩⟩,⟨⟨Z984,(R Z4358 u60 60),(R Z6861 u68 68),Z984⟩,⟨Z1834,Z5141,Z1834,Z1834⟩,⟨(R u113 Z2605 113),(R Z5483 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R (R Z5968 u68 68) u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R (R Z6268 u75 75) u108 108),(R u1 Z39 1)⟩,⟨(R u93 Z1299 93),Z4518,(R Z7152 u108 108),(R u93 Z1299 93)⟩,⟨Z2083,Z5247,Z2083,Z2083⟩,⟨(R u120 Z2868 120),Z5601,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4135,Z6582,(R u8 Z310 8)⟩,⟨(R u93 Z1497 93),(R Z4628 u103 103),Z7761,(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z5331,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,Z5701,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z806 80),Z4247,(R (R Z6732 u68 68) u75 75),(R u80 Z806 80)⟩,⟨Z1736,Z5079,Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z5420,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u120 Z3292 120),Z5788,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z1019,(R Z4390 u103 103),(R Z6894 u108 108),Z1019⟩,⟨Z1871,(R Z5162 u60 60),Z1871,Z1871⟩,⟨(R u120 Z2660 120),Z5508,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3500,(R Z6010 u68 68),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z6378,(R u1 Z99 1)⟩,⟨(R Z1381 u28 28),(R Z4542 u60 60),(R Z7362 u75 75),(R Z1381 u28 28)⟩,⟨Z2156,Z5271,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z5623,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u8 Z366 8),Z4168,Z6614,(R u8 Z366 8)⟩,⟨(R u93 Z1531 93),(R Z4662 u60 60),(R Z7799 u108 108),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),Z5352,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3048,(R Z5722 u60 60),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4280,(R (R Z6758 u68 68) u74 74),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R Z5099 u60 60),Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z5442,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u120 Z3308 120),(R Z5823 u103 103),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z1105,Z4422,Z6963,Z1105⟩,⟨(R Z1946 u46 46),(R Z5190 u60 60),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2714 113),Z5532,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3613,Z6052,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3847,Z6426,(R u65 Z227 65)⟩,⟨(R u92 Z1448 92),Z4566,Z7543,(R u92 Z1448 92)⟩,⟨Z2199,(R Z5290 u103 103),Z2199,Z2199⟩,⟨Z2973,Z5653,Z2973,Z2973⟩⟩,⟨⟨Z530,Z4195,(R (R Z6650 u64 64) u108 108),Z530⟩,⟨(R u29 Z1569 29),(R Z4700 u60 60),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z5374 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z5741,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z931,Z4326,(R (R Z6841 u68 68) u108 108),Z931⟩,⟨Z1818,Z5117,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5463,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z5860 u60 60),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1154 24),(R Z4458 u60 60),Z7013,(R u24 Z1154 24)⟩,⟨Z1973,Z5208,Z1973,Z1973⟩,⟨Z2768,Z5550,Z2768,Z2768⟩,⟨Z3649,Z6118,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R Z6196 u74 74),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4495,Z7129,(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2035,Z5229,Z2035,Z2035⟩,⟨Z2807,Z5580,Z2807,Z2807⟩⟩,⟨⟨Z293,Z3885,Z6556,Z293⟩,⟨(R u93 Z1484 93),Z4602,(R Z7740 u64 64),(R u93 Z1484 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5317,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3011,Z5678,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z712 80),Z4226,(R (R Z6714 u68 68) u74 74),(R u80 Z712 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5065 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2491 49),(R Z5400 u60 60),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3211,Z5768,Z3211,Z3211⟩⟩,⟨⟨Z989,Z4366,(R (R Z6865 u68 68) u108 108),Z989⟩,⟨Z1838,Z5146,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z5489,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,(R Z5980 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R Z6280 u75 75),(R u1 Z43 1)⟩,⟨Z1317,(R Z4522 u103 103),Z7165,Z1317⟩,⟨(R u109 Z2116 109),(R Z5255 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2874 120),Z5606,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4144,Z6592,(R Z347 u72 72)⟩,⟨(R u29 Z1501 29),(R (R Z4640 u60 60) u103 103),Z7770,(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z5335,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3033,Z5708,Z3033,Z3033⟩⟩,⟨⟨(R u80 Z813 80),Z4252,(R Z6739 u68 68),(R u80 Z813 80)⟩,⟨Z1752,Z5083,Z1752,Z1752⟩,⟨(R u113 Z2514 113),Z5425,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3296,(R Z5794 u103 103),Z3296,Z3296⟩⟩,⟨⟨Z1042,Z4395,(R Z6903 u74 74),Z1042⟩,⟨Z1894,(R Z5166 u103 103),Z1894,Z1894⟩,⟨(R u120 Z2666 120),(R Z5513 u103 103),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3519,(R Z6020 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,Z6392,(R u1 Z103 1)⟩,⟨(R u92 Z1390 92),Z4547,(R (R Z7376 u64 64) u75 75),(R u92 Z1390 92)⟩,⟨Z2179,Z5276,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z5629 u60 60) u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,(R Z4178 u60 60),Z6620,Z406⟩,⟨(R u93 Z1536 93),Z4667,Z7806,(R u93 Z1536 93)⟩,⟨Z2382,(R Z5360 u60 60),Z2382,Z2382⟩,⟨Z3079,(R Z5726 u103 103),Z3079,Z3079⟩⟩,⟨⟨Z894,Z4292,(R Z6796 u68 68),Z894⟩,⟨Z1786,Z5103,Z1786,Z1786⟩,⟨(R u49 Z2530 49),(R Z5446 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,(R Z5831 u103 103),Z3318,Z3318⟩⟩,⟨⟨Z1114,Z4428,Z6993,Z1114⟩,⟨Z1951,Z5194,Z1951,Z1951⟩,⟨Z2734,Z5536,Z2734,Z2734⟩,⟨Z3618,Z6072,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3855,Z6436,Z247⟩,⟨(R u92 Z1452 92),(R Z4578 u60 60),(R (R Z7551 u64 64) u108 108),(R u92 Z1452 92)⟩,⟨Z2209,Z5296,Z2209,Z2209⟩,⟨Z2979,Z5657,Z2979,Z2979⟩⟩,⟨⟨(R Z534 u12 12),Z4200,Z6660,(R Z534 u12 12)⟩,⟨(R u93 Z1583 93),Z4707,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),(R Z5379 u60 60),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z5746,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4331,(R (R Z6847 u64 64) u68 68),Z936⟩,⟨Z1822,(R Z5124 u60 60),Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z5468,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3357,(R Z5867 u60 60),Z3357,Z3357⟩⟩,⟨⟨Z1186,Z4465,(R (R Z7021 u64 64) u108 108),Z1186⟩,⟨Z1983,Z5212,Z1983,Z1983⟩,⟨(R u120 Z2772 120),(R Z5556 u60 60),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3665,Z6134,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R Z6216 u74 74),(R u65 Z28 65)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R Z4503 u60 60),(R Z7138 u108 108),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u8 Z2043 8),Z5235,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2817 120),Z5587,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4122,(R Z6567 u64 64),(R Z297 u72 72)⟩,⟨(R u93 Z1488 93),(R Z4612 u60 60),Z7745,(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z5321,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3017,(R Z5686 u103 103),Z3017,Z3017⟩⟩,⟨⟨(R Z746 u16 16),Z4232,(R Z6722 u68 68),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2497 49),Z5406,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3237,Z5773,Z3237,Z3237⟩⟩,⟨⟨(R u24 Z995 24),Z4372,(R Z6872 u68 68),(R u24 Z995 24)⟩,⟨Z1850,Z5150,Z1850,Z1850⟩,⟨Z2628,(R Z5496 u60 60),Z2628,Z2628⟩,⟨Z3467,(R Z5996 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,Z6352,(R u65 Z68 65)⟩,⟨(R u92 Z1335 92),Z4527,(R (R Z7250 u74 74) u108 108),(R u92 Z1335 92)⟩,⟨Z2133,Z5259,Z2133,Z2133⟩,⟨(R u120 Z2883 120),Z5612,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4151,(R Z6600 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1505 29),(R Z4647 u103 103),(R Z7775 u64 64),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z5341,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,Z5712,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4262,(R Z6743 u68 68),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1756,Z5088,Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z5432,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3300,Z5806,Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4409 u60 60),(R Z6913 u74 74),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z5175 u60 60),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2673 120),Z5521,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3566,(R (R Z6028 u64 64) u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R Z6399 u64 64),(R u65 Z130 65)⟩,⟨(R Z1412 u75 75),Z4552,(R Z7494 u108 108),(R Z1412 u75 75)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5280,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2946,Z5637,Z2946,Z2946⟩⟩,⟨⟨Z466,Z4183,(R Z6628 u64 64),Z466⟩,⟨(R u29 Z1555 29),Z4675,(R (R Z7822 u64 64) u108 108),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z5365 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u92 Z3085 92),(R Z5731 u103 103),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z908,(R Z4304 u60 60),(R Z6800 u68 68),Z908⟩,⟨Z1799,Z5108,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z5454,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3324,(R Z5840 u60 60),Z3324,Z3324⟩⟩,⟨⟨(R Z1142 u88 88),Z4442,Z7001,(R Z1142 u88 88)⟩,⟨Z1963,Z5198,Z1963,Z1963⟩,⟨Z2752,Z5541,Z2752,Z2752⟩,⟨Z3633,Z6080,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3873,(R Z6448 u64 64),(R u8 Z258 8)⟩,⟨(R u92 (R u76 Z1456 76) 92),Z4584,Z7606,(R u92 (R u76 Z1456 76) 92)⟩,⟨Z2229,Z5301,Z2229,Z2229⟩,⟨Z2985,Z5662,Z2985,Z2985⟩⟩,⟨⟨Z618,Z4207,Z6676,Z618⟩,⟨(R u93 Z1593 93),(R Z4726 u60 60),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z5383,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3158,(R Z5753 u103 103),Z3158,Z3158⟩⟩,⟨⟨Z960,Z4336,(R Z6853 u68 68),Z960⟩,⟨Z1826,(R Z5130 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2587 49),(R Z5473 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3395,(R Z5950 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1193,Z4470,(R Z7035 u64 64),Z1193⟩,⟨Z1993,Z5216,Z1993,Z1993⟩,⟨(R u120 Z2776 120),(R (R Z5563 u60 60) u103 103),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3675,(R Z6142 u108 108),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38304 ok38304)
