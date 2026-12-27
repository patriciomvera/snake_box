import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s21525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (node (lf 15906218125) (lf 1130512370469748792) (lf 15906218125) (lf 15906218125)) (lf 12322920488879407054862) (lf 68727329366077)) (node (node (lf 1006739467) (lf 112163071557696) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 8560117987306438590472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17114587295) (lf 3473693)) (node (node (lf 1237141) (lf 1144006672785145896) (lf 1237141) (lf 1237141)) (node (lf 2056383) (lf 7674674288259443916838) (lf 2056383) (lf 2056383)) (lf 16040911015) (lf 3440973)) (node (node (lf 88859811120685952352403462) (lf 1130517865075179532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 46734412161093) (lf 1941737) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 100066832859176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 1130517868967493702) (lf 16040452263) (lf 16040452263)) (lf 12544308438262509879316) (lf 115457138711704186634747966)) (node (node (lf 918828891447050372) (lf 786516) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 9445471633052583362572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1876163) (lf 3260711)) (node (node (lf 1286173) (lf 819750796135940142) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 7674737355146901635140) (lf 8389107741) (lf 8389107741)) (lf 1908905) (lf 3424599)) (node (node (lf 57727112241189) (lf 1130538755930636302) (lf 57727112241189) (lf 57727112241189)) (lf 126457193447558) (lf 2007157) (lf 12080930868))) (node (node (node (lf 11074117765) (lf 11543429164) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 1130537662458789992) (lf 12148170899) (lf 12148170899)) (lf 1810587) (lf 141304359002305)) (node (node (lf 1543675923) (lf 9297942725255005323292) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 7305649324896429572116) (lf 31339772813353) (lf 31339772813353)) (lf 7047258149) (lf 3473717)) (node (node (lf 999903581552459918) (lf 1135012667535818816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 9076861048134287851600) (lf 8523358271) (lf 8523358271)) (lf 15906726061) (lf 3195235)) (node (node (lf 11342749833) (lf 1130511268676403222) (lf 11342749833) (lf 11342749833)) (lf 1679437) (lf 13798732086116386390070) (lf 16913031292))) (node (node (node (lf 11208302727) (lf 12080185396) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 6051171642093026263048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6241755165) (lf 3547567)) (node (node (lf 810733704834072708) (lf 7527046293573482151976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515701) (lf 8560036937906308562980) (lf 1515701) (lf 1515701)) (lf 7449944167) (lf 3350935)) (node (node (lf 88255274378863047984037892) (lf 1130504670667014152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325151) (lf 17114718443) (lf 3309941)) (node (node (lf 1417261) (lf 1130531060825522212) (lf 1417261) (lf 1417261)) (lf 130305886822541) (lf 2007225) (lf 138551552344136)))) (node (node (node (node (lf 1138821) (lf 95668115193886) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 1130534360702631992) (lf 1433647) (lf 1433647)) (lf 5436448841) (lf 114852675792889672121417788)) (node (node (lf 11476787339) (lf 138551351017536) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 9445615746041636225032) (lf 1499191) (lf 1499191)) (lf 8657838161) (lf 3408159)) (node (node (lf 12416360585) (lf 9372080988917983051816) (lf 12416360585) (lf 12416360585)) (node (lf 2056347) (lf 9445615762534310641702) (lf 2056347) (lf 2056347)) (lf 9076870068535266164902) (lf 3408207)) (node (node (lf 127004935774343) (lf 1130537656284774412) (lf 127004935774343) (lf 127004935774343)) (lf 97926681079912863791333380) (lf 2105577) (lf 3473791))) (node (node (node (lf 2483101701) (lf 11274977320) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 1130537660177088582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12618104422856248672278) (lf 9445881521099734106334)) (node (node (lf 2080497675) (lf 16912449622) (lf 2080497675) (lf 2080497675)) (node (lf 135802102669479) (lf 8560226075896518934540) (lf 135802102669479) (lf 135802102669479)) (lf 1892547) (lf 3391789)) (node (node (lf 990878240020267148) (lf 1135002771931168814) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980123837) (lf 9445669822222513602628) (lf 16980123837) (lf 16980123837)) (lf 16040943787) (lf 3391835)) (node (node (lf 31338833158153) (lf 1130504671472320532) (lf 31338833158153) (lf 31338833158153)) (lf 40136939708425) (lf 13724904574675183108148) (lf 12886237248))) (node (node (node (lf 13221798021) (lf 98967723868206) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 1130537662727225452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 2056403) (lf 2105597)) (node (node (lf 12013723795) (lf 9298023790048298139676) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271937331240) (lf 8707754996888236507156) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 7852564517) (lf 3424567)) (node (node (lf 6510092319) (lf 1144026463994478664) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 9076897092324469669996) (lf 4228243487) (lf 4228243487)) (lf 15906676909) (lf 3228009)) (node (node (lf 128104447385737) (lf 1130533258909286422) (lf 128104447385737) (lf 128104447385737)) (lf 59928820162629) (lf 17114783975) (lf 774711497837576227))) (node (node (node (lf 13355835527) (lf 12080382004) (lf 13355835527) (lf 13355835527)) (node (lf 99517816152213) (lf 7305586267904576503816) (lf 99517816152213) (lf 99517816152213)) (lf 16980353181) (lf 3326217)) (node (node (lf 10256777031044682629126) (lf 819747495990444072) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 516147) (lf 8560118002699601379364) (lf 516147) (lf 516147)) (lf 7986864231) (lf 3522881)) (node (node (lf 125906229469349) (lf 1130531058946473992) (lf 125906229469349) (lf 125906229469349)) (lf 11806492703664705601592) (lf 140203773485231) (lf 3309943)) (node (node (lf 11068532865973856059428) (lf 828753599156125734) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 8707854109071898132620) (lf 1153056760913526968) (lf 86871887822876)))) (node (node (node (node (lf 1138823) (lf 10603790366) (lf 1138823) (lf 1138823)) (node (lf 11142112669538808283150) (lf 1130512371275055172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1513262256791060552) (lf 9445872513900345000124)) (node (node (lf 42334217805837) (lf 786504) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 8707800026287440527368) (lf 31339772698647) (lf 31339772698647)) (lf 942181) (lf 3522847)) (node (node (lf 101165137297544) (lf 9297969755648862617644) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575917) (lf 9445777892120896274470) (lf 4362575917) (lf 4362575917)) (lf 13282128667113555558440) (lf 3375445)) (node (node (lf 6715398561535624495238) (lf 1130504671069667342) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1026932878448541828) (lf 7986913395) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (node (lf 1581231) (lf 1130533262801600592) (lf 1581231) (lf 1581231)) (lf 778315) (lf 9408965512754617893054)) (node (node (lf 96217938911367) (lf 139654889193596) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 8560027918612425900046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1925283) (lf 3359023)) (node (node (lf 1302559) (lf 918833285667848244) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8707800060372300988486) (lf 12684992669) (lf 12684992669)) (lf 68726792478765) (lf 3539291)) (node (node (lf 11342766245) (lf 1130533258775068692) (lf 11342766245) (lf 11342766245)) (lf 57729796874309) (lf 16980549813) (lf 13691805772))) (node (node (node (lf 2617319431) (lf 112161863598126) (lf 2617319431) (lf 2617319431)) (node (lf 29140480991253) (lf 1130538762238869612) (lf 29140480991253) (lf 29140480991253)) (lf 6510321749) (lf 3187075)) (node (node (lf 46732801187861) (lf 774706003769131038) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 7305658333195195957270) (lf 12953526455) (lf 12953526455)) (lf 15638241445) (lf 3211577)) (node (node (lf 352291) (lf 138002668584987) (lf 352291) (lf 352291)) (lf 12953575599) (lf 139104127590573) (lf 3195245)) (node (node (lf 8560118005452542083208) (lf 1153059503383511062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 59928551661581) (lf 17249001717) (lf 918841537642201128))) (node (node (node (lf 1188972292462395396) (lf 12214403126) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103916265447573) (lf 8560027915313891016712) (lf 103916265447573) (lf 103916265447573)) (lf 8523620447) (lf 3195157)) (node (node (lf 10671546503) (lf 819747497601056808) (lf 10671546503) (lf 10671546503)) (node (lf 352283) (lf 8560226089090658467876) (lf 352283) (lf 352283)) (lf 7986798631) (lf 3227973)) (node (node (lf 8412526040113757855906) (lf 1130538755527983112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1153027620231151800) (lf 16040960209) (lf 3219847)) (node (node (lf 11611234469) (lf 1130517866820010022) (lf 11611234469) (lf 11611234469)) (lf 7449747527) (lf 1007731) (lf 98966515908636)))) (node (node (node (node (lf 1204363) (lf 10603986974) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594819598) (lf 1130534361507938372) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 133055068520594) (lf 70927023792239)) (node (node (lf 95118293049477) (lf 13690994764) (lf 95118293049477) (lf 95118293049477)) (node (lf 93694038668630720082395158) (lf 9445777875628221857800) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 106994141370981130044981282) (lf 3260709)) (node (node (lf 1286299) (lf 1135001672419442732) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 8560226100085774745656) (lf 4094074909) (lf 4094074909)) (lf 1908967) (lf 3490133)) (node (node (lf 8486322024707295297670) (lf 1130531059349127182) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217821732469624815622) (lf 16443662515) (lf 13087604776))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (node (lf 105564794618024) (lf 1153035862406725659) (lf 105564794618024) (lf 105564794618024)) (lf 1827037) (lf 70927023611969)) (node (node (lf 95668115988618) (lf 6715389547731715719196) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 9076626824669780443150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1876069) (lf 3522863)) (node (node (lf 122606218043535) (lf 1135007169977679926) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9076861042636729712710) (lf 1564735) (lf 1564735)) (lf 13429720636300764741676) (lf 3473761)) (node (node (lf 15637749927) (lf 1153002877058244628) (lf 15637749927) (lf 15637749927)) (lf 1663051) (lf 69826975260759) (lf 1597526))) (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 1153059509289091182) (lf 64325255864341) (lf 64325255864341)) (lf 6241820749) (lf 3318163)) (node (node (lf 10537312389) (lf 918821191039942686) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 9076680872263355498518) (lf 1515703) (lf 1515703)) (lf 16443547845) (lf 3440955)) (node (node (lf 1400995) (lf 1130484879457419272) (lf 1400995) (lf 1400995)) (lf 12819292319) (lf 8523735147) (lf 3482023)) (node (node (lf 15772000427) (lf 828752499644497956) (lf 15772000427) (lf 15772000427)) (lf 100344827939109294114897932) (lf 2023657) (lf 107213927022636))) (node (node (node (lf 1188989886728839174) (lf 12214599734) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 134702859460773) (lf 7674593206973476683784) (lf 134702859460773) (lf 134702859460773)) (lf 6376054815) (lf 3277079)) (node (node (lf 100615985488007) (lf 918826688061177896) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 9445669804630327558180) (lf 1548459) (lf 1548459)) (lf 15638257863) (lf 3260743)) (node (node (lf 1368103) (lf 1130494775330652172) (lf 1368103) (lf 1368103)) (lf 1630403) (lf 17248936145) (lf 3441021)) (node (node (lf 12684992677) (lf 1130537658029604902) (lf 12684992677) (lf 12684992677)) (lf 7449862215) (lf 2056427) (lf 112160655638556))))) (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 1130517868027969592) (lf 103915460010125) (lf 103915460010125)) (lf 12322920488879407022094) (lf 114852675792889672658419804)) (node (node (lf 9597722763) (lf 12885590080) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 8707691939896383438856) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17047478430) (lf 3490077)) (node (node (lf 12416376969) (lf 918826688598081576) (lf 12416376969) (lf 12416376969)) (node (lf 1466539) (lf 8560118003799113007142) (lf 1466539) (lf 1466539)) (lf 16577781959) (lf 3457357)) (node (node (lf 100617059377319) (lf 1130531059214909452) (lf 100617059377319) (lf 100617059377319)) (lf 55531042086981) (lf 17248919761) (lf 3383707))) (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 1130531063107223622) (lf 16040452239) (lf 16040452239)) (lf 65426780905495) (lf 115457138711704186634616894)) (node (node (lf 918828892453707914) (lf 16912449620) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107957927) (lf 7674593209172499939340) (lf 101717107957927) (lf 101717107957927)) (lf 1876131) (lf 3309863)) (node (node (lf 1946329101) (lf 9371765740242601426990) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 9445624786226239815748) (lf 12953559221) (lf 12953559221)) (lf 7449976939) (lf 3473751)) (node (node (lf 31338833174537) (lf 1153059502846640142) (lf 31338833174537) (lf 31338833174537)) (lf 126457193447558) (lf 68727329415253) (lf 13087703092))) (node (node (node (lf 13221601413) (lf 11543511084) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 1130538761970434152) (lf 16308936883) (lf 16308936883)) (lf 1827027) (lf 2105599)) (node (node (lf 82814444134824463330082835) (lf 7527082315773431414812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 7674584206371291693076) (lf 35737953558569) (lf 35737953558569)) (lf 7315693637) (lf 3506485)) (node (node (lf 8191210140077751713934) (lf 1144019866924793920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 9445795929609149972560) (lf 4228309039) (lf 4228309039)) (lf 139104127639757) (lf 3342691)) (node (node (lf 15637749925) (lf 1130512368188047382) (lf 15637749925) (lf 15637749925)) (lf 44535388921925) (lf 13798700558169410289718) (lf 17046986878))) (node (node (node (lf 13355786375) (lf 112162266251316) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593222676) (lf 6789041405042750504968) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8389369885) (lf 3178761)) (node (node (lf 1237015) (lf 783718700582027304) (lf 1237015) (lf 1237015)) (node (lf 1581241) (lf 9445480653445977653284) (lf 1581241) (lf 1581241)) (lf 7986815079) (lf 3375425)) (node (node (lf 88255274414891845003001860) (lf 1130511267736879112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1581121) (lf 17114718439) (lf 3162487)) (node (node (lf 24741897609229) (lf 1130534359360454692) (lf 24741897609229) (lf 24741897609229)) (lf 8707854109071898132676) (lf 2105577) (lf 138551552344148)))) (node (node (node (node (lf 1204357) (lf 98966650126366) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 1130537659237564472) (lf 25841409253391) (lf 25841409253391)) (lf 6510223437) (lf 114852565098911132447113276)) (node (node (lf 13624270987) (lf 139650862661696) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 7674737322161552801800) (lf 31339772796967) (lf 31339772796967)) (lf 12987084341976450695248) (lf 3440927)) (node (node (lf 1220745) (lf 783720899605282860) (lf 1220745) (lf 1220745)) (node (lf 9224227824150015983770) (lf 8560226090190170095654) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1908841) (lf 3457359)) (node (node (lf 100617059360903) (lf 1130538755796418572) (lf 100617059360903) (lf 100617059360903)) (lf 97926681115941660810297348) (lf 1908945) (lf 3506559))) (node (node (node (lf 4630585349) (lf 11274993704) (lf 4630585349) (lf 4630585349)) (node (lf 12953444525) (lf 1130538759688732742) (lf 12953444525) (lf 12953444525)) (lf 12618104422856248573974) (lf 9445881521099734106302)) (node (node (lf 3154239495) (lf 17046683734) (lf 3154239495) (lf 3154239495)) (node (lf 135802102669463) (lf 9076861010750892507148) (lf 135802102669463) (lf 135802102669463)) (lf 1892515) (lf 3440941)) (node (node (lf 990895282651873428) (lf 9298023803242437673012) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 9445777908613570691140) (lf 12685058221) (lf 12685058221)) (lf 9224444023324234301610) (lf 3440987)) (node (node (lf 57728185999397) (lf 1130512368053829652) (lf 57728185999397) (lf 57728185999397)) (lf 57729796874311) (lf 16980549875) (lf 13087801408))) (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (node (lf 1482805) (lf 1108015258624950299) (lf 1482805) (lf 1482805)) (lf 2056395) (lf 17249050817)) (node (node (lf 14161207443) (lf 918820091528314908) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937314856) (lf 9076861015148939018260) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 6778560549) (lf 3473719)) (node (node (lf 6510092317) (lf 1135019264605585484) (lf 6510092317) (lf 6510092317)) (node (lf 8523341871) (lf 9445840980998586548332) (lf 8523341871) (lf 8523341871)) (lf 16980484301) (lf 3260777)) (node (node (lf 12416524425) (lf 1130534358420930582) (lf 12416524425) (lf 12416524425)) (lf 44535388872717) (lf 17114783927) (lf 92363809120296))) (node (node (node (lf 11208417415) (lf 138550545711156) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573477) (lf 6125057697579801018376) (lf 134702322573477) (lf 134702322573477)) (lf 138553297830044) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 7527091329569755938856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 9445561718239270469668) (lf 516139) (lf 516139)) (lf 7449927751) (lf 3547567)) (node (node (lf 125905424130181) (lf 1130533257969762312) (lf 125905424130181) (lf 125905424130181)) (lf 12953575609) (lf 140203773452463) (lf 3342711)) (node (node (lf 11068532865973856059404) (lf 1130504672680280102) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8707854107422429315212) (lf 2056315) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 112160789856286) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594852390) (lf 1130517868833275972) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1712332) (lf 9445872513899808129212)) (node (node (lf 9887797121270128132100) (lf 16912449608) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424767508519) (lf 9002947931467330224136) (lf 65424767508519) (lf 65424767508519)) (lf 942183) (lf 3178789)) (node (node (lf 237595) (lf 9371756731943835041836) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 9076861025044543668262) (lf 4362575901) (lf 4362575901)) (lf 13282128667113555558440) (lf 3391829)) (node (node (lf 8486322024707362447522) (lf 1130511268139532302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 125357547602052) (lf 111830139851395719213236274) (lf 10940039198))) (node (node (node (lf 4630683653) (lf 95669054717996) (lf 4630683653) (lf 4630683653)) (node (lf 1417385) (lf 1130534362313244752) (lf 1417385) (lf 1417385)) (lf 680011) (lf 2105473)) (node (node (lf 783713206178758790) (lf 6346391615862070296604) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 9445480641351349747726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990851) (lf 3408175)) (node (node (lf 2080563215) (lf 7527136373262611120182) (lf 2080563215) (lf 2080563215)) (node (lf 16980091053) (lf 9002947965552190685254) (lf 16980091053) (lf 16980091053)) (lf 68726792233005) (lf 3318163)) (node (node (lf 92919941079177) (lf 1130534358286712852) (lf 92919941079177) (lf 92919941079177)) (lf 44535120437257) (lf 16443547829) (lf 1335380))) (node (node (node (lf 4764803079) (lf 11677630510) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412501) (lf 1153059509154873452) (lf 64324987412501) (lf 64324987412501)) (lf 6510321741) (lf 3195139)) (node (node (lf 10182836931262867980292) (lf 783713203023888414) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 7674593214670058078230) (lf 12953526455) (lf 12953526455)) (lf 16443613413) (lf 3277113)) (node (node (lf 417827) (lf 138005084799003) (lf 417827) (lf 417827)) (lf 12953575583) (lf 139104127393965) (lf 3244397)) (node (node (lf 3154485291) (lf 747687706351681572) (lf 3154485291) (lf 3154485291)) (lf 100344237589254090412032012) (lf 16577896681) (lf 92365419511843))) (node (node (node (lf 1188989884648439812) (lf 112162400469046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973625493) (lf 9445471630853560107016) (lf 101716973625493) (lf 101716973625493)) (lf 6510338079) (lf 3293461)) (node (node (lf 12282224791) (lf 9297978760649094119464) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558540946620442) (lf 8781587017975575740452) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6912794663) (lf 3293509)) (node (node (lf 8412490009117514285188) (lf 1153059502443986952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 565315) (lf 1958125) (lf 3375485)) (node (node (lf 11611234445) (lf 1130531060959739942) (lf 11611234445) (lf 11611234445)) (lf 5436399631) (lf 2072827) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 138549069316126) (lf 1335435) (lf 1335435)) (node (lf 11745452199) (lf 1130537660042870852) (lf 11745452199) (lf 11745452199)) (lf 64327135043605) (lf 69826975227999)) (node (node (lf 112710479093893) (lf 138552156323916) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 9076861008551869251592) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892581) (lf 3309861)) (node (node (lf 1302683) (lf 1135001672419541036) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 8707908139066776682552) (lf 8389107765) (lf 8389107765)) (lf 15638257833) (lf 3539285)) (node (node (lf 1384489) (lf 1130533258372415502) (lf 1384489) (lf 1384489)) (lf 15436669122) (lf 16577880275) (lf 11544059948))) (node (node (node (lf 11074084997) (lf 11543314476) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1153059507275825232) (lf 1466419) (lf 1466419)) (lf 1810643) (lf 70926889394241)) (node (node (lf 95668115988614) (lf 9297933718055750565916) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 7674737325460087685134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7315726437) (lf 3375413)) (node (node (lf 855771350710796430) (lf 918839882200711232) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 8707908152260916215888) (lf 4362592311) (lf 4362592311)) (lf 13429788191944845393964) (lf 3490145)) (node (node (lf 128105521160359) (lf 1153059503249293332) (lf 128105521160359) (lf 128105521160359)) (lf 630859) (lf 69826975260727) (lf 1335392))) (node (node (node (lf 4765048839) (lf 139649654702126) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 1130538762775740532) (lf 64324987297813) (lf 64324987297813)) (lf 8389369941) (lf 3449251)) (node (node (lf 12147990677) (lf 86867861733406) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 9076861016248450646038) (lf 12953526453) (lf 12953526453)) (lf 16443547813) (lf 3473723)) (node (node (lf 1466531) (lf 1130485978969063432) (lf 1466531) (lf 1466531)) (lf 17114325175) (lf 7449960495) (lf 3424627)) (node (node (lf 11745452171) (lf 1130504672546062372) (lf 11745452171) (lf 11745452171)) (lf 130306155323589) (lf 2023609) (lf 1135014321366990912))) (node (node (node (lf 1188989886728839172) (lf 138550679928886) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 134702322458773) (lf 8560036922513145774088) (lf 134702322458773) (lf 134702322458773)) (lf 1040479) (lf 3375389)) (node (node (lf 819742003734659206) (lf 92364614467624) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 9445777891021384646692) (lf 2056381) (lf 2056381)) (lf 15638257831) (lf 3293511)) (node (node (lf 30239724216359) (lf 1130504670935449612) (lf 30239724216359) (lf 30239724216359)) (lf 1663171) (lf 2105583) (lf 3473789)) (node (node (lf 11611185293) (lf 1130538757541249062) (lf 11611185293) (lf 11611185293)) (lf 7449665551) (lf 2072701) (lf 10469670940))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 92369580261406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1130531062167699512) (lf 130303739076749) (lf 130303739076749)) (lf 12322920488879004368910) (lf 114852675792889672658419772)) (node (node (lf 11476770955) (lf 12885606464) (lf 11476770955) (lf 11476770955)) (node (lf 9002857884217955877012) (lf 9445561702846107680776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8657838175) (lf 3522845)) (node (node (lf 1237129) (lf 1134999473396383784) (lf 1237129) (lf 1237129)) (node (lf 2056371) (lf 8707691956389057855526) (lf 2056371) (lf 2056371)) (lf 16577781927) (lf 3490125)) (node (node (lf 100616656707719) (lf 1130533258238197772) (lf 100616656707719) (lf 100616656707719)) (lf 46734412128261) (lf 2105581) (lf 3408255))) (node (node (node (lf 872488965) (lf 11274879016) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 1130533262130511942) (lf 131403384971407) (lf 131403384971407)) (lf 12618104422856248672326) (lf 115457138711704186097745982)) (node (node (lf 918828892453707908) (lf 17046683732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 105015777091751) (lf 7231952416195958210572) (lf 105015777091751) (lf 105015777091751)) (lf 1925351) (lf 3326247)) (node (node (lf 85837127663780156267462668) (lf 1135002771931070510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 8560226106682844512324) (lf 12953559213) (lf 12953559213)) (lf 16040960235) (lf 3490135)) (node (node (lf 57728185999399) (lf 1130493676355878932) (lf 57728185999399) (lf 57728185999399)) (lf 44535120453701) (lf 68727329169461) (lf 12215148598))) (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 1153059508886437992) (lf 12282388627) (lf 12282388627)) (lf 1827019) (lf 17249067201)) (node (node (lf 10134659219) (lf 7527091322972686172188) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 9445471637450629873684) (lf 35737953542185) (lf 35737953542185)) (lf 7315693605) (lf 3359031)) (node (node (lf 4362330141) (lf 9372081002112122585152) (lf 4362330141) (lf 4362330141)) (node (lf 4228309023) (lf 9076861061328427384936) (lf 4228309023) (lf 4228309023)) (lf 16980484325) (lf 3178857)) (node (node (lf 101716168319113) (lf 1130517865746268182) (lf 101716168319113) (lf 101716168319113)) (lf 59928551710789) (lf 17114783987) (lf 17047249022))) (node (node (node (lf 10134610055) (lf 12080283700) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 8559928836122088685576) (lf 101716973740197) (lf 101716973740197)) (lf 16980353229) (lf 3211529)) (node (node (lf 47832447049751) (lf 810740296735686696) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515689) (lf 7305739405685070168100) (lf 1515689) (lf 1515689)) (lf 7047274567) (lf 3408193)) (node (node (lf 99517413531813) (lf 1130512367248523272) (lf 99517413531813) (lf 99517413531813)) (lf 8657575999) (lf 16040911023) (lf 3252619)) (node (node (lf 59926403915789) (lf 1130537657895387172) (lf 59926403915789) (lf 59926403915789)) (lf 8117504253868195217548) (lf 2105529) (lf 139651063988310)))) (node (node (node (node (lf 1335429) (lf 100066161770526) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 1130538758749208632) (lf 34637770711055) (lf 34637770711055)) (lf 6510223433) (lf 9445872513900345131228)) (node (node (lf 7453250302387237781643) (lf 13690830920) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508531) (lf 9445624753240890982408) (lf 65424767508531) (lf 65424767508531)) (lf 843877) (lf 3473695)) (node (node (lf 1515669) (lf 7084360466799689891884) (lf 1515669) (lf 1515669)) (node (lf 1548349) (lf 9445669805729839185958) (lf 1548349) (lf 1548349)) (lf 1621353597059760200) (lf 3539279)) (node (node (lf 127005875364007) (lf 1153059502712422412) (lf 127005875364007) (lf 127005875364007)) (lf 125358017388738) (lf 2105553) (lf 3539327))) (node (node (node (lf 2483134469) (lf 11275075624) (lf 2483134469) (lf 2483134469)) (node (lf 1433773) (lf 1153059506604736582) (lf 1433773) (lf 1433773)) (lf 761931) (lf 9445881521099733975230)) (node (node (lf 3154370575) (lf 16912449632) (lf 3154370575) (lf 3154370575)) (node (lf 135801968418967) (lf 6789140487533087719438) (lf 135801968418967) (lf 135801968418967)) (lf 1990891) (lf 3457325)) (node (node (lf 990895282651873420) (lf 98961818452020) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 9076861041537218084932) (lf 12685058205) (lf 12685058205)) (lf 1941613) (lf 3473755)) (node (node (lf 57727112224777) (lf 1130517865612050452) (lf 57727112224777) (lf 57727112224777)) (lf 44535120453641) (lf 16443662517) (lf 1597512))) (node (node (node (lf 1006706695) (lf 105564793733166) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579237) (lf 1108015261108060268) (lf 31339638579237) (lf 31339638579237)) (lf 9224371956932425629850) (lf 17249050817)) (node (node (lf 7748434236364146507923) (lf 6715371534432717832222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 7305649325995941199894) (lf 12416639157) (lf 12416639157)) (lf 16443580645) (lf 3506487)) (node (node (lf 303139) (lf 137997836312584) (lf 303139) (lf 303139)) (lf 8523341855) (lf 16980484269) (lf 3309929)) (node (node (lf 15637881001) (lf 1130538756467507222) (lf 15637881001) (lf 15637881001)) (lf 59928820162573) (lf 16577781943) (lf 107213658587176))) (node (node (node (lf 13355901063) (lf 139650057355316) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573461) (lf 6789140484234552836104) (lf 134702322573461) (lf 134702322573461)) (lf 6510338135) (lf 3195149)) (node (node (lf 10671546515) (lf 819747496795750440) (lf 10671546515) (lf 10671546515)) (node (lf 516123) (lf 7674728330355460833316) (lf 516123) (lf 516123)) (lf 7449927719) (lf 3178821)) (node (node (lf 125906229502117) (lf 1130534357481406472) (lf 125906229502117) (lf 125906229502117)) (lf 12953559225) (lf 1144045712696983726) (lf 3449251)) (node (node (lf 90673421238057828838834188) (lf 1130511269750145062) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8707854109071898083468) (lf 1024123) (lf 94568469331996)))) (node (node (node (node (lf 1335431) (lf 10603888670) (lf 1335431) (lf 1335431)) (node (lf 11142328842320922066958) (lf 1130531062973005892) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 5839167571) (lf 9335178535360133824700)) (node (node (lf 95118293049483) (lf 13690896460) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508503) (lf 9445669789237164769288) (lf 65424767508503) (lf 65424767508503)) (lf 843811) (lf 3195173)) (node (node (lf 253979) (lf 7084369473998944649260) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 9445795906519405789222) (lf 8389140541) (lf 8389140541)) (lf 1621353597059530792) (lf 3424597)) (node (node (lf 8486285992611741450374) (lf 1130512367651176462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1026932878448541828) (lf 16577896691) (lf 13087522846))) (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (node (lf 1581229) (lf 1130537660848177232) (lf 1581229) (lf 1581229)) (lf 679963) (lf 70927023841377)) (node (node (lf 86871016292486) (lf 6641584557038233780252) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 7305739393590442262542) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990819) (lf 3457327)) (node (node (lf 86441664369572064459407374) (lf 9298023804341949300790) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091037) (lf 9445669823322025230406) (lf 16980091037) (lf 16980091037)) (lf 13429788191944845590604) (lf 3375457)) (node (node (lf 12416524455) (lf 1130537656821645332) (lf 12416524455) (lf 12416524455)) (lf 57729259970569) (lf 1135041812513980596) (lf 1597524))) (node (node (node (lf 2617368583) (lf 11677646894) (lf 2617368583) (lf 2617368583)) (node (lf 31339638464533) (lf 1130537662861443182) (lf 31339638464533) (lf 31339638464533)) (lf 8389402717) (lf 3219847)) (node (node (lf 10537312403) (lf 819742000042917918) (lf 10537312403) (lf 10537312403)) (node (lf 12416639145) (lf 9445480645749396258838) (lf 12416639145) (lf 12416639145)) (lf 15906676933) (lf 3359035)) (node (node (lf 1351843) (lf 1130480481410842632) (lf 1351843) (lf 1351843)) (lf 17114341567) (lf 9298226494919463764140) (lf 3162479)) (node (node (lf 11745468587) (lf 1130494776941264932) (lf 11745468587) (lf 11745468587)) (lf 100344827885064449117683724) (lf 2023669) (lf 1134999473395925027))) (node (node (node (lf 9740205152082650513412) (lf 12214501430) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025317) (lf 6789149491433807593480) (lf 134702591025317) (lf 134702591025317)) (lf 778327) (lf 3162391)) (node (node (lf 12282159239) (lf 864783492264230952) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 9002947946860493013028) (lf 1564861) (lf 1564861)) (lf 16040927463) (lf 3342661)) (node (node (lf 8412526037914533249156) (lf 1130481581190922252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 581699) (lf 16040927441) (lf 3391869)) (node (node (lf 95119232770189) (lf 1130533259983028262) (lf 95119232770189) (lf 95119232770189)) (lf 7449747471) (lf 2089211) (lf 105563585773596)))) (node (node (node (node (lf 1597579) (lf 139648580960286) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 1130538759554515012) (lf 12819226791) (lf 12819226791)) (lf 12544308438262509879364) (lf 69826975227967)) (node (node (lf 112711552966797) (lf 139651667968076) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 6789068428839538032652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925349) (lf 3162407)) (node (node (lf 1269907) (lf 810743595270570030) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 9445777902016500924472) (lf 4094009373) (lf 4094009373)) (lf 1908965) (lf 3359063)) (node (node (lf 31338833174565) (lf 1130534357884059662) (lf 31338833174565) (lf 31338833174565)) (lf 13356253318) (lf 16577880243) (lf 13087637548))) (node (node (node (lf 13221568645) (lf 112161729380396) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 1130533264412213352) (lf 3691421747) (lf 3691421747)) (lf 1810635) (lf 17249067261)) (node (node (lf 783713206178758790) (lf 6715398554930970476572) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 9076861011850404134926) (lf 1515577) (lf 1515577)) (lf 7852597349) (lf 3391797)) (node (node (lf 999886538786652302) (lf 105558754000960) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 9003056057440805912656) (lf 4362592303) (lf 4362592303)) (lf 13429788191944442740780) (lf 3514795)) (node (node (lf 128104447402121) (lf 1130494776001740822) (lf 128104447402121) (lf 128104447402121)) (lf 15772262603) (lf 69826975162423) (lf 1597536))) (node (node (node (lf 9597689991) (lf 100067638165556) (lf 9597689991) (lf 9597689991)) (node (lf 93089501971846011145191444) (lf 1153059509691744372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6241820701) (lf 3482023)) (node (node (lf 12147925125) (lf 1144001175227203614) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 6789149506826970382372) (lf 12953526453) (lf 12953526453)) (lf 15369543845) (lf 3506491)) (node (node (lf 1351717) (lf 1130493675550572552) (lf 1351717) (lf 1351717)) (lf 12819226783) (lf 8523735087) (lf 3178869)) (node (node (lf 15772016811) (lf 1130512369127571492) (lf 15772016811) (lf 15772016811)) (lf 114912724033677) (lf 2105589) (lf 1144021520621748288))) (node (node (node (lf 92368171745412) (lf 139650191573046) (lf 92368171745412) (lf 92368171745412)) (node (lf 6936804533563976614036) (lf 8707610875103090622472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 778271) (lf 3391773)) (node (node (lf 10134659209) (lf 92365419773992) (lf 10134659209) (lf 10134659209)) (node (lf 1564851) (lf 9076861023945032040484) (lf 1564851) (lf 1564851)) (lf 16577847527) (lf 3342663)) (node (node (lf 88859811084653856798556166) (lf 1130511268005314572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728707) (lf 1958097) (lf 3506557)) (node (node (lf 15906218149) (lf 1153059504457252902) (lf 15906218149) (lf 15906218149)) (lf 12322920488879407054918) (lf 70926889558125) (lf 10469687324))))) (node (node (node (node (node (lf 1106053) (lf 94568603549726) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 1130533261190987832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1712209) (lf 114852675792889672658288700)) (node (node (lf 13624254603) (lf 12885688384) (lf 13624254603) (lf 13624254603)) (node (lf 9002857885867424645268) (lf 7674728314962298044424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8657838173) (lf 3359007)) (node (node (lf 1515671) (lf 1144006672785342504) (lf 1515671) (lf 1515671)) (node (lf 2056363) (lf 9445561719338782097446) (lf 2056363) (lf 2056363)) (lf 15503777959) (lf 3359055)) (node (node (lf 127005875314855) (lf 1130534357749841932) (lf 127005875314855) (lf 127005875314855)) (lf 97926681115943860034904130) (lf 1941713) (lf 3441023))) (node (node (node (lf 1409359877) (lf 112161460944936) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 1130534361642156102) (lf 131403384938639) (lf 131403384938639)) (lf 12617996332616565440534) (lf 115457101795695841518534718)) (node (node (lf 1171471) (lf 786518) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9445615748240659480588) (lf 101717107859607) (lf 101717107859607)) (lf 1990887) (lf 3375405)) (node (node (lf 846763051944411276) (lf 9298077843139431333934) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 8707800059272789360708) (lf 12953559197) (lf 12953559197)) (lf 15906726059) (lf 3359067)) (node (node (lf 57727112241161) (lf 1130494775867523092) (lf 57727112241161) (lf 57727112241161)) (lf 57729259987013) (lf 13724936101522781798452) (lf 13087719478))) (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 1130534364192292972) (lf 16308953267) (lf 16308953267)) (lf 2056415) (lf 17249067201)) (node (node (lf 12013707411) (lf 9297978754052024352796) (lf 12013707411) (lf 12013707411)) (node (lf 1405154423445291048) (lf 7674674278363839266836) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 7852564549) (lf 3408183)) (node (node (lf 6509813789) (lf 1135019264605519944) (lf 6509813789) (lf 6509813789)) (node (lf 8523341879) (lf 9076870070726705397868) (lf 8523341879) (lf 8523341879)) (lf 15906676941) (lf 3211625)) (node (node (lf 128105521160357) (lf 1130531059885998102) (lf 128105521160357) (lf 128105521160357)) (lf 42336231399437) (lf 16577880247) (lf 107212853280796))) (node (node (node (lf 11208351879) (lf 12080300084) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740181) (lf 6124994647185017716744) (lf 101716973740181) (lf 101716973740181)) (lf 14832738461) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 7527082322370501181480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499763) (lf 7674674287159932289060) (lf 499763) (lf 499763)) (lf 7047274535) (lf 3440961)) (node (node (lf 99517145063557) (lf 1130517864806744072) (lf 99517145063557) (lf 99517145063557)) (lf 8657575993) (lf 17114718383) (lf 3277175)) (node (node (lf 11068316684945203691532) (lf 1153059504323035172) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 8707800064226900869260) (lf 1908921) (lf 1144052856904466556)))) (node (node (node (node (lf 1597573) (lf 105563719991326) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 1153059505665212472) (lf 61026049777679) (lf 61026049777679)) (lf 53331750395977) (lf 9445872513900345131196)) (node (node (lf 1155085) (lf 688200) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 8560226073697495678984) (lf 34638441930791) (lf 34638441930791)) (lf 876645) (lf 3490079)) (node (node (lf 1515657) (lf 7527082324569524437036) (lf 1515657) (lf 1515657)) (node (lf 4362575925) (lf 8707908129171172032550) (lf 4362575925) (lf 4362575925)) (lf 1621353597059760168) (lf 3244369)) (node (node (lf 127005875298439) (lf 1130494775464869902) (lf 127005875298439) (lf 127005875298439)) (lf 112163408068740) (lf 1153052362330144976) (lf 10940022812))) (node (node (node (lf 4630618117) (lf 138549740404776) (lf 4630618117) (lf 4630618117)) (node (lf 1433769) (lf 1130531063778312272) (lf 1433769) (lf 1433769)) (lf 778323) (lf 9445881521099197104318)) (node (node (lf 96217938911371) (lf 17046683744) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 7674584203072756809742) (lf 135801968320663) (lf 135801968320663)) (lf 1925315) (lf 3506477)) (node (node (lf 8117414155484147122316) (lf 1144013269854912564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 8560226107782356140102) (lf 16980091061) (lf 16980091061)) (lf 68726792478797) (lf 3490139)) (node (node (lf 57728185999369) (lf 1130531059751780372) (lf 57728185999369) (lf 57728185999369)) (lf 57729259986953) (lf 16980549861) (lf 13691543628))) (node (node (node (lf 1543577607) (lf 11677532206) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579221) (lf 1108015258960576620) (lf 31339638579221) (lf 31339638579221)) (lf 1810525) (lf 2105537)) (node (node (lf 1220629) (lf 756691605259616286) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 7674584207470803320854) (lf 12416639157) (lf 12416639157)) (lf 15638241477) (lf 3178809)) (node (node (lf 319523) (lf 137998775836694) (lf 319523) (lf 319523)) (lf 12953575607) (lf 139104127590605) (lf 3342697)) (node (node (lf 15637749897) (lf 1153003976569085974) (lf 15637749897) (lf 15637749897)) (lf 59929625468997) (lf 1144050111280365750) (lf 918826688060915747))) (node (node (node (lf 13356032135) (lf 105565330604086) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447589) (lf 7674584199774221926408) (lf 103916265447589) (lf 103916265447589)) (lf 794719) (lf 3522835)) (node (node (lf 12282159251) (lf 819747496929968168) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 7674737337554715590692) (lf 417835) (lf 417835)) (lf 7986798663) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 1130537656016338952) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248559289) (lf 16040960233) (lf 3187075)) (node (node (lf 11068532865973856010252) (lf 1130512369261789222) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 5436432455) (lf 1040507) (lf 95667980976156)))) (node (node (node (node (lf 1597575) (lf 10603905054) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852366) (lf 1130533261996294212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7718232147) (lf 2089087)) (node (node (lf 112710479093899) (lf 13690912844) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 8707908112678497615880) (lf 65424633159703) (lf 65424633159703)) (lf 942187) (lf 3227941)) (node (node (lf 221203) (lf 9298023798844391161900) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 9445840942515679576102) (lf 4094074925) (lf 4094074925)) (lf 1621353596925313064) (lf 3473749)) (node (node (lf 8486322021408760414342) (lf 1130517865209397262) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5839069255) (lf 16443662547) (lf 11275624488))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 1581225) (lf 1130538760359821392) (lf 1581225) (lf 1581225)) (lf 104576584825608356753915930) (lf 70927023841345)) (node (node (lf 95667109314694) (lf 7527028272577902870556) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 8560117990604973473806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8929278100447367282850) (lf 3506479)) (node (node (lf 105014031999119) (lf 100061330079798) (lf 105014031999119) (lf 105014031999119)) (node (lf 9298023808193998979228) (lf 9445777909713082318918) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429788191944845590572) (lf 3408225)) (node (node (lf 11342766217) (lf 1130538756333289492) (lf 11342766217) (lf 11342766217)) (lf 57729796874249) (lf 2023543) (lf 1335382))) (node (node (node (lf 2617434119) (lf 11677728814) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 1130538762373087342) (lf 64325255864357) (lf 64325255864357)) (lf 6510321693) (lf 3293443)) (node (node (lf 12147925139) (lf 864777995645616158) (lf 12147925139) (lf 12147925139)) (node (lf 12416639145) (lf 7231952421693516349462) (lf 12416639145) (lf 12416639145)) (lf 15906676901) (lf 3391803)) (node (node (lf 1368227) (lf 1130481580922486792) (lf 1368227) (lf 1368227)) (lf 12819292335) (lf 1957999) (lf 3285391)) (node (node (lf 11611234443) (lf 828752495148040219) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947084) (lf 2105591) (lf 1144006672784883747))) (node (node (node (lf 9740205152082650513412) (lf 12214517814) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915996881045) (lf 7305658325498614562824) (lf 103915996881045) (lf 103915996881045)) (lf 8523604055) (lf 3211543)) (node (node (lf 100615985488019) (lf 864783493874843688) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 9076734923155465437220) (lf 1548467) (lf 1548467)) (lf 16577798375) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 1130484879725854732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1614019) (lf 1958121) (lf 3416479)) (node (node (lf 130303739125901) (lf 1130534359494672422) (lf 130303739125901) (lf 130303739125901)) (lf 7449698375) (lf 2056435) (lf 10469572636)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (node (lf 11745419407) (lf 1153059506470518852) (lf 11745419407) (lf 11745419407)) (lf 12544200348022960848916) (lf 115457138711704186634747998)) (node (node (lf 774704907278172292) (lf 704596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104703966975552176150) (lf 6789140486433576091660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1990885) (lf 3211559)) (node (node (lf 1269899) (lf 819750795464851502) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 9076861034940148318264) (lf 8389107757) (lf 8389107757)) (lf 15638241449) (lf 3408215)) (node (node (lf 22542605918217) (lf 1130537656418992142) (lf 22542605918217) (lf 22542605918217)) (lf 126457193447558) (lf 9224480056519836713138) (lf 11678277678))) (node (node (node (lf 10000375941) (lf 11543412780) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 1130534363923857512) (lf 12282405043) (lf 12282405043)) (lf 2056413) (lf 17249067261)) (node (node (lf 1204243) (lf 7084333436405832597532) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 6789140490831622602772) (lf 35737953558581) (lf 35737953558581)) (lf 7047258181) (lf 3424565)) (node (node (lf 999903581552459926) (lf 918839882737614912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 9445777915210640457808) (lf 4362592287) (lf 4362592287)) (lf 16980484331) (lf 3162467)) (node (node (lf 12416524453) (lf 1130504671606538262) (lf 12416524453) (lf 12416524453)) (lf 13758980235) (lf 69826975031351) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 1153059509825962102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8389369933) (lf 3514795)) (node (node (lf 99516339626117) (lf 774711499716657192) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622761) (lf 7674593222366639472676) (lf 12416622761) (lf 12416622761)) (lf 1892455) (lf 3522875)) (node (node (lf 29140078370853) (lf 1130494775062216712) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 13503584176538450182190) (lf 3195253)) (node (node (lf 8633859947400709554314) (lf 1130517866685792292) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 121510062301325) (lf 2007273) (lf 112163272884296))) (node (node (node (lf 1138699) (lf 12885491776) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 9445480638052814864392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8523603999) (lf 3440925)) (node (node (lf 12416376981) (lf 1134999473396187176) (lf 12416376981) (lf 12416376981)) (node (lf 1564843) (lf 9445831934216913190948) (lf 1564843) (lf 1564843)) (lf 16040911047) (lf 3391821)) (node (node (lf 88859811120682653817520134) (lf 1130512367516958732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1613893) (lf 17248919785) (lf 3539325)) (node (node (lf 12684992653) (lf 1130511270958104632) (lf 12684992653) (lf 12684992653)) (lf 12322848423588385046542) (lf 68727329366109) (lf 10469769244))))))
set_option maxRecDepth 524288 in
private def p21525 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f22074caf10ed6179c07440a9804e0304054807281d32bbc074805f125a2b3a074caef14de2b9c6118ae706ea012c56785d90bbe2bdc57a84ef08460a54601859104e102a6331876f0cea19a437086fd0cca1dc43298375073203a424a80a90009308e0358adf0346308a495c423052a24aa623c29118351dae5788b990ed531160ab89108ed71dac5378af10bce04145678aef125b2b9c2ec85df02162bdc57a82831586108c12c892c98870ddc1c947698ede19d237dc29102fd09c637d87690b85099e1388267061531062f185d90bbe2be457b8af50c3216442e04c3f8aee2bca03dc14f00f530f629185389877087c5d24c39841202da60ac375052e300c60d8c150df5309e2e284b68ed72bc4613876a8e831dc43a084988ed31ccc3b44c3782ae065a3b0c7610de530d63b78762984f2e646134c338c32157a613caef184e13ec56f81a30bce2b9a613c19b0bce2b9c0d18adf02ae309c0ca4c3186ce2be25e8c14f00a201ee2788bd080f301e4000807a985f0aa40cb4c2d86e600ac1c54c2b95de309c5d24c2186ee30823b5caf117321daa614c1dd06151dae578876b15dd309e60c821f184b2bcc1fd8aae9843011c1c94c1b829e13cc0bf41bb89f606ea3b5c053184201d433486e10ed6308c56f85d915ee13bc60d82890bc6177c57c8af50b22170430c8c1915e5306e6118adf09f6055c60d4c2380a6308403a86670e661a8c33486e10dfa0dd40a784f30bb22bdc601817f159e0a4c0838ae69843008c0158aed183f0ddc60ec4cf07252f260a78291179201e260dc521032d30661108ba4982f0d84240813e980b301435241ff852209645ad8bf083e707fc0f9830a982b1ccc3514c1198221432609c44507c512b627e85cf095a15b2608c7330e99303e1fd8af2981b24144114bbd86f22ef2605c06f171d16562ca84d9096d24ae601892b01d5302626c8bbe96b30ddc5ac4c07852e2fc2602c6e10e9e143a495c92b0df1300e2778423073130065f2805317ff1d3403b8bfd8e66199a1d0c5030573018c1d042b7856e0bf415c4bfb806e2f5a5d8c14d17612fc60a78bf097f3053c14981a502fe2f1428a4bf78ada190c3164bf5829e068c0be8bf3978e01da5f8c4e700ae05fa5c4c379073524ae3ab8678850f01a41cf4283850e0bdc141491180de2e22486c90912560c7c4864909862a0c3c1888910920b241431d8639121124164828637120d2fbe21f843906b618b2339c5cb0ce52fb627184bd0b2214343a2876f0ec617025f5c155008205ba5f4c1eb17cf1dec356c7590d592f96272851297c7074c10b4be189ba05da5efc083013d2f761ab82b096a7085c2f78b5282c3053401681e502c12f6e04180b697b3020c0594bd7810602825eac78d0dbf0bcc37586de97a70a743c386c98eda1b221cac37709b20e52096c11902591d7e3b8875e83af05640eb802097a30a4c0bf4bcf802a12da5e6c37500b60e625e5c23f06152f260bf8bc78176198a5e2c0bb0e892f0e3f5814710092f061db83ab12c926d6505825513691c563b68714977f0ddc5dec03d07252eee25b85f70b3611325dcc33d06d10e261b983888def1dbc37b4bb7852623a25dac14d02c118162f686048c0717b430145978bee165a5d9c373097e0ec41c445978b2e11325d8c255098200c40b14b5b858e1a743b786ce814b12041b0862e8147028c00480a4885b0d645ad43d9863e14cc304413f823604fa1eac3d5085a0f625d7c45109152eb61aa862e8c27119430944d38be61844309859509a612da0e2c1550076136c13a81c502e92eae023838e8cab001432a8652874701b41d14ba98f021cd21d1c3790a060e8a0ddc157054e06ec0cb4ba78982058234dc157036a0a9c0cb467386b62e0232cc69b01a619643394ba582ae13ec0dc81949747138428a46d18d2a1b42318c5f50c611b4e3ab86d297430ddc0aa804900412e7e1358279061519c63b886708eab1dbc3aa47618cb21d825cec6950e8d2e6e26e804907211a563b88694973313e45c8408d823e023210dc21d04360c2a5cbc37907392e5613584db0b3216d25abc3ff0cba1a32385cb570e1506662fa81990a0214143184b9382ae06625c8c37907452e3e1bc8b8d8a0e0e8a5c1c11917051c1e3c187068ea71d943a94b8b8be6184a377c7710ddd2e262838196970f1d4c3b286f08e3b1e0c38e465d8cba1c2a354c7770d512e163ba87368e4b1cf4392465b8cb61c825bdc11916f52e0e233832702590276233809c96f711a45bd4b818bea18aa5bfc51316fb1bbc3b8874696f70cd40964b798d7e1db43bc4b778f021dca5bac30304512dce0ac815b06152d762f68b5c96bf0cec5af467d8eee19f25b8cb6506d11af63bb86bc96df0dec1be844c96db10542104b6b882a10a25b4c06d073d2d9e11f81d506560c2a5b2c7750dc92d8e19680db02552d8610b82ef05392d7e11e829c96bb118c3034b5b823603cc09f4b5989b20e4a39fc69301771dbc34e40b98172004405d46e98f1a0da4330c6610dd11ae633086b88ca3194439f849896a72d4c3124b578eb21e225aac21716a71e2435ac7590d691ac63c186b096a303140104141823605025a7c16703a11dd63bb87748d0f1e0c3434b4d8f161a3e39e868e8f031e0c3c0468385ee0aca04ec119013a0cc4096465f8cbe1a0a095c1190255) (ReplayFast.packedGroup 6 0x3aa39ec05117e91cee1d78c00873b139c1ce467580a219d20ccc15703311cce1bb876e8e6301443ae459586ee1652396c37518051cae02d8c46829b05345d343d98bda0f62305c5ed0c15058e0a68162824b044c092438786e60e1a375c2bf16bd04d608a81348303053c0c0439986ea0e620bec14f02f918862f786208c4f17bc31346238bde188a30fc5ef0c3d181e2f686068c1317b430446258bde1892061c6eb01851a4637586908d0b1bac34247198e7a1cea382c73d0e311b8639e87048cd31b8433440058e660012381c7590e05164e3b685928d7f1db435f46d98eee1b6232bc7770cad1bfe3bb86fe8db71e0c36d46c58f061b12394c7570ecd1c3e3b2870e8cdb1dc433645938eb6164a24cc743093110de39884368e4f1cac21b46dd8e5a10da36dc727086d1b66394843685e71b7417946d78db20bca337c6db05e5195e36b82f2818719bc06140058cae0012557c05b18350a1e1bc8286898b05545f04161898a0582309c5f30c2529be0d58bb093bf0ddc5d5469b8bea2eb2317c06d172d0476035869a819b0474066459f8bee167a0efc15903bd18a62fa86288c5b17d431646118bea18ba0cac1570329064e0ab8192824f04640934129823204a2097c119025d05de0aa817682eb05540ba417182aa05c20b9c15502e506460ab8190871f0ddc1c7452b8bf214aa307c5f30c2118362f9860e883317cc306424982b609221bec37d083105be0aa816e827b046c09e41438236050a09dc11b027518562f98614925b0c845ae439186ee0e421c6c377071906ee03581ba9257019c61d40a58bea0292488c37717351dbe1ee839081d300842548194815302a408280e88e5f03b401046f9836e01f20bfc4e7029e0e6c0bf419780c2055c0db821f032903a60cb80a901d201845678059171e2bba0cbc0a901d201845c7819681d31be407446fb886e0bcc37d872e8df3043c05440e9959e2b7c573829101d2069427386f9180a2fc23b1c4ff17210e861bc83a08e9f0d5c5b346fb8e7a1b7237cc0a901d212f425f8af518122bb2352c6e10d491bce0d286fa832f065c08580a88cf31614103438b86ea00cc20d838b054f304437941978152043c5738ac301d22bbc0548197074e2bb46048af5020a2b3c1538adf03ff06940ff42a7815200f403082a700f9065e0548197020a2b3a1cec1a500f60e6e5e285128727002405b42a7836e02a20cbcae715862bbc05480c107362bdc0cb8adf00c20a9c1c9419781d206940cb439395de14141c9439b86ea24aa1c9c15715e50a9e57780a915862b9c0cd8197036e2b7a0cbc0e9182a07fc4ef8af6815303a45378393033606bc57380a900a6244457740a981d229bc1c981a715be302c0748a6f15de0e4c0d38adf02ae06bc573819b054e02a456740eb82ae065c0ca82a3043502a653780e9072606bc5738b6915de03ac054839b15ed02a60748a6f0726069c56f8067155e0ebc21180a8873703a45378393034e2b7c0ab81af15ce066c154850515e2064a075ca6f018203a457783af06ea0e4c0d38adf02ae06bc573819b07362bdc60184230df21d5c33c80eb05122e921cdc1570ec50e4e53780e90e9e0ed41d78aed15de0ddc5c68a6f01d21d3c1da8aed06ee0ebc577839d008e0e4c24d839a873b29bc074874f076a2bb41d78aef073a0ddc496439d94de2b0c0138acf01d229bc3a783af15de0ed4576876f15ee0e740378adf0d3a301a1cec0e914de1d3c1d78aef076a2bb41bb839c8edf0ddc281839a8d3b1a743b7866300e11c4e3bb87128ccf139c5fc45978e66199c03c40cb8b2e113406584189793087c5ed474f8e9e2b3c0838bc89833106c57cc37307151d3e57c8bc901d2199c39986a30e9e2b7c60385db15ed1d3e605874e97932b9c57c874f06f229bc5e48b8d809601445c64bc98e9e0de433387330d462f2403683a315ee01ec5c6cb8d15bd303e0a7817e9793199c39986a30e9e0de40748acf0df62b7c0378b8c8df7053c27386fa854f0a9c0358ba595e206425b4c10d15851d3e3a78aee95f301e45374af395e206523a7ca6f0e9e1b8433480788e9f03a4272874e95e3087c1108c2493bf175457a492d80da0e72488c0511222055c56f4721886e1c843b6872a922301440278adf159e0a9c488476b8cd21b843a7c74f0a291d8e2828c2e8dab009c03b40e981d2179c57846cf8d4a1264370874285930de45b442b986f20ae2074c0e915e213e41bc82b90daa2b7c57380e915e229bc3b1806d159e0a443b58af70346014403d869d0ede1b3c16485e318611dae2ec8af08ec703a45cc8af08dab2bc4074839f89f208761bc806f073d03a610e80e914de2bbc02e8aaf0daa2bc2074c21d000e005c57780e915e20ea460e8aec8ebb096433a47518ee21d4210ecaf10bce087236ac577181d08765738aef15e217642f185df043a29bc0858ac30daa2bb42ef8af504b22bbc2ec8af709de30ac56f82930bb22bdc2ef8af50b2216a43ae876f0ec6310461f46d5899e2efa2d4c4c7083616a210ecaf515ee2b9c0748af100a60ea4576865315860a0c12c8675043a2b7a33ac1a30c570a4c5ad807a843b2be457b8af113be30645d28af3043a1864315886c8ca7133c61044958f061b5417940e995e21dac07485e700da018c0378adf14de2b9c0258acf04e213b461f42718346)) (q (ReplayFast.packedGroup 6 0x95403885df0cca2d2434a8c198992058a5f0cb41155600b454d8b2d07ce0ecc5f040eb81d601cc41240eb89a203ac5968c158092310a1dec3bd0a5503ae01680eb15352fd611f82b4873f2ce41cf8abc80ab162c02a46d18da20b1a33bc02d153601440268b1312562af202ac02d15362d0402a83b3165a010c60f4055968e01540dc8b1309da00b454d805103862bf401481cd163e01cc0fc8abd0cee01dc33180bb17922b6c5e3c06517b519de0168a9b04121cf202acb41168e0154039867697330a444744677805a2a6c41283ad0cdb2ce41cfc069173107e62768051041e01d45e3817c83970fc45a34073968e01cc0e540eb87660f7a039c073168a001c0168a9b183624ac55e83fb17322ce2039c023000e00240168a9b034e06b45898afd009201145968acb00e62ce41fd8abd043e02da039c4bf005a2a6c1da81ad15fa06bc58f81a71626066c5288a4d17ea141c55e80eb009a07e4137807302e2199426d86ef040730645a441cb83362d1c0168a9b14a229340e58aab04060e7c57e866d168a069c0d783af16262c7c6128b388cdb0e7c57e819b005a2a6c5288a4d0bce2c7c0d18b130cee01bc2c58b39075a2d021cfc02d153606b40d48c151689080e0168a9b004a066c5288a4d04062ce460e8abd009a01cc332866d073e2d140d381af035a2c4c58f8afd184b01bc28380eb184707e4137816e873f00b454d808118462bf40cf839f1625308e0168a9b004a066c268817303c2024c1e08391165a0f2c1ef4c1d805a2a6c5fa8b451256306e58981a3182b179c58f4bf580d2066c0168a9b034e2c4c10f85070329080e0cd802d1536294452683f116820fec55e858b168a069c0d781ad16262c7c57e8067043e06440ca82a3054a126c0ba817304de07c418541cb805a2a6c1018afd033e2c4c0d68b4503522c7c0cd81ca893b0fd45a041cb89f6072c16c8c3683972d1c4958abd00de072a101c19b005a2a6c5fa8b1f04062c4c0d3849c97eb066c0168a9b035e12765a281fb0e7d080e0cd8a51149a080a10dc3fb1579080e10181fb02e62fac24d849d04ca03ac10d80110326077c152830a840709bc1014be1879623e25bfcb7f07112f562ef8b489793015c1488c0e8ed3136c0ba474f89362e4239fc4d102e5080e101816e8de70f745a0467789f6134461b819502ea1d3c0b9465989ba05d2310cbd50c41065e099881280ab0fd455e402d80aa2c4c3bb8b47005a2af40cb81ca8cab13740b94517806e01f20cbc055162601845c740e783f605ca060c03b02dd015602a8179021e2c7c082851680ab030457e8197165a132c0878b1f033a042c565803304aa058c3498769005a2af402a810515b604cc14880e68183042c5658197165a00cc1b9810f163e00b455e8055029e00ec0e0807d020a018c56d8b3901820a4409983a701ce2d1433b84d10caa05cc04081fb1555065e0cb8afd09ba2efa0cbc10b1596065c5a0810f163e30245a4803d006213240ce8c15168a133c32c873315550f7e2c58b4083970fec59c419782f2042c565802d157a065c5a285e31696043c58f810515b60adc1b38133052221bc567880c832f0ec45968c09020a2d2456d810f03fe2c7a016c05d005a066c03e803b15fa072c5a2892b162606740cb41cb8356065e0878b1e805b01745f081cf168a00b45968bf5005a2cb45f081c115fa073c5a281cb036e2f22016c03d17c2070457e81cf168a0f7c555802d0982072c58f81b71626065c5658b5901fa2d2456d825700ae058c39f86f2832f2f840e58b1f039e2d140e08afd0982065c53786950e8e143a5f0c05d17c22cb4608c03d00f92f866028023007600e401b8afd15962aac2658659821e041458f8adb04aa048c060865902c5065e26f84e7032e2c4a577c29115dd2f2658984e7163e1d6c3a3869514de2b2c07e851795b60adc28b43df87be2d045e48c11036e072c0e08b1315fa139c60d8b2d07622f8260dcb1f182b04140858c0915b62b2c0ff8b48982300dc602c05d00f92f26041803703362f2457e81fb17d6028404f8c0381b60cb45fcc46702550f7e041803717f2066c5e48afd03f62fac050809f01b60cb41ef812a979301740d08bc897f3020c02e8bc5168e138401b807d03822bf45fc8b2d18030f741c74bf980ba2f845fac3a717e32e5c59c4be1806a130428887470dde1a541c48bb5078207845fd4bc997922c4a5e2c223016d2e961118bda9727139c0d3817c87db1b1c14e43e787ce10f41f64b6789e6016c05d8c3902f9089e113850117251d0e11387428ecb1d943ac40e78182039a293c4bf16cd07de0fb852717492ec6356866e975b08fc13e4bab8a0a06525d3c0cd00412e9604281de97370f245d94b8d86b60c2a5b4c4bb0a192d9e153875896bf015c3794b5d8e8e143257bc35106e12bd6377874709192bce1b08af189020502577c4bf02fd2bb625e85128eb300bc3ac4ae7898e2be256fc32702552b3e1a9813a95870914066478388ce04a23bbc1b700c21d5a387c70f0de1145e1488870891b145c24685148ee31d1428646f980c21be23b7c40d105906f60de807c8edb12040a14767877e02323b2cb7d0eb51d763ad84bf00661d1c3778af88eb712fc288475987962eca28fc51f0bb2177c2cf84b68eaf08843a1c501032906d625f8be481972dbc06540eb836a) (q (ReplayFast.packedGroup 6 0x402a814d162600b454d8051017e2b2c013807100ee199437780bd168a034c59680c517a9034e2688c14818b106c57340bf817a2d14268800109ea1d0c0168a9b00aa0534589805100e201140e3817504e209a413b80c5017e198c55e8076817f03140008055029a2c4c279802d153601440388a51149a02ec557817d0512082407d813702720c2c2948bf6817b00b454d8071017a02fc56580450cda09cc5a48175097a233205fc0bd000201540a68b1309e600b454d805100e2009c03b86650cc602ec0be8209017e09d45a484bd0e7502fe0168a9b004e1bbc101874300aa0e4c0ba40bd800201540a68b1309e61d0c0168a9b00a201c45288a4d163e09c45a08acb004e01dc39e86650cc62ff410486ef0ce202ec3a68203155e0a245768b49054612fc596804902ea05cc125826b04f202f400c8b47026e03ea05ec02d1536009c02a8a51149a02f45d08137017e0c2c06981f502462aaa151c071005a2a6c1388b4105462b2a5a3c00901122e7c0ba4b418e8601c402a802d153619b40628b49097a1cec55ec02b004a2cb455580831741233626e8b2d0ed700ac39d4743805a2a6c02a806916721d0c5a283af00e22092138c00100aa053458984f315b600b454d805104e22c7a3a1c00100aa053458980691672019456d800700e213440ba824b0bce2c7c395829116b501c602a8001033605340388b12829b019c3a14071800200b454d81a7043501560168a9b00aa2c4c038814d033e2d040228afc841b139c289414d841a00b454d8abd009a0534596802b00ea2ff43a688cd0ed61d6c5a2476b8bce1daa466c76b00aa2c4c27385e716891dae58f820d005a2a6c55e804d029a2cb401580750cc602ec02a8b130ed62b6c39582711672137c5c4476b820201c2379c29102662332106c001005a2a6c0a68b2d076a2d1427a83a917122ce20a6c07100aa2c4c0168a9b157a01345258a4f008e1dac5558b410ca62d145a38afd0052053403a83b70de6277a0a6c4c10052139c02686650cc61a5405d814d02c62e4c607823d062e082c1068b8f892a1a9c0f54b4780e2011c26e8c42968301c402a8b13005a2a6c0cf81a3034e2bf458f81c716891dae3b58b4500e2011c5ac8b4900aa2c4c0168a9b034e2af4012804d0002310c26e8afd168219945a38074968300b454d80250d2a03ac0868b1e8ed7194c038449d808205ca038cacb005a2a6c24e8b1f00aa2c4c0d18027157a01343b58b4100e22ff43a68001005a2a6c2bb8b45076e12323b5c57d00011276565876b168a015458984e7005a2a6c0d38027157a01345c7807517fa1d343ad8b2d0a2612e426084bd15fa2d24024849c971f00b454d8001168f0ebc59c84ff171115d62ba8b408ed715dc0004733800e05d22ccc5990491080e25c84dd09b6080c596466d808a136c13d8174854b12f4151c0270e7507c627283af005213041ef4055800214040168a9b14a229341108055033606540c98011000e15dc5a281af035a2c7c57e82a50546308c18581f103bf14a40ef40558002015410dc577168901560008501157a00b454d866d00aa0ebc10d4055805a2a6c026805515561ccc57e802900e91cce0168a9b036207ec020817309ba2cb437ec02b00ed19b600082210a022af43368afd036206540378b3907e615f45a0466d8002140426080730437087459c407397fa1d340168a9b075e2f9202ac025009a01d2000c055005a2a6c000804b00a2014c5898b8f1671000610d802d15360004555802500e601d202ac21b168e01545a284e100e61daa24ec1bf04ea05d210dc49d04362b6a28ac4dd1829127602a8b45005a2a6c1d7862f1671086e0008aab005a2a6c0128073009e01c40168a9b00aa2d141d78b390cc602ec24e8055168a2d1c0168a9b00de01a410d449d805a2a6c02a8b45075e2fc210dcb1307f22af2000c055168a00b454d8001076e0ed45a08b2d008630020e5c02d00ea2a6a000c00100e600b454d81cb157a013403a81cb157a2d1c02a8b4509c201cc5fe874d0eb6144459684b90cda12720e5c00103962ce402a8b4500e600b454d808300d2145403b86630176086a28ac02d153601445c78b12843701a40168a9b016e2e44104850704350fe61078b928003072c59c802d153600ac596802915fa13743368b41000201545a28b4707ea2af40418069016e08241fc874501762e4c10f8b1287f32d1c02a8b4509c201cc28a41cb805a2a6c0298b4700aa2d1427080730396008c0218b2d097e0f7e5ff851084372e4c58941cb968e086c0168a9b03962d043998b47005a2a6c0298055168a138437e83f907ee0e640e58b41011e01cc5258a4f00ee1994377869507be2cb41ee8bd703c2053457e84dd07210f7e25f83de8dfb072c5a0802d1536014c03986fd0cd201dc0168a9b0e6700a40158afd165a137433646dd808e2d62336c0430e650f7e57c838908b210541eb87030db9071e0e384d1073f09cc0ba40eb84ae306202ac073168e00b454d867700aa2aac01280eb039a06e458f8b1309da0e7c1ef8abd041e1a740be43df8cda00b454d80250cee0ea459684cf00e2198c05d817d1792082456d80650726310a1cfc3df168e03ac0dc8b13005a2a6c02a8aab004a01cc0fc83f1073d03ae03980550b162f84555802d153603ac57e80250cee194c56585e7163e) (ReplayFast.packedGroup 6 0x309a3b6c3610ed90a8601d81c116890a7e15082e9053d157e291855e8e7700a4260873a818f031c2cc4b9380a22e4a62ac25b02c5314e0df828087370e6c0be417f852205fa5e7c017179d314625f838887b70f6c488420580820812627c04516891d860248b448b531d842d4420589ae08140b94b4583fa2d12626c22301711c3e3878388989712ec0d38510988f06840544c418232046c6238c409893118c1908608988f311c3f481490ffd311e0a581451031310608d81191881310e24a873498832c944434c3f874e06d261dc63d0c1d1d9627283ab0ec930e62d5859e84f7011413d4c3180a60e62617c4e30a25089e1138074985713541ed8390929318644a44c2587a20ed41c4417184ea05c2611c649066a11a43a18b8b0b56306a373c6c90dcd307e5bd803f10e1307623885ef0226115c36c427b84f62ed21ebc45307ad306e2a2853f096d250e236847112850e565bd8469066a04ac01f8391072a151430a4c1986b203cc09d4c158cba1c8a600c34b0aba2d4a5fbc54b07d52fc626c86dd1886026c0974b258fea051c4074a8f964a2a3c1d48b2e97c30ecc1d88a9890232ca454483b716551d0e19a860e851f0a3c408874310fd2af62348abc90e311a44384ba586222e925eec469066a19243074bd588d20cd43248b8a976b136c0bb489388d2224a5a3c32d168d0f66229869907b12e960e981ea9743152c1f14b9f882a1b6a0c1c183056d2d562b389d986be1842449c0db10e30cd4095483b815a157410b46718e061a32147c671051e2042386c55d16aa189a147c70d064e20ec11b811510e2023c5bd81271706036c4128b9f10c20d240e9815f062e0a3c449888d0d4e14cc0f44871846e27640958469022a2e7c1a48871063e224a438c825024e0b8c43888610c9e2d3417e86e104fa16cc24e4871973e074c43849d9846e045406d882510c22e7c18b81d313b12e7e118884e93b30b8c43883390c9e0dc2438c15f03ce1a9c147c64f173e015c44988710bda0a3a14cc23d02f60b044ec8298973f0c9c2348b7b0c9a04ac04780571672033c06d88710a5a07bc4304b798a0a064a5abc2e316a3192c1b84ae785c62b9a59cc329171511fe23f834d0b7e2ce25a6c3230d552d2e033819094d329a43bc4b498d7e097a320c3550c820dc25a3c0db024d2d1626b8172839b085c0e684009683074c5c7459b8b360df259cc0e50c4e2d3409a4b2d892a1a9c0f446ab85ba0dc20f7c317047a0b040af825d0d5607ba58fc4d702e12c4e2e5862c8cdf05ec14cc345022a1b5c33786c90d6a0a6257ec64f00ad0946128812495cf0c9c1b846af8d5e197c0924adb89b6135c30a4ad18a96184a565c53308be182a55ec33517152aae22f83d88d571afc3554a9b8c86159c3394a7786d20ba413043d787760f5a534c7150841062e0c58bdc8a8315242a084b694cf0d043114a51858a2ee2338c6711021293e205848a949b0c6c2d2860694970c9432586fa925711141f443c387861072466c4d518851d8e07a8185056119c6338874382922242265c31b0996181a33bc50103250a6614c8133042111f623e86768e7b0b8c1b8470d9122051c3fb46fb96f611a41008b8a8dc3036c140429b82f60a6a368c3bb08011ae635a86ca8d6715345c546998efa1c642454677815a04d2338c23510fd198e11e817b0cde194e35a82128b2f140c5c4439388f60eec1c945758aba1892294c47d01ca0e5c5ab813489972de413043938c4a1c2c20042cb8b62183a151c5bf0c450a3e11e849484f30c5c22c809103c7034409241cd8d721c320e5c7250f15071e370877c826f136c0b840bf8ef61c0c1eb40bd808a05ba039c4d102e101c60b8816f0936001c0ca4057869e0b441b8405580aa015c02d805914cd015e02a8a7700ae29a202ac04f00a2014c568402d89a200ec0b9402781d6095c36840018002015405e807301a62ce401384f303722c4a013c02715b6000402a80d3167201cc05e80711256073405f8b13163e198c05d872a804f072c0168027000201540698b39038e01cc05e8071014e155c5258a4f00ca02fc33286630d2a02ec5da8163062e24ac0e68ba516262c7c5558aaf02fa09340f1828f026d072e13c8acb005a132c2648b2d0dba2d2205fc0bf004e072a13cc02d004e01cc03885e30bce177c5a58b1f1692095407586990da60d9c165402d80e602f40e18afc804f01cc0168a9b0056009c5968653159509de0328b5084e313cc0be41cb838e072a0f8c4150df5071e33b8073817a00b454d807315fa071c02881b11625071e0f881c7167109a6063824883e32d140168a9b09ca0ebc0f880230056009c0128b2d15962aac1348b45005a2a6c1d7807104d7165c3a6426980e62bf426e8b4500e22bb45a4827b03f605da113cbfd0e9a2bb210dc5970d45080e033822683e32d140168a9b075e072c5fe874d005a2a6c1d780710919072e03881ca80e72d140e38b39005a2a6c03883af00f213040388072838f00040698054817b000402a80d3017904e61a181d3026f195c3598216817b2ce4000821b00aa02f457e8001029a2c4c0168a9b00a201c40f840bf80aa00040168a9b01a62ce41d780bf1689034e0348762817f00040168a9b075a15d205ec001005a2a6c3a180bd0ec62ce41d783ad0aea2d1205ec743000202f43b18b38817b)))) (q (q (ReplayFast.packedGroup 6 0x52c3f54ae189aa31d2540c31306220c5445d4a7180c600ec03e426f80763012132c26f04c929b62fa823f171929ae5388a8114da06840d68a6a950329c40d781a514d529b653681a715b929c65388a81033a06a45354a819606067c5404a7195d22b840d18a7099ff090406b80cc964b2c940a581490fd133f64118149100933ee555881a85370d0c14d494b88aa114c228894a99db0c4418a8844993711b42124ab788f2039409a48dd86820cfc46e4ab18caa2c7c5f583e6955b2fac05e81268d730c9c64d40b399da02cc25b44d3896e003c0bb42df89ae05da156c4c502ee135c1f140c981920c2a0b4c2df02d10aae1b081190bea0cd45b984d2853f026406c812681930ab406440ff98ca0c9c6568361090204fc1558af3014a04642fa80c9061602240f980ff024d08560bd82150d720a7a0efc00903bd040e081813e81672f3c00e80b294c329840d78ab08b3b2ab455b81ad14c115462a885af0c19032606482498b3a09220f1c31903c52eee43880d5177630620f1c45d03c533e618b823d171d33de0538c188b7b16f41b44cb988ce036465c46e98dd20a8a5b2c315057e1cb45b28bb899eb1ae410a4bd381ca2f4a33dc0370221089608982250cf6049262fc34718bd33ce09b8b1f0c1933c610f8c1899df0c3c1304cb9813604a25ddcc1f19051a362818bba877f11141df468983a60c5c32b448389061132108c6890d1a195c35a823b197208422a9c3330aa533b600d80150165331e177823b198e0842009c019002602da675c23d04bd33a62da85e898bf11dc62f4ce7848a0ad2672c54b08312d265a486d68a9f11942a78ce38b5e106227cc4f9096d2ec617b82b48cf709541278bb103cd089618b867a81130894044467b8cf61a0424a86ad049b0bbc12681e697a70d1c2df8bd3054533863238c908c433064079862118c108662688174842b08641758214956306a45584cdf81da092266ec1ad16391966024865899b719fc35f825c99b3017405b4cd780821da2165c32f0595314e020803f04f92d4631f8c908ad70cbc16e8b50850b314c14245698ad215aa66ac4c102c5334e00880070141334601b86f8999f332c01d827c999b036c24e8b4694ff069453f4be783b6025c3b347498a321d22302cbe70c09332e13e8cc502e507b65f381ec98bf16fc3134c29847e16cc2d68c5e81f317e461440f781f203dc01042438bee090a664c03f00820a0a61dc32f0b6230ea292c361190d077e00380b6811302240ef44d388d2046455e84d30a4a0292663c17905611276662849d04f92c4e1ad8b12998b09f426d828099870eec0e64cc18dfe1c4c1e984330839182e18f81eb17ce182a638c23f18e132fe067887085e71a3c1794cbd84fe135c640470d88f61c3265dc4650a96185265cc179056532de0e981e6996b1004219842894f70d5453ac6471699188631082b494d729d453581ab14f532ce2b18b8099631ab40f34caf81f604423a4c5050bd108062348b7b040218520c5c7530e9103d607a818a89a717cc63280a5090213f42694cad86a60dc2655c445012a0232654c43f185d2a2e1d38a8a994f08fc1584ca5827e01940a04ca38656037c04c812699431dcc64cc781054529965ed813a84170a2c1054a63993229fa530ca6114c606ac5324c9f941e29140d589e68c431414033819484170d0c149820b0c4132765838a7f03522b8a64dc35506e11dc62e58c648b7b1b8c3c085748b7716ec2de86510ee1326653981a115310666240836103312d8624080a518ca04fc0a085570b6e038c0538b60992f0c54303453d865e14ee3248ad0891f14f4247853a98af19242a6874282d316cc0b4828296df02942b08c5689a72dbc2694c958a9e1852649c5570b6e31ca2bac47b0ae932261b08481191132462b380a4991f038c15a492b887224aa645c1d3191507662fc81d906151cbe195816d0b6609fa078c0f10e5d05760ae85a1050532363218672991708ec24a4c838162320a644cb47190f05040418c768a930cac2a4816d040d32160358194970f12042164af1811231da29ccb870a711d7620d875c877f0efc63b41998332019c578430386060be413f4c83815e00822d4c5a90189320613f8281008a05ca63fc5b30bd131ee0958c7b025931f6020873e98f700fc0504c79825a04ac01f8bd68487090c1854c77827e050403280b698eb010c1c8426584ca0c2a639c48106c218c22b5c56b096d31c61ac830a98df1ab45d240e78082039a62fc4b7189631560c682b28b47168c3a04c4b8b8e173425b4c2f865a04aa294c3450a512fde2738c4a97e313645f84b5788da2daa565c4e116d1293625e8c2e8993132462a46fb86522d5a1ebc40b07ad1b862328bf68be30cb437043f986661bea08bc05107f1030e08b80c28b2717c42c942a3868e0a8a3a1c32f18bd09c602d827082e3136c0b8472d88b62932320c3290c81031601980c484db0c7c565405980b21cb2063c26d018d19560248654839311a43a1402d839200b2262c049098931b60968c1f01410a8e23b82a297e30e342338bf08d37191c34d4c6b8b960ad2634c56718cf190c0524c6589020d843164c638776116421b4c6181e60d641584c5f8b62183262ec32906a62d5a62dc141051d154e2a9861298b30d7c2b38b80984f17246134c5786c21204052862d0ac6) (ReplayFast.packedGroup 6 0x66c0b283af04d612320b2c515004605943178a1082cb066c011802502ca0f6c1da84bf054a2ff43a6820d07bd0a960cd8023004a05941ed82a507bf27bc1d189fa87b70ed425f84e30a261d1c3a286ef01762f444fc80c50202269a0b2c3b5097e00ac0cd85f90bee17cc26d83df09c6144c3a387450e9a1bbc05d8bfd07122f441e085b502ce05942aa89f507b601dc4bc804d17ae263a1efc4db076a12fc2fc844b0bee0c24223843f02aa123c1bc84b70d1a137c289874d17fa0f7a247c5d514550f7e4fd82a580a205fa0e1c5d505f60c1408081c2850b295415289b284f7040414041c3850a08cc2624025804600943178a00804b070c4ff8d25004a146c5024025838627fc69284df038225844f580510046066c1d7827b140612343a2874d01762ff40be83f3041226440328bdb12f6009403a427b875e09ac5fb8587140d09ae1d7826a838727ac0e18a010a42281425f81c112c20ea4279802b00a2066c1ef41c38bf217dc0aa83790386281426884f8838727ac01181c112c20e8c50684f103360ed42474023804627ac13d81c31419123e3ad80510e9a2ff40bf41c3838225840e18a05091e066c13581c112c2070c502848f0336134c2ea8a0a89a7139c576448f876a0ebc4ff8a010a06349213dc1c1004625844f58051137e070c502819b180e1a8c05d8bfd0e8a08cc13d83b50a2a27fa13dca4d141609ec36a89a887b7009425d8c24858f0f441c44023838607040cd8023091e0b1c4f9805117a21a8c5fe83db142a00ac03b8d210cea092c248823302ee12e624d8b888923001c5cb43db838627cc119872109890b1e01184b909c6123c0cd8233058e123428783b7076a124425d83db05262f4435087290b82186428a8a130b1a287a1edc9f113da0f6c4fa42c78e8a1d2c3a680bb0da62ff45e889bd009e0a54163817f049613144f644b98046138c24785b70386066c11984b9137a27dc027857d0af615cc4f889f5076e12ec28885e90e9a09ec5fe86d5134d12e6271805117a2199c05d83b5075e1d1428784b909a61c86125867489a717e42fb81550e42131426984ff14311cae028839c8e431454508448f838607044b4895f12b6066c60380bb0e8a139c0e0850f097e086e28a89628047070c1828301056207040cd85f70bea008c10d8d2912e1086e2fb85f5043634a44fd421b80a201542818a43139a2d7c3518bfd02fe145450e417f876a1bf202ac05106f217e42fb85f502aa349425b84b900aa086c2e7817f1399086e2fb85f5043501562fb85f500aa086e2e78a4280ab17dc2fa83b50435008e0e1830506020ac40e0819b0bee17d40118d2500aa173c6984079875e0ed4508405580aa1c8403c896912be2bbc4b140798e42123c03c47218bee17d42e789cc891f123c3958b5f1445123e2fb85f50d462ff403b802b0437173c50e407993e627bc4f684bf0ed5008e0e081c30336137c01189f312be27bc4fd83af00f22ff43a68aed0baa27e203cc3af00f1008e0e081c30336008c27e8a4312e2273451583af04362d7a011c1c100aa070c0cd85eb0a12008c148895b129e271c4e189cb075e34d43a387450dde1bdc5e6847507ee123c28a89c0891f0ebc25f802b15f20e2420a804996d6116439040238336137c60780bb0e8a1a84369869f0ea2070c011849b0382066c5118a27058e092c5d1896517820ed45108a110092131461583910bae17540f08a25078228b451485fd091d008e0cd84df181e02ec3a286a317fa1a84369849b0386070411980231a6e25a461f83ab0a1e258c4b384bb009230ac4b54d378382066c1d782c71a42092c26240238382066c2468969058e01dc125802302ed34d64ad89c713960ebc5d14d33943e0ea44b94d3192e228ac1d48a1c9a5f0a4c14b89be9a5b0a444e64145964a206444381450ffd34ae69583ab07622842695ca21074e284a694c5030b9d349e27f856c9a4b17e42fb815506ee137425b4d2389ca139c4f74d21944628541d489688e1f12fc25e8a1a88230f24261870f082106ce030803b036601f268fc63914cd2bde32782dd15ed347619381269a3709cc5f5439b89ce0e6a68cc13f051d29d61b08a7499fb33f44164d17808207ec0d881730936321266bc27519ad2d6e5ad8aae993b32740d1819d14e519560fd865498fb07ec63e4bcd89e62f32563c25b158d34561d18c0b0561243e1e881e5121d30ce194860c89d313a46194d138a9618fc20c4d1188ae11443fd4d0f865219345684ab7857e0da2534c35f1701150e3248418877b150c1de4a618e5a1694534459d94c21672399c1930322126c39942018666080239dc1ad0e7515461998550868b0d1455b4ca9864e32b22bac34b0ae9132601884c88cc70d0c331451f8a36147a132c11904e632a41324d0d863e181a074c15701d1342e238847310392b8628384b687c30f845704d0985fa0bd413f4d078032002c050461588d21852638c11b18e129e60d68a789a03103c680493f88a6114449f47e388aa11443f14d0589ae1552664ccc917ad340e2298451112934063fc814b110133ee67d8806871b24441c689df09b20a0a63ac46916f6020c6364b8d899a134413f438f81be0e3a465c45708a6114446540df865a037c02181269607119c1f14ae98722003425b48238a66074c30547f790fe052c3fb47eb9046)) (q (ReplayFast.packedGroup 6 0x17544b84491835e06944b781b313f1059603c85e102ca176c52d41658bc201e42c5804f0bb6290c50e84e50e1e14343a386ef02ca04344db448f91fe23ec2d288e487ef17f41edc587147901e603c810707310e96027850c8733013c0c0c4470602346203cc07903010a961fb86da8303162c2c6857d147e162c52286190b16291450282fb060217d41cc4079854a13bc02784bf030201e41d2850d0e8e1d1437786f70eaa01644df810512c200ac0d385870afa31444f58a0714120f442af897b0412345a1d2c2fb060217d40d784170b1a25cc1ccc37106ce222a03cc399035e105c2c6857d00f225ca1ccc58d141e18642be8a08830313bc027875b0e8a1d3437b8bfd00b206044df8105074a25820c0c0050bea20c402784ef0eb61d1437b8059097e105c1cc86190302065c4b9418189de013c3ad87450dee01641cc861b0c32105c20383750b060f6c0c04417809e111c18083df820a34620c0c04f0eb61d1c25f80050bd617cc2fa894d12d606042ee896e87b713bc3ad874d17fa0e9602986fc873312fc1cc839f0af2272c082819712d90e7e2be8a588733013c00282fb060217cc31988ff0c6e0dc447a42a58b16163450f82a50c320aee2be8a18854b28544ff82bb009e001415242bb835e06944b181b313d90a962fa89008303148c2c8874102a2054c3eb87d30faa18740c042a1808a0e7a10cca07035e25aa0cbc1af0ed506062ff86011886122a040c1a317a101e630c896c809f02040c08911009e01e40cb83ad0752284a0cbc967074a258a03cc58b00f1013e04081811222013c03c896514220ecc2c58a208303145403c8175000a112c21f858718fa0faa0bac005089610fc1f2820507c501e603c8081009e145469040798102013c28a807912ca0e9c4b140939782259c1d78a208103013c002803b0576020410c80931446018402f89c307be27ba049c0050102196401d821902ea135c0b7830105760174223805f02860184225843f03f60fac04983a7147a26644e3898307a2065a049c301060a28544f689c1021e0f6c4ff408185760174027839901020604049857705420e944cb83fb14650a864c983fb143106061528910812734ac0c040818732013c04084d109ba34ac5114081809e0a8451282bb00c227bc02e89950732288401d8005089610fc0b981e103f60fa44bf8911079a02046958a11144600bc2ec85770bc6024c5158a27145a19ac10785230eaa13a21ccc04f0732105c22cc58b1445105e15d805f009e270c03089ef000a0f7e180830507b6043c50043db857a069414882b110410e6615d824b00be01841cc83a707be0af422c841705f60c141ed89c088b30bec18289ed07b7042c1ed4417852206945ad43df85f60c14087810b13fe0f6e604828087330aec02e858b0afa26641fd8a3e857700ec002807c8437288c0c0ca15074a28ba027c005009e29c40c0404f809e030c10d851514290a96002844b087e1d8432a83e88437013c1db821b052e069c28a82a4852f145414b82a5981627b214bc4e700a2143c3a280bb181e0a24317827b13820a5c50e421b809e12ec28a8a130b0e285a0c0c21b009f0de42fc8307089617dc1848447060210fc2fa830502aa0dcc02784bf076a0a940d8868d096e137c27f8b97009601b4034806312b60aec114895712be25c44b68297041e053c48f8923030215642dc86ce855f001453842a5809e0ec41da84db050e259c51a81050216043c4e289ad1816280c0ff89f0850f136c26b849b097e0dcc1808305050e1d3c025806d00de018c4ad895f12d625bc4ab84e70afa25b4291820f054a25c42ed82b104f50a960a78591052e12643528180809f0014061804f14e225a2061c15509a2030a027c3b306e6001451782a50bc2176c5208a43098e164431789c7009e0abc62289f3052e13c42be8399073b01a45cb4399933227cc0a78307060217d451f8229041e0604491869f0ab21d02157c5db06020c1460582ba854b18bc5028301060a271c60589f305620a4413d8a430922068c2f9800511e619d412588ed0ed21694520427b8bee17d4694426b809e05fa0e1cb7d018906fe0158b9a836317e42fb837915c105f63a885a30a6900160d8800482d717dc2fa8505055e173a0b3c5d5143900160df800482cb0e9c0624025876a284a011c5f90bea349a002c023004a00140b2852113e605f41198a430bee17cc08089af0e62070c520816702d616d20e1c7310cea29041258bb482fb05f40e18a1482fb17540e0837f04f600ac0be819b0bf2112c21f85f304d628f40fe85730aaa08bc2c38a3f07ca07e45e3899884f70e8c690426b9482131c0be82fb060a09ac13d852d14820dfc225843f02ee011402089af13060fac12c841b07a224c2135c02b00a2066c0fd898307a20e2437a866900ed05f602881c1033617dc2fa849b09ba28541d18a231a4213cc0be8c0f0512173a0bec02b17e5059600281c10a4225a2061c5f90bee0de427c4005804a008c0e0851502ca257c4b180050c5e259203fc3c100b701040fd8bd6800b07040cd8c3f097e0e9c02d839d12e20dcc273814f129a038c2f585f50e8e1d143a686ef01761bdc0be8c0f07320824144828b08ea12b44b683fb07ee156c4ab874100ca2f6c5b3841712aa01fc017800515f20e2422c8c630e4e030c062859282cb) (q (ReplayFast.packedGroup 6 0xdd209bc4e70a1901e60198a21018628bc1bc804f000a17e42258309088e10fc0aa84db03621a342f08a3713e20c041828a03056606945db4049942600cc51080c3145e12fc0ba804f000a0bec1828155009226041378a31005e1bbc3a38079146a136c3368171026e06c466789f117ee259a03cca13097e00bc377874707a20dcc1328a03159628cc1508079058f06bc0d289670eee27c2150c5f3128d09be2fc85f31a09099650984bf005e1bbc3a385db146e0716271850c809300cc51080c3145e284c027800500822fac0b9824b09b628d40e28273009226b20e2c175058d01e62fe8a3b00f2175c51b4079949a1644271874500b3016447087c90a5e194202cc5310a661f3c3284049897e03142d486ef09262d72019c04f000a01240ba803300f201641378a2f09ca12fc0e28a35032e0994150898117d60b1c139838b13590b1e002804102e62fac17d8305058e3312150c04902ea01e402c826f145e065c51884e5009e12fc153802e84cb078403c804900b209bc51784bf009e28c41508a330a4607ec132437583f62602150c059009209bc51780330bf217d41c289f1034e06944b3810f1405071625f804f000a17e42fa84db032e039c518898107a200bc37887530542078461e8a33070a27c40d381a503890a8626d800502e605c401d8a03035e259a0e2c967038a280a137c04902ea065c268805900f2012402780050bf217dc0aa8a310aee28cc275852304de12dc27b84fb146e27c41508c7d13010a860a784c306ea00bc37686510b22177c51a426f80b2012451885771466148c03c84c309a2013c002800f0e7e0784073826593020f440dac539005d01660da857700f201641e483cb009205d40cb898500b60f7a02cc059036a00cc02481750bf217d41c2826f07e6099402d8979034e06944aa810f12f5099600283070602263c4ba81a503f626445f58265014509be4c1804103f62f5c1f9899880b306d403c8033009205d402785f90be617d41f982a10af60e141378a3d148a2664261802f04461bb437b856d09fa290c02c89c70732178452085fd128d0e664f98a05034604144b4426f80f2013c137438584420e0e280856c854301240e1c175032d06d603c804902ea013c00285f90be605541f881b5148e081426b8555130e0f2c0e18a3f04df139429341c38bee1f7c28c8540836b0fc403c804f09860f240da896d00560e243778747038600ac027858914b2122420841c3947e13945b441b587e200141f9826f1339040e0fd816f16c6028a03cc049142601e408185771429065e2fc85f30385040e0248a1300660014223830107e20fcc50c8993029a27b40d281a713fe258c0818c4c82cf15b450c4033809200cc0ba85f90be6059c0e18a1682cf01240198a1302ea013c00285f311fe23e429983cd11be07ec4be407987e22862019c04902ea013c0028167070600cc0b38049009e00142ef8197146900ce0b38079006601240ba804f000a0a8426d838509ca06d43ae8a34836b2e6c5be81b4870b28bc52083c90836240a150c16700f200cc0248175009e001407382a1145e0e0e1e488f88543130c27285110e8e1bbc5cd802f1301059e02481750bf217cc0b38a310387135c1c1416780f201240ba804f000a0e140e181670542106c47d4167819e001417d843f011e0f2c0978903116e106c0688a4111ce0b840b341c380f201240ba8385009e1d9461f81c305410e1600284db0bbe0e143b2839901ce26121ccc5f90be60e0a1c2c5f90be628f41c1c1fd0aa90a860028a49040a26220cbc5f311fe17f42f18a3a80f3065c03c8045009205d400282a1130207ec0b782c781b6028a150c197009205d403c82a11462001402783d111f100be01782c685430014627419780f20e641e483cb032e001426880e7130a15bc1f88986832f0f2c1e48005009e0a8447d8383070a0fdc0cb898312aa014c5ff8c3e832f00141028a07147a065c4b543f7809e111c18080fd1a310f7e1f9899a85430014336804f0be60a8413984d7091e29221ccc04902cb05d40b24167941600143e885f90bee0c04182815509a212dc27d84f7056627e452d829311d501e60248175135a01e40b2c005009e23e203cc00507920f2c4d8820512ed01260b3816500f2101c02780050be617d402483990bae28340d781a512e206cc4fd43998c6623fc48088fd08aa11c424587350f02347c32788f4809301240b384bd0b42059403c858b009e001417d83010be617d41b883f70bd2105c1ef8a1f032e0e6220bc04f088e0c040d781a51a3205ac082895e87ef0c0417d8371009e001422385f30bea28345078d1902d604144f58961034e0f7e48288f48733013c223830107be25ca0b3c04902ca01e42c5804f000a17cc5028a430bae291420b8969073205ac4f981a307ee23fa024c0790b16012452085d51485012603c8049097e059c387404982ca01e402785eb088e0c0426387470e8a1d3437786f717fa126450589531436124402483df12dd0126272802b185a09ac6188389082a11d41dd8048893301e4027800502aa136c24c84ad143a02ec2fc85f70bea1f3448084b70a0a13f44f68a190aba09c2256c04f088e0c042ea84ad07be25c2263c4e5074912b6029817e8933059403c84990baa283224cc04f088e0c040d781a509320f7c4af44998366) (ReplayFast.packedGroup 6 0x40018049080e05d402780050bf217d425d802f13da069c5fb807f0e8a082405d8033079a25f4073805b0936264c08b8166806701242038164805f01240008003009e06fc377874717ee00bc0d789eb16d2138c2ed89fa805f013c001800100922bd40df4001805a030c1bc8003009e17e42fb8155018a285c51e802b0002291c27f84b709b6292401789f509ce069c0288226805f03140168001148e001402a4001818a00b40008c0b13e9000606280490002285c1e58985005a030c51e80030056101c0ba804f034e07e402d899a80030124203817500b200b40618049080e05d40268003005601245d986f50dde19a43a380c5097e00bc0278001041a27d2000c4bf005e00b4001804f02aa06c426d8a49149a00040b58078805f000c024840702ea013c0d78197140e176c0e28000805b01242038175006600b40cb8a24805b00cc508802d14460124203800302ea013c00285f90bea0f240df88f90dde069c3a389ef070a2b2c513402d800600cc508802b0092101c0ba804f02aa13440168a2509860f241c486f10ea6034c0f08c3d005e289a069c033142201240168a250792000c015804f09860e2437680bb09a20dcc00285f90bee0554039873f001e12dc27b84fb023a28ac4f78a29010209d4500402f8bf217dc27a87df096d00b601980c314221344024840702ea013c00285f90bee17d40aa82050ade25fc2bf8a27079628b43ef84b709ee25245154003800600cc0618965005a078450884d10092101c0ba804f000a065c0738a2512fe130c1e4802f0de21d4c61e8577144d000e019800500062594511803b020625fc03e8033018a28940308d2301a5040e01d8049080e05d4002843f0205034e02480331422013c09b40038092101c0ba8003055e065c4b540c58092101c0e14059832e285a026c1971479000e027804d000601640628a3e80b3013c223830101a6016450c40d3800a0c0418280d3188a0e84082810f0569034e02483c9080e05d4027800501a627dc47c81a5021e2822069c04f018b111c180805981a6316a001c04d06f201242038175009e00142fc85f702aa25a44b68963097613fc1b983c9096e136c4b7815312aa05445b487470e8a1bbc3af8b9b018a0e1c001895902fa125c0b8895f03f62fac12582730b4e25840d2805882e313fc10e415182a225a20a9c4bb0eb21bbc3a3850d02a3139c4af805580de1d5a026c049009e01344b4896309c201544aa8137826e1d6202ac049080e05d402d83f512ad01360268054826f1bbc09b405580aa00ec002817303f600ec002817303c212ec024804f02a225f41e68acb031630f20a8c03b000a05cc0f084e10976012402783c9187a1d4409bc74716d1015601d80490a46013c0028a1509860f24026817301ce07840da8982809b018c3a74049809a0124019805508b1047626f84f509ee13ec5138a2b13de148c2c8814f0ca101560278447060218bc68c404d8092013415d804d00920154019811d055e15f44b64055809a012402a8033023b15f45134055809a012408e804f000a01542be802b06e612ec2f985f5181627dc0a784e7034e01445fb87470e8a1bbc05d85db18a2303c47f890114ae14bc2dd407f834e01441cd4055809a012408e84bb0afa142c027800506020c1450481af00fe0b2460582b1139627dc474829500a901fe283850313ee1cac52b404d809201fc026813709c2047425d804f000a17cc2fa815102a61bbc0b881af11fe24042c68297005600bc628853311be07ec11a898d0c6e23d20b8c11d0976013c223830113fe00ac0178c5112f60f0402d8c5a82a7138425d804f16b9054608e84bb009e2d744b1811d0976013c00286ef005e255414380e680ff013409b84e1023a12ec027800502a21d1c3a286ef01761784605807f12c625bc01780c512aa054c4ac407f8bc21bbc08e84bb009e001403f811713da27e401780c512f2269c0a9c1fb1a3501fe08e85570dde01fc2f084bb009e00140b8817f029e069c0a98b9282ff27b44c7802f00d22f6c4bc407f8976013c1838301041208a45c989ed005e00ac4bc807f18a105c625d89f902e208245c941719436267c017806917b626220a9c20909c2148c2ed86ef0976054c2c887cb0e81054e50e89a1005e01a45ed898a82a3047425d83a4809b04dc270811d097600cc0278a1112ca0134153804f000a00bc4bf81fb19ae2fac5148273018a26aa026c02b09c212ec0278a01035e1d6c3a3874d0dde2ff40178c5112fe0f0402d8995009a05fa09bc033055e00ec2ab804f000a0c1c18081b3180a27bc4ca8229041e213a08ec033023a161c512411d81860f6c2be804f000a0c041828587148e047409b80010bb6345413d41378bea240430c858d14a504762c3800514e225ac0278219034e27d4283811d030101e613589c8809305d40248197146101260248a13006628840618a2f097e013c03c8a3302e22b2a03cc049006628840618a2f00f2280c1638a13097e013c0b8848c80f300cc51080c3145e01e451a804903c2284c4a8804f000a17ac09b89f1188a01bc14482a9146e05443ab8a3282a3138c2c884bf06e6148c5658bed0e8e1d1430e861b0ea21bbc3a08c35187a14dc0a8800302a6170c1e283cf0c0207c457c4137806628840248a13018628bc25f804f026e05c63a386ef005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc0358a2d13a2019452f8295084623bc49b81891a660ebc5e784cf148901960378a2d12e600044f385f90bee14145e7851d0e762912025c04b14be0194097c27b145901964fe84f30096297c507800113ce01244b981a9005217dc2fa85d514ba03ac34980bb04e22f244e880651346173c10784fd14b1012e507800113ce01244b981a9005227f4025869d00f5017e00089e704ae175452e40498092073c52281bd13fa283c00089e7021626ec537869301762d7c08289d0809306f44fe8049141e111c1808305025e017402f89a313a20ac40a186f2825f0124507800113ce0bec21f83050a2e04bc03e41bd8092283c00089e705f610fc1828cd1036e1be4097c98d007226ec13e812f04aa048c45a4049941e00044f3830708960bec21f83050336012464f819d137609f44fe825519a201842c0898d1822294c10383eb121e287a0ddc5d914bd054618083050b6e0acc5db4109981628b2024c00113ce01245078c9f035206744b989fd00c200e40de4049801e00044f385f90bee04244b981ad033e29144fe8157037613ec25b84cf0b16287c223830114760ecc68c403386b203cc1668bf4801f1ef4102800f043a070c3da804908a200cc3dc841504461e8c0a887c1066a21c4067826b0f0a1e2c38987190842122c2d08cbb037d09ae102833508d208743dc87c505461e9c60c819717aa152c63c4223801e070c102821d0f7200cc3da84510f8a01245b182230872122c216873519321e9a0a8c151040a1ed400781c3043a1ee420a803308a21f14024872d14c21dcc06787811a3e0a8c2db87a706b20b6421680f308720ad417b812a8447081460181be840b003c3de826b0f21070638a8700836b21c40678195884205ce2d08bdc82e311dc2f7841508a2122c39a87810e3a188c30f842505da0a920a8c00f0f5503a63c08574801f08d400740e78c6a2aaa00fc64b0e850076531819f035a2c4200bc1af035629ca007c2370952005c007801d032a33c461b401d801e00741688c6105ee2bf200ec00f18ba0b8c10e84a90966173c1a9801f094200743198b4d0b1633a200ec7bd001e31743f1801f080e0874019801d0915016e3278ca8803b1cd43c087c50f4e0a8c3dc400f843a1ef41118171003a016c3de822302e21f043ce84a1096616d4007823702e61e643da87a302be16943278afe803b003c00e81b4806711c423687e480570d545c0401f80561eb43de8033003e343c0078377003a027c1f3852d01ce1f143e087910f6a11c4624840d170a2eba073c01f0f7a00cc687805a80571ef4019801f1a1e00ac02dc7c50c6a1f02015c01f0f5a0dec1bb8b03064e119c3de812b021610341bc8377040a15fc0e0401f8f7a06fc1bc8017001e0ddc015805b16622c9c00f807d01cd007e00f81cf06ee00ac02d8b2706f22cc4073ca9107521eb202dc581003f12bc250801f002e003c00e826f0aaa08dc1188151168a028403e80e9015208143e6805b01cd09be015837906ee2cc45938b3b074e1eb2015c02b0a5a09cc137864d0b1d09be1398017001e09bc11b807d040909ce296858904e6177c61942738f621f04299879c84df1f7c3ec85330fc10996223830118b500ae01587bc81cf2a8c0d08aa88057155c019802b04ca09bc07384710f6201243d5845306820134312426f805606fa132c0330f8907065948b3507522a52073c03301cd01263d586390f8900ae2be8033009200ac13980e7895e12a4118856c806b2a241378a8c805715f42bd803304ea15cc1bb83e7078212bc250837916522d0c59a84c30aee2cfc13284e500562dfc0cd838501ce311c586402b805600d454a80a90382039a13ac37b06ee101c2b98b0307ce003c00e809f0f2208d4135427384e61f9c31d87dc84e718e431a87da84df0e9c54c426b82961eaa132c37906ee2ca459a83a7167d08a65f088108387070c3d542278c96015a111c791028e1e5210ec0330f79086616b818280ab0d5402a420586f20ddc1028a8f074e08361d78a8680ab19145734033806601540e1420586f20ddc590802f165d07e6381873883e30e5c1fe41c58c76325a0e1c1490f29040e2a58abc80ab007408140338f56191c30b82e300aa051c3ca803315e506fe20587b082e3343c234833502e105460a88b7a836b300c0508b4683630d640798bf48207120408141978a9a2f520c5c54b17a905d62348335157a2b440ba417f86661534306417d86661aca024c465009105d62a68c6c82e30074636416787d6161c1f241658a9a2ce20a9c3230c9e01d20a8c00f003a343c32683f90141053e19a812e826f1c0c1ea411d865e0a0208bc23f06b631aa081cc6901a70d8463b40c586362dc439640c3887210b205ac34f056101fe237807988160f6203ac3530d55016e3e387df01221f6202cc57d014901563c886b90f89013e2388d1e809b2ea4245404986f60ddc5d04033802e007405a8bc5014900c621c812a805f0ed4545402d86462bda011c68518c50016018802680031454000400394460fc451f4001805a302c000802d0186000c024840702ea013c0028a1513e600ac26183c9029e01441c486ed0dea19a403a81a3140a17845208033147e00bc2768022806717cc2bd889b0bfa2912017c99907ea28fa011ca1509860dcc0118a3f0a4619442c885db1485008e1118022800b) (ReplayFast.packedGroup 6 0x12a10ec2470b3d086e3d4878f02961eea102c15902b617d41aa830a83ff0afc11e8cee82cb1934687832908d2059463d41dd8b02162455e418f823617cc0c741d78f261eec0a487a8839f18d415141c58c8631920e1c15702b60b6463041bf8bb6175414141bd86760afc06241bb88aa07120d6c11b035906e62328d12836f11c431241ad8bea0d845b9414f88d2053a0cdc55d015a11fa0c7c35306522dca0c4c6370f86062457940b582ae056c05a4189802a006c63480b6830304642f9833516e505ae006801b013e2fe40504161823205820b1c587015105861a7832716e5054629f81510c2210e42228b8b05f214aa0a8c2f505fe2e2c21e852a8287102c409412f847e0b34140410b8bda116c36c410987a610cc20f40f783ba0ef2069c48101a503c61e186da81d3014439640bb8bde0fbc1f886d90f0a187a049c0e90dc502362198426807f183c21c84410c5a2dcc024400f810600fc00782768103003c5744077801e03da037c00f01e101b60078bba80cb003c6144063801e15a202fc00f1905012e0078b6e8093003c613403d801e312a01cc00f1845009e0078c1a804b003c0eb4021801e12da002c00f0041000e02480bb000600f4025858d000a18bc2ee800506020c14158827b004a27ac4fd89f1137a0edc14a802712bd00960028301060a0ac413d8039004a009c6978d2d1419009e000830505f609fc18082b110ba042c01340398072044425c8c208073018c5c8849b17790016014850b0002017c049806d1812175c082810b00720eac5008a2b135628a44ee8d2f0009012e01e80030a1602ec0008447060234640258061820a0742025c0bb000600f40148824807b00f405d8301060a018405d808d00ee00f4024800318161774000830505f609f4013891d0bea24bc0c0816b00d6012c0cd87570aba01ba025c00100ca28044ee8a29145626ac0258a4c80cb02040008be50e8e1a54032895d12c229bc4ac40658aba0194142408d80ee111c18081011a3101de01e80490176000c60580770b1a024a03bc301060a018603081b7020a014a032c5f90bea0e0a01ec0490006302c0ab850b060e112c1828449043e01940308cd10216023401e858d00da099201ec00f020a00f45d340658442012405d80031816087c117850b0002163403b806500de0fec2ce40eb882a01ee22d8a6080ef024c4124065800228040d589dc80a72eac15a819080a303a43b9404b973a29ba014c001009600a44ed404b800206ac0d289d4807328d450189c503fe26b2014c1ab034227aa001c0490b12000a013c001004e276c4f282591349009e4da825704b626a2001c00113c202ec5028049007225a40d4802900a627cc02880030096009c521807b00ca1a7a013c9f3000227840148a0503520e8c4e382910ba2009c5204003809202ec01c805313e600040e88a0513c225a40d48301060a054452180030746271c1588b98800701242c6857b0005014e605800113c225a40148a050352288c029804b00ee1994032c69501d61774520404b8b1a019201cc105009202ec2c68a2f00022784502844b05f6111c180843f060a04fc2c2857b147a012c0848039007a00dc13e89af025628541f1898304aa048c1e488c2821328f4517800113c2112c21f805d180a08cc1178bd913060fa41e681e51079009601283b70762258a012c02512cd02ee2f280488103000426084bd13c901be00089e3035a25b2036cd2b043501960498a2f12d20eb4511405f93e627bc1d589f08007000c517404b947e28bc1fa8998809301240368a448093012c51680bb12e60ebc00089e7009213045f283af00a600044f3802917fd0126024800113ce06b4037404b8002279c02f806d148a0684025405f8092017c2f38a4480bf012403289bb025e1a543a3805f14be138c00089e70982143a032c00113ce1304040844b087e308426a89df14a60f04032898d07d207940b086970ea630f41cf40658102277c610849b02120f7451d83b700c90426223830102123462097c00113ce13242f08a5c8213020402f8a5f009200044f382c9093617846108a5d137629345ce84c881030204084862f13a10426223830101c6346205dc10f0091020650f804900da29141da806f821e25ca036c5e70091019615c897280bf176c024404b981627f2024ca0f009225cc032804b148a01b4097800113ce13040d48029075e2f943a3869500bd01b600089e700962914024897300da302c39d8a2c80db012c52f85e9148a283c00089e7009225cc0d489fd03a202040a8869f076a1a5450f8a6f0dba26ea025c1bb001e01940258a0f0002279c0248973035200a42fc83050892177c52e80eb0d2602ec04089fd02ae13ec28f8c3680cb0194084800f00ca055c2fc85f700da291427d84b70372050a02fc05f02c501b600089e700921cec4b940658512283c00089e7009225cc0d4802906020c144fe82b305620e8c0c4404b941e00044f3804912e606a40148301060a012c144806500de27f4158806d031328b4557869f0d2a03ac52e85d300be3354522406f809601244b985f90bee111c1808067030a01bc0c78a2d179e050c52283af18b5050e507800113ce01244b981a905f60c1426684cf171a2974699825711c901961808305056601ac15a404b941e00044f3804912e606a42fc85f70096)) (q (ReplayFast.packedGroup 6 0x6c62e825e80eb006c12f863918ba221200dc8a700f2221403a88a9003622ac136825a80f308d403ac8a900ea229c442884104be18ec00d814b11561ff4238807910ce086442a81d304de09f443b40759152229c42080ff0ffa044c171825f06a60c7c2f68231046e193c42a882b195a01d40e982f710ce057c310887702f60b0433185570506029431a88aa85072c1c3998aea81ff0c9c420825f046208dc3278855105601d402b886701fe2ab443b815f115605ec31a8ae304ff2d2c0c8806b159d097e40b8283046a210412f8329102e045432582e30df6015c320833906a221dc45588550bde074c45381470ffa224c5bd8abd10ce023c2968cf884bf205c14188a904fe22ac12f80550ff9097e12f881684ff205c13f8283910a0524453427f846a0a1443b827f05060b8c42083270c9e08dc1b8882b05fa33344338aad050f057c1608aea850b070c13f42838c6a229a13fc8170ffa097e0a388a6800321c40008b7a8037052440b8481085a21dc634885502961ff422a863b062a097c42081d30036219c13ecb65113d097e240842d10ee31a460b8af306c20cc444f825f10ce169411e82bf0996033c643812684bf328c5a3808300dd086623886390292205c0a587fd00f2219c10c887704be227a13dc5331556071e0e383d684bf0afc1a080c484330d7407982d9113e0c5439685a50ee61de43c086bf14ce16dc10c82b5105608ec0af82c504bd01e66018079112d09be60c80a71801006e5a38c03011e006c44b426d82961ff40a488170c72227c13680e910cd09b604e88970696328c5b18b4708720254037813d014e1574205839284cf052c3fe889f08a218e4238809d112e09962ba840b00990706579848106c217d408d8647046a1a6c65480ff1922022413381c084b708b442a42478a06091a01fc63d007d09662a28c32848f2e441d180690ed908762f4851d043a0082114c5cb1626110c1148bef0ce6158c2b0802719c60082114c247187100fe2f98c3b0e860cbc2d8843b0872151429f803f00920bf42cf86290ac6009a029c35305a23064079805702220bdc118823700ba014c630421b8ac20542103c77504d9081619a820717e208140a7409b812e026c00240df89b20e4406f85b483f307e42454207808e1b74466826e840b0f8413741f588de0ffa0ebc35d00be04ea0e1c32715f90476167811c83830d842408c871a3906b660b8b7b10e20004579419f87a6070420f418f8c6e15d20c4cb7115550606388841c82d707d40504165963a2a640d18b1082c3058459583a9166d05861da83af1645056e624860908be1fe208ec23f023905662a6863f1579055e19a8c7482ab14b43198abc80570bf45ba400f8c8a00aa000c001001d01de000807680df0004037406d800201b2032c00100c9018e000806280bf000402f404b8002012a024c001009100f6000803c8073000401c40278002009a091c0010b2900860008020800b000400240fd887204fa05bc46519c902d61a58b52816720441148b3f076a2a52040cc9d160e2bac0cf8a8480530674588401d963a2c1c0d08aea803714cc5f48aaa802b00745318ae3034e2bea006c4550d321cb2001c7790efe1afc3308a76800305943df8157001a056c0aa801b000208c411b82350f3e1e5c3cd80150f1e027c01480810f42057c00187a5069e02d4159864f0b961eec3e1863515422bac0918c9d01fa2b12040c0010c9e0004191802902b605540b287bf04fa08dc3cb82310f3e12c425584a302ae12d41b8834f06aa0d4c3d287c30f2602cc0bd808115662c1c0998c9d01fa2b52014c001046a00543c7879b046e1e5c118879f06d60db4014815f05ba1e82014c02916e6046c13d87928053055c132817b05a61e9200ac001046a1e6c11b879702ca1efc08c8327040a1f0c00a87a102be00a41b5836f16e60964040c6350f7500a600082350f3608dc3cb82310f3e00543d0815f064e055c00187a502c20d3c01483710b12096a001c15702aa05ec1608adc80030594000879f045e000c3cb4015865a036c0b58b4680071efc3d4831503ae062463487c30682070c3d287b705861ba2000c7a902ca00040c481d68003059410d87bf000208cc3d481d700061ebc60187a103861e945b287b28007075c3cd8aab016e1dca000c1d702ca1ea410d87970f7e082411c809d0f5e0cc408c84b10956128c0ab84b502b6005400085810b160604001808103e60d643d2817b162a2c341e48b08800305640c782bd058a0b0c00087a118e21e920c7c315031e2ee200ac1650436082411c8331035a056400a81550cf2081c3d2835901e62992103c7c30f2e1ea43df831505862ee4371878105461eda0c4c1890f7d063e37180b78f02082400a801b0aea02dc57987c2830305640aa8331040d05960b282370f52006c32487bb029605d43c741658302006c0c781650f261e3c13dc1470f7506063dd87a903ae052c3c7818106ba065c11c42778c7222c213ac67716f218a2018c031027d09ce2e38247056909c622f83bb086d09be19a861484d7158c3394065859e019203ac32300e900be1d8802e8003000464f41518c7e054208bc2cf022d099600089d484b700044f042598002279a112c34316c1083e18e82248417083c105424d85d2331a032c35700c9088e173824c84430d2c386404b8c86) (q (ReplayFast.packedGroup 6 0x42ae8575016a1e1c3c4878d014e196c35a86611832084c15487f305220a4c5ab87fa809f052c027885910921fbc31d82e118060254055c85100fe20ca027c14b0236013c00080ab10d61fc4198821902ee21b42fa836109022e1c0188ca5049207120bbc09d10c618ec22a846d04c902ae0a582e1012a02ac04c88028157052c40083150c7604f43f9800106c602ac0aec2330fd502ae1618214809f0cf40a58ced02ba21ac41a87f10c7602ac4368af3014e034c4318aab0ee61ac40278be281a7305c0768af3090217d408d846701a6022c226837d02c3127c02540ab83a611c4435863b067a15742ba80b50f0e1e243c680a70156196c35a86611832084c1b4800110ba05ec148862b16ae21920aec2e102ba05846018b4716c6252c21c8c87168e023c60182fd06c217c44588847113a16844114161867a052c3f6880303a6305c579800101c6029c170804b18ce190c28e8c7f0aae1fec2db821706122d5a0aec2e102c2252c000817701b62d1c5b1808f087210b40ae8b63087210b4000863905fe11c4527415d99da226c41e887303a6073c3c286a90eea079c0ae81ba82ef052c31c88010fda05dc3fc41618c7211c4676833d0296300c3f681d3000215742ba80b50f0e1e243c680a70156196c35a86611832084c1b487f302f60a44315820b086a10a209ec32b05c2046c1ac823f03621cbc0ec803c81331204170804b0b6614940b0409581b62d1c6178099012a10e4037813d19b204421c1c8a5054621d21bdc5dd06e7300c6648b46859711941654251842a0002044c11b0bea0d840528c6515e6022460b41ed88c617b418b809103da2aac3b9877d092a197c12842cf847a0d0c34483ec849b0d2423e41ed8a6602440f68aaa83d32fac1b940ef86b6172c16c80ef19cd06be053824c819318140f4400b85ee0332003c00b000e03ea044c0890191069e2b985850149069632282ce8347069c0d181a5035e29f20d1cb0f03462a5a0d3cb1b1506069c582437586ea234210dc2d90c41012623286490a9610642d58ad105ea153c10d804919660082091c92b07ce048c3164379869620ea00fc3290ad616c400f43778ca61e221bac15f119d0dce2628b1f07d5011619a846915b601121b7cc5f0e1607c21b6c27901a2336a1a0c23d0bde198c36b86190d920a6a0aac1ff03a61b0435e86ad0dca07ac0aa82a880f3192403c421586821ba206ec2c30429035e06b80dd00090dae2998aab18de1dea112cbb90dc61ac43628224868f11d45cf431f87022b5a129c253171d07c623a83bb081207c2011c11304f2105401142718d2209c218cc41517c610a4184c7250d6d0c1e37386ea85631d0c2d8832f18ae0b742b582370561073605381cc860b0c8c02b42598b5e0962167c3550b96015c1698bb085730ae438b4079865e16c43a182cf047e151429f8cbd007a01e200fc2b1003d099e10d863f02fa05fc21c855104ce16ac314856300410c0e240836115e22bca180c64316250b1e0ed82c685df0c44187891284bb0bbc12e411d8b62047217fc7350e6e1e043ba82a3106e2aac43d42fb8652089a176c2a30aea22f2174c81d0c72203a173c81d0c6a206a16bc6390fe90b5641c8639108d0b46436863510d50b2643e863510f50b1e1ab8bca838f14cc0e342bb900618d440042b98e060f5a158c2fd1979037e1ca80de84e317b413841ab881606aa133c63d04cd003e252800e852b0c3c14a42298c7e08a212cc64d04b108961b08224817711ec05d420b8bde082a157c93515562452154c31117710a9e0e98cc2854b01342ba417780a2039a0a7c40b110101160bb80450082053a150ca81052a243214fc8310c6a20ba137c34704dd0a5e2ae884a85070a0c2f4426f8696212a124c24904dd095e00b8a98835711bc36841a184ae2b1a0b2c4391825007600e8029805206940d58ae281ff059407f8a85034e2c1a0cec0a9034206ac0ce8b0a83432c640d08b00805300a457d429586360c64464428986760cf4425428588de0eec20583fe80b3163402c420d8816226a0b6c40b112905860b683030a9103fe07f8164805f2a3c017820d164100d60b080348507126c2da4245848a0ac2012c2ff194a009213ec45108a623620fec2db0ad616c400f81fd1a1109de205889c84df0094185426d88de102c006426184c218ec13b4261911618d444441f983f20f5a007c0490ac6003a013c63f004d0546185859917b9009e2b3815116aa10e462c85c90b8a09840138ce284cf15440244263819e07fa130c04914d107561ae81d50662086401881d700be01bc6558140806303b406a803084bf193c573425b83ae110c06a8ac284330cc414f405b85c6016a100cb770e5907ce3238b548327119c5c18cb915be025c06a806f03ad05ce0c984a7093616d43a440ff835e29fa03cc5210bd101d602f8be6809f155c633401b847a0a6a000c25f0036013c4558c1715e600043fe88a700f2052c442404f803617cc12f811b114e013c03c88850296099c3fe8855112621c45bd820106ba01b406a859903e5013e453801b04be01e4442814b0ffa224c433804f057e21dc60c818b02ad013e00d8079110a052c3fe8871019e224c433884106220d0403a83690dc61b943c086bd009e16dc0b9831104be098c0ff826102be21dc11d882b01e60d6416a82b480f3) (ReplayFast.packedGroup 6 0x1bec49340139a22001c0098113029600845c38017107e21944418875063a317411e88a30bda2e1c43a8af3014e19140528c910aae04e4429401780260084000846d182e03b40718b8715e612040a58113000e105400b802903e6191c00e81df18ca034407085b700f626e4214884510f6216438f823d06861a22014c85f1112034403d40218026052c01088a5110608c442981bb111d008600980210076000420a8231003a034403d88b110b21054068807b08da15d4014805f018621ea01dc14b000e217c44480d1007601ea010c14b000e1194687854b003e217c010884d0aea11c402f803b882a0002010c47108ca0d74000802910de3064079802080271fec0098c1701c6120400b8043000207cc323801d18ca16dc5ab803b0e3d010e00383370c86022200bc361182e12042fa811b08ca2d440dc83bf0195004e3fd8007002e010c60c823103be004c070864f00a5010e6878001100608c400e82ed0f0a00ee3ba872d1001005e00080070fe2007c2388415002e10b460c80f30872111401d8801001a1cb42d2807b080e1de40678715083a0dfc1f28083013e00dc16c81108077005c2168445087230642a5803b03be2f7c3708b590a8500ee00b842d08720d640798c190a960086021840702e216dc0104017809a01ac20382a30b7e1e143c387750cb62d5c0718063003a1cb401d88c1002e232201dc54b0076010a031c407000e0d74021852d0a960a84304880080430b641398183056e0ad40a6818d05ee03dc01085af1929017e06887850f1619f43898c1d0e32078c20f83b90916023c1bf840707c9005e3c2878d0eea19843968017118e0afc154403b85ea14ea003c007089e2d8c68840179176052c48b400781ea001c4498c03002e204c000846d00761cdc0a1848a80771dd467d403598062d1c6698d0716c610e406d832d05c20d7c0328caf006e028403e81db02d2090c03189d90bae18c200bcc03168e341c5b1843905c2092c00e835d01fa0504664805f17f616b406f80410bba18bc2ef8035002e209410f8b4e800f001c1258b25003a31a4003824b164a00741ae803b0102007c00082e1009a01ac20382a30b7e1e143c387750cb603e40ad8b5701c604ec09f8043015e110c21c84450a8e33fc05880d703ae04445df803707c9056e441814b0ff503e60a7820d029633b40ad87f90a661fb2040c007003e092c592801d0002020429e87f71a020136236804d00d5010e09f804301f101ae437814b0fe5007e401814b1115001e125800704620072003c099003e0b6c19180f514f6193c0008237169a015c5e182fd02ca168403587790e2a001c0678b6d1029001e66780070221007e0a980f505b6007c40d40f581ea06a409881b10292071c5a3808f02c209ec44041c78362052441c40f5836203d40a48888835306a40d8ca7b03b206c407a820b168e023c0988161029222244408839038e039a105c149111507660d481b181320c8c0a3864f00021fec4018057023e1fca07ac89301ea06a60988b24823f03940d840f585ba007e11b801e80cb036c1968119047e0d5c032812e81030b8419785f301ea0472035c92d1a1a22ca003c00719960204120806b01f5005e00b82571509005e00b8cdd15d5005e0d4801715f503d611f80f501ae047c16340ff968e300c6838cd301f503362d680fe807708fc0798033059a03d42168c19088602bc06b8111019a075c01d81be82cb320410581d918fd03fe2d980ff00c6029207cc13b027e2f7c49540439256010c0b2406581f20192105cb8d190103fe2d985ad0ba2082a040c0ff0e7e020210bc821054620c2109c76f1049082e0318c72840709c412641d9893e126c2e741cf8c9a0ac20e2c8450c6a211a0ddc471081a0a920b5c08f02ed05866018b2480f3212400e80bb046a02ec04c8078817720240a4884c81330c8c17080db04be347417e823709390216426863910b501e640481470fdd013e629808502d5013602682a280530a8c2df87870cb602ea00ec02902a600744244029803a013c426401d80f2013c42f82350039009608d8219066200c42168525004a049c185816104d1007603c804f10be007401481bb15e500a662e82d0803b01e4027885f0052120434d8b8715e6080c00e402980f221b403c804f10be00041a9864f05c632b411b82f7103e188442e827f0b7e05ec58b8099160e03042ec80288377077c5c38af30c66029410182e30096147411b8059103e05bc0dd401d83be191c171804b0a3a08dc40f816f003906ee244819c8133020403980fe80f301e404c807914ea01e40258c17020205a411c40bb88ae044c20a81710176109203cc153009e222c02781c5039e01e462b826080f30004130855d037601e4440886f06de21fa0e7c5750f161c6423884570242122c20687f6838b054c0e287f5112609820e2c7f51116250c60182e11126025400080db185e10e421681c5180624fc0e5c14f0915071639a87370f021dd415182af126506ee31982ca82ef0c4465b404f8296013c0bb884911261fba0bbc04f029605dc3f881ad10da219431c855d0aea1e1c3c4878d0cb61ad433081bb032e20d20ddc63908e20cf40e980b5014e306410982a900022174148829316ad06c62df82a303962d5a0bbcc571126052c3f68177007e200a0bbc1d311260cf40a584710c72)))) (q (q (ReplayFast.packedGroup 6 0xc04f83270c9e015402b8847014220da04fc1470fd9002e031800b100d018e0318003013e0c9c171800710ca193c11b8057155a20a41438874813f018c0058815028e1fea043cc8b0569018e001800b000e027c031825f046e0d3c02a80ab051e01540008d0b0166169439680eb010e1dcc3bc80cf0f021afc56f821700da119c43940b3903622c408f887a8157202c436885d0143047c00040638006002c3258c1f16f6081455e818b046e07742c38cd300fa018a04fc00108da027c001864f05c6002c003828f0106025c18b85ed0e5a021c075800d046e08c43b980d1080e2f0c3f487ef0ff2057c08a81d306922ac4575824f0929027e0018d0f01460ca432782e30016001c0418227046e2f0c679815f15d62a8416087f3012221ca04bc81b028e2002041c80b00cf051c3f8405d81a203aa001c0671072000c005806700ba222400380831105021e20783d88107020c0008aab0ef21c543b985ed08a610541ec880f10be04542d280f0810711b423988d680f7074c029403b881e10541dd83970075017602e8b7b011e21c4067800300ce002c441807b051d01d61eb86710499000e0338003110101b618b815f00d9019e03a800b00cd020612e81e680f7114c207838100f61cdc2458431085e067a03dc6ff0e26042203ac1490002000c005827d00ea0174003846d00f6202c40a80811036050c00640818c7a2dec0a18abd011e14b40fc407f86762ada03dc0030016204a03ac0031a0600040058d0b000e052440e8813101620542f7841500ea206c67d85a50a6600343b987790e2a03c420e82f10796182a03ac00b0006017408c85f308d20cd44388b7b18f603540438039094e0df4241406f997e1082001c00b000601ae41c80678292201a001c00300ce001c005846f1106217c035888880db0b04675406b801a1034147406783160172001c00b000e0524405831100ba062c40d8067045e202405c82e50006023c40a833d03a617b4188872d018a1dec3bf86ad02ee088c12a86df086a01ea001ccb908ce1e0c096800301aa0bdc17a82f9057e1d9c40687630009019e0a4800b00ba001c405818b10360c4467e815f058a000c047881506221cb4062877b05d632c2001c783102a033c2d280030e59018e059828e80bb002c5924053847a0b04337403b88e61c1c38e803b03e9010e2378a4e807704cc213402981e6337a009c14b10dd002e02e8013001600a45c3803b0086070443a885311060c6c0294043835a24a448d83170382010a02ec029000e2192021c94100a624e2014c013001600040e08c17170e00ec01080e315e6029c0d6846d003a1144021805d0052226c5b2887280bb02ac42c4053857e190c112403b98d2002a010c05f01a5002e009803b003a002c452883f10a615d42ae87890d6a016c441800106960c5c0108be319ee21d201dc00b0026017c0038015114a000441f88951146039c3b98781009a0e0a00ac05f06ba046c2f9887108d201b419a80d518f6076c0a8400b8026014c00a800b0076000400e805d00d60d64106820100c500ee009801502ae000460c8871019e002c029841508a200ec031c26f05460a5c0db400b802a014c005801300020d7402e404d885a03cc16c804d0872036433d812880bb0174205840d1119017602e847108a2122c006889b05fe05c421680f318320b642db8439176231e202ec007106a218c03f886a8017004c4388c1f0202002a00ac0630026014c000805b00be0074035805d082a222403d80cf002901760038909082a017c00e847100d601d400a80cf00f621140e9855d004202d467b887a802b101c02f8cb908ce001c3c1812b012e0bd403783bf02762994156806700ba04442f285e705ca00541094075803a01ac206884e80d711c4228800d054a2162031c18b0025017e65c800b01da01d4037400b86ba075c09f80d50062110c00540538002017c009841508da114413b848b0e6e1c4c029800d036a22c202fc01300be018c0c58001003a1054233806b00f6033c56f888a80d7016c4a240638326222a02fc001082a11bc65c8467000e0bbc0c5805f085a0134222801d10b60cf442388b1018a074c39685a5001a01ec12a877b0192101c356852d02d60fa202fc8b100a606f443e4053800e21b2026c42d01e6096a01dc7850e26065200bc6b1035d004e0098017170e013441f803b003a014c089814b112a21d4429888303a60d0c62e81ed1145014e3fd804d802e305c0718af3014e004c465803b003a01340a580d1000211b420a807b00863174014889a809b005c60b80e315e6029c00988cb000211b401487f8808711b401488808077005c6708b510085005e00b883f00261fec44a8091114a232c0b683bb0076228c0738533017d00ee00b87fb0296317444140178026232c01d804d000211b420a8053003a034403d8c5d1162083400b40538076004c4658231009b052c003801f1072217c440847104f219f439b81ca8077013400e803b00261fd43fc8c5d04da2002026c03b04621fd201dc363003e11c42f780130ff2001c1b187f111960004136840b077620040b8848b009a1cd460c80f30e0e0d1c0538649050a108c4e7402988160eec24587350e0e1c742008c9316ad008615f8214802f17bc068841500f60d4c089848b0e6a1cdc36d867d0e26078c20f83c7054a) (q (ReplayFast.packedGroup 6 0xa40048c5d101500be0148633056208d40048029046201e46878863026218cc017825f157a08dc1a7887116f6161c000881f10c2217406a8cd302f6103c072819101f62b4a017c00900cd00b611a8098805300a40168235038900b60178029005a002400e82e703c202640a382ba805f00a400482d08053015400c800914f6020a00cc0090c66324400e401183921c4c2d0806e8017146c1728187007a018415b4009801600641258c1f032e18cc55e82df0022122400482d5005200541178cfd02be058a014c00b0032065c004801105aa022c5bd808f10e2033c3198abd0a5a07242d0810302ae121c04280291832000402c84150076108415c88808053033c2d08489090e0ba40a4888100021054050401980220024130401180160c9c3198231091200241258057046e0b8c11a805b155a012c6878abd02ea307c1ca803903ba161c008801900fa0a3c00080a9032203ec0178a6b013600a42818831104e208407283810b7e2b62025c009049618cc14f804b059205cc173817b058227a403d81c4801701a4004800b003e2c9405a84870c66029416a822d02fe05f400080850b4210e4045842d01a2105402c84210b7e1c44362801b02b901a6004800b003e029431c8069110217bc242808b011b008c000400b811a02d411a8c5d0015023618b81e1016a0ca41188069049618cc02b823705c631746798bc3011a057c0a387ef01d61fca034c0b5001218cc6878553003e18e441c80b50012343c319854b0c260bd45928001003e17bc2a980b70b420c342328485090e092c052808b0226034420a84210e221c6c36d86850772049404783eb098a1fdc36e8069072e2b040f28ac8816b00241308009046a071411b823100120b8c18b863300960aec14f81d30226051c1738353195a0bdc10d82c90686039c1608341116102ce16c803d18a9029616b88028117220c31c88a480b321f431c886e8097216c31a88588063046c1988ca5043200c41244029907e057c4144009805202cc0258259016618cc6488b870332012c28e8029019602942b08c6509fa12040e0811b06aa17d41258489046a31dc6438af3194a0b8c0048019011608dc02c81a701c205bc2cd819d015211340d0846b0246209403e8b3315260ebc59e40b380520d5437d80b30052206c02a831b005208d4403800f0c661fa40898237046202245e1880901ce2032059c02900aa051c08a8029001e08d4319809700160c6c11b823101122f0c3f780e70fe5026e403815f1009023640a8807100a203440980d90fd102262e582d306aa069402b8c850d0500a631980290112023463280a50b6e155c60b8af301c6029c0008049016502360448029004e08a40248001029e02ec407808d10dd022601480890c66012464882290512000413382ab0912052c05f40898052009c133822901760524035880d164a00ee5ee85a1019100a6319824b005208bc000803b18ca029460b8af30b6e155c11980e3014e022419b80210166122423680b4807718cc1258029045e122424382e50a42000405d8b2501720a3c07a888901ee21bc646830106b6172c077888301a610e422285e90b4a02f40c2880f007602b41cb8881157632e404d857116b20faa07bc0f501761224000808d101d034e5c48597094e0a0a05ec2b7056604145ca81d0805318cc01480bd15361dc4592809d047102f601480f70912000431980bd192231940528021182e2bcc2db85570fd6038c05380d2817b00041258633164a33f44378467013a02f4160806b02be0a3c11c8c590b2e203c0728397159a041c57240f7829203f401080f68053000431980f90052122459287eb182e2bcc6488c65014a038c05385b70aae03f4069c86f08da034c42640fd8c76052c400401b8582006a07cc0010c66323418085cb0ee20b64135894b0ac2110c10e85a1051e03e40a488810076220a07cc80f01ef18ec40d40f190f618ec4374029849600a4078886f01eb18ec0a4881a81e333f4244824b0c6603c41168b55087202f4035815f082602a205ecbeb017a04a2078ccfd058212241258633017603c467e817b02e6104c58040f1847233f4244863301ea0524078884c81eb08e467e84890c662024078c17b0bce0cc407a80f103f6043409340f5866209d421c810d025503c620980a91616043c53c4029823217d43198c9100960d8460b849f060600a41858331047103b611e81d302be05ec16089d31691036618b815f01b101ee18b807a81d7074c14c40e782be074c2f68343047a0b0459685fd1691034e11e82c101a60a6a06fcc8f0499036611e82c106d901a65cb862f00d204ea05fc46d003a305c0718af3014e02942ab8c650b6e034c37588b9118a22f40e983bb017d034e36586cd0cba1c9465a40cb848e3192064c2bf061e2dec438808f019e0552046c0ad011902fe0528af30aae073205ac63b0169023623680e5068a1a2c147865b072e023429440b586ca02d41cb842b182a100a05ac947124a0a9c48c40b3829e11b405987230cba06ac2018397127502ce236842b16ae0e5c49e403b882a00ec1c08180815710541dd846d0bde1b64384871f082a07c41cb861919350286210828f0e2e0e0409b4093812601fa04fc22d000501fe1878a508087114c0214063861e01fa007c49b001d002e04f88068007018c41f80630016) (ReplayFast.packedGroup 6 0x1bac2d086c710e21af4131402180160d5c5ee8bd5007216bc29f8565031a14642e680b300560e74284401b845a002a00cc003115a000c0058027115d004e18380628017000c42b800b002600b400840138026006c1708c03168e02540478c89003a006200fcca10c0d00760018887115e2264421863706d5006e001800b10d1004e001800b0026004400c82e11032221c43c80e50036210c4508b47180603fc047889906d60d9c1c7831f051d006e001881901ca11e404e88991142105402a40199126001a009c1c30016004419680db025e04742d080070026000c44388af11420c5431b845b00a2181a009c32d01b60b6411f8bad023229b45a38c03009d004600188688017000c42b800300320cf40058011003622bc00186370aea1e143ba80128037000c12585f500422e1c60b848106c2190c44c887901c6319411e82bf0b6e00c4450829d1086169410386c68033000c008805b110d004e39688a08017000c42b8003002222b462e88870006307c1258bdd17aa00e40cb85a10b5e2ed429f884300160062008c0031032000c00d80110026228442b88af0c6e03a200dc00300220cfc23c811500260c6c2f688a110ae006c31980b9015a007444c809d1086074c012887905b20d6c2e58211026a0d9c2e582d91572108c00f4025822a0c6c2f6823d05e60d1200fc2d904d62e2455a401d800602b4319841508f204541dd805502160394384887906ce0b642e586731572155c21184048037000c22d8415067e11e408a831b0bda1cb43b9877f0d0e1b6c330807f105a0b94056824d07760d14071889910f202741ad85cb010e210a008c00300260c6c2fd824b001a0c9c11a864f04be0b8c02b823706722ab40b9801111a6236c46888d5119e0dd42d282c113ae03b2008c24b064e2ab408a800310ae22842d280108027000c42b8003115a000c009824b1032045400d88af0bde2f745ea8039032e16bc29f80451086002c43c80e50b7e0afc167400b86c6002c11c401b8006056431f8843039216841148019819221e2009c00d000e0c9c5bd88710c9a08dc525808f019e2af402b852d0026000c471890b03de2482009c871064e193402b81c9018e17cc08c8b7b157a07dc1858339046e343c5258cd30322000c43883270c9a015c5bd8a4b157a14b4067808f046e004c46888d503de233a009c64d0392168452583270496307c11b816f00ae0454008c003108621e4416831701d9003600188868013000c4574007915a000e004809f00060024008814b000e0064009801d0fde15d43c287750e5a1fea001c019002600740048003013a0034429826d10a100360048003013a001c00c8455000211b40068265112900360098009000e0064074801c800f0064009801d0022002400180010296001c401809d114a09dc006401980220024001800108da052c00c801b1a2220043f783330a7609943fc401b80320024001800108da02740cb8d0310b2099444d401980220024001814b000e22c40cb8802802700440048003000211b40a48363000e051405d881d013a340c13288128023006c0048003046a00440048001002604840a2803b0039004e0088013003600240018121003a051404b81fd0105004e0048003046a004400480030002115c09080071112007c0a28649110605f40bf80d1082a10e42d08421085a1c4464c801280230024001823500221fd40048003004a0754441809d0002001c445880f022a047c437814f003100960048003013a00042368455000e222c44082651099006600480030002220c20a809d11020cc423684550bda0034245885f0e6a1cdc06d8b470db61dd4097808f0b4233041e286028023002400c87f50052222400480108037002404f4011832e000a003c0090036001c11680090036001c0088029003a00040a2809d1126190c01288130286252c2368009102a206c20a85ed00860eec39a86db082628e2012c01b0052004400e80090002051406d8c2f08720c044498007013a11b403c814911022224441886f082a039402a401b802200a400480250036000c00881d5003900963f8814b10bd006e008802910be05244054011804a0044014800900062e1c3218c6904ce0a5411987eb0036052c16287f3044a1fba00dc011001200a40128003170e2bcc63382330fd6190c63285b704ce00d42ab8c690002029c437801b00770174441401b917e006c0bd8cf4801b11b4004800c806b20040a58888804b00440148b248023009400880090292000c40a8267013a206c1368812802300a4000846d0012000c04e893f029e220c20a800d0916222439b863d002100961b08481049617d4004800303aa0092017c3550c8a1cf2014c009003308d400140098032002401480350a7a224c052808b0002052c01480a5022634444458881015621fa00cc02904c20026004802f003200ec01f880a807700ec00c80f4807700640178029101d00be01781310052098401a8893164900d6014800910be18e4436402f805200d4000802f007e08b402584150076002403c84730262052401e88891102015608a8202806b00bc01f8131005200246208149164a01ac01e8b471112220401a808f0a6601e4000803b00e9012e01488a30c76220a01ec02902c100ee01480e301ca045c078402f805200240a4885e805318cc01482b1005e))) (q (ReplayFast.packedGroup 5 0x2e945a080130d4e306416c835901e6005a00ac00908f617bc00f852d0a66001c324874300220234012400f80360084007802708c2005400485ef069a05141718235003e028c0488231006a074c0168533000e0bec009402d8c9e08dc00f831d02262e3c018823b019e00b41588323000e0a042d0860a805b006400f8011005a057c1078a9e806f08bc00c402f8466006200ac021002a0d2400d800f004e1184089814514f600bc008830d06520c94003801f0bda024429981d30062094c305400f801e005601482310289003e01b80110412005402480070bda190c0108145046a08dc007801f0032022403d8002806f005453d8144802b051400a82090069005600d8021028a343c0038009046a00a4327801500220c1401b8002802b00a400f864f046e00640e9832105c617bc0298003069e015c17b80ad06f2088435b85b70d1e037a009c007002608d40e7801f1a1e0ca432680030022002c0518039046e006467982c102be0b8c54f4013801a000c324800b00760af40098c570596007c012838d004e028c01c801507020d9c553403b801a1924005801b007a004411e803b045a05fc13380290b42002401280d103fe1aec362823300320a6c2df800080770094006800b007a004400d845d01a200ec2d081ff0d861c145b680008077006c01e801101a2007c32480b7004e028c01c80d900320b9454e89df007500f63248c5705960b8400f8025004e028c01c838d007700541c08aa4800b01dc122800480570c5c01581248073009c048801a806f066c0004035846200a2018c31d0d5e07aa016c071163e01cc06081a280571a0433f86ad0d7e0202001c00310f100a60018856804f000c44c402580062282010c0031031007e00188428037000c3ff4019800620b200ac0031121004e001888710f20afc434400b8002002c009801506a22d8c11582db169a10e4010837b0281005600180130016019417080150032006c5a38c0316c610e4227802106ba05045eb8bfb06e601042d080cd0bbe08bc10f8a6b11ee23c46068907062a007a010c01b00262d1c6018d0719a60b84005806501b632bc01b822f00f9006600380159126004e008800b0462000c0068015002618dc3198019001621e4457822d18d208bc62c8843103220b42db80e50dd61b1c35e806d0b4a2282009c0030032003400a831b001621e411e82bf0036210c010889900be20640728bd3115e190c62c85b70025008619d81888033003400a800b003218dc0018a9b115d0066001800b045e01340068a9b11ba005441682c5018a228200ac003115a003400c800b0042006c00a8003103221e407285bf17ba) (q (ReplayFast.packedGroup 4 0x4c001822d001a18dc19d83130b7a00a2003c007045a00a2003caf3014e305c071800d0006319c32185570466319400c85b701b90016007800500020ccc2a6864901862e2a002c005001a00040078007027a004400a80090c6e08b411980290126006200acb87001d001611a8001801e00146348029170e000c1a1800108ea0d8432184810c5a16dc6338557003e305c57980e3014e0c640124005803e003c00d80090bde11ec00a835d0462003400b82d9045e0064000842d1832009421c8445016202bc22e801d00220b140af80d1004600ac013808f03d22afc10f8167008e001200ec0f305b200cc65380d7022206cc0df4017802a08c40068003002e0b0c01b401780120054118800d0026006c001801f063a18dc12840158036007c18e800f022600a400a8027002e0d4c62e82e30c9e0dc40038153046e0bdc00880190436000c13f817b0582039c5834017801200a41a5801f03a611ec2f7800d003a000c00986370aea1e143c686570cc20da4146828b002d0076004834b03a617bc00e823b05ee195c29d8785031e001a00ec2d901e60d640e9800908f6318415a81790b6e005e2ae834b06ee189a00ac00900520d2c00f81d30bde003c00d83c108c202440518015002e0b8c0164017801200a41a585ef003e0c74089800d003a) (ReplayFast.packedGroup 1 0x16000411a8001000a00340018007058600ba003c01b001e000400280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21525 : (runProg 6 (evenMask 217) (s21525,get4 s21525 0) p21525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h76 h80 h88 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4766 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1137 88),Z6500,(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u39 Z2001 39),Z3176⟩,⟨⟨(R u1 Z195 1),(R (R Z4850 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z6833,Z1356,Z1356⟩,(R u109 Z2424 109),Z3455⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5381 u100 100),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1492 93),Z7580,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2614 113),Z3674⟩,⟨⟨Z962,Z6072,Z962,Z962⟩,Z1723,(R u120 (R u88 Z2879 88) 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4787 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1181 88),Z6572,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R Z2159 u44 44),Z3233⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z4884 u8 8) u72 72) u106 106) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1385,Z6958,Z1385,Z1385⟩,(R u113 Z2509 113),Z3503⟩,⟨⟨Z671,(R Z5527 u112 112),Z671,Z671⟩,⟨(R u29 Z1510 29),Z7733,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u124 (R u120 Z2672 120) 124),Z3719⟩,⟨⟨Z993,Z6164,Z993,Z993⟩,(R (R Z1815 u100 100) u107 107),Z2946,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4807 u8 8) u72 72) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z6664,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2317 109),Z3294⟩,⟨⟨(R u1 Z408 1),Z5113,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,Z7206,Z1415,Z1415⟩,(R u49 Z2526 49),Z3568⟩,⟨⟨(R Z774 u80 80),(R Z5736 u106 106),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),Z7810,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2764 120),Z3767⟩,⟨⟨(R u88 Z1027 88),Z6256,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z1924,(R Z3021 u60 60),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4828 u8 8) u72 72) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,Z6734,Z1330,Z1330⟩,(R u45 Z2338 45),Z3339⟩,⟨⟨(R Z510 u106 106),Z5318,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z7495,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,(R u49 Z2576 49),Z3613⟩,⟨⟨Z906,Z5988,Z906,Z906⟩,(R u93 Z1595 93),(R u120 Z2815 120),Z3848⟩,⟨⟨Z1095,Z6380,Z1095,Z1095⟩,Z1969,(R u124 (R u108 Z3094 108) 124),(R Z4584 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4770 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,Z6520,Z1148,Z1148⟩,(R u39 Z2031 39),Z3182⟩,⟨⟨(R u65 Z232 65),(R (R Z4857 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1360,Z6847,Z1360,Z1360⟩,(R u16 Z2455 16),Z3462⟩,⟨⟨(R u76 Z605 76),Z5417,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1498 93),Z7596,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2626,Z3682⟩,⟨⟨Z972,Z6092,Z972,Z972⟩,Z1735,(R u120 (R u88 Z2884 88) 120),Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4792 u8 8) u72 72) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z6592,Z1200,Z1200⟩,(R Z2212 u44 44),Z3258⟩,⟨⟨(R u39 Z315 39),(R (R (R Z4892 u8 8) u72 72) u107 107),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1395,Z7010,Z1395,Z1395⟩,(R u113 Z2513 113),Z3528⟩,⟨⟨(R Z719 u80 80),(R Z5570 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1530 93),Z7747,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2720 113),Z3735⟩,⟨⟨Z1003,Z6192,Z1003,Z1003⟩,Z1822,(R Z2970 u60 60),(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4813 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,Z6680,Z1304,Z1304⟩,(R u109 Z2323 109),(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u65 Z446 65),Z5146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1438 u12 12) u60 60),Z7260,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u49 Z2531 49),Z3575⟩,⟨⟨(R u16 Z787 16),(R Z5760 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1567 29),Z7846,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 Z2773 120),Z3795⟩,⟨⟨Z1031,Z6276,Z1031,Z1031⟩,Z1936,(R u124 Z3030 124),Z4253⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4833 u8 8) u72 72) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1341,Z6770,Z1341,Z1341⟩,(R u109 Z2365 109),Z3359⟩,⟨⟨(R Z534 u12 12),(R Z5353 u100 100),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1473 29),Z7516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2586 49),Z3619⟩,⟨⟨Z924,Z6008,Z924,Z924⟩,(R Z1628 u24 24),Z2828,Z3856⟩,⟨⟨(R Z1117 u24 24),Z6407,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1974,(R u124 Z3100 124),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4774 u8 8) u72 72) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1169 u24 24),Z6536,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z2056 u8 8) u56 56),Z3207⟩,⟨⟨Z267,(R (R (R (R Z4863 u8 8) u72 72) u100 100) u112 112),Z267,Z267⟩,⟨Z1368,Z6858,Z1368,Z1368⟩,(R u49 Z2492 49),Z3467⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5441,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1502 29),Z7622,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2651 u56 56),Z3707⟩,⟨⟨Z983,Z6128,Z983,Z983⟩,(R Z1761 u100 100),(R u49 Z2895 49),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4798 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z6612,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,(R u45 Z2303 45),Z3263⟩,⟨⟨Z343,(R (R Z4903 u8 8) u72 72),Z343,Z343⟩,⟨Z1407,Z7089,Z1407,Z1407⟩,(R u113 Z2517 113),Z3536⟩,⟨⟨Z724,(R Z5618 u106 106),Z724,Z724⟩,⟨(R u93 Z1534 93),Z7771,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2743,Z3741⟩,⟨⟨(R u88 Z1016 88),Z6216,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1830,(R u124 Z2985 124),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4817 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1315,Z6684,Z1315,Z1315⟩,(R u45 Z2330 45),Z3318⟩,⟨⟨Z478,(R Z5217 u112 112),Z478,Z478⟩,⟨(R u76 Z1445 76),Z7323,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u113 Z2552 113),Z3582⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5922,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u93 Z1581 93),Z2778,Z3811⟩,⟨⟨Z1039,Z6292,Z1039,Z1039⟩,Z1943,(R u124 Z3079 124),Z4280⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4839 u8 8) u72 72) u100 100),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1345,Z6800,Z1345,Z1345⟩,(R u45 Z2385 45),Z3413⟩,⟨⟨(R u76 Z543 76),(R Z5358 u112 112),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1480 29),Z7540,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u49 Z2590 49),Z3635⟩,⟨⟨Z931,Z6024,Z931,Z931⟩,(R Z1655 u80 80),(R u120 Z2869 120),Z3868⟩,⟨⟨(R u88 Z1122 88),Z6420,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u39 Z1983 39),(R u45 (R u29 Z3124 29) 45),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4779 u8 8) u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1173 u24 24),Z6556,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z2133 u106 106) u107 107),Z3216⟩,⟨⟨Z290,(R (R (R Z4871 u8 8) u72 72) u112 112),Z290,Z290⟩,⟨Z1381,Z6873,Z1381,Z1381⟩,(R u49 Z2505 49),Z3493⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5471 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z7706,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u124 (R u120 Z2659 120) 124),Z3713⟩,⟨⟨Z988,Z6148,Z988,Z988⟩,Z1789,(R u113 Z2928 113),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4802 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z6625,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,(R u109 Z2313 109),Z3274⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5090,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,Z7126,Z1411,Z1411⟩,Z2522,Z3543⟩,⟨⟨Z768,(R Z5691 u106 106),Z768,Z768⟩,⟨Z1553,Z7789,Z1553,Z1553⟩,(R Z2757 u56 56),Z3761⟩,⟨⟨(R u88 Z1022 88),Z6231,(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z1871,Z3011,(R (R (R Z4028 u8 8) u72 72) u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4824 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z6700,Z1323,Z1323⟩,(R u45 Z2334 45),Z3326⟩,⟨⟨(R u76 Z496 76),(R Z5278 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z7360,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,(R u113 Z2556 113),Z3593⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5964,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u93 Z1591 93),(R u39 Z2801 39),Z3830⟩,⟨⟨(R u93 Z1077 93),Z6359,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1950,(R u124 (R u108 Z3086 108) 124),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R Z4844 u8 8) u72 72) u112 112),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1351,Z6810,Z1351,Z1351⟩,(R u45 Z2395 45),Z3427⟩,⟨⟨Z555,(R Z5373 u100 100),Z555,Z555⟩,⟨(R u93 Z1486 93),Z7545,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2604 113),Z3647⟩,⟨⟨Z936,Z6052,Z936,Z936⟩,(R u113 (R u65 Z1701 65) 113),(R u120 Z2874 120),Z3876⟩,⟨⟨(R u88 Z1132 88),Z6440,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u39 Z1994 39),(R u109 (R u93 Z3151 93) 109),(R (R Z4759 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4767 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1138,Z6504,Z1138,Z1138⟩,(R u39 Z2002 39),Z3179⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1357,Z6834,Z1357,Z1357⟩,(R (R (R Z2433 u103 103) u107 107) u112 112),Z3456⟩,⟨⟨(R u76 Z599 76),(R Z5383 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1493 93),Z7582,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2615 113),Z3675⟩,⟨⟨Z967,Z6080,Z967,Z967⟩,Z1729,(R u120 Z2880 120),Z3881⟩⟩,⟨⟨⟨Z35,(R (R Z4788 u8 8) u72 72),Z35,Z35⟩,⟨(R u88 Z1184 88),Z6580,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2209,Z3234⟩,⟨⟨(R Z297 u72 72),(R (R (R Z4887 u8 8) u72 72) u106 106),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1388,Z6963,Z1388,Z1388⟩,(R u113 Z2510 113),Z3505⟩,⟨⟨(R u16 Z682 16),Z5531,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),Z7740,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2682 49),Z3721⟩,⟨⟨Z997,Z6168,Z997,Z997⟩,(R (R Z1817 u103 103) u107 107),Z2952,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4808 u8 8) u72 72) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z6668,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2318 109),(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z429,Z5118,Z429,Z429⟩,⟨Z1418,Z7207,Z1418,Z1418⟩,(R u49 Z2528 49),Z3569⟩,⟨⟨Z776,(R Z5742 u107 107),Z776,Z776⟩,⟨(R u29 Z1564 29),Z7811,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2768,Z3774⟩,⟨⟨(R u88 Z1028 88),Z6260,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z1925,(R Z3023 u60 60),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4829 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1333,Z6737,Z1333,Z1333⟩,(R u45 Z2339 45),Z3351⟩,⟨⟨Z512,(R Z5335 u112 112),Z512,Z512⟩,⟨(R u124 (R u76 Z1458 76) 124),Z7500,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,(R u49 Z2577 49),Z3614⟩,⟨⟨Z907,Z5992,Z907,Z907⟩,Z1606,(R u120 Z2818 120),Z3850⟩,⟨⟨Z1101,Z6388,Z1101,Z1101⟩,Z1971,(R u124 (R u108 Z3095 108) 124),(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4771 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,Z6524,Z1160,Z1160⟩,(R u39 Z2032 39),Z3183⟩,⟨⟨(R u65 Z233 65),(R (R Z4858 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1362,Z6848,Z1362,Z1362⟩,(R Z2456 u44 44),Z3463⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z5426 u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1499 93),Z7606,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2628,Z3684⟩,⟨⟨Z979,Z6096,Z979,Z979⟩,Z1736,(R u120 (R u88 Z2885 88) 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4793 u8 8) u72 72) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1229 88),Z6596,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R Z2214 u44 44),Z3259⟩,⟨⟨(R u39 Z319 39),(R (R (R Z4893 u8 8) u72 72) u107 107),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1396,Z7029,Z1396,Z1396⟩,(R u113 Z2514 113),Z3530⟩,⟨⟨(R Z720 u80 80),Z5606,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z7758,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2731,Z3737⟩,⟨⟨Z1004,Z6200,Z1004,Z1004⟩,Z1824,(R u124 Z2973 124),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4814 u8 8) u72 72),Z88,Z88⟩,⟨Z1307,Z6681,Z1307,Z1307⟩,(R u109 Z2325 109),(R u124 Z3303 124)⟩,⟨⟨(R u65 Z447 65),(R Z5158 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1439 u12 12) u60 60),Z7285,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u49 Z2532 49),Z3577⟩,⟨⟨(R u16 Z793 16),(R Z5800 u106 106),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1568 29),Z7848,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u120 Z2774 120),Z3797⟩,⟨⟨(R u88 Z1032 88),Z6280,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z1937,(R u124 Z3032 124),(R Z4275 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4836 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1342,Z6793,Z1342,Z1342⟩,(R (R Z2381 u106 106) u112 112),Z3372⟩,⟨⟨(R Z536 u12 12),Z5354,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),Z7521,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2587 49),Z3620⟩,⟨⟨Z925,Z6012,Z925,Z925⟩,(R u88 Z1637 88),Z2831,Z3857⟩,⟨⟨(R Z1119 u24 24),Z6408,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1975,Z3105,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4775 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1170 u24 24),Z6540,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z3208⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4866 u8 8) u72 72) u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1369,Z6860,Z1369,Z1369⟩,(R u49 Z2496 49),Z3488⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5442,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z7625,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2652 u60 60),Z3708⟩,⟨⟨Z984,Z6132,Z984,Z984⟩,(R (R Z1762 u100 100) u106 106),Z2916,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4799 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z6616,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R u45 Z2306 45),Z3264⟩,⟨⟨(R Z347 u72 72),Z5058,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,Z7106,Z1408,Z1408⟩,(R u113 Z2518 113),Z3538⟩,⟨⟨(R u16 Z729 16),Z5654,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1535 93),Z7773,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2754,Z3756⟩,⟨⟨Z1018,Z6220,Z1018,Z1018⟩,Z1831,(R u124 Z2987 124),(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4819 u8 8) u72 72) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1317,Z6688,Z1317,Z1317⟩,(R u45 Z2331 45),Z3319⟩,⟨⟨(R Z480 u12 12),(R Z5230 u112 112),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u124 Z1446 124),Z7324,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2553 113),Z3585⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5942,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u93 Z1582 93),Z2780,Z3813⟩,⟨⟨(R u29 Z1044 29),Z6351,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1946,(R u124 Z3080 124),(R Z4293 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4840 u8 8) u72 72),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1347,Z6805,Z1347,Z1347⟩,(R u45 Z2386 45),Z3418⟩,⟨⟨(R u76 Z544 76),Z5361,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1483 29),Z7542,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2591 49),Z3639⟩,⟨⟨Z932,Z6028,Z932,Z932⟩,(R u49 (R u1 Z1669 1) 49),(R u120 (R u88 Z2870 88) 120),Z3873⟩,⟨⟨(R u88 Z1124 88),Z6428,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u39 Z1984 39),(R u109 (R u93 Z3141 93) 109),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4782 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1175 88),Z6560,(R u88 Z1175 88),(R u88 Z1175 88)⟩,Z2156,Z3228⟩,⟨⟨Z291,(R (R Z4874 u8 8) u72 72),Z291,Z291⟩,⟨Z1382,Z6876,Z1382,Z1382⟩,(R u113 Z2506 113),Z3495⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5492 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z7718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u124 Z2663 124),Z3715⟩,⟨⟨Z989,Z6152,Z989,Z989⟩,(R (R (R Z1812 u100 100) u103 103) u107 107),(R u113 Z2933 113),(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4803 u8 8) u72 72) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z6628,Z1254,Z1254⟩,(R u109 Z2314 109),Z3280⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5100,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1412,Z7137,Z1412,Z1412⟩,(R u49 Z2523 49),Z3563⟩,⟨⟨(R Z771 u80 80),(R Z5708 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),Z7803,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2758 u56 56),Z3762⟩,⟨⟨Z1024,Z6232,Z1024,Z1024⟩,(R u45 (R u39 Z1873 39) 45),Z3012,(R (R (R Z4030 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4825 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,Z6704,Z1327,Z1327⟩,(R u45 Z2335 45),Z3333⟩,⟨⟨(R u76 Z497 76),(R (R Z5293 u106 106) u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1451 76),Z7390,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u113 Z2557 113),Z3594⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u93 Z1592 93),(R u39 Z2803 39),Z3837⟩,⟨⟨(R u93 Z1082 93),Z6360,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1962,(R u124 (R u108 Z3088 108) 124),Z4548⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4847 u8 8) u72 72),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1353,Z6812,Z1353,Z1353⟩,(R u45 (R u39 Z2396 39) 45),Z3451⟩,⟨⟨(R Z564 u107 107),(R (R Z5375 u100 100) u106 106),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1488 93),Z7556,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2605 113),Z3649⟩,⟨⟨Z941,Z6060,Z941,Z941⟩,(R u113 (R u65 Z1704 65) 113),(R u120 (R u88 Z2875 88) 120),Z3877⟩,⟨⟨(R u88 Z1133 88),Z6444,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u39 Z1996 39),Z3158,(R (R (R Z4761 u8 8) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4768 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z6512,Z1140,Z1140⟩,(R u39 Z2003 39),Z3180⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4853 u8 8) u72 72) u107 107),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1358,Z6838,Z1358,Z1358⟩,(R u16 Z2445 16),Z3458⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5410 u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1495 93),Z7583,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨Z970,Z6084,Z970,Z970⟩,Z1730,(R u120 (R u88 Z2881 88) 120),Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,Z6584,Z1190,Z1190⟩,(R Z2210 u44 44),Z3235⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4888 u8 8) u72 72) u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1391,Z6982,Z1391,Z1391⟩,(R u113 Z2511 113),Z3506⟩,⟨⟨Z696,(R Z5549 u100 100),Z696,Z696⟩,⟨(R u93 Z1528 93),Z7742,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2708 113),Z3722⟩,⟨⟨Z998,Z6180,Z998,Z998⟩,Z1819,Z2965,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4811 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z6672,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u109 Z2319 109),(R u124 Z3297 124)⟩,⟨⟨(R u65 Z434 65),Z5129,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1424,Z7214,Z1424,Z1424⟩,(R u49 Z2529 49),Z3572⟩,⟨⟨(R u16 Z780 16),Z5752,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1565 29),Z7835,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u120 Z2771 120),Z3793⟩,⟨⟨Z1029,Z6264,Z1029,Z1029⟩,Z1930,(R u124 Z3026 124),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,Z6742,Z1335,Z1335⟩,(R u109 Z2363 109),Z3352⟩,⟨⟨Z531,(R Z5342 u100 100),Z531,Z531⟩,⟨(R u124 (R u76 Z1459 76) 124),Z7513,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,(R u49 Z2578 49),Z3615⟩,⟨⟨Z920,Z5996,Z920,Z920⟩,(R u16 Z1616 16),(R u120 Z2820 120),Z3854⟩,⟨⟨Z1114,Z6392,Z1114,Z1114⟩,Z1972,(R u124 (R u108 Z3097 108) 124),(R Z4692 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4772 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1165,Z6528,Z1165,Z1165⟩,(R u39 Z2035 39),Z3205⟩,⟨⟨Z244,(R (R (R Z4859 u8 8) u72 72) u100 100),Z244,Z244⟩,⟨Z1364,Z6855,Z1364,Z1364⟩,(R u49 Z2490 49),Z3464⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z5432,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1500,Z7611,Z1500,Z1500⟩,(R (R Z2649 u56 56) u60 60),Z3688⟩,⟨⟨Z980,Z6100,Z980,Z980⟩,(R (R Z1759 u100 100) u106 106),(R u120 (R u88 Z2886 88) 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4794 u8 8) u72 72) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z6600,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,(R u45 Z2299 45),Z3260⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4896 u8 8) u72 72) u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1402,Z7084,Z1402,Z1402⟩,(R u113 Z2515 113),Z3531⟩,⟨⟨(R Z721 u80 80),(R (R Z5611 u100 100) u107 107),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z7761,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2734,Z3738⟩,⟨⟨Z1005,Z6204,Z1005,Z1005⟩,Z1825,(R u124 Z2976 124),(R (R (R Z4012 u8 8) u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4815 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1309,Z6682,Z1309,Z1309⟩,(R u109 Z2328 109),(R u120 Z3305 120)⟩,⟨⟨Z455,Z5196,Z455,Z455⟩,⟨(R u76 Z1442 76),Z7311,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u113 Z2550 113),Z3578⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5874,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u29 Z1569 29),(R u120 Z2775 120),Z3799⟩,⟨⟨(R u88 Z1033 88),Z6288,(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z1940,(R u124 Z3034 124),(R Z4276 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4837 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1343,Z6795,Z1343,Z1343⟩,(R u45 Z2383 45),Z3373⟩,⟨⟨(R u76 Z539 76),(R Z5356 u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1475 29),Z7523,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2588 49),Z3632⟩,⟨⟨Z927,Z6016,Z927,Z927⟩,(R u88 Z1643 88),(R Z2839 u103 103),Z3861⟩,⟨⟨Z1120,Z6412,Z1120,Z1120⟩,Z1976,(R u45 (R u29 Z3115 29) 45),(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1171 u24 24),Z6548,(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u45 Z2084 45),Z3209⟩,⟨⟨Z281,(R (R (R Z4869 u8 8) u72 72) u106 106),Z281,Z281⟩,⟨Z1370,Z6862,Z1370,Z1370⟩,(R u49 Z2498 49),Z3489⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5443,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),Z7626,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R (R Z2653 u56 56) u60 60),Z3710⟩,⟨⟨Z985,Z6136,Z985,Z985⟩,(R Z1763 u106 106),(R u113 Z2921 113),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4800 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z6620,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,(R u45 Z2308 45),Z3267⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5075,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,Z7119,Z1409,Z1409⟩,(R u113 Z2519 113),Z3540⟩,⟨⟨Z750,Z5661,Z750,Z750⟩,⟨(R u93 Z1536 93),Z7775,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2755 u56 56),Z3758⟩,⟨⟨(R u88 Z1020 88),Z6224,(R u88 Z1020 88),(R u88 Z1020 88)⟩,Z1834,(R Z2997 u106 106),(R (R (R Z4024 u8 8) u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4820 u8 8) u72 72) u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1321,Z6692,Z1321,Z1321⟩,(R u45 Z2332 45),Z3320⟩,⟨⟨(R u76 Z486 76),(R Z5253 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1447 76),Z7331,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u113 Z2554 113),Z3589⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5956,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u93 Z1583 93),Z2785,Z3818⟩,⟨⟨(R u93 Z1070 93),Z6352,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1947,(R u124 (R u108 Z3081 108) 124),Z4305⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4842 u8 8) u72 72) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1348,Z6807,Z1348,Z1348⟩,(R u45 (R u39 Z2393 39) 45),Z3422⟩,⟨⟨(R u76 Z546 76),(R Z5363 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),Z7543,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2602 113),Z3641⟩,⟨⟨Z933,Z6032,Z933,Z933⟩,(R u49 (R u1 Z1675 1) 49),(R u120 Z2872 120),Z3874⟩,⟨⟨Z1127,Z6432,Z1127,Z1127⟩,(R u39 Z1987 39),(R u109 (R u93 Z3147 93) 109),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4783 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1179 88),Z6564,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R Z2157 u44 44),Z3229⟩,⟨⟨Z293,(R (R Z4875 u8 8) u72 72),Z293,Z293⟩,⟨Z1383,Z6906,Z1383,Z1383⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5511 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z7722,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u124 (R u120 Z2665 120) 124),Z3716⟩,⟨⟨Z991,Z6156,Z991,Z991⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),(R u113 Z2934 113),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4804 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z6656,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2315 109),(R u124 Z3291 124)⟩,⟨⟨(R Z352 u103 103),Z5103,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z7165,Z1413,Z1413⟩,(R u49 Z2524 49),Z3564⟩,⟨⟨(R Z772 u80 80),(R (R Z5710 u100 100) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),Z7805,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2760 u56 56),Z3763⟩,⟨⟨Z1025,Z6244,Z1025,Z1025⟩,(R u109 Z1905 109),Z3017,(R (R (R Z4032 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4826 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1328,Z6708,Z1328,Z1328⟩,(R u45 Z2336 45),Z3335⟩,⟨⟨(R u76 Z499 76),(R Z5306 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u124 Z1452 124),Z7490,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2558 113),Z3595⟩,⟨⟨Z883,Z5976,Z883,Z883⟩,(R u93 Z1593 93),(R u39 Z2807 39),Z3842⟩,⟨⟨(R u93 Z1083 93),Z6368,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1963,(R u124 (R u108 Z3090 108) 124),Z4552⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4848 u8 8) u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1354,Z6813,Z1354,Z1354⟩,(R u45 (R u39 Z2397 39) 45),Z3452⟩,⟨⟨(R u76 Z593 76),(R (R Z5377 u100 100) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1489 93),Z7559,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2612 113),Z3651⟩,⟨⟨Z959,Z6064,Z959,Z959⟩,(R u113 (R u65 Z1705 65) 113),(R u120 (R u88 Z2876 88) 120),Z3878⟩,⟨⟨(R u88 Z1134 88),Z6448,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u39 Z1998 39),Z3169,(R (R (R Z4762 u8 8) u72 72) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4769 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z6516,Z1146,Z1146⟩,Z2030,Z3181⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4854 u8 8) u72 72) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1359,Z6840,Z1359,Z1359⟩,(R u16 Z2451 16),Z3460⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5411 u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1497 93),Z7587,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2617 113),Z3680⟩,⟨⟨Z971,Z6088,Z971,Z971⟩,Z1733,(R u120 (R u88 Z2882 88) 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4790 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z6588,Z1193,Z1193⟩,(R Z2211 u44 44),Z3237⟩,⟨⟨Z300,(R (R (R (R Z4889 u8 8) u72 72) u107 107) u112 112),Z300,Z300⟩,⟨Z1394,Z7000,Z1394,Z1394⟩,(R u113 Z2512 113),Z3527⟩,⟨⟨(R Z718 u80 80),Z5557,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z7743,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2714 113),Z3733⟩,⟨⟨Z999,Z6184,Z999,Z999⟩,Z1821,(R Z2968 u60 60),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4812 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z6676,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2320 109),(R u120 Z3299 120)⟩,⟨⟨(R u65 Z440 65),Z5136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z7240,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u49 Z2530 49),Z3574⟩,⟨⟨(R u16 Z781 16),(R Z5759 u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1566 29),Z7844,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u120 Z2772 120),Z3794⟩,⟨⟨Z1030,Z6272,Z1030,Z1030⟩,Z1931,(R u124 Z3029 124),(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4832 u8 8) u72 72) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1336,Z6766,Z1336,Z1336⟩,(R u109 Z2364 109),Z3357⟩,⟨⟨(R Z533 u12 12),Z5343,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1469 29),Z7514,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2579 49),Z3616⟩,⟨⟨Z923,Z6000,Z923,Z923⟩,(R u16 Z1625 16),(R u120 Z2822 120),Z3855⟩,⟨⟨(R Z1116 u24 24),Z6400,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1973,(R u124 (R u108 Z3098 108) 124),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4773 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,Z6532,Z1167,Z1167⟩,Z2041,Z3206⟩,⟨⟨Z247,(R (R (R (R Z4861 u8 8) u72 72) u100 100) u106 106),Z247,Z247⟩,⟨Z1365,Z6857,Z1365,Z1365⟩,(R u49 Z2491 49),Z3465⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z5434,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1501 29),Z7618,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2650 u56 56) u60 60),Z3691⟩,⟨⟨Z982,Z6120,Z982,Z982⟩,(R (R Z1760 u100 100) u106 106),(R u120 Z2887 120),(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4797 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z6608,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,(R u45 Z2302 45),Z3261⟩,⟨⟨Z340,(R (R (R Z4897 u8 8) u72 72) u112 112),Z340,Z340⟩,⟨Z1406,Z7087,Z1406,Z1406⟩,(R u113 Z2516 113),Z3533⟩,⟨⟨Z722,(R Z5616 u100 100),Z722,Z722⟩,⟨(R u93 Z1533 93),Z7770,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2742,Z3739⟩,⟨⟨Z1009,Z6212,Z1009,Z1009⟩,Z1828,(R u124 Z2983 124),(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1310,Z6683,Z1310,Z1310⟩,Z2329,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z459,(R Z5203 u112 112),Z459,Z459⟩,⟨(R u124 Z1443 124),Z7312,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2551 113),Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5890,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u93 Z1580 93),Z2777,Z3800⟩,⟨⟨(R u88 Z1034 88),Z6289,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z1941,(R Z3051 u107 107),Z4277⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4838 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1344,Z6798,Z1344,Z1344⟩,(R u45 (R u39 Z2384 39) 45),Z3410⟩,⟨⟨(R u76 Z541 76),(R Z5357 u107 107),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),Z7531,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2589 49),Z3633⟩,⟨⟨Z930,Z6020,Z930,Z930⟩,(R u88 Z1650 88),(R u120 Z2867 120),Z3866⟩,⟨⟨(R Z1121 u24 24),Z6416,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u39 Z1978 39),(R u45 (R u29 Z3121 29) 45),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4778 u8 8) u72 72) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1172 u24 24),Z6552,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u45 Z2095 45),Z3211⟩,⟨⟨Z282,(R (R (R Z4870 u8 8) u72 72) u107 107),Z282,Z282⟩,⟨Z1380,Z6869,Z1380,Z1380⟩,(R u49 Z2499 49),Z3491⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5462,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),Z7632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2654 u56 56) u60 60),Z3712⟩,⟨⟨Z986,Z6140,Z986,Z986⟩,(R u39 Z1770 39),(R u113 Z2927 113),(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4801 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z6624,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,(R u45 Z2312 45),Z3268⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5079,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,Z7122,Z1410,Z1410⟩,(R u113 Z2521 113),Z3542⟩,⟨⟨Z767,(R (R Z5666 u100 100) u107 107),Z767,Z767⟩,⟨Z1552,Z7786,Z1552,Z1552⟩,(R Z2756 u56 56),Z3759⟩,⟨⟨(R u88 Z1021 88),Z6228,(R u88 Z1021 88),(R u88 Z1021 88)⟩,Z1837,Z2999,(R (R (R Z4026 u8 8) u72 72) u107 107)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4821 u8 8) u72 72) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6696,Z1322,Z1322⟩,(R u45 Z2333 45),Z3325⟩,⟨⟨(R u76 Z488 76),(R Z5262 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u124 Z1448 124),Z7343,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2555 113),Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5960,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u93 Z1590 93),Z2787,Z3823⟩,⟨⟨(R u93 Z1076 93),Z6357,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1948,(R u124 (R u108 Z3084 108) 124),Z4309⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4843 u8 8) u72 72) u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1350,Z6809,Z1350,Z1350⟩,(R u45 Z2394 45),Z3424⟩,⟨⟨Z550,(R Z5368 u112 112),Z550,Z550⟩,⟨(R u93 Z1485 93),Z7544,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2603 113),Z3642⟩,⟨⟨Z934,Z6036,Z934,Z934⟩,(R u113 (R u65 Z1695 65) 113),(R u120 (R u88 Z2873 88) 120),Z3875⟩,⟨⟨Z1131,Z6436,Z1131,Z1131⟩,(R u39 Z1989 39),(R u109 (R u93 Z3150 93) 109),(R (R (R Z4758 u8 8) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4786 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1180 88),Z6568,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R Z2158 u44 44),Z3232⟩,⟨⟨(R Z294 u72 72),(R (R (R (R Z4883 u8 8) u72 72) u106 106) u107 107),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1384,Z6948,Z1384,Z1384⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5526 u107 107),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z7725,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u124 Z2669 124),Z3718⟩,⟨⟨Z992,Z6160,Z992,Z992⟩,(R (R Z1814 u100 100) u103 103),Z2942,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z6660,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2316 109),(R u120 Z3292 120)⟩,⟨⟨Z406,Z5104,Z406,Z406⟩,⟨Z1414,Z7204,Z1414,Z1414⟩,(R u49 Z2525 49),Z3566⟩,⟨⟨(R Z773 u80 80),(R Z5718 u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),Z7807,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 Z2762 120),Z3765⟩,⟨⟨(R u88 Z1026 88),Z6252,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u109 Z1906 109),Z3018,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4827 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1329,Z6712,Z1329,Z1329⟩,(R u45 Z2337 45),Z3337⟩,⟨⟨Z502,(R Z5317 u100 100),Z502,Z502⟩,⟨(R u124 Z1454 124),Z7493,(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2575,Z3596⟩,⟨⟨Z894,Z5980,Z894,Z894⟩,(R u93 Z1594 93),(R Z2809 u56 56),Z3843⟩,⟨⟨Z1091,Z6372,Z1091,Z1091⟩,Z1965,(R u124 (R u108 Z3092 108) 124),(R Z4556 u100 100)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4849 u8 8) u72 72) u100 100),Z194,Z194⟩,⟨Z1355,Z6817,Z1355,Z1355⟩,(R u45 Z2398 45),Z3454⟩,⟨⟨(R u76 Z594 76),(R Z5380 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1490 93),Z7565,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2613 113),Z3672⟩,⟨⟨Z960,Z6068,Z960,Z960⟩,Z1712,(R u120 Z2877 120),Z3879⟩,⟨⟨(R u88 Z1135 88),Z6496,(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u39 Z1999 39),Z3175,(R (R (R Z4763 u8 8) u72 72) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21525 ok21525)
