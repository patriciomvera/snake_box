import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s32987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8707800028486463782924) (lf 57349)) (node (lf 12416589991) (lf 1144019866924638272) (lf 9002947965552190685254) (lf 12416589991)) (node (lf 1613893) (lf 9371729710346070769708) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1062934734277804054) (lf 15101305049) (lf 15101305049))) (node (node (lf 1122313) (lf 3309923) (lf 6789194534027151147028) (lf 1122313)) (node (lf 91277957880799342247591950) (lf 86867055984656) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 936859236700815496) (lf 9371954891426951331886) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943819) (lf 1071957873766367259) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 138546787147792) (lf 8707745990788493377558) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 139646433132560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 918844280784126024) (lf 15101206733) (lf 15101206733)) (node (lf 64328208916533) (lf 7674476113383164837896) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 33537050976269) (lf 810742501865848876) (lf 9076861025044543668262) (lf 33537050976269)) (node (lf 1564843) (lf 963882476215304220) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1130504670935449612) (lf 761939) (lf 761939)) (node (lf 8523849825) (lf 8707836055084459556872) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1597579) (lf 3391803) (lf 9076473702282449567758) (lf 1597579)) (node (lf 11745468587) (lf 112155823800387) (lf 1071971067906293840) (lf 11745468587)) (node (lf 12027736550504451858498) (lf 918828887621337132) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1062939682415673380) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3277175) (lf 9076626827968315326484) (lf 1155085)) (node (lf 1450033) (lf 810743593928343568) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947140) (lf 918833285667848244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598604) (lf 1130534361507938372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 98966046916740) (lf 107214597963804) (lf 6789149506826970382372) (lf 98966046916740)) (node (lf 93696104730989123407757334) (lf 810742494416699420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 9371909871923351961676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 666607518621007880) (lf 16577880247) (lf 16577880247))) (node (node (lf 15101075615) (lf 864786796906020910) (lf 8707836077074692112432) (lf 15101075615)) (node (lf 8389107765) (lf 7527046288075924013086) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 6124985642184786214924) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 7969876223440722624526) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 1135024764781297750) (lf 9076897092324469669996) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 7896017207143898185774) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 112161729912964) (lf 3506559) (lf 1062930883168501780) (lf 112161729912964)) (node (lf 1466419) (lf 1008905279020367888) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 7527172402059630149686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 1062963871671484496) (lf 7449976937) (lf 7449976937))) (node (node (lf 118208171532435) (lf 123151745310748) (lf 7969822192339821985828) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 963865983540641820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 792718755695558664) (lf 119311441748167) (lf 119311441748167)) (node (lf 16510779608) (lf 7305658325498614562824) (lf 16510779608) (lf 16510779608))) (node (node (lf 10773132750418740527108) (lf 98966985932852) (lf 891813888269008952) (lf 10773132750418740527108)) (node (lf 4228309039) (lf 7379517371482252951582) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 747682760227078164) (lf 8389369941) (lf 8389369941)) (node (lf 3358995) (lf 6125057699778824273932) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 7969669061156398088212) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 100059182235664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 7896107279136445759534) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 1062946279485440048) (lf 7986798663) (lf 7986798663))) (node (node (lf 44531361898509) (lf 109955994902544) (lf 7969741119849947774998) (lf 44531361898509)) (node (lf 33538661720085) (lf 1135012667535654928) (lf 33538661720085) (lf 33538661720085)) (node (lf 1071978771065159878) (lf 7527172407557188288576) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 860241) (lf 135250333057128) (lf 860241) (lf 860241))) (node (node (lf 3825377289) (lf 900809546275553310) (lf 9076734923155465437220) (lf 3825377289)) (node (lf 1581241) (lf 1008906378532012060) (lf 1581241) (lf 1581241)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 882780300735184904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 30239724199943) (lf 1135007172595253302) (lf 936856481612562500) (lf 30239724199943)) (node (lf 1581121) (lf 9298077834343338311710) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1130534358286712852) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 8707655913298387664908) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 8707836057283482812428) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 109962102210632) (lf 8781623065464292442182) (lf 11879620745)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877))) (node (node (lf 4899086345) (lf 3309929) (lf 7969786154746709934100) (lf 4899086345)) (node (lf 97318524510351) (lf 1144001175226662928) (lf 97318524510351) (lf 97318524510351)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1107986673805738040) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161436819) (lf 139651063988240) (lf 7969885235038023893014) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 1135030259721961488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1144024264971288648) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 6493893499862860808200) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 7969876242132420296752) (lf 10478164998020038606860)) (node (lf 1466523) (lf 117653516222492) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 1024097) (lf 1098953083654569992) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7231862345302922264590) (lf 1089541)) (node (lf 8633859947400709554314) (lf 1008918479804039244) (lf 9076861048134287851600) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 9371864818334892130348) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990851) (lf 828753594659684379) (lf 1990851) (lf 1990851))) (node (node (lf 24740152582149) (lf 3187075) (lf 882786897804951572) (lf 24740152582149)) (node (lf 35737416622097) (lf 918829986595848208) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939107644646129676) (lf 9371864822732938641460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 1130517868967493702) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12080816260) (lf 109962102112284) (lf 7969741127546529169444) (lf 12080816260)) (node (lf 135802102669463) (lf 918828887084204060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1144031961552699476) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 6124994647185017716744) (lf 16577781975) (lf 16577781975))) (node (node (lf 1835200) (lf 1008901980485435427) (lf 1098975073887125552) (lf 1835200)) (node (lf 12953559221) (lf 9297933719155262193694) (lf 12953559221) (lf 12953559221)) (node (lf 1728715) (lf 882790748645785614) (lf 1728715) (lf 1728715)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 7969930266636251168782) (lf 11074117765)) (node (lf 130303739125901) (lf 1135030259721961507) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745223) (lf 7084369475098456277038) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 828759098861748272) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603766799) (lf 86865915133968) (lf 6125057705276382412822) (lf 25840603766799)) (node (lf 12148170899) (lf 900819985864507408) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 9371846809433940754486) (lf 14027415751) (lf 14027415751)) (node (lf 909417) (lf 1107999867945271376) (lf 909417) (lf 909417))) (node (node (lf 819742003734659206) (lf 138551552344092) (lf 7305793448880598712356) (lf 819742003734659206)) (node (lf 3825655861) (lf 864790088797028380) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130511267736879112) (lf 119311441649815) (lf 119311441649815)) (node (lf 16510550200) (lf 7305703361494888349704) (lf 16510550200) (lf 16510550200))) (node (node (lf 12148121765) (lf 1135006073083625524) (lf 972878681561825336) (lf 12148121765)) (node (lf 8523341871) (lf 9371765731446508404766) (lf 8523341871) (lf 8523341871)) (node (lf 8389369885) (lf 828743699054944276) (lf 8389369885) (lf 8389369885)) (node (lf 3490073) (lf 7305649320498383061004) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 6789140490831622602772) (lf 4765048839)) (node (lf 26941189349415) (lf 5637373968) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 7896125293534955274286) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1098975076504469552) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175837705) (lf 112161125400592) (lf 7674638250666331865110) (lf 26939175837705)) (node (lf 101716973740181) (lf 963880277192015888) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978771065127054) (lf 9298059838636526469184) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13577299093589848621104) (lf 1130537662727225452) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 1261038683465875464) (lf 918821190502998046) (lf 1062939679261524004) (lf 1261038683465875464)) (node (lf 1007677) (lf 918839882200645660) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 698139315498287116) (lf 5973401685) (lf 5973401685)) (node (lf 1139548160517701820) (lf 7674737322161552801800) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10847144907794593103878) (lf 900825483422752832) (lf 9076734940747651481668) (lf 10847144907794593103878)) (node (lf 12953575601) (lf 1134993975838146590) (lf 12953575601) (lf 12953575601)) (node (lf 17114587351) (lf 1130494776001740822) (lf 17114587351) (lf 17114587351)) (node (lf 3227941) (lf 828739304229896204) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 6789068429939049660430) (lf 1335429)) (node (lf 101166882275492) (lf 963880282359513160) (lf 1098987168515031110) (lf 101166882275492)) (node (lf 125907571875973) (lf 9297978762848117375020) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 828752501791981604) (lf 1892581) (lf 1892581))) (node (node (lf 109960357789828) (lf 3285391) (lf 9002803822876323872788) (lf 109960357789828)) (node (lf 131403384971407) (lf 864785690750451728) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 864790090139303988) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 936856485035114564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004465171) (lf 94562496643100) (lf 8707800033984021921814) (lf 29139004465171)) (node (lf 65424767508519) (lf 783713199668314140) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 6051198663690790535176) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960965571011592206) (lf 963864884029186092) (lf 7969885249331675054128) (lf 10551960965571011592206)) (node (lf 2056347) (lf 1008923970718318620) (lf 2056347) (lf 2056347)) (node (lf 1007699) (lf 1130522263121756172) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 9076861008551869251592) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 8781388847497343172622) (lf 4630585349)) (node (lf 59926672416805) (lf 1144026468625399884) (lf 1098997064119681112) (lf 59926672416805)) (node (lf 127008023060679) (lf 8265105209906579554348) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 1130511269750145062) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3416479) (lf 7969885233938512265236) (lf 42334217805837)) (node (lf 4362477613) (lf 1135002771930857488) (lf 4362477613) (lf 4362477613)) (node (lf 130306155323589) (lf 1144013269855010868) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 138001997692998) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563207) (lf 112163272884252) (lf 7305703376888051138596) (lf 2080563207)) (node (lf 105015642742935) (lf 1135001672419213340) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 9372081014206750490710) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310421687) (lf 7305586267904576503816) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 417827) (lf 1135002774548742190) (lf 7305793459875714990136) (lf 417827)) (node (lf 16980091061) (lf 7527055295275178770462) (lf 16980091061) (lf 16980091061)) (node (lf 1663131) (lf 137998239596558) (lf 1663131) (lf 1663131)) (node (lf 3211535) (lf 8707529812508821061644) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 9076861011850404134926) (lf 13221798021)) (node (lf 103915728511117) (lf 1144037463741677664) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 8264961095818015064110) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099008066820014244) (lf 891809493645049904) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 10671480971) (lf 95660598910992) (lf 7674584207470803320854) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 1008906378532012048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730823) (lf 9371864823832450269238) (lf 16040730823) (lf 16040730823)) (node (lf 909361) (lf 1062968269717995608) (lf 909361) (lf 909361))) (node (node (lf 963870386419851398) (lf 774708756708950046) (lf 7674737337554715590692) (lf 963870386419851398)) (node (lf 12416639157) (lf 963869282075574300) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1130517864806744072) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007723) (lf 7231952413996934955016) (lf 1007723) (lf 1007723))) (node (node (lf 15369412773) (lf 864791194952532022) (lf 9076861034940148318264) (lf 15369412773)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8781388846397831544844) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 7969732111551181389844) (lf 13355786375)) (node (lf 34637904994319) (lf 139646432673808) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614601) (lf 963865983540953134) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1130512370469748792) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035244958226898321416) (lf 5637693456) (lf 7674674279463350894614) (lf 10035244958226898321416)) (node (lf 134702322573461) (lf 112155823800336) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 9298077853035035983936) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 1130538762238869612) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933621256) (lf 963857187447791646) (lf 7969786164642314584102) (lf 1261056277933621256)) (node (lf 417835) (lf 1144019866924613660) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 747682759690207244) (lf 5973385289) (lf 5973385289)) (node (lf 115457101795695841518534718) (lf 9076689871766028861448) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15503581351) (lf 105564055699520) (lf 9076770969544670511172) (lf 15503581351)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 828744803063103510) (lf 17114587295) (lf 17114587295)) (node (lf 3162407) (lf 7674728317161321299980) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 6124994650483552600078) (lf 1335431)) (node (lf 101166882259080) (lf 1135017070347386952) (lf 8707836094666878156880) (lf 101166882259080)) (node (lf 1026930679425286276) (lf 7527172396562072010796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 90166933094427) (lf 1876131) (lf 1876131))) (node (node (lf 11476770955) (lf 3277173) (lf 7674674278363839266836) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 963864884028997648) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162629) (lf 900818887158333492) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 107762542248004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704491029) (lf 98966985670684) (lf 1062931982680129558) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 963857187447488540) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327403610133) (lf 1135019264605585484) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798732086116386390070) (lf 7231790284410349322248) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12819095703) (lf 1135014320024813612) (lf 8707800048277673082928) (lf 12819095703)) (node (lf 4362575917) (lf 1144037459110920220) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1071941932861472780) (lf 1810643) (lf 1810643)) (node (lf 3318163) (lf 7674485122781442850828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 792711606722494478) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 138549404860500) (lf 1071986461069115496) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9371954890327439704108) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 1130522264866586662) (lf 7852630117) (lf 7852630117))) (node (node (lf 94567463469188) (lf 3359103) (lf 936830093333495828) (lf 94567463469188)) (node (lf 106114751783085) (lf 900818886352863248) (lf 106114751783085) (lf 106114751783085)) (node (lf 121509793800333) (lf 9371954894725486215220) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 1130537660177088582) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 117653516083228) (lf 9002803831672416895012) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 864786790262095900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1130481580922486792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896665) (lf 9076473698983914684424) (lf 16577896665) (lf 16577896665))) (node (node (lf 1466531) (lf 864790095440904244) (lf 8707746009480191049784) (lf 1466531)) (node (lf 4362592311) (lf 7379508364282998194206) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 698140415546802196) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 7305586270103599759372) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 6789077440436839301140) (lf 1543577607)) (node (lf 130304812884109) (lf 86863432089616) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 864786791604420654) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 972874286937866288) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 100060054863888) (lf 9076536757075279380502) (lf 11745353871)) (node (lf 64324987412517) (lf 918839882200645648) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681671) (lf 9371909859828724056118) (lf 16040681671) (lf 16040681671)) (node (lf 7315726385) (lf 129752774836328) (lf 7315726385) (lf 7315726385))) (node (node (lf 5972877333) (lf 819744752982736926) (lf 936838889426518052) (lf 5972877333)) (node (lf 1515703) (lf 900819985864507420) (lf 1515703) (lf 1515703)) (node (lf 8191327264458147414166) (lf 137997836943368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056427) (lf 828737105206640648) (lf 2056427) (lf 2056427))) (node (node (lf 125905692565637) (lf 100061195821110) (lf 8707755023276515573828) (lf 125905692565637)) (node (lf 17114325175) (lf 9298059819944828796958) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130522263658627092) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 7305703363693911605260) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 7231871355800711905300) (lf 11208417415)) (node (lf 34637770711055) (lf 819741997224149008) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 8265105211006091182126) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261412394) (lf 138001058168888) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1204243) (lf 123156241842192) (lf 7305793441184017317910) (lf 1204243)) (node (lf 134702591025301) (lf 1144026463994478608) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 1144019866924777536) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 5239505895649074839560) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221195) (lf 1144003926154002462) (lf 7969930279830390702118) (lf 221195)) (node (lf 1548459) (lf 1008916274136809500) (lf 1548459) (lf 1548459)) (node (lf 14564384969) (lf 1130500272888872972) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443547838) (lf 8781587002582412951560) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 9076861041537218084932) (lf 8486322024707295297670)) (node (lf 1614019) (lf 783720898799976492) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 936833944711200790) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309863) (lf 7969885229540465754124) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3506477) (lf 8781587004781436207116) (lf 155653)) (node (lf 11879637129) (lf 1144021520621748288) (lf 9076734941847163109446) (lf 11879637129)) (node (lf 46734412161093) (lf 7379508371979579588652) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1130533258909286422) (lf 15101305041) (lf 15101305041))) (node (node (lf 1140924423) (lf 3342691) (lf 7231916391796985692180) (lf 1140924423)) (node (lf 91277957943850287122169870) (lf 963857187447488528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 972888033719779464) (lf 9372080992216517935150) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 138551552344080) (lf 8781532967083465801750) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1008923970718318608) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 9298077857433082495048) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781798452) (lf 7969624018563054534664) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478020865789331144716) (lf 864785690951942188) (lf 7969822198936891752496) (lf 10478020865789331144716)) (node (lf 1564827) (lf 1008918473160097820) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931)) (node (lf 8523849793) (lf 8781623031379431981064) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1335443) (lf 3506491) (lf 6125057700878335901710) (lf 1335443)) (node (lf 11611234443) (lf 112163272949836) (lf 1098992666073170000) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 7896125292435443646508) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 1130537657895387172) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559947) (lf 3309943) (lf 7305793440084505690132) (lf 15944059559947)) (node (lf 35737416622125) (lf 819750793317302288) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 7896125296833490157620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930598572) (lf 1130537660042870852) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10000416900) (lf 105564055535644) (lf 7231871364596804927524) (lf 10000416900)) (node (lf 93696104730988573316399126) (lf 819749693805658140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974708232082422267924) (lf 9371954907919625748556) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 8707529810309797806088) (lf 17114783975) (lf 17114783975))) (node (node (lf 1573022) (lf 864786790463569966) (lf 8781623053369664536624) (lf 1573022)) (node (lf 4094009373) (lf 774706002963824670) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 6493920523659648335884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 882783599270068238) (lf 11074084997)) (node (lf 97318390292645) (lf 1135024762163740739) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852103) (lf 8264952088618760306734) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 1130534359494672422) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 4496523280) (lf 1071938082557460500) (lf 1171471)) (node (lf 3691421747) (lf 1135006070465789968) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 7896107283534492270646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909421) (lf 1130533262801600592) (lf 909421) (lf 909421))) (node (node (lf 100615985488007) (lf 123158389325852) (lf 828752498369429540) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1008901980485435420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1130500272620437512) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510779576) (lf 7969741112153366380552) (lf 16510779576) (lf 16510779576))) (node (node (lf 10773348923200854310916) (lf 963869287243235380) (lf 8781541992974418231352) (lf 10773348923200854310916)) (node (lf 4228309023) (lf 7527091324072197799966) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1130494775867523092) (lf 6241820701) (lf 6241820701)) (node (lf 3424531) (lf 6493992581253686394892) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 675621314945531924) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 105557411463184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135164195684672269221896) (lf 9298059828740921819182) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986798631) (lf 1130533260654116912) (lf 7986798631) (lf 7986798631))) (node (node (lf 26939175854089) (lf 109962102112272) (lf 747680008495218710) (lf 26939175854089)) (node (lf 64324987297813) (lf 1144019866924613648) (lf 64324987297813) (lf 64324987297813)) (node (lf 999913480043151502) (lf 900825484228100160) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 860209) (lf 138005219033192) (lf 860209) (lf 860209))) (node (node (lf 5972860937) (lf 900806791725080606) (lf 972867686445547556) (lf 5972860937)) (node (lf 516157) (lf 1135007169977434140) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1107970729612066824) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 8707745983091911983112) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628540203047) (lf 1135007169977540662) (lf 8707800059272789360708) (lf 56628540203047)) (node (lf 4362543153) (lf 9371864810638310735902) (lf 4362543153) (lf 4362543153)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 7231952416195958210572) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1062926485121990668) (lf 1106053)) (node (lf 12416491657) (lf 109956800512067) (lf 9076770970644182138950) (lf 12416491657)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181))) (node (node (lf 9740205138888510980100) (lf 3342697) (lf 792714905257377812) (lf 9740205138888510980100)) (node (lf 97318524477583) (lf 783720896249823248) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996939) (lf 9371765743541136310324) (lf 5167996939) (lf 5167996939)) (node (lf 8389501005) (lf 1130538758749208632) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 89620801110044) (lf 891795196571336726) (lf 1220629)) (node (lf 9002857885867424645268) (lf 1144037459110920208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 9298122893429356281928) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 7674485120582419595272) (lf 16980549861) (lf 16980549861))) (node (node (lf 85837127663780156267462668) (lf 918828887084392492) (lf 882802290967740464) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 123151745450012) (lf 2056371) (lf 2056371)) (node (lf 778315) (lf 936833944040112140) (lf 778315) (lf 778315)) (node (lf 1024065) (lf 1107960283043528712) (lf 1024065) (lf 1024065)))) (node (node (node (lf 872488965) (lf 3440961) (lf 7305649321597894688782) (lf 872488965)) (node (lf 1417261) (lf 1135019264605519939) (lf 9076870055333542608976) (lf 1417261)) (node (lf 14430052551) (lf 963864884029325356) (lf 14430052551) (lf 14430052551)) (node (lf 1990819) (lf 828753601303609382) (lf 1990819) (lf 1990819))) (node (node (lf 24740957921293) (lf 3219847) (lf 8781532965983954173972) (lf 24740957921293)) (node (lf 4362477615) (lf 95663149137936) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 963869282075836468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413527748780) (lf 972886381565771846) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1237015) (lf 109955995164700) (lf 747687705076613156) (lf 1237015)) (node (lf 100617327796375) (lf 94563637493788) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1135030259721961556) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 6493929528659879837704) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 1008901984982138926) (lf 8781713125362212110384) (lf 303139)) (node (lf 12953559213) (lf 9371720695450234617886) (lf 12953559213) (lf 12953559213)) (node (lf 2056403) (lf 1130511268139532302) (lf 2056403) (lf 2056403)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 936826794798612494) (lf 13221601413)) (node (lf 103915728511141) (lf 1135030262339436640) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964745) (lf 7379517380278345973806) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1130504673351368752) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 107212987154448) (lf 6493992586751244533782) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 918834384642424848) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 918834385179476022) (lf 16040730827) (lf 16040730827)) (node (lf 7449944145) (lf 1130538760359821392) (lf 7449944145) (lf 7449944145))) (node (node (lf 963857191810515078) (lf 139648916504604) (lf 7674728330355460833316) (lf 963857191810515078)) (node (lf 4362543159) (lf 900818886352863260) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 891797947497889800) (lf 135804250415255) (lf 135804250415255)) (node (lf 16376332472) (lf 7674638242969750470664) (lf 16376332472) (lf 16376332472))) (node (node (lf 11611185285) (lf 1144013272338382900) (lf 8781623057767711047736) (lf 11611185285)) (node (lf 8523341855) (lf 7379562407478526738462) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 828747553519894548) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 7674584201973245181964) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 7231862348601457147924) (lf 9597689991)) (node (lf 26941189349391) (lf 117653515763728) (lf 26941189349391) (lf 26941189349391)) (node (lf 119310502125765) (lf 8265060175009817395246) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1130537658700693552) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361882121) (lf 112155286855696) (lf 7969786155846221561878) (lf 44531361882121)) (node (lf 134702591025331) (lf 1008916274136809488) (lf 134702591025331) (lf 134702591025331)) (node (lf 1071978770662473870) (lf 9371846814931498893376) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7986913395) (lf 1108015258624950299) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056275651919880) (lf 89620801552414) (lf 1071946878650482724) (lf 1261056275651919880)) (node (lf 516147) (lf 105558753935388) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 666609718919331852) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 7969885227341442498568) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144912192639614982) (lf 900827140743299136) (lf 972885278631592004) (lf 10847144912192639614982)) (node (lf 12953559217) (lf 1144001175227105310) (lf 12953559217) (lf 12953559217)) (node (lf 14967038111) (lf 792718756635082774) (lf 14967038111) (lf 14967038111)) (node (lf 3260709) (lf 8707691942095406694412) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 7674512145478718750734) (lf 1597573)) (node (lf 96768164659336) (lf 963880277192015939) (lf 1107994367903989830) (lf 96768164659336)) (node (lf 1026932878649893058) (lf 7379562415175108132908) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925349) (lf 1130504672546062372) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3408241) (lf 9076590799171296296980) (lf 1006739467)) (node (lf 131403384938639) (lf 900814488306286608) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 7896071253637961613364) (lf 1663115) (lf 1663115)) (node (lf 139104127639757) (lf 1130517868833275972) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 107213926793244) (lf 8781587010278994346006) (lf 46731190509587)) (node (lf 30239992635415) (lf 900806791724777500) (lf 30239992635415) (lf 30239992635415)) (node (lf 1089988771729391762) (lf 9372081006510169096264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 6124985639985762959368) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 1008900885470511148) (lf 891809490222497840) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 1135024762163740700) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 614427) (lf 85221547245580) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 5460875833932270125068) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 7969741115451901263886) (lf 1409392645)) (node (lf 59926672416781) (lf 117653516222531) (lf 1108004263508639832) (lf 59926672416781)) (node (lf 15503909063) (lf 9298122878036193493036) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 891794097059708948) (lf 81000833945388945089052676)) (node (lf 3288702993) (lf 1144009971319816208) (lf 3288702993) (lf 3288702993)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1062958374113345606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 10939432988) (lf 7674638258362913259556) (lf 3691241495)) (node (lf 135802505322663) (lf 1144008871808172060) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 9372081019704308629600) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 7674521149379438624776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 1135002771931029550) (lf 7674728341350577111096) (lf 1351843)) (node (lf 16980091053) (lf 783713202218582046) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956932425629850) (lf 1062934733740933134) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244303) (lf 6493929530858903093260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 6051207677487115059220) (lf 7231862348606289805445)) (node (lf 130304812916909) (lf 1144052854756982908) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120437257) (lf 9371765740242601426990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130512369932877872) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 95668450738192) (lf 7969732112650693017622) (lf 11745222795)) (node (lf 1482805) (lf 1135007169977434128) (lf 1482805) (lf 1482805)) (node (lf 14027382927) (lf 1135007169977679926) (lf 14027382927) (lf 14027382927)) (node (lf 7449747505) (lf 1130533263338471512) (lf 7449747505) (lf 7449747505))) (node (node (lf 7896026205551422750854) (lf 783715955963707422) (lf 7969885242734605287460) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 1008905279020367900) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 972862740790706184) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 7305739390291907379208) (lf 2072827) (lf 2072827))) (node (node (lf 15369281669) (lf 900819991971561526) (lf 7674737355146901635140) (lf 15369281669)) (node (lf 17114341567) (lf 7527172388865490616350) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 3473693) (lf 9076536751577721241612) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 738671709728833556) (lf 10134610055)) (node (lf 61026184060943) (lf 774706000279355408) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 1008901980485746734) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108016365720617126) (lf 1130517868027969592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10035389090457605750796) (lf 13086916624) (lf 7969822184643240591382) (lf 10035389090457605750796)) (node (lf 103916265447573) (lf 963882476215304208) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 9371864829330008408128) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 1130537662861443182) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 1008895937332641822) (lf 7969876236634862157862) (lf 237595)) (node (lf 94905178124558540946620442) (lf 918844280247222300) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 1130494775330652172) (lf 6510288969) (lf 6510288969)) (node (lf 140204310388927) (lf 7969930263337716285448) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12282290311) (lf 105558753960000) (lf 1062957271447568452) (lf 12282290311)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1130504671606538262) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7969876222341210996748) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 6789077437138304417806) (lf 1597575)) (node (lf 1400875) (lf 1144024264971190339) (lf 8781623070961850581072) (lf 1400875)) (node (lf 1026932878448541828) (lf 900814489111822380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925351) (lf 90170356203556) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3309941) (lf 7969822183543728963604) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1008900880973791248) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388872717) (lf 7896107282434980642868) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 138001863475268) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3556941829) (lf 98960543219740) (lf 1071939182069088278) (lf 3556941829)) (node (lf 93696104730989123407855654) (lf 1008893184392282140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 1144026463994544204) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 7305577260705321746440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14966579351) (lf 1144008871808360492) (lf 8781587024572645507120) (lf 14966579351)) (node (lf 4362575901) (lf 1144052852273938460) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1130534357749841932) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 7969633027961332547596) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7969822180245194080270) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 138546787287107) (lf 1108015258624950376) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9372080991117006307372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 137999850209318) (lf 7315693637) (lf 7315693637))) (node (node (lf 112159649513604) (lf 3383707) (lf 8707800032884510294036) (lf 112159649513604)) (node (lf 12953460911) (lf 918833285130780688) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 9372080995515052818484) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1130538759688732742) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 117660831105052) (lf 7231952429390097743908) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 900815587817930780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 1130484879457419272) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577896633) (lf 7674584199774221926408) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351717) (lf 900818892459933748) (lf 9076680890955053170744) (lf 1351717)) (node (lf 4362592303) (lf 810734799982854174) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130485979774369812) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 7674521151578461880332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 7231799298206673846292) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 94560953008144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 7896071250339426730030) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 1130522265537675312) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 107214597963792) (lf 6789149499130388987926) (lf 783713206178758790)) (node (lf 31339638464533) (lf 105558753935376) (lf 31339638464533) (lf 31339638464533)) (node (lf 13624729743) (lf 9298167919530025418806) (lf 13624729743) (lf 13624729743)) (node (lf 893009) (lf 138004547862632) (lf 893009) (lf 893009))) (node (node (lf 3825393673) (lf 819741998096760862) (lf 8707800041680603316260) (lf 3825393673)) (node (lf 12953526453) (lf 918834384642424860) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 7305793433487435923464) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 107214598209590) (lf 9002902928456405270596) (lf 125906229436549)) (node (lf 12819226783) (lf 9371846796239801221150) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 137998642249748) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 7674638245168773726220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 7674593213570546450452) (lf 13355901063)) (node (lf 61026049777679) (lf 864777994168942608) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311039013001) (lf 9298122879135705120814) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 1062950674377408539) (lf 16040960235) (lf 16040960235))) (node (node (lf 1543675923) (lf 123151745310736) (lf 7674728322658879438870) (lf 1543675923)) (node (lf 103915996881045) (lf 117653516222480) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436416017) (lf 9298122889031309770816) (lf 5436416017) (lf 5436416017)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 1144001175226966046) (lf 8781587019075087368230) (lf 1302683)) (node (lf 1548443) (lf 1135017065582231580) (lf 1548443) (lf 1548443)) (node (lf 15101272265) (lf 828739301008433164) (lf 15101272265) (lf 15101272265)) (node (lf 1148555359906676926) (lf 9002947931467330224136) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11879637157) (lf 1135012670153392192) (lf 7969930297422576746566) (lf 11879637157)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 15101321433) (lf 1130517865746268182) (lf 15101321433) (lf 15101321433)) (node (lf 3326247) (lf 891789699013197836) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 9076734909961325903884) (lf 90119)) (node (lf 12416508041) (lf 918844280247222339) (lf 972886378143219782) (lf 12416508041)) (node (lf 55531042086981) (lf 7527082324569524437036) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101272273) (lf 1130534358420930582) (lf 15101272273) (lf 15101272273))) (node (node (lf 4899020807) (lf 3178857) (lf 7305703368091958116372) (lf 4899020807)) (node (lf 91277957943850287122137102) (lf 1008893184392282128) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 972891882211819656) (lf 7379517383576880857140) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9224444023324234301610) (lf 1098979474550980664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 139648916504592) (lf 9076680872263355498518) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1135024762163740688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 9371864833728054919240) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 8707493781512778776584) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 900814494413422636) (lf 7305793455477668479024) (lf 10478164980977407000588)) (node (lf 2056383) (lf 1135019264605519900) (lf 2056383) (lf 2056383)) (node (lf 1007709) (lf 1130511268005314572) (lf 1007709) (lf 1007709)) (node (lf 1040481) (lf 9076770936559321677832) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6493992582353198022670) (lf 1597587)) (node (lf 15772000427) (lf 963882476215304259) (lf 1107999865462128720) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 8265060173910305767468) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 792724804284579878) (lf 1925315) (lf 1925315))) (node (node (lf 42332338626571) (lf 3342711) (lf 7674728321559367811092) (lf 42332338626571)) (node (lf 26941189365777) (lf 864786790262095888) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 8265060178308352278580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 1130538759554515012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12080816274) (lf 105557613084700) (lf 7305658340891777351716) (lf 12080816274)) (node (lf 101717107957911) (lf 864785690750451740) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 9372081008709192351820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 8781316786604770230280) (lf 17114783959) (lf 17114783959))) (node (node (lf 1835166) (lf 900827139535339566) (lf 1062946276331290672) (lf 1835166)) (node (lf 8389107757) (lf 7895981169550786134046) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 792718756098211854) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 7969885230639977381902) (lf 13221568645)) (node (lf 97318390292621) (lf 1144031961552699459) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 9297969756748374245422) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1130537658029604902) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226315) (lf 13086457872) (lf 1107966880113295380) (lf 25839664226315)) (node (lf 3691405331) (lf 1144013269854748688) (lf 3691405331) (lf 3691405331)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 1130534362313244752) (lf 7449976913) (lf 7449976913))) (node (node (lf 118208171532423) (lf 138549404860444) (lf 8781478931584518651940) (lf 118208171532423)) (node (lf 1515577) (lf 1135002771930857500) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1130504670667014152) (lf 122610110881991) (lf 122610110881991)) (node (lf 135256306548920) (lf 6789194527430081380360) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10773348927598900822020) (lf 963869282075697204) (lf 936849884542795832) (lf 10773348927598900822020)) (node (lf 8523341879) (lf 819741999237611550) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 792718756500865044) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 6789140486433576091660) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617434119) (lf 3490135) (lf 8707538824106122330132) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 109955994845200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754491495030974873608) (lf 9371846805035894243374) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 6912794663) (lf 1071953478740197424) (lf 6912794663) (lf 6912794663))) (node (node (lf 44531361898505) (lf 109955995164688) (lf 6789194535126662774806) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 918844280247222288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071971074081079438) (lf 7896107289032050409536) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047094321) (lf 1071986464089030764) (lf 7047094321) (lf 7047094321))) (node (node (lf 5973155861) (lf 900827138461597726) (lf 8707836070477622345764) (lf 5973155861)) (node (lf 499763) (lf 1144014369366392860) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 1130538755527983112) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 9002893888271801679880) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10846928735012479320070) (lf 1144014369366499382) (lf 8781587035567761784900) (lf 10846928735012479320070)) (node (lf 11806208975238779568176) (lf 963857187447930910) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321375) (lf 1130538756333289492) (lf 15101321375) (lf 15101321375)) (node (lf 3178789) (lf 7674674273965792755724) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 9076861010750892507148) (lf 1138821)) (node (lf 12416589961) (lf 109964249694280) (lf 1062958370959196230) (lf 12416589961)) (node (lf 97926681115943859833552900) (lf 7379517379178834346028) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 792723704772952100) (lf 942183) (lf 942183))) (node (node (lf 13490004103) (lf 3359083) (lf 8707655917696434176020) (lf 13490004103)) (node (lf 131403519221927) (lf 810742494416699408) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 7379562419573154644020) (lf 1679563) (lf 1679563)) (node (lf 8389500973) (lf 891820488761327684) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946329107) (lf 86865915133980) (lf 7969930271034297679894) (lf 1946329107)) (node (lf 1499191) (lf 1144052852273938448) (lf 1499191) (lf 1499191)) (node (lf 7718232147) (lf 9371909869724328706120) (lf 7718232147) (lf 7718232147)) (node (lf 16980549813) (lf 7969633025762309292040) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 918841537910636588) (lf 8781532981377116962864) (lf 1302559)) (node (lf 1400987) (lf 138546787287068) (lf 1400987) (lf 1400987)) (node (lf 1007711) (lf 1130517865075179532) (lf 1007711) (lf 1007711)) (node (lf 8389402689) (lf 8781713103371979554824) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 7674584203072756809742) (lf 1409359877)) (node (lf 24741897609229) (lf 1144026466477916236) (lf 1062968266563846232) (lf 24741897609229)) (node (lf 15503794375) (lf 1008900880974118956) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 1130504672680280102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3375485) (lf 9076680871163843870740) (lf 42333143965709)) (node (lf 3288719377) (lf 963865983540641808) (lf 3288719377) (lf 3288719377)) (node (lf 130305886871749) (lf 1008905279020630068) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130522267014070342) (lf 1957999) (lf 1957999))) (node (node (lf 2080563219) (lf 109964249595932) (lf 6789194542823244169252) (lf 2080563219)) (node (lf 135801968418983) (lf 963864884028997660) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 1144052852273938516) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 6789077433839769534472) (lf 16577650871) (lf 16577650871))) (node (node (lf 319523) (lf 1008901980485607470) (lf 9076861030542101807152) (lf 319523)) (node (lf 16980123837) (lf 6641611579735509680158) (lf 16980123837) (lf 16980123837)) (node (lf 1728667) (lf 1130517865209397262) (lf 1728667) (lf 1728667)) (node (lf 3244301) (lf 7969660049559096819724) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 972855591817641998) (lf 11074183301)) (node (lf 97318390243469) (lf 1135030259721961539) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 7527091332868290822190) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 882802294390292528) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 94568939094032) (lf 6789140491931134230550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 100061195714576) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 7896125297933001785398) (lf 14027415695) (lf 14027415695)) (node (lf 7449944113) (lf 118757658525784) (lf 7449944113) (lf 7449944113))) (node (node (lf 963870386419851410) (lf 139646432993308) (lf 7969876235535350530084) (lf 963870386419851410)) (node (lf 4362543157) (lf 918833285130780700) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164807) (lf 1130512367248523272) (lf 135804116164807) (lf 135804116164807)) (node (lf 1024123) (lf 7969786148149640167432) (lf 1024123) (lf 1024123))) (node (node (lf 15369347237) (lf 1144013269854871604) (lf 1062950674377801784) (lf 15369347237)) (node (lf 12953575607) (lf 864777995511398430) (lf 12953575607) (lf 12953575607)) (node (lf 16980386013) (lf 828743703551475732) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 7969732107153134878732) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3440987) (lf 7305649324896429572116) (lf 10134560903)) (node (lf 26941189316623) (lf 123151744991248) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 9298077843139431333934) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1130538758212337712) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398541) (lf 112163272884240) (lf 792716004769005590) (lf 44533509398541)) (node (lf 99517816152213) (lf 1135017065582231568) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 918839882737614912) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 1108015261108060268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056277933637652) (lf 86867056287774) (lf 1107975676206317604) (lf 1261056277933637652)) (node (lf 516139) (lf 963875879145439260) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 698140415009931276) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 891787499989942280) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952352403462) (lf 918839888039215168) (lf 8707836088069808390212) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 9298122870339612098590) (lf 12953526449) (lf 12953526449)) (node (lf 2089183) (lf 1130500273559961622) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 8781478918390379118604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 666610817155891214) (lf 1138823)) (node (lf 101166211170440) (lf 963880284506996808) (lf 9076861042636729712710) (lf 101166211170440)) (node (lf 918844288368394372) (lf 7527136367765052981292) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990885) (lf 936838892849070116) (lf 1990885) (lf 1990885))) (node (node (lf 5033287691) (lf 3457393) (lf 7231952420594004721684) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 918828887084204048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 9371810779537410097204) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 972885282054144068) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1946329093) (lf 95668450738204) (lf 9076734915458884042774) (lf 1946329093)) (node (lf 65424633258023) (lf 918821190502694940) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 963882476215369804) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975260759) (lf 6493920521460625080328) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399822) (lf 1008913530458210348) (lf 7969930285327948841008) (lf 10551960982613777399822)) (node (lf 1548349) (lf 1144031961552699420) (lf 1548349) (lf 1548349)) (node (lf 104576584825608356753915930) (lf 137998105378828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 6051171644292049518604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7674638246268285353998) (lf 2483134469)) (node (lf 59926403915789) (lf 117660831105108) (lf 8781713147352444665944) (lf 59926403915789)) (node (lf 14430036103) (lf 9371909854331165917228) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 936839992360697894) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8707754996888236507156) (lf 81000834017446539126980612)) (node (lf 4362477585) (lf 819754091852234768) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323533) (lf 9371909858729212428340) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 1130533262130511942) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 5637693468) (lf 7969786163542802956324) (lf 5838725143)) (node (lf 135802505322647) (lf 810743593928343580) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 698134917183275016) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310192311) (lf 7969669054559328321544) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 1144009973803499566) (lf 7969876246530466807864) (lf 1368227)) (node (lf 1135012671898681516) (lf 7895990176750040891422) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 6789077436038792790028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3539277) (lf 6124994653782087483412) (lf 1105927)) (node (lf 130304007577741) (lf 1144052852273938499) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 7379562416274619760686) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 936845489918836784) (lf 7449944167) (lf 7449944167))) (node (node (lf 96217938911367) (lf 98966985670672) (lf 738672809240461334) (lf 96217938911367)) (node (lf 31339638579237) (lf 1144014369366392848) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040845521) (lf 1144014369366638646) (lf 16040845521) (lf 16040845521)) (node (lf 893033) (lf 1130534362850115672) (lf 893033) (lf 893033))) (node (node (lf 1543675913) (lf 810737553727979550) (lf 891802893152731172) (lf 1543675913)) (node (lf 12953526455) (lf 1135006070465789980) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 7674674271766769500168) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499013) (lf 918834384642531382) (lf 7969885260326791331908) (lf 99517413499013)) (node (lf 12819292335) (lf 900806792530427934) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 936833944576983060) (lf 8523620447) (lf 8523620447)) (node (lf 3490077) (lf 6789194529629104635916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 8781388850795878055956) (lf 11208351879)) (node (lf 25841409253391) (lf 783713199668314128) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311039013061) (lf 1135002771931168814) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621353597059760200) (lf 972878684984377400) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750792) (lf 117653516083216) (lf 828744801788035094) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 1008918473160097808) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1008911876090396736) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 1130538762373087342) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 1134996726899245086) (lf 7969885243834116915238) (lf 253979)) (node (lf 1564861) (lf 109956800512028) (lf 1564861) (lf 1564861)) (node (lf 123709622509769) (lf 792718755963994124) (lf 123709622509769) (lf 123709622509769)) (node (lf 1148555360443678942) (lf 936823496263729160) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 15503646887) (lf 963875884313002048) (lf 1098986069003403332) (lf 15503646887)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 1130511268676403222) (lf 6510338137) (lf 6510338137)) (node (lf 3227943) (lf 882782499758440460) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 7674521152677973508110) (lf 1204363)) (node (lf 3154485291) (lf 1144024269602144328) (lf 9076770976141740277840) (lf 3154485291)) (node (lf 1630279) (lf 9298059827641410191404) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 90168208719908) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3342709) (lf 828743702276407316) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1135001672419213328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 59928820162573) (lf 9298059832039456702516) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 1062957274601717828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 100066497314844) (lf 1107967979624923158) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 1144001175226662940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 8265105227498765598796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 7674512142180183867400) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819095695) (lf 1144021519279570988) (lf 9002947953457562779696) (lf 12819095695)) (node (lf 4094074925) (lf 6420241643651337650206) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 1130537656284774412) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 5534689831825006821388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 7305793436785970806798) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 139646433132611) (lf 1108016358136594536) (lf 90673421238059478307651596)) (node (lf 48933166964805) (lf 7379508373079091216430) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605))) (node (node (lf 918828891447050372) (lf 3408255) (lf 972858890352525332) (lf 918828891447050372)) (node (lf 12953460909) (lf 98961684070416) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 7379562420672666271798) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 1130522267685158992) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 123151745048604) (lf 7305739405685070168100) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 918829986595848220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 1130485978969063432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577667257) (lf 738665112659066888) (lf 16577667257) (lf 16577667257))) (node (node (lf 29140078338053) (lf 900827139937992756) (lf 7674737348549831868472) (lf 29140078338053)) (node (lf 4362592287) (lf 7896017198347805163550) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 738671705165357076) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 7969669056758351577100) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 7305586274501646270484) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 95660598853648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 7527172397661583638574) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 96767425970224) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 105564055535632) (lf 7305658333195195957270) (lf 9346855575561)) (node (lf 64325255864357) (lf 963875879145439248) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966907023) (lf 9371954895824997842998) (lf 14966907023) (lf 14966907023)) (node (lf 892977) (lf 138004682096744) (lf 892977) (lf 892977))) (node (node (lf 5972877321) (lf 864780749256523806) (lf 8781587017975575740452) (lf 5972877321)) (node (lf 12953526453) (lf 100061195714588) (lf 12953526453) (lf 12953526453)) (node (lf 9076770979996205891734) (lf 1130533257969762312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566573) (lf 7674728314962298044424) (lf 8389566573) (lf 8389566573))) (node (node (lf 8412526040113556504708) (lf 963870386754863158) (lf 9076689904751377694788) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 918821191039942686) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 1062934734143586324) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 7969786150348663422988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3514795) (lf 7969741118750436147220) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 900806791724777488) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 972891882211819716) (lf 9371909855430677545006) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906726091) (lf 1062950677531951160) (lf 15906726091) (lf 15906726091))) (node (node (lf 82814444134824463330082835) (lf 123158389325840) (lf 7969876227838769135638) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 123151745450000) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223377) (lf 9371909865326282195008) (lf 6510223377) (lf 6510223377)) (node (lf 68727329415221) (lf 5534653800828964536328) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 783720904101576748) (lf 972868785957175334) (lf 1269907)) (node (lf 2056381) (lf 1144024264971190300) (lf 2056381) (lf 2056381)) (node (lf 123159866687688) (lf 828747552983023628) (lf 123159866687688) (lf 123159866687688)) (node (lf 9408965512754617893054) (lf 9076734907762302648328) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416508069) (lf 1135012667535679552) (lf 936857581124190278) (lf 12416508069)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 15101321425) (lf 1130522263792844822) (lf 15101321425) (lf 15101321425)) (node (lf 3375405) (lf 7969930265536739541004) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155659) (lf 3408175) (lf 972854492306014220) (lf 155659)) (node (lf 12416589989) (lf 918844288233209928) (lf 8707836089169320017990) (lf 12416589989)) (node (lf 97926681115943860034904130) (lf 810742496564248620) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1013431976714764496) (lf 1130537656955863062) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1140924421) (lf 3211625) (lf 7674638249566820237332) (lf 1140924421)) (node (lf 97318524510375) (lf 1134993975837704208) (lf 97318524510375) (lf 97318524510375)) (node (lf 972891882211803272) (lf 7896026217641687826484) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 139646432993296) (lf 7674737329858134196246) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 1144031961552699408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 1135017065582329928) (lf 123159329734856) (lf 123159329734856)) (node (lf 16980549875) (lf 5460875831733246869512) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 7674728336952530599984) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1144026463994478620) (lf 1466539) (lf 1466539)) (node (lf 761883) (lf 891797947766325260) (lf 761883) (lf 761883)) (node (lf 1040449) (lf 1062924286098735112) (lf 1040449) (lf 1040449)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 6789140487533087719438) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 963882483530252364) (lf 8781713142954398154832) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 9298077842039919706156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 1130500274633703462) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3449251) (lf 7969876226739257507860) (lf 42333143932939)) (node (lf 3288719405) (lf 900815587817930768) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 9298077846437966217268) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 936857584546742342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 98966046916740) (lf 109955994902556) (lf 7674593222366639472676) (lf 98966046916740)) (node (lf 101717107859607) (lf 900814488306286620) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400518164) (lf 1135024762163740756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783927) (lf 9076464691784659927048) (lf 17114783927) (lf 17114783927))) (node (node (lf 15033958558) (lf 963865983540813870) (lf 1071953475720249392) (lf 15033958558)) (node (lf 8389107741) (lf 8264916051025648255006) (lf 8389107741) (lf 8389107741)) (node (lf 1826971) (lf 1130500273023090702) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 891790798524825614) (lf 10000375941)) (node (lf 130304007577771) (lf 1144031966183538774) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120453641) (lf 9371756733043346669614) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1130538757541249062) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226311) (lf 89620801110032) (lf 9076861015148939018260) (lf 25839664226311)) (node (lf 12282405043) (lf 864791188308672528) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 9298059833138968330294) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976881) (lf 1130537660848177232) (lf 7449976881) (lf 7449976881))) (node (node (lf 118209782210711) (lf 138546787147804) (lf 9076626836764408348708) (lf 118209782210711)) (node (lf 35737953558581) (lf 1144009971319816220) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 882790748243132424) (lf 135804250415303) (lf 135804250415303)) (node (lf 135256306548920) (lf 7231916385199915925512) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 8707800052675719594040) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 9297978755151535980574) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1130500273425743892) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 7231862344203410636812) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3539287) (lf 6125057704176870785044) (lf 4764917767)) (node (lf 1433647) (lf 112155286536208) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485861384) (lf 918829987132964910) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577847527) (lf 1130534360165761072) (lf 16577847527) (lf 16577847527))) (node (node (lf 44533509398543) (lf 109964249595920) (lf 7305703369191469744150) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 109956800512016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1071978771065159822) (lf 8265042170506912530496) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 663601) (lf 1130534364192292972) (lf 663601) (lf 663601))) (node (node (lf 5973155849) (lf 918823944785068062) (lf 8781623046772594769956) (lf 5973155849)) (node (lf 499755) (lf 900825483422728220) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 698136016963354636) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054572732) (lf 9076680864566774104072) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10847144912193109418018) (lf 900825489529700416) (lf 9002947964452679057476) (lf 10847144912193109418018)) (node (lf 12953575609) (lf 1008893184392724510) (lf 12953575609) (lf 12953575609)) (node (lf 1827031) (lf 738675561106538518) (lf 1827031) (lf 1827031)) (node (lf 3195173) (lf 7969822179145682452492) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 6493920524759159963662) (lf 1204357)) (node (lf 828759099600830600) (lf 963880277192015907) (lf 1071965570348154950) (lf 828759099600830600)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 1130500274499485732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490004101) (lf 3539307) (lf 8781442893991406600212) (lf 13490004101)) (node (lf 131403519221903) (lf 819749693805658128) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772262603) (lf 7527136372163099492404) (lf 15772262603) (lf 15772262603)) (node (lf 7315497005) (lf 1130512371275055172) (lf 7315497005) (lf 7315497005))) (node (node (lf 5704425491) (lf 94568939094044) (lf 936831192845123606) (lf 5704425491)) (node (lf 31339772698647) (lf 774706000279355420) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 9298167929425630068808) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 5534689829625983565832) (lf 16443547829) (lf 16443547829))) (node (node (lf 10551816850382935736334) (lf 94568939421740) (lf 7674737344151785357360) (lf 10551816850382935736334)) (node (lf 2056363) (lf 139646433132572) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 972862741059141644) (lf 680011) (lf 680011)) (node (lf 794689) (lf 9003074032256896827400) (lf 794689) (lf 794689)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 738668411193950222) (lf 2483101701)) (node (lf 26941055082509) (lf 1144026463994478659) (lf 1071975465952804952) (lf 26941055082509)) (node (lf 13490512007) (lf 1144008871808499756) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 882796796832153638) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3391869) (lf 7674737328758622568468) (lf 42334217707533)) (node (lf 35737416605713) (lf 1008901980485435408) (lf 35737416605713) (lf 35737416605713)) (node (lf 112713566560397) (lf 1135006070466052148) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 108862053875782) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838659603) (lf 112155286855708) (lf 7231916400593078714404) (lf 5838659603)) (node (lf 135801968418967) (lf 1008900880973791260) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 9298167937122211463254) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421719) (lf 7231799291609604079624) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 352291) (lf 1008913530592428078) (lf 9003083061446384140336) (lf 352291)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 2056395) (lf 1130522263255973902) (lf 2056395) (lf 2056395)) (node (lf 3162383) (lf 666609717644263436) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 8781623034677966864398) (lf 13221666949)) (node (lf 130304007577765) (lf 1135030264486920288) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852101) (lf 7896026214343152943150) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 1130511270421233712) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879698046982) (lf 107213926793232) (lf 7305649325995941199894) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 963870381587218448) (lf 16308953267) (lf 16308953267)) (node (lf 14966988999) (lf 9298077847537477845046) (lf 14966988999) (lf 14966988999)) (node (lf 909393) (lf 138003205652568) (lf 909393) (lf 909393))) (node (node (lf 963870385950048390) (lf 139651063988252) (lf 882795693897973796) (lf 963870385950048390)) (node (lf 106115288719541) (lf 98961684070428) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 936833943771676680) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 792708308187611144) (lf 1040507) (lf 1040507))) (node (node (lf 12148056197) (lf 1144021519816441908) (lf 1107986671322595384) (lf 12148056197)) (node (lf 12953575599) (lf 9298023791147809767454) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1130504671472320532) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 738667311682322444) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 7674584206371291693076) (lf 11208302727)) (node (lf 61026184060967) (lf 138546786828304) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013063) (lf 9371864819434403758126) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 1130511270958104632) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 10939432976) (lf 7305739397988488773654) (lf 44533509398537)) (node (lf 134702322573477) (lf 1144024264971190288) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 7896125303430559924288) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 1108015258960576620) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933637640) (lf 963859941058854942) (lf 9076861023945032040484) (lf 1261056277933637640)) (node (lf 1007679) (lf 1135012667535654940) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 738675560435449868) (lf 6510288981) (lf 6510288981)) (node (lf 8523800687) (lf 8707754990291166740488) (lf 8523800687) (lf 8523800687))) (node (node (lf 12282355879) (lf 918839882200670272) (lf 8781623064364780814404) (lf 12282355879)) (node (lf 869299194305118384) (lf 9371909846634584522782) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 828747553654112278) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 7305793435686459179020) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 6051207674188580175886) (lf 1204359)) (node (lf 101166882275464) (lf 1135017065582231619) (lf 972891875701358672) (lf 101166882275464)) (node (lf 8412634141899923931268) (lf 7896071249239915102252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1130517866685792292) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3482023) (lf 7305739396888977145876) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 94563637493776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 7527172400960118521908) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 1130522266879852612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3557007381) (lf 95662008287260) (lf 972859989864153110) (lf 3557007381)) (node (lf 65424633159703) (lf 86867055984668) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 1008918473160163404) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975031351) (lf 6789068426640514777096) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671546511) (lf 1135001675037114412) (lf 936845486496284720) (lf 10671546511)) (node (lf 4362575925) (lf 1135030259721961500) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 6493893502061884063756) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 7969786151448175050766) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 123158389325908) (lf 9076861052532334362712) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 9298167914032467279916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 1130517866820010022) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3539325) (lf 7969930269934786052116) (lf 112711552835717)) (node (lf 11879702701) (lf 864790088797028368) (lf 11879702701) (lf 11879702701)) (node (lf 130306960629957) (lf 9298167918430513791028) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 1130534361642156102) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 13086916636) (lf 792723701350400036) (lf 5838921751)) (node (lf 135801968320663) (lf 819750793317302300) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1130480481410842632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372058511608756486326) (lf 675614717875765256) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400995) (lf 819754099167117364) (lf 882806689014251576) (lf 1400995)) (node (lf 1564735) (lf 9297942726354516951070) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 7231799293808627335180) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 6493929535256949604372) (lf 1006706695)) (node (lf 130303739076749) (lf 1144052856904466556) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 7527136368864564609070) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 1130517867491098672) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480967) (lf 98960543219728) (lf 8781388851895389683734) (lf 10671480967)) (node (lf 29140480991253) (lf 900825483422728208) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040730767) (lf 9298122883533751631926) (lf 16040730767) (lf 16040730767)) (node (lf 7315726417) (lf 1130537661385048152) (lf 7315726417) (lf 7315726417))) (node (node (lf 3825393685) (lf 810734798842003486) (lf 7969930278730879074340) (lf 3825393685)) (node (lf 12953526455) (lf 1144013269854748700) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 85221278810120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056435) (lf 7969822176946659196936) (lf 2056435) (lf 2056435))) (node (node (lf 125906229502117) (lf 918841538581725238) (lf 891820485338775620) (lf 125906229502117)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 972862741596012564) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 7231916387398939181068) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 6789149498030877360148) (lf 13355835527)) (node (lf 61026049810471) (lf 810734797835190288) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 1144009971320127534) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 1130522266074546232) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389090457605734408) (lf 117660831105040) (lf 8781478923887937257494) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 1135019264605519888) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436448785) (lf 1135012667535818816) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 1130538762775740532) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 1134993975838007326) (lf 8781541983078813581350) (lf 221203)) (node (lf 1548467) (lf 963880277192015900) (lf 1548467) (lf 1548467)) (node (lf 15101272279) (lf 792710508485935116) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678910) (lf 8707800026287440527368) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 1107993268392362052) (lf 127005875364007)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 6510288977) (lf 1130512368188047382) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 7674737324360576057356) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 7969669057857863204878) (lf 1335435)) (node (lf 3020251147) (lf 112161125466188) (lf 1062963868517335120) (lf 3020251147)) (node (lf 47833655336967) (lf 9371846803936382615596) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892547) (lf 137999715991588) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 9002839851673342902292) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1144008871808172048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551661581) (lf 9371846808334429126708) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1130533261996294212) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 100060054863900) (lf 9076861016248450646038) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 783720896249823260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 9298122895628379537484) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880279) (lf 7969660047360073564168) (lf 16577880279) (lf 16577880279))) (node (node (lf 8191210140077751713934) (lf 810743601377476654) (lf 972874283515314224) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 7379472335485979164702) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 738675560569667598) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 6051198665889813790732) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 7674728318260832927758) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 139651063988308) (lf 9076870070726705397868) (lf 90673421238057828838834188)) (node (lf 57729259987013) (lf 7527082325669036064814) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549))) (node (node (lf 112161729912970) (lf 3441023) (lf 8707836061681529323540) (lf 112161729912970)) (node (lf 105564995961004) (lf 963869282075574288) (lf 105564995961004) (lf 105564995961004)) (node (lf 8117504253868195217548) (lf 7527136373262611120182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 138002668781648) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 123156241842204) (lf 7674674287159932289060) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 95663149137948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 1130494775062216712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443449529) (lf 8707601867903835865096) (lf 16443449529) (lf 16443449529))) (node (node (lf 55528894341157) (lf 918833290969448500) (lf 7969885253729721565240) (lf 55528894341157)) (node (lf 8523358271) (lf 7084369466302363254814) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 8707538819708075819020) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1543626759) (lf 3359063) (lf 7674521155976508391444) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 98959536390160) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 900815588623450158) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 138000521297968) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175854093) (lf 105557613084688) (lf 7674593214670058078230) (lf 26939175854093)) (node (lf 64325255864341) (lf 1008911876090232848) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040648847) (lf 9372080996614564446262) (lf 16040648847) (lf 16040648847)) (node (lf 7315529777) (lf 138005084799080) (lf 7315529777) (lf 7315529777))) (node (node (lf 5973155863) (lf 864777994370547742) (lf 9002947946860493013028) (lf 5973155863)) (node (lf 1515701) (lf 963870381587218460) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061472918) (lf 1130534357481406472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 7969876220142187741192) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 963870381587324982) (lf 7969930296323065118788) (lf 1368103)) (node (lf 17114325151) (lf 7896125284738862252062) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 1130533258775068692) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 792710507210866700) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 747678908983590932) (lf 7305658333200028598407)) (node (lf 91277957943850287122169894) (lf 918821190502694928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7969930299079227113608) (lf 9298167915131978907694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 138549404860432) (lf 882787997316579350) (lf 10134659219)) (node (lf 134702322458773) (lf 138546787287056) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 9372081002112122585152) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 6493884492663606050824) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269899) (lf 878297596391964716) (lf 8781623047872106397734) (lf 1269899)) (node (lf 1564851) (lf 112155823800348) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 828739305504964620) (lf 778333) (lf 778333)) (node (lf 1040509) (lf 972852293282758664) (lf 1040509) (lf 1040509))) (node (node (lf 11208532105) (lf 1144019869408149568) (lf 8707800060372300988486) (lf 11208532105)) (node (lf 1728707) (lf 9297942734051098345516) (lf 1728707) (lf 1728707)) (node (lf 123709890961617) (lf 137998776467478) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391789) (lf 936825695286984716) (lf 3391789) (lf 3391789)))))))
set_option maxRecDepth 524288 in
private def p32987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f361bc8294a79700fc04853c9861e07aa9e3c5a90aad4f1625d841aa7770fe402593baa7874e149bf9317835a4c5a9e0c2f307254efe02e9312a77b0fcc18b9359272e4dfe9bf8842a77712ec20b44b9897212bc2d953b98a9a16ca9dbc19702994e2e9c587faa76b197498852f5a5ea1fea144c289048e027411453b3895a16ca9d8c05d26214ebe38e862ca75b01749c243338de20e4a196c32d06660e4a9d5c16120de065c99d487f915621fc307483982aa43423ccc79910714ea6027932ea74f20fc9894245808e026412280b8a74b06b402d93178cc64c5a9d1c67b0d494e86294830d029d4e7e3329302a73b1ef43ed5307a60e20d29cdc03126dd4e660ad90d0a72f06b433281eaa72b22c443b85f8a72700b49815391832e40b29c7c26d03d14e36421937f03d14e2e412884526254e260b3913ea70f011c3bd538587e619842958426a4af002c00d9256a707002c00b812284a309441228392a7030314004537f90e61fe29bec6230d7d4dee3188674a6f34dcc33a53778cea4dd69889373a5ce22129b8c26f03d14dbe1f8863f0a2a102a9b6c7ab25eb2094422931088470fcc211455f87f611b497a455d8aba16842af536b8dda192c31653698a2e102a9b3c06f01214d9632592f6a6c70fe492b5361808e4c7a9afc31726914d7621c846b0cea18d48a5535b805e00ac7e553598cc214cc213535790e61ea21a0c66d00e210da19fc33f06fe0d02995c03f26554b7e0d592dea69306b49a45355829e003c04853538fea4d4644f87b2a69f18a430e8549086d4d36007800b02914d2e005814aa693196c03281ea86171c94393814c860f0c2c1bb8306a51b179c215855682a30f74946414d82a2005c0a646ab891a138a353c6ab0c261a9a400c89710014d1e32c8674a68b087414153438c9e07729a0c67b0d7d4cfe04b80b8a67b0f5419c533b81fe052a99cc6110c261afa99bc7bf094a20c442a521ba436485c3609218a66b02bc5c153338c8e49c2998c8a9107a4c420e1c1ab006a08d40e1532f81fe049a996c09701b54cae04b80bca65346648cd86c1232d4c9e0da81f98cde07e2992c3f90b96106a40cc8a710314c8e1fc864f08354c861e786bea63f025c05d531d82fe02ea174c2e902414c6e0db8223004d4c0e02e9302a63306b498bc31103d54c5600c862ca6271994988c3f3084922661f98069084d1fae3f5889111314c3e0278122a61b06d4335862ca617494c3d24543820e150c28953098bc2138a3f3c08b0fce4c1e45587a6a60b494c442530387e61094980c08b107a22a43d252ff88be11146a652fd84420a5297dce8705b6378a459c8b310b7229c42d52f981b6138a97bc3f908f24bd60228418a5e718b43ab86f30b654bc60278418a5df00243f288a90f2110261f88408a5db00d401e8fa6a5d70fcc21052e98fca4b9e454883ca5cb06ac0e152e380da0242377c7570ddd4b861f8863508a21022377c6ef0b654b7e16d86370072071296ec63508aa19d23bdc0ff024503062f883df0ef502fe05f800d01814b6e27a80f28e6b1d542f487350ef14b660ba83c30266064a3b4c3d30eaa1c743bc45838eaa0f4c2f187790cce0eb42e687690cf60492255c5e325ad1296252858309554b5e3aa83d30ef54b5629c92d38f3e1f72968c5cf0ed104a624887590bda1ac43bd83810d0904963a987670ed21bb4322862c800f049400781288007001c001849b01654b3e0278414a59b144426985588f2b00243ca8792a5971d5438e87790b421be23e3c8a70f8d4b261ee877ca58f18dc0e152a387f64a8a962c71b0c1619d2961c197257a05440a583d5051204141c983eb03454b06163833aa57b065c95e80daa57f013c09352bd803a052a95dc8a911094ae607f814e8efb1d543be52b187f24ac295bc3eb07254ad61fc81b300a2009a959c61f0c224ac620d84ff08314abe32384b70835226e95686748f331e6444d44cf8992133c2a785b29b6b36dc6da85b2a55b4a9444352ab8c9e014420b52a990e620e2953c1970292007406d52a591561f9a951c54908de10da950c10107254a7e07f804d0fdf0bfc093479d8f3a1fba04fc17f013d4a6e2e5848d0a0212fa948c4d325351f6694887d8a53b1d543bd529b89a20a6a94cc75503f219ac337877ca52f06d40fc529581fe0522949c221056e0a6a948c8bb10e94a3e06c822105354a363aa85ed0d7a1dea945c1b50ce207e23d6c89f0f594a262e584bea50f1d4c3b45285915620d2941c87510bf22ec42f48658f7a21da3ffc8b10ffd218e43e88648f3f1e7c431481b90ca21f440d528185760fba93fc83910e61fb293ec811114e1f4293dc3610e911dde3aa8776a4f319d493bc8351156221a93ac2ad18a949ce15a82ab154d49c633d86a2916b088414b4895a49622d23d0c7a1112949be0db81b9072549661dc9258a4db1e843dd80f28f9f20a43dec8b10f9d1e8e3d187bc901f22c4407526b87fa0ffc2d9526991ce238c01352678a1614e2932c68d0479498e163926184420ebc1c9525f82e617240c3525d8a2616ca92dc3bb0772312a92cc2c30639495e3258418a4ab1f94929c8a90fe1201645d8804a4a3073c10a48af916222ba927c827249b22ec3ec47e190fa1f8245cc8bb1171492e3d187d4a49305cc0558189248f03cc922c7cf11621eda921c49109c1) (ReplayFast.packedGroup 6 0x208c21c843f2296102c02283f922b2106432386d522b5208e8ac92c3255d1f563ea837310fa208a957d2af22a14bc607f92f0a60b0b4c0935277a4ee449a961c40b22b218cc31a915f26ca452a93bc40b280649da3fdc8250ff510968ac84490cb24b0c3338424a5eb06b41f987f1107a07ac9d08426a5e30cdc0a752bf80824b8a957c65926ed49de1019132a4bb12342615243808a3cee0358090942b19ec92148ab8cb24bd2452c6670cf618b2445c03b25ba49dc9574859a62e20e69828674906b17bc3d4c48d09c1102e79d9159081611648a583f908c2455c22691510872500c8998e171c2a1ea441c804f259e106430a86110c96457c42c85290a8e15248b090d10cae22ac375871b114222443fb93491069216692e857c90733cec8ac840b08b2452c1fc846122ae11348a884391072152403d84370cd2109241cc8391e751ea679d9159081611648a583f908c2455c226915108721ea402784190c224fbc868854928191ea69f98f3a8aa721dc295c8b110b1102e79d92bf224e016c8ac92bf224e196c50a83fb0a5614a420591571e764eac837938921a2153c2aa855300f64584452830d252a4bc48a587a911154bc68ac92dd0f53222443987a928314afe9f0935ca55f0fc431a9368942b14ac294840b22ae3cec8ac9151090a0fcc32c805d084e210c439888902c641bc9a392dd0c5e452c1fc92f09117013c8ac8e171c2a19d49bd862f22b6106c95793b28a57102c8ab940322663cec8ac935d27324d6c8b08657277e03fc295807b04024ae4893830d035a016c0f587fb104a222c95f452ba77e45649ad91610cae4e649ae840b22ae3cec8a8848500ba4e142958843142a21cc1ac888925724b7433a800b229618bc20c53bf9e76102ca009156a6b74e649ae940322663cec70b8e1506524eac83780ff2572053400a800b00aa01ec039819922a240b4a09935b05d2094405c53ab8816455c0b18f3aa7334e2486847cf8f9e0f929c4c40b22ae057479d538187e6503a9aec40b22ae4e2479d53598dde16cc0838512a587456433a937b0c66456c8af936b0cf61096364915c8817500c8998f3b22b2109420585290a8e15248b090d100b2056c89f88ab114a20d2455c3171069102ea0191331e764e64205805b106b0804893440ba7321094a0191331e76456470b8e15278a434403d93ab277e458432b935920de00b404592c3205a1cfc8af86330cea221445487f1081619c4334912722ba1e4e0d6827b03d1102e9ac906f00f60fec21b8201224e06b48ac846b26ba452c443888507e218d445588a9106a1e4c3f8840b03d2043c9c0535980f6456495c830d064e449c0d6935903d54eae21293c521a201ec1fd91590f561ea49d5882510e6449c44587f9035a196c0f5830d029e003c33a935d0c5e18d420c914aa7930fc420553c5a73245649d591270cb64efc8b0935f26b31fec412888b26b219d29dfc73d27314eae9f093999e7644fc9cc805500b2015c86893ab20594e6689f93f1084a01ec9cc941b1e754e6621283fb280644cc79d91590f564e64412805500b6016402b888b224e43448168671051610dc0fc91610cae4d729ccc42507f6500c89991590f561ea4412887311161fe49cc807b277e458432b931726ba449c3388436a77f456433693ff26ba195432d915d27da449a9c8c1ad03d5182e0d6865b2791109679d915922a20fcc32c805d0c161094294941d084d4d663199410851319fc1444425a2a23cec02e935921a2507c8939415084a3cec02e814d277e210c4398889278a4d6c9c853bfa77e3cea9e2d159268e18d48a5804b278910968ac865907e60c342129396a82b50548a8541fa2a2182c9f0d403040244ca9acd3e122c245443058f3b00ba0fcc8ac9359283b210c4398889280e504639f915ea7db0a340fc538d835a4ed413d938ca7c3454439e860a914719649b644258ff62094212460ba27e3cec02e91590cb20fcc10a94110a52109c421883d10e622a444488a30f4a4fb4868854b00f245840b0934720de182c38d9387061a4d6c9f05411842a44fc79d805d27e201e4a0888250f56506e0b0906f267650660cb902d270e4d6e7e5935b282f03740454425908a10920fcc079036a0cdc0fc53c587f2456432c934726f618bc9e2915aa82b3cec02e94138f562094a08c84522b24b1632c9310914b196c0d681eb0ff6209444588a525894afe96e8675229618cc8af82f9257d503e2968426a6e306b49b8540d80f610da92ec5cb086e005c24685e124b9502e32d938ea7334e6479d540981d2022a9cad39510b1501e3199346a80b19649ba54038dc645629dcd277268d4b2635e92c88aa315449dc48838ff6183c4128882a803058c83744dd89ba16ca9ffc3fb00f6155421b53fd80e202429fdc3e1034513a624685b289cb13942d184e8a7f318fc28d87048f5f22a43d74839907241ba9f9d3f3227d4fde0cb814aa7eb011404853f382c241ba40fc8bb103e0dca9f8d0d127df44fc9f6c15b1e754fae3ae8c26a7d30ebc184538f835a4e3a9f3c137084d4f962f08606a7c70c3c9cb53e1a7224a529edd3db01214f7e9a980cca7bb1cb419f53db8082055c83753d9a2ae05949ebd06f27ab010404853c380d24f0a9c5c06927164c5a9e9c72d0ab94f461fc8418a79f16a42d18556a74f20d44558069274d)) (q (ReplayFast.packedGroup 6 0x139c2468fd1205e40c636590309fa341d40708fcf0d963f4283ac06d061a4b44572907506b244ec24d8fc4a0eb0d1492c833b058e2ae453281170d9641d2968d2d126aa0384049935b0a6314c48aa845122914d6e21b92770ca64b3c030939126b31fd49a880caa6ab3f3c2288fc6a6a7116c227914ea69f0d640a6534380c2502a991c65b03d14c4e3348436a27b450c222913ca5eb40bc222902aa5e34bb495386e522d210ec931914ea5db44c42229136a5a340bc2289028a59f44ac22891229c3b44dc228912e9c3344cc507d37f22a1249e24d92e08ddb1d2c37687488a63111421d914e84e3018c957426ba55644ca0c0c3f3025644dc8178e191c3a45b47e7907300c619840498033262221044229351019a032c1358271031a052c07c879b0362283c29881930fb60dcc0c08926a5931cdc376874aa2d31b9436f9168a58f05948395279893600dc31a927925c14af6066935303d14a2e9459153088a458a957d1330cca09b4955c8450ff607a2924c59724914966817912b1f9e49648b58061012609ec9ef81eca54f44c43729154a54717843555299a0e61114836528b88b6110c8aa52778ce210da932c6830d7d49668959155062238548b652498b36138a8b0d26b26b1457603993549c2f0e8c92448bb808e385a42cc65b10b122c632e938c9153014499148a780e64a9a450c0732579225e0da929891230e94932440b87f2102a447c07925e1223622494069103015ca05487d80b64e3a439c3f926d521c603493bc90df01a49f142e982020ba2429c1ab258d160e2c184aa830f05cc0c3418f82ea063a0cac17503291d7e3a6875e838f06ac0e341c1835607020e2c1ab038906260b98188831705cc0c5418382e6060a0c2c1730309101e1f88406881b0fc42064831868e49620c9c175032506460ba819083db06b40f641e5835a0792213c3f3084d07a60d681e883cf06b40f347718e9e1dc2214c3f308512076418881c8fc720c43f147d790621f5a3e5c8310f951efe41887be904b21f442947c990fa1f223cdc8250f351eae41287aa8f2f21cc3cb484390e6210a428c89710a1212644b88488f77225c3dd4791914e1e42423c8a7108d204645388108f8322c43e0437391620dca426c8b1109921ae45d886a8f8722ec3e140fd917603f240ac8bb102921b644888a0801322a40044679911e19e2435c88d0cf1183e440860e8b2b21c42ca486990da1652410c86f0b291f0e43485948f8321ac2ca437390420dca07ec7c101f91e463e180fc80131e4400447978f2e00223cdc79b0011456e31186a2a2b3018c9da515780f64d3a8a8c069272d0d061fd8340a297112c9d6513f83664d0a0e1c63d0385150e1ff8542a26701a4989512780724bb2868c75325a141be1fc92cea05b01ec95146f98eae1be2114c1b704511dd63aa87748ef31d543bc41dd8366077220ac3f90829106e1fc841a8d0b1d6434247678ea61d9a3b2c7530ec91d8e3a98762886f0fec21b42d183720b42289c3ff0a25067e0bd819e8ed71d4c3b5441787f2105a209c3f908253f2e2f692c89c2b19b49ff4289836e0a2239ac3d90e6903063aa80c0911701f494547b387f24aaa210c65b113d102e2598416866b0e1c1c0833a83d707ac8a89159066a01a4893840b04064d6a132c65907e64de421041eb881609940f58205227e1ecc239915702ca41bc3f8c0410ef51ece2058265040a44fc33883fb00da10dc2a493d883d7456420587b308da452c23991570872449c32d826511164b74837888501fe22a43f891590cb606b4205826500da10ac70a814b03d6065c030902c8f67449c3d9913f22b20fec205826500da3f2c8ab8549086e19a48ae820d0d9a44ca7e5d1590cb6102c132806d21a2452c22a888b27ad1ece89383fb081609940368fcb068210dc8b0866922ba1ecc8168091001e4fda868c40b041a456c8994fcb84ca15248ab9159224e196c205806d01220114020914b20de227e22a888a8f67102c132806d00c209ec98b87f5113e1ecc048800f007e052c7e5818d26d120e632d81ad107207aa178c2f107253856205846d229611cc8ab84390856456432d830d08160994036814f01fe222c83742658816434493b806f255e44fc0ab906f27aa4abc89f90d102be455c205843908e63854033915084bf097c1bc8264a587166c273515b8816456436c915b0c8e157a957c40b040a49de93b935d041a102a93bd0d1224e019493b8439227e102c8938065066a01c49ed52779c2a455c868815f227d385e090801d017138568688e1508160cd421291612586456470b915f8cae20e49af4e17881608148934e15a2b2102c19a842522c2195c96190d1227e2164893840b08e6055c837804126cd109623983fb0a8e0d0220cc67b0d410cd6205841922ae4d7419a906f02ca083489f433588164abc868806d22b2454420c9157089249dc32c8e171c2a010407f93890c6618d48af914b07f2049c17c82fd227e4f0c97a91611152221419a926f08490cd619a819902914e2695790d101fe102c036915922a210648ab844924ee4aee32c92f525764d1a9b4c093019d4d768ac935b8dc644ca957d15922a210648ab844924ee057c41e93bd227e18cc8b0873b22bd498e32393ba907b06b432c83f3268e221445487f1107a4f9c0f5482387aa498a20cd15122b2) (ReplayFast.packedGroup 6 0x4352895d23b2246080c8c09243087211b490a842120d5449686a9228a247196c86550c980d60244101923b2302432432d900d20d6221c4429285011a249c90a84712451432686490d78dc248a2864c06b007e432404850d589a64852864c4d7247e195421c8471242a432404690cb84064602864c88520d541ce364923ea0db12cc283506b841245bc31b8674898f00fc93c900c811f023c91491f9246e414437291ad00c218d432d820d23a214c444f8675061e431c443911f254a03fc104916f007a4c140e244c18982166c26350678cca01a4137826a9fa70a4c335929681670f5c19e405f85a6001a001c05f000602cc0f5488f80ce4e02420c7070c59017e001820500bd0266124867f013118261e683ee8197007405d405f83d6419c02f84391082032c23c860900c61b94817912e8197419c06591371082107402f847d00063f4c0f5916922c6450c0af90d50cd60fe40da86470cf618b48a19163111e05943a390730e124ea2447d163111e4b1a7e9c841083a1392420c05f108211cc00181eb04064a9a420c003040a017c047906703d621047e986e52269210683581eb0dc22102835c1eb0dc2450c3bd92c6a0cf080c00148419082450a818c5a70b62138a817c6590c6a4dda815c61b0d4140962f7819ea02f1a0c04cc09904513f4e8aa847322c5069e2f981a69f9f12649704fcd891a12f27e3c3d9072507b609981ec9f8717cc0d24fc18b9a1d8a7cfd24927c90c96192814e9c3f01943054e1b8f861f32420c15f21a920de31a915e800707ac00180cb0c131b9c89b400380be10e41068003019644ac8a1935b22aa08348a1847302be458a001c1eb00061b848174421910a02369739132800707ac0018fd280671bcc2894003841a017c046808f0872000c01980cb1c3e386c8aa912b2286018c89988b125323864422916b061a0c443fd814f029a45b40f4801d020a041c3338267249217bc35585b3017a1a0412883df0d7d032e37081ea8067000c106805f011a10e4239846d006644848a1913b00c218d406580ff029e03ee18688388197450c32d9140806707ac370916302ca4e1c839400380be07ac00184390dc245548958fcf00c2024c07091331c3221041869351029a06340654003841a017c046843903d611cc23680fb000603fc99d814f031a0c347e3803301c23f0c7e040338dc244ac7e78061012600dc06587b126a24a143fa84090c124e42001c0031f3e44848a1842120d1000e1f8912920e23f348b181ad00c200cc0708093124e20cc41b80090f5a04340014f9f82ca419c7cf90730cb649e207dd13b229a059483580ff2676053c0c6830d01f53f1e836849b1f8701847e785318c6a20e207dd14f22463f1c030865b27220384049935880bf07ac298805f0167080c81786e52049017e0f580b301f614c4815805f00de49dc10282032062405c896815f226e44d432c93cb26223f0c41f92e7250a2214493912f26ca44e483ac6330ce940c680b9130924f00dc493502b8406432a814c3ef06ee0ce2811c63f2791405e07390289f2b3e545eb813319853e5609b8135178114c67ca902f0a62409437281ea9f934e449bf84269f8b04dc21345319f2a40bc05980fb03d6405c8118531205608349ad90269f2b3e5407d80b303d63f147e480e70dc244da7e4d02921913f167ca80b32062083407d80b303d640a47e2803f012200547e485ef0d5602ea7e4c1a3057a02e27e2c0e11f823f249ad8fc4a06307ac7e9c6e121a93e56038931301f602cc0f590d71fa608347ca4fd380e24c4c86b805f06820cfc9e58091008a40c40708fc11f9e3f1c7e992d11f8940c6574813715913e560388091007e3e54814cae9026e04d45648a7d1c3b17bc1eb819e81f703ec0f592f5205e14c60389313206103ee07d806f24ee49640f58531008a15f4945841481f703ec0f59125016641d489e820d00be4bb4814809325e23872814d29901ce40a294cc65b0cca4552892d125088a44aa89ec1eb01f614c402280b3227a0242945c5fb0d5544f683a9383227a055c94c4e1d9f9e11147e440fb83d602cc92c8071262610dc32990d700be03ec308820d27964bdc70e935501ce024c967902984da4af207dc34100e24c4c21b865321ae0cfc9e5809127aa00a402292cf26aa0384049902901f641cc228906aa1af435436590d6a4b307ac9459259219f01149fe50cba1aa1b9486550c9a192018486792af21954d6e1878e188137026c05d5141a27641a48a1889f22814d4e24684bea5a318d442c5259a6a645342289162a293191c92e51478be2067a86cc5e30c0d41d686a8445219d40a603090752052433418b9146a0eb0184814830f06224362814c1ad11b24e443cb87f89fa3126c2044f9581ce03847e14181801220ca059d2e3007e0114014800f00da07ac0a7830d1fa202cc817902b1f2a40a4493883324a6454481186e504064092059cfd103d601b49718045007e003c0a5818d029e0c349688041016638647e085ef0d5606027e0c0e701c23f0c1018fc0830301b418692d11c32018c572906d04060cdc0c08659262221049a880cb01261b947e1506d9f82126c89140b3805245547e4914920da0384049849b124e20dc3d680b302322b9a7e8c1eb00da4b8c022803f001e052c0c6814f07ae010420e84371c2a49dc98985ef0ca6))) (q (q (ReplayFast.packedGroup 6 0x8ac16980db117645b4863502380be137c8394fc989ee4cea778c5e30ef13bbe26f92149dd7065c0a9489b8a36408a440c0ff0cca023c7c8805b00be065c9fb92950a520c347e447ef84ce229a198d07309ae017a146c64f08ea102a122c81f101a0b9a02fc331011e3e44828805700be47e4018824501164d5c444828d2476131e31a8674851b0a3444d918085d3196c96e4245a0a2023c7c880e3235a131c91b824507da4b42122d051011e3e4406e900d20d6038c8d68245008e3bc477681a30fde47441748881265e06649e04881811e3e44263923702ba447a3f7c08f1f224504263d051011e3e4406e900d20d6038c8d68245008e03949148ef11dda18140d281a907a20fac1c9810102450cc602f91f920e6023c7c8845308820cc202fd06b051a46040478f9120a2015c7758eef00be4034263923724761fbc8b7802f110241b4045843908be44b4837506d811e3e4407292290c0a41b2440c637005e196c02b87a70f4a4a949298853038a2204991939105860e7413a827921af207c3fe823c8fdf48ec02f900d115212cc86b44c7a476017c806828d2302023c7c8905108c249043f780e301ca46b491484b3017e08ac126916f005e131c42947ef8fde41ac027808f1f22414402b808b02ba059c017911f23a24b3c8b75241a0d618dc319916f22bf490417f80068fdf0a348c0808f1f22414402b87a526ae494c444923b0cb61184440915f272246b49b487ef23a1457e9ab8889051a46040478f910cb6118433a405fa47641ac027915f26c64904319808f1f22414406e802b00ae41cc9e8864f22de017c3d392b70115017e0478f9100564a9402f81c4a2bf0a348c0808f1f2248ec32d905108724bd43d2925300ae4e449ab88890fde457c8e847ef851a460432d906b009e0c3c88f867501fe18dc319916f0fde49028afc28d2302023c7c890512476196c97a87a524a621f48d6935711124da433a50c989a2130a835c08f1f22431c93f808f1f22431c8af923b26b246b40478f91005a0a348c0905100ae41ac06e80e5201a48a41f6860520da47e422c863526d611bc90a9133107e211495287fb21924c8c13382bea6d741cc28384d1092a485499dd3a7081141b623a906ca0d748ec14691810cb6023c7c8906b27264cea9b4c637040e45ba9acc28d2302023c7c8802d20a2015c83980e326861fe49ab808b02aa058c22f844d223e48dc91492150cd240b2146c28d24751bc637882d0a24717b43bc506b811e3e44226935924290a368359215051a448c8d65367809610529aec46b27a141ae0478f91051a46b49ae91f926ce00bc015916f201a22a4259906aa6cf19640478f91089a0a348d6905101c64c0a9aec659011e3e44226828d235a414495ec0e325794d66839808f26b23e42982c22907254bb63418228851b48ec8399051011e3e44982828d256f117c2268331a452134490a428da0e60a34335808f1f22015c7788eed25ea40340fd916f005e022c072922925da447c03c8201252e4744198832b02c2094486382bf048a4ada9acc45f09a248a2982c08f1f22414402b930526774cec90a535587b21de299dd07309a2435a982c7a525ce023c7c8844d25894bd60158057282d4bc6327805127a115162a285410b654bb60478f9102ba056c91b91d10c0a0fb40d4516d811e3e440aa916ca5c309ec99152d182ce4742967c0ff05ea0482839d07324754b1e02793628817012c20552bd80624c0a956c4a7254f214441044dd89b6137294cc65f26e149e616e9278a517190c20451698cbe00ac06e9168a4ff05848e852798c82071292cc44126213f463218fd0a47f0b1c19e516d832e447a8b5c26701b545a613d808b261607a28afc163246d450e4219310a283059c91b513d8be606a2047c08f247544ee01a822f25c944e601d82db0389023e04786e3235944de034865b0c6a10fc9bb513590b621a2898c03d087e07149569346a25f145c9e450cb88aa432a891c6e50d9a448c914512d896648a2895c04301214496021825ea197190c972927f279141ae37292289137196c91d408f811e432a263c65b1135023e263808f218e0834104923b23a245bc32d92df255a41aa864c22b049a214c8b7460ba5be18dc44d44c7898e4144030808f218e43249149125041a474489591f9007608248b7864305b607143f292532476196c305843f03d2447c90a827b205a19a491f512ba25608248b7512b811e431c21c9125041a47449b2924105be131c8288061007219040e287e524a648ec9fa860b00da447a892d0c92452131c8288061011e431c91b923b0892196c90a820d041247448b792df0fca494c0f4827b2247134491f50c9887248ec2228451242a433c8fc408fa1924854038808f246e11cc9ea50c9898e414403180410406460486493d5041a01b410491d1223e48ec8b7886f0c6e1fcc95290d5088a10fc91491f926c6490420a82dd0966071401a900ca1ab0c3c41c50c9811e48dc23c91f92476131c8288063087240ba047c041098e4144864911f00da03fc047921500c6024421c8203041248ec8c0916f0c6e4aea047c56300da131c1018091230210e42368471011e48ea864c20d02be4742263d23b225647e42638451087e4492263d12b23f208248b7923b224608348e882032302432426380412452431c96f87e5011a) (ReplayFast.packedGroup 6 0x3aca047c6570cb23bb4759854708de49da042c0e9011e1fb49ab80851d660174220808a810b023c3f692a926ae1f943d7808525ea3f446d48db2810b03a422980851d8213442698ee51b66024c13980cc864f00a40288045009e08bc7108d5b1bba058c76881551c023b6442987e524a605f40bd8161269a052c73e830d0a920c9c75991511c7936a62698ec09b4b058c7684da182322ca26ccc17b1afb18140d24d71965204646104d6f893e1164204498d89be12024bfc1171651233e2049307011508ce28d8c20846335bc118898d119e244c11993bf1b25244e77286cd1db1233e1bd838d04c208c40bf817d0366009c2cf85b1256a13149eb8913119e0dec1c682610b3e16c40bf817d04624ad426281b3004e26340dd8d6f070635f414b897e846335bc1bd838d04c205f41c1817f1ae208c411793d71b420a5c0da80271b4a4f043638d989b4b08bc48988cf919e365a6d0c22f12ff25fc6c585b102fa169c0bf8da1036a009c1fd84ea845f08bc9de8d96846335c46b7837b071a09842d8817d0706167c0bf84c507f2009c0da82971b1636844bf822f0462365a117c22f046638826d0cda104e609b47204da18b62169c2cf85ad1b4209bc6da4d8b82fe05ec06d4d719ade0dec1c682610b6205f41c1859f02fe05ec7308d751cca38346b88235098a0fe401381b5052e38944bf827b01b636926b7c37b071a09842d8817d0b3e05fc6b78e611aea263470682351ae2130c26283f9004e06d430c8e252192070c72887e50cca01a492981e902f6254426b8da5019223326b8ce0d046a05f40bf93d7093a127c72a8e4d07f2009c0da8619082e11dc109498d9aea39841bd838d04c216c40be859f02fe06cc95a8027098a393424f898d126202ac4764d6f86f60e3413085b102fa0e0c2cf817f278a450c6c582951b5206cc95a8027098a0fec6b78d711ace360c6c38061255e10fc6c94d6f846635bc4bf4da987060dec1c68261278a362c14a91430b6205f42cf817f046208cc71a897f004e0fe42628d6fa7ae127c717826d1b5108c66b88d671ade09b4118897e9c6b0e0c1bd838d04c24f146c58295228608cc4bf82ad1199362e8a1837b071a09849e285b10b3e135c26184df09ae05f40bf8d8b04664f5c8b5849d07f24ad471a8ea7004e07ac33280690c32070c20b87e508724cc26c5c4d70dbe362a985d30b01154f5e0be817f13122634013516ba2d6127424c8d82a2d7362c24f8e90a2870dec1c6826102fa05fc8a180271b2e06cc710822f121e45ac4c480ad119945ae6cb81b31c4208bc2d8859f0986135c46680df1b6543262d8859f22d6432420b516b88da084a8a1c37b071a09849e28ed91c7a0fec75980690cca0fe474e843f228601a4332817f02f61fe49a181e922d636ca9e2c5b102fa167c0bf81b5004e0fe41fd84c527ae365c74e8eb3006e4f1471081ff1ab63b6407493d988b2196498153c5845e4f129ebc59f0b620fe42628d7d046226349eb86d91b254f5e1fc849f0db23a626becd7d04664f164c693c19226233e05688ce9afb05f46b781fd03fe35f469a8161024635a29dfcd990d9a35d24bfc17d02fe25fc4be8026a77b08c46b74191826a064218ac21d0e9e08f486b87fd117220143b8831504fd4eee05881888ab717ac39681470ab54ed640c882a8d031d6434085b2a76716f486e53ad8282051401353ab83ea084a9d4c2ff27014e9e1fc83fd097909062de9398847709041b3823aa743030c2755399874602ac0c45397a3c23dd422091fc9167170437f875f11664e329c9c54509c54e3628585690a414e263118710a70319340ee537f8bce10d4275429d8e4a17a43bc4299853a0e0414c4fcb8e4a3f2a9bec1ef067d4de61968214a6ef178c9b8c3dd25394db614d8201053d4dae2e69286a6d31bfc1735359875a4a1a99dc2a7043a1a3c058823ca5b7385493b833a813f124c04f52378746408c37f87d7116e48da968c61d26f94b3e40f87fd0471202e4058282a56f17b496b527f8e4e1de2920c74f0e9a344a405c7e1101548ee10e82a7047948de34885c50ebd48a60408214a42b1c343b351f98b1214828e8c1df0e260cfa307c7970c1d46b633d86450d4146060e48300a2df1cb42ad516d858e0c128afc64727a1206e40d831ca2830ecc89dc5cd0ecd44b640c87dca23f1f5c42e50dd822e061a863c38104b941ce2c584a6a0db0f3c14d506b826e0c72828c2c3103d3e467c884a2a0470e742df80b10317047c0c5500d9e8205a27c8c8510fa5218e43188c09e831ef43e24f2984b608943504eef83de0a52421c0af01920a940ca92db107b1eec3ef4331866220f403480671e5120f61988f4100ca3cc2198c05900b6017486e408f8c8644ea02fc05f20e6023c7c8833100ba3bba198c05f20e63bbc91d8659011e3e442268331005a431c988808f1f2248ec22686591086222441e916f247641d48af4331811e3e4491d844d0cb220f48b7936d06613f4e9768392910301d47e94331811e3e440458881235a03bc19892289103017c0478f91040e07ec8e8918102b6058488f90c700e6220241ed23b0c6e408c90a900d00be01cc88f80752302023c7c8844d00ba20f2806c08f1f2248ec8119215089a196402e8637005e017c83984d726064c44914883f01d603bc952900d235a214c0e28097051e)) (q (ReplayFast.packedGroup 6 0x4440f6807d1d66044c32c8ed8822704440f6807d1d6601d46d981130302398403792bd1ab507b60c08113022207b46ad8031071a39a47608e611c7a356c7598517124d0e360c08e611c7a07b46ad811302220e341c180771b660a5413680e3154d145e02a866502ba38040398db301c64c2c43e41ed9c7a06047308113022239a4760838d0b4e0e0c2d6806b00e201b46cc8db3052a3acc7008ed10ab209b42968c60830305ec089811100aa39a476085a70b5a06046ad81d580d601bc038806d1b3236cc71e8eb31c023b442ac86650a5a223c5748bd7108a03243fd81ec8303023c7688e9102ce39f2089c1131ab6116476c4113822201c46b88eb2822339a47608ed902263a740888455124d04463ce8d971db200140898e9d1c4a0a2c6d980930c6a00dc1f8859f0b6213141c6837b0a2e356c06e8a9314ca2384131804d03aa377455c811f02224f2402b81808a2f38940898e9d0b3e16c43ce84c51b2e39a4760838d06f6366402080431da23774131851724b32dd468080b118350a2e7348ec102fe05ec1454e2582263a743ce80051db239a4760817f02f63894145c4d301b63acc1458659087e38f403492589c4b044c74e879d1b2e3b647348ec1071a05f41bd817f1b6649a421f84591d66356c1fd84d1004e3894131928aa4d31e746cb817d02fe49a406e80911ab54a2e6d981b51c7a0e341c18ee5053e09ec4698915015625f2089d28b1ab6044c048528b9db205fc0be83f90226009c0da8e3d0cb61e740028e691d82016c9458db309a63acc2269258a51705fc0be83f90226009c0da8e3d0f3a365c76c8e691d820e341c180c301ba49a42268eb309a23b9414f827b11a5044e3ce8d9702fe05f495a8e211db239a47608045009e356c6ee928b1d66134c6d9811308c24aae768808f9cd2023a089c05701ba024c01a81ab25ea2394089528b9db21e746cb8035035600141f98659089a017492c8db30126037497a811394ca2b9c3d381130f2949660bf817b01b6099c1459311255638f28a1ca8d01622aea3ceced91cd23b043ce8eb309a21b24772479d9db239a4760916b1d3a18d40bf914324b24abc24a9301017208ac1268e21007a4a2c41d879d25c94c067348ec102f600fc0238d5b1bba058c6be8ed0a55f19647348ec122d63a7431a817f017602fc014803f009208ac6ad8e2100ba4b9486587e4a2d7012c8b552599cd23b04226843f1ab63a7401f916b89664c728a1ced91cd23b048b584b31d3a10fc7348ec122d612cc74e84951db2450c9e58d5aa28718d432c8031228610228b5c38d06f605fc05d80bf009209728a1c05d1066432e9739258a193190c01e87e78fce4b926dacdb525c93f462d885a702fe05ec06d828f09c13bb62d8859f02fe02fc05c804b09793a9e12680b89d230fb472a4e8d80b6022a712c17d02fe3892734c6e11db139962ee81949cbb19b421b4e5990520f9272ac17b034539461ae83ee9c9b125c3e1497f92fe355a724c37b070605ec0d18e4186c20fba71ac6170c32009a717c3e313d5028e323804508ee028a572c3fb09c122ce08e88b295272b9453280b1152538960d98043004d37e60aa8df89c1b1c1c3b34deb86f60e0c1f74dc59b8a0aac1538a909b8b2a2c1588aa49b6b49540f44da19b42112c2208e949b433a3422b8eaa9aeb01349d44d4180ba4c048a547ad89a225fc22c844d0f5925fe6a5843f1a8d244e489845908be3a42489cd4f08a2351a3f4c0b1151518ee323863a8f5b1344746463b89624e8a206c05d084d0c9e0be804d024508ce33d930c846319ec94e422f82fa05ec2a4814a838f195c33a41c382fa048a05ac64708ea028e2588416810b186c354400586f60e341308231010a39846ba81c71c9a08bc0288e0d046a013c6e280451a8200a40e187e90fda1eb49ab8e5d0146395424e80eb08be02d4002808a8147397470681c30fda4d5c11a81ab1a8211d419382331ca20fcc02e844d01162c9c08680a30f2d08ce8168232864f35040be817b02aa4eac0a48dea846705546f5422f809e371402282331a81071e0428d751cc208c431d849f038e08d47068043009a35046e2822f0467058c72c422f80863504014822f081220cc929823285f3328408b8b7e846701346e280431a8205f40bd815502c237ac724934d029607f418685491c4a4544728422f88b239720e3c59f0b62100426280851aea398424f823106f60e3413081c7008601346a08dc5045e0584724422f845e371417b897f180908be6e282331cd1071e2cf85b1080213140428d751cc2127c31d823106f60e3413081c700a6086400382f90ed64fac73441c79c1a2ca401480411b8a045c0e387ed255236842064085846200a41bd838d04c216c42cf86dd1b2e0c9c2628e9d010a356c0218041045e38846ee89131b6a38bc760847b1db23b4428b90ca9c5f03b424d8a949b6b3acc6b88da995262c9c0568c189ae310fc76c49279b323b42489c6dd06f60e341308231064e3a740428d5b008601046ee822f0b3e16c42628d9712261344760849b1ae1244e36e8912811f366476040858dba08c41938e9d1b2e00a40748ed9010a4f6475984df0d9a3b92042c6dd04620c9c74e80291b2e0214710804d1db211646ee80e91b664bd40b187a70f4a3b449429253124e4d0c7608e3d0d9a3b9404784d12606) (q (ReplayFast.packedGroup 6 0x509e69587cd25795096401924b257a34aaa11c6670e6d508638986ad0ee108c618383050c920dfc11886a4a83f1c3c0e883069a3b13dc68e53c5a78a156274ec4f70b7e3a7223fc42b08fd348e11e86870d1e43446914881a4d604923bec1bb060501d603a88810ef9491e0569246a83b0e6c71e541b89e2100c252541982560ce2a0bc49f23654f6e35e93daa82b0dfc18054138eb208941c95411875e075c38783028e6705d492688050e66207a9dec5dd2779503e3939122a81b1a3410e8238a8171ef492f540383ae1c3c183526da4da1f7aa00c0f30f46200a9ffcbfd26ea2d0a9f8d3f1181d225e06b889684ef0dc413b831aa7ef0f1c0ca53f5839208529d1c0c9078e4e8a9f9c8010fa54fc69ba8b60a7df2d0c71e8c6aa7d731e48358c50a7cf20143e6431f82560c7a44bc0d1004d01d60fc889700ea3882440c881112e01e40cf53e3860a0c0c1938392a7c30e1c1bc8302905f0b2c37c41d583aa00ea3e4c7c9105d4f7e16587092595130e262847509854f6e1ee93d981b24a4a9ebc4910d094f263878742a4c30ebc930926f059618b2399c27d0626063a398c7330e614f162d484e09ddb167c2d88eed09854f060258486a77f04dc29c53bd8192065268bcb8b1c7a345a131c26306114eee1c9926f044a18b2572c3fd15c9493e92783e4a773012c20d53af803a053a9d5c5ed0ee94d760358e208efb17c41ef877c8d731ae431647318e6218b2348c69126b94ea692a9390a747176c0ca4ec181923b029cdc3d707254e3e09e85db03254dd62e49398881f103c328536b8c5a1c840fb833a84c70e1c13147218e421cac316535d815e08f2059c2c701653f261af874a90870f1c4214d4189f63f22190c43f0641244e2258d408f5b1eb448951318c8644c2817c43f205d36462468d90a2d3174c8b453558c66071a459c3a1116506462ed8190a1bb0e7c86e533d80e64fda970c05b25c10c96082832490d701849c7479182ee1e4207ec17701f91d463a8886a8cf31d4433c533187464c72980c5e126014ad62f092b4a2730ec489c512f874e44ba865c5ed21953b962e58ee49137115c9cd403b8076226a991c04f26b945262f791489c0319247004da58c96369293bc3ad26d501f603e9276a27f014489f48a587a64b5c4528778a63b171c9dd53158b8e1f3c9dd52638f66498c12d530b8b8204641d38186a60f07bc99e53038bc64d52980c48d0a02139a96ac399055e0f9295ec5c3273138f62e38e3ca2930f6c06c819e9b23452425f4d8f9b22363c2d94e1d828e387295ac5cb0a02181a957d2d503254aae0ca883d01e94a2e273859b0c0d49a62ed8135032545ae1598e16a2d315949334eef87aa3bba8a3c5f107be1de289cc70d0ec944be2e48188a1971adc39187749dcb123428084c29db32d9c0568ce09da313dc0794ec18266063a759c5c7015a3a7607987b50f6e4934426907303293a4639287749cfb15dc3034e7587a60f7c0d14e359c6a139a734c69f21a13986358862c9c7b02b40c44e35a65a01dc2704e258e464eba710c3df228d3806024825703b912de25684b70b65377632282328643196431a93470062221c442928525ce4f242b4840c863f0c841b5831e9b67016c9914da5809e106a6ccc06d2571365e32384b1082508be03d822e9ae313fc3554d5b89621a820a9c07302a504467248005008e0442574c33d111509ae034826a916301a44584927807a190c97248e180364c523cec4df052909ae332826a8b5b1a8405b86a28a2f190c89c447b823a046452f4477822e060a237d37520e90e3631a8408851718449d141f388d207b625887b282ff095425a80be822305fc08841c3809e070a0eac79927f1060675784411d31044612a80b8811f056473a407f82fa05fc71a400580fe39a476080051ab611c47598ed902223a740478e210c8610e49dc807f1cd23b040028d5b08f63b440888e9d011e3884321803d087205f48978ddd02270104091400582f6001476881a51cd21814760400580fe020400281110ac6120a002c07f1cd23b040bd846f1da2044c6ee815d02ce380473e81a300f64e1c1f68004822739a4760818100fd023e03f8e691d82023c021804d1ab637740898eb3030311bc6d24113811e010c6ad81111d3a017476c86590226432c3d2411380fe3b64089808f0086356c02e80290872022a089c08f0086356c0058049000a365c0888e9d01ba0a2c6d9408f9db20c9c7348ec100fe023c6ad847b1da2044474e84711d66196444f8ddc811f06cc03f8e691d8205f40bf808f1d660fec23780271da201ec0ae8e00811f01fc0408111083a023c2414111822237740278113022339a4760807f08ee356c23a8da480ff01fc08881811c0201b403d8d5b1d66113476c418180fe04447348ec1030201c46cc8eb31da2112476c41819ab6044400581550227070c6ee407f822201fc03e8eb307e601e470080751b6606046ad81131d3a01547348ec102f645ac6cb802b01ba4bd40498a7d11c21e9c0f9879502722b2203fc1811ab6044403f8db300e638040ae92aa80ff38f40c08d5b02263a740888e691d8201fc700807b1d6619948b58d9700560374981407f818638f40c08111025601fc0c08d5b02263a7408880551cd23b048b58d9722d21344772418182f6044402a8e691d82169c2d681d48227) (ReplayFast.packedGroup 6 0x1a1c5c58b43054a1d4c5cc83c90d5e03f458d83d102720b041c3828b058e10145b0428b9fda19ec14586be880b51dc59780af054a2e2c1e480fd16361abc27b8941127a0b4c2c887b50ffa212c07980f70476129c2529445018e0314043815b02c2163c20288bf0f2252d22c8c6af079213dca3b8b2f015e08741528943127e22e4402828304fe030c0ef8311013e067c3b8858b0bb2129c5c88855275a1efc0e7922901ed04e618193e303a219fc3524057835251dc02b82ad00ea0ec416287650ece1a1c2cb85b50b9e164461284f7015a04e461c92d7046219ec08586a528fa07443e983030f760b1c07980f7019202045d3942d042904e605684f728ee30b41e486af0232520ca3e40fd81923a7204ac6870d1e1dac2e78c6a80af51dc5fe82b301560e8c4d689a900ea0ec416282d30eca1d9c63986870b6a173c95e8c6b0f9a1f4c27b87bb100221448b584a701ee129411e823b0b1e025402b802f080a0dc40dd83070606042c1638c51038a1f943d78009019e04e407e4591874602ac152821d1a2e07869f9823c80eb06a42c88b9728ee0b143448075034902a6324927080eb17c40bd83d3165e1a341d4874d074a2d0c10e82a51286250449e893f0182451c35687130d061c9493382c105922e445b08075078204dc3be8283100e20243ff88af06e62064448940d0b0e05dc0bc8323063a02a43af81e125de49e23bed1470e3a1c944a1893f01863884a258e6103a20852307c34b07c916462c881a883c7078c0f0860e8b2331e41d482c528ee0ab42c882c706060c140dd810b0efa30dca5183a327fd1df615683a7034a497c3e9880124ce52a4055821d046d164663c82ad07520b14526821d034a52ec66d83c10efa1d3c2c685850b2234cc9cc87cd10be0f4414e91471a5e1c4ca1b93be8efb02ac1d18173284a042c0c187cd0fa6207c40082c10efa08da526d477058a30dc0d283d1074e51dc607949f053a50b46188137294e0c1c085925f0fa21f1c52654ab8ac61d2aa53d47727be0744a5546838eaa0c0c1c981d10d063892a4fd47729514ffe10e94a7030509f61e08805102a17bc13e533f80964cfa63ccc7f28ee4ffc3e887c717fa0b14a2b82b30d1a0f4c14e949f18f206ec0d2830724ce042c628942d026e29363a582150ac62932a58c5eb033d52be2c78538a95726544c98e60a84f12348b042c5858a06a2996d32d00164cfa514c7530042004ca42926b146e02e42e78761023228a43478fb0949302b47d542c58e1a06941628a49128605ec1d483d10eaa49bca584a49858a06945249426a94b13ec07b542787a205ec1d4875524de293ca584d2b8fa21f1c0b54a49834a529416294bb14912936040816a94930f440bd94770e1e26541d4875524de52ba162c2c50d1352b45cb42c5a94a0ab4a55821d297a34cc1e486af058a0a0c4029426858b52f469994a507921d3c0d283d12956087415683a90186031c0629025149a292405583a302e61bec16994251a56042c3bd85c3257a00a43e687d30fa2207c400885b047a08dc9c68689038a34bc3f28e1d00120b1466d54bda94a52aca5dc0ab043a0ab4a5cd375296f1f4c4008890a96b4bbc0e254aba8ee52aaa59c5eb028e067aa52c6fb28ee529266ec3c107923372a26c3c7249a20140ca82830ba2513268bc3a3257a345aa58c70f295f1c2473054ad8efe2e62a55cc3729531dfc61c54a7a7e608daa52cc7f16862ff49ff85c9074e1a34a27c7d7289d515ea2b8c7ea94730dc0558b96a94305cc3ea549f98fe2d0c5fe93ff015652763e988010475526e2f8926aa55f176c9574f41a48a03da0b8cf4102e152562e19494a9334cb4005931ea92f170c1cd94958232061aa49c753228e03042f88667110152461e783eea91f0af41ad9475a8ea0fbaa46c5c302e23d040c250c7a18e0fbaa45cc73168631e4a44c1192719521e1e782b907dd521600980250245520e3e687d311722144a22c70d22721a1c253858b288a1d0aa40c3d107dd1cc62f6929d0ef21ac43984eb389ee3acaa3fc6af168551f60568184a8f70e9c71e5479874e497aa3bc1a91f2f3e5ca3ac3d1034920be287871f0e1220baa39c50b255d51c63378748a8df10fc7b4546d858e0ce27cbc35f1f2d4d76036935ca8d713dc253544f916e1d7a7cbcf97035140d644b90249f2f513c1d783ee9e133c247cb80eb206951a62cb859b09d5519e7848eff01c23d2aa32c48d09d5518e0368148a8c310ac2f384e0a78b179c9e2545f82460c02a2ec00d01b5516e28985b2a8b344bc92280f09cc317b48658e61253929463bf8a50a8af1dfc640500d874e403492f42ed85da0e4aa2ac4fb01e9514e40a87cca8a31dfc66e544f857a06a2a26c6ad2539512e036814ea89300fc12d5447867651163898770a887003c0a754419fba3d3406e9036a87f10e433a543d843208440379326a8770104183543987c206a2a1bc5691a5550d6321803d1a81499e3939146863f15c40b8431b8ad2499a13ec31b06e209f413f80c30ede0c7c0cf431b86320c6c095876f033e030c14254338e5a051c19e543182660c72a17c5dd25b14dae06480f490470b1ca0888230eae4daa3f5c7eb0e0950b62f883df00e950ae164830290171abc40554298f9e060a9b5c2c710460f543ac936aa84b02ac0b99425046e06ec18082c1103e))))) (q (q (q (ReplayFast.packedGroup 6 0xfb404a8b43043a0a9402b8b53073a05e40638b6105860d2408d8b1b16860eb402b85cf16a62d841618b9907921d3c3b386fb16a62e2c003811d1b92091208dcb9928fe2d0c1e4874f075a08dc10e823d21ae1ff47408e7b1af620140bf867b017e0a0c2f7848d0d7e030c33484e2818f02540bc80c71636173c0bd8753075a0f4493790d10ece1a4c32285cf128605ec3a987070e4218b40fa833f0336051ca1340c7812a2e64a3f8b4300ae05e41d683d1046e0c341e4874f043a0a945a9839d128224f411e87fd11722014141827f0186031406381df204a52cc09f8b910bb21dc438986630e2a0cec9c882c10fe6435c2c981770ea21e5443f8029023606f431781dd024236f211bc6870d1e43445c1409582f2025418a823708ef0d841d69480862b337462883c5190108de18a83ed046d0c5615083ad00ae32e46218c890d5e0b5c10e80ab074605cc11e8315100615fc9259398846f02ac1d18057046e314416ac2c3075a0d2408b81830fa2204417386fb0ece173c5cb4237843a0a8405583ad05aa08da04ac179075a0f441aa83ef0156015c04a847719720f24621447785420db41d183ad046e0f2408b81830fa6200411e86870d1e43446354237874608da04ac2a106aa02ac1d18173075a0f4402b80951972310c357874f043a0b5c11e90d70ffa200c16088b9100a492c13f939903be15fca2342d78d0e1a3c8688ca4812b0eb405583a3012a320410e8237822e060c3e988011a4502561e88355075a02ac1d1817302f61d4c93780570e9e0b5408b81830fa61f4411b87bb1002216c10d8393059e0b5c06194b308ee1d9c04a85b50b9e08ec05f800729160b747d244778df631cc2e1948a85af26bc078880b010231ac86886870d261a6411d862d037607d410a42d58e9e02ac1d1817300ae087423b8237875a1f343e9881f10020b5411e82370d0e0b5c8688b97817e001c7d248bb8796177415d83cf03de0d5445d87e111820fbc1bb83790676508414b493f904e4b5245dc35505760f2c2ee8e650326030c09588919dde0e1c98347af87b2503a0bcc17903491a2649f87d082f305e40d44587851e0afa148c3b925a90276148809c82f305e45cb94a30b0e336c1b08057196e30dc159868918fe0aec1a481171fa91a2602b83c1186e087465b82c3073e05cc1a4811703061f3440f8d7f117637322c3cb9729460d8461b858718fe1ebc10e92671a66015c65b839f02e60f4435786890f9a11da344c3c90e9e22e4402881f04fe0b040ef88091a5e0cea0f1c713201905e60bc926706c2161c0f18688903b010c9c046fd8676077c13f4679823a2e2a2c3c3d10b0d0b561b882d5046d078e0bc81e326ea1f4c40080ab24ce515c152821d1121161e15d83ef06ee0de498381971ddd078e93394a882f351440bc8c0f17fa0f041e8805718120b0c59794bf06921f3440a94a9228e0a74389906b186105e6a28805702f2310ca5d8b52837f087405594b882f351440bc8c5116c24fc4152821d015652da0bcc3a528a20d843a683d105864fac5a1893d12820a9410e83c106921a24346942d0182451c14e86ad0e262e4409b831d102e20743ff88af06e650342c9858702ee05e471481bd037e19e43af86fd03c54fae161945107a202ac9ba87cd0fa6205440094a10692515c1599147053a2244389836d27d551461b09451294e303aa55c815103e086c8a480d902560a540ef8318a94f015c60482c3165e0e7c1e894bf0692045c3e887c710220b9c37d94a9053a30c409b94ab02d95146a288151294d51460a894ad29820d24a2854c185760d840558057022e0acc7ea53b5850e0cd2697c7131a5e40362ec8770850b045c8064281850a0db41404fd59faa22ec8404831a76a20c29b4c11f26d152fe2e490dca76b4ed41f254bd873e170c08f8186a71f0f0c9c7512d827a176c18e912d0325528610e83a526ea0f043a694a0a96b49f417354a780ae1dfc65c544f8b920e9ca27912ea93f17740c95491803e004405d5467965e525461646b98d661ae2a21d467288602f2a41c67d09d53d2e7a586e11e9d51de8248ffd01ba3dcaa39c305009a0c0aa33c015001602f2a32c021002602e2a22c5dd0796064a732c3cb1cc950de3eb8866a8674d34971542589ee02bc07b405780ae06a29ffc4e728ca13fc70a527f87720f9202bc05705760d7c93f483d907a063a9f1c6450d45089e113809ea7371924351527fa4fe06a299bc7170ee14cd635a86bb0c594bbe30d86a2a5db050c09f8026a4ff015c93cc3a929213fb60a38c309e13011c02483069d3b0ec490a4d1796362cbc0568c24813b02749764c79a8ce3c2406e80e51fb52e9e2e790d10d26524a58dc0ab266929369ae809080af0d7c02b49ad8a2216ca4d4c7dd127f1f1c0b648bf8d5e3b9a405c0af1da120261eb94328f5f30dc1528c7e8f230f6493f477da66e03da341c19b22c1164603d814e880b0b1c9cd42c586060e4c0dd821b04710a2e2ed856928e504e6064813884631714345875e8273202c9de40fd8fba1f1c0b4407584220864037929680af06a402b8b4328ee2cbc152807507620b143b2876717161a1c2cb85cf170602bc09c92d7046219ec35281d106060b1c1648b61078203f458d942d0226085209cc05700ea0b141d887670b9e2e0ca3b8b2f015e02fc2da85970eca) (ReplayFast.packedGroup 6 0x9cc136917ea30709ec8d1512d8b361382875c43709c116ee2dd85b90b6e346286bc5a909d540ee7a28f4d02c242227f6d0eb1e9a05548444f45a3063d140b190808a6b174c29a4dc9a0763d5c06e8fe6991300549d74c318b321be2607d39d271d0c661e3817506312e9e1ef8dc8950b02c4347949d266106f686585ed037a1a4c094427f8bba493445c880503261dc413f812b23a106f609c81bd06ea1de2063c0b10d1e031a40bc17b1fda067a3eac7d50bda020c560879115a2205c1a48a850f222b4456082c307a61de438983d3053a35ac58148ad903e4b3c3e688ad07420b8c92f48178bda1e445688ac106922b0453685ed0f222b4440b8b0906c22b045368afd023e23e40bd83ad174e2bd41e983ef057a001c54d80bf181d205e0a88aaf0bda0f4c3bc8713053a2c0c1cf83c10586045c09b831d2816205a607c0b11f491f561b087d4917b493496c4319a49a205440f818f04ea0c623eac7d501062c2c61881a4900f1abc2ee817505860f143a782a7181e087445e87db100d30c61e883ef075a435a403c8070ee2322413f47d5834a0fb41e88083057a2a6c15d8aaf043a2c2c1e486af15820e743a782a114da05cc6188afd15a21f54a4a4c3182e60f243a78afd292a1f343de881f058230c440485d91605435e3bf8b08a0d719149c486a0984b0f0c61249af87a6448a1aac35506b60b42470c9af11c218b2828c06b28ba024219ac35903de0cd4777500d8c9a1c427f6cdbd0725054e74081529fa700741668fd29fab0d7ca0f4ed187be499c14e814e9d67473424f91b69b7b0cbc6de4831877220c2740c01d002e036a73dc3c701923aca470c8e10042036a734c4df09ae11f2714c5ed09a24b5a706c69b0e161d926e4c17b0eaa49bc5d34dbd820a35fe37a82d09af70b0c6b5c3c32259062e1cf85c3031534ce32287109a5f02b47a08e3c8b270f142c94d2381924aaa68bc3c9277919e608b867899bb493493440fd878a177409980fd0325336e396814a83ef07dc9ee4cb9875a046a65bc2c304f132961ed94aa99130c5c0c94c81828e4522441c1ad1106079a63fc64125c9143e38f850f0aad31ce7a68f4f08923d22635c66d25e5314602192e298870e3c8b04c3989e203da61bc11d271930c645e8807185b1dc4389827c984b1f7440c8c08981f08741ce837298130b0c1a4943087430e843af4bfd8c22192403a4b9986b24c1a5cbc34905cd2e462bc927a85b305849c642398ffe0dcc16c823883c749c433d81e29717087407846ef8dde1c425c1c3b31c192d861a3924e96870ecc1c94b1b86b20cea418c347106128a613a881e84f30e7c13c94bc935f007c00c80da92870f7c3aa817b24de250c943499586920c724a1c695292524f63de90dc90830eac15e884091270f048284813873e05cc4068813103e492c2c290dc90ff49f486e47d585861f52420c3d31c8120961cf94bd24fa4da240ec5972585202e238809090074b243a447a3803a003c05d4751875605fa37ec2ad1da103c615680f08b27176499b427784ee1dc2041c083034911de2158484862b0ecc7344083810606a216bc1b3036a084216ac4d720490b3e396874884fb0dc416086fc84f3047ca5a424587560af408d4237807e02ea0f1c6110d7d020e04182bd07a20eac72041bd9c4a04fe2e7813e82f3084440e8216810706a40bc808303370eb40bfc3cf057639020bbc3ad0ecd04fe34c870b0ec504e62e790d10ece1a4c34c884082370f341aa83ee81e30f1c09c409583ea0cfa041c1a50352020c597805718120e7c0bc83ad012a05ec3a983d124de2e9c6128e3d0fa61eec3e6817317fa02fc68b80c1228e0ab427b80f301ee030c71081f9022e02240038fa11ad63eac13a827909a2207c7d482c31c31020e0bc83ad012a05ec3a983d124de2e9c68b805701e20d8404140f196a6310c16b8ca50746031e91d93f32639020e1e88179075a02541f782a102f61d4c9378ba71a2e451c02b839d01062d0c9f78c6b05aa1f4c3478c510f76200411d9425047a06ec040821b26f1020e1ce83d102f202541d683ef054205ec3a9926f174e02fc68b80c1228e1ab402b821d018e2e0c11b84f7047a200c3ff88250f46224c252942510161ba422c8083018618d471093ed1716001c08e8fa51f420d2441c40c7843a0e741e883ad07de0a840bd875324de2e9c68b85f1022e060c3e98769100208f434387650e1628a4730409582f2025423b83ed18722ff4597805718120e7c1d683d1022e031c60782c3069203c468b85cf0ece1bec17388132496519a078c05718120d241618117055a0f243a7839f02e6060c3e687d30fa209f440f87bb1022077c13a82e501e206ec91440c780ae302459783d1075a045c35782ad073e05cc0bd8753027e345c0bb80c704360e4c1678b2f023621743eb946682ef015c6048b2f073e1f34a33413f80ae302459783d1022e1abc156839f02e6060c3e680c702f61d4c1e883ad04360e4c16782cd00ae30245978117073e060c3e8885b0fa61eec156899524de046c61280bf09ee03cc07b80c304ea0204812809f02860cac0138fa1009a085208dc3d1075a26540bd875324de173c86887670d261a6437d862d0e4230b40fa85c3271a3fb419f40c7900a22e41e4874f103e0a0c13f82c10186077ca59833b03c630c204ac17908ee)) (q (ReplayFast.packedGroup 6 0x31466288e9708a23af233bc67708aa393c36c8e9e906715841c5838506721d5c2d287550b56156439b8667106652b47294833889219de72d86cd1da9158621c842525e2386421f86e31c9d0796239826b000210e42d285ab03ca158433b92f11b3220ca70cc6e31ca5366621c86050af919de21c92f10ced314622a845b1d2531263279322910713447494473808611cc0004833906611142288e8e90673aa421f8e928cef19dc21f84491d2d19de75684551d1d11ce21c92e284d70004135843918a109ae1048e5f041639e41f181ff1c76082c73c8dff061e0e141c782090086000421c838b06723cec14a8e5f1b6209b41be83ef189107960388001087244aa000c00104d60794758426b800209ac0ff808d1c750796000826b24a6082c73c81ff1c76082472f86771bfe1d5c3aa88331b6209b4030886b03ca4c5c329830d08e63b8a419c1ff0412082c0008e5f07f609ac9298e791c761d642d783910b4a16740d984df1dba197c13781e710660c446358ee290673b7472f86490e371b1c76d467780ca21bc18792991d62079438d8edc8abf19b4239c5550e6d101e71b80691d5100060ff8209041609ac3719253070a0e2c7138e4b0cb6387c6f68677110e4a14203833b1cda0c4498b915100c2394c6d3800108e615248ae40019cb60004727864f0abd00060008043113e4dbc6e38e6b05fe4cba203d2531c9619dc44392851c3e37b497387590b5e0e442d2859d036620cc72d91331ca60fec3368e1518d614bc23886490c9a393c72b8e63080e39aa419d2e7084a44cc72946778cb606cc33b426b841608240ff81b3110a09ac72f8e271c96196c33bd0751cd619dc73688330e72396a419c65b20ea39ac3ac82e91c9e4dec4398e630cce028c73386cb1cad19de32d90751cd619d49bd86351cc6393c29793650146396c72b93c308631b2c72986691ccd09ae419820b03fe1b8c73c8e3b08623ac49c5826a8c731d643ab81b30a5e18b474d864d00763b7a135c1ff0dc638ec41984311d6209ac77184311d6207fc71d820b1cf208243ac875706fa0e143aa81b304de09b476e8db10cce135c9ad8e191d7e37fc18687371c82152c767852f1d3611f4717862d0c92193476d84071dbd14be3ac875703660fe4327862c880f18e428a8499080d10c60ff8e3b041608243ac838f0b5e0e442d283850b3a06cc1fd94c31d3610c47718c6b084a18bc324864d039a3b3c76d8edf0a2a4dbc2038037092a12646ca8ebf265611c414a8db104da317a218c1ff0412082ca618e9b07e20fec71d8e790eb21d5c1c2838b03661c4c3318311067610c4316862f0c92193476d8edf00761bac6ed852f1dba19dc38dc26d09be36c233bce3b0622198c03881e70fee21b438d8529262636642398dff02be3b3a297c26f0cee220a218ce3b06220e3c1c28669052e3b741378c4b086211cc6278ecf0a5e05946ff8d991bb5530e1fd8e3b1cf21d641c785af0eae0e442d283850b3a0e2c0d9864f08da31ac3168ee3067619a418882971dba09bc62554c18d9a3a82a5cc6d91c7d52de36c90751dd152d632c865b1c6552ce3728e36a95b1b3475b51598dca3b126dbd1590d9a36da8acd2e724a64d0c72191591c6552ae7588e9b08823562a54c6350c663a8a2ffc5ff0a89529e347868d15ed528e31a843f268d19ae3358212a943196c33a41d585be075218cc3bd072e0b0c1f28319104d527608c8689292948561d885cd2429524e1e98778935304cc96c83491351522e1c483830671054e0cb8152a81300aca0448998cca2262a40d2e7085145968b286c322cd16862d08606a7e30ea49f883eea8ff020c57a50c78756431aa3ec18510ca17e29dfc50b0bf221d442f93bea8cf0eb43b253958b6e174c9ca938ca73b51e49ce8192a8bb43749ce9268a8b716f42db8a68963707bc58d477787ba1ddaa2bc57703494f662e3947ca7670f6c9ec4e0d87663832113c39f2765034e0698226a72700bc0f552bb80d24aea98ac5e727254b6e1d19314a30701ec96d51718a92507a629c3bf07760ee4629504f9ebe11447bf503386064b1c180427384e640cc827826f206d09ce139918322e151461d18188a88f19b439b5441a81a4f42a18c64b0835509e1de9268a7ef03249fb40e798f2038c06f80e71e0150962d285af09cd50862f385589df303bc0768ef8a1af168486b541f80f610daa0bc015001602e2a05c6710c59412682491949f375104a058f0d01d23e6a938c4bb24e145fe8bf904901de3c32131c263082941268bf9048a81f4ee49ddcf5f27763dfaa06c611086d502e06f80e31e054fc61bf837506054f1e9e384eaa7df040c09153ed8b4a16bc27053eb88b2477a202c17b08094ef62de8e16a7734ee48f5844124094eee21f8f6aa773113422c91d4a75f1ecc209906f0c960c1a9c4c1cf009e0c1a9c0cb7119e602b457153798ade2e3a9b4c5bd0b7216dc5bf426380a2098a896c59722590b2e164838b0596516a99bc1f90aad4c760568b0e810b18440425307808a105a979c00d0016036a96ac3af27754b3ea0b91c6a5931ef499852c3a3f6485c2268f72a4fb191c20952718c8e4ee292fc37f06ea0c22927c2c90611492e0208308962b02bc0558b149f8f1d541638fc684c70ebc025804f04c548a621b861d0a2547460568b24a2ff038c0738f7284e7) (ReplayFast.packedGroup 6 0x127c65048838062093415b8d95093e102441d87ab02ce4bd47678db10a962282306c05b00021d5c3aa86110c9a074c32781d11dbe3a6c3068eb1295619946a29391061a220c39b460d9d363b7c02d87570eaa38542aa84390e6e0c346a293910c1a07546244d458fe64a1401d8c49a65e376a507c001011620ce21c88329107152c42cc1671d9d20e650c877f14390ba6507889881f702140008d58810b0cc41358001042e021407d8d3f1a9244dc6a682e900c234e46cc847389be357a174c001226e353432d87570eaa0ba44429253262e4e446b2830d0abd0ba600091371a9a01ec31a865b05d235542a484731aca216421c8d992626357a239d43f1c2903ee0428001042e03ec02e902f089a196441c8421889a0174a0240fb810a000410b833104d606cc2398e311d1e016c07d93a524a62214441845f1d26134475086c10841220e32d8839a6f6108641b8e9e81f73a3c3ab87551d4a10842aa866d1c2a18bc39b843901f511ce00082170c6a11642399285110e19d4a508655296a20dc7218e3f09a21b5c71b447384d60cc4239888308b231246b788391c8a00ec6e1483988b218d43ab875500b620e418681611bb2374c2a59446989309ac026877a9107116431a838507161c4c32b833b0cea221c442928524a64e947198e4500f6226c01d8e391b86152495c447388b218d43ab87530c9a11cc32b8675110a494c9d28de088e719343ac85af0eae0e442d2859d0ea606cc23983fb18d63602239cebb02ce1ce475644218eb216bc1c885a50b3a3a9474783fb18d502161988473189235146f1826b1bb203fc4418085084218cc0b38ed688431134a50888902ce4d5c95d92f500e636ba042c001042e108429787530c6218cc6ce8ee9049a12ec0424421866211cc6248d451106113421094a09bcb058c6e14de38c9e1d5c3a9871105fe37660b381611bb135162398c49089a017432783310eae1d4c6a28de31c8a378638882ff1bc1378e297865308dd37860b08dc29a8b3124239852f066209ac6a286670e7214bc3298de1089a37940b08de29bc31134297865301fe4bc423a8de11d8a3b1c45886331b5a01cc95d4de1889a023444290750d963bca6a2c473189211342978653066235146f08ef71bcb108483a4de18c9e1d5c3a98d818e220bfc6b7c1611bc93516226938a989311cc0008217066234fc62492f108ea1b846a84c49800214bc6aa8449278635943338d991abd11ce000847318923532239c001042e11cc1984c498c9e0fe43ac85af072216942ce81b318d61d2423592f09107059c71c44738a5e20dc2398e331d6a016c31886c11d6e199c75d8859098f10e497844738a5e193c1fc87590b5e0e442d2859d036631ac33484731dea1b0402f44738a5e19a420084731dce390c318805b10b2118433b8c4902c23782239c6c102ce3b4c62481611bbd0cc600082171cf220dc36a8e7e84d700043ab83850eaa0e2c19c83311a8a38b473c8df30cb609ac7458473110639bc2638d6f1ce219b40ae87370a8e39da6b7c65b00b6221492992e71f8a4542441c0011a8a39e4239805b0eb216bc1c885a50b3a06cc1fc864f18d639c4a02852f0cce3a0c2d281b307f216743ac85af0722193c6358e7100a200046a28e791ade220c7434d6f911a1b2c73b8e730d8202d473f488382ba1ce473b447388b211347378e710cda14ba135c001066235147168df31cf24d7c929888504d611cc21c845925e239ba239d3551d0e35d40aa8dce84d711cc1988e79049e09ac36b8e7e8ac3116433a426b88e60cc473c8e2d1be64d7c3f9928500023514127824d1cfe36042b0826b089a220c738426b8e2609ac441c8830d823a0a2b0c02b0c6235ba198c473066215846fe8e2e9c0b134476e4dfd88e60cc46fe88370ac21b047024dfd866211cc6fe85609c0b056c7014dfd9c3220dc32b805b262e494c442815b1c0a380c9bd86d708b211344418df6906f1d643a98836910719a429788828cef3ab474b8ed50cd214ba2b0c0011ab234fc69e85611b32357c3348d4d0cee21c26ccc7590ea61b046ae8837849e4e6a2b0d35f24a6221400087590eae06cc2978d49106e528c2288d4d1aa20fec31686491aba1b04298c4d11abd0cc61c58385067200043ab8755066214c46ac8d3f1a7a359432d8e1f0cda494c2978737110a35242a392dd1aa914c670c85310cda3662298c05b07f61d643ab8755036614bc316862f0c9a14c47178dfd0e6e151c2b04dfda1aa38222b0c65b00b6435433a8df51c0e37f42b088869c5f056c6ff4561a50a226a298c7570eaa14c47718e9b0e6e115c2a38ece8a631d5c3aa846108b23a9474b84278a8e1cda198c38b070a0ce400085610a5e0cc4a558427089a11647474427800219dc6a643318662109c7178d591a7e352418785309c5f056c213c7570eaa37fc7048df71bea52d439b8529084e4dcca514e1982b637a22b0c0010ac2199c6b28d9982b63822628d2e7258920ce97894aa8cef10e40008d59087e4bc46a44561800215846ff86c91c0915862b0815b1abd1586364815b1ab111ce000821684d738b46f98e7110e23a2a0f2c1e51aaa3ab42208e9683cb07946a4844b1d1d079621e84571a9900063ac85af072216942ce81b303fe0824105800104d611cc0f2856110660fec3368c6b0a5e192462884d10ced))) (q (q (ReplayFast.packedGroup 6 0x35949af8d3d00e64b9c44392850c6a10fc9c292bb1aaa03fc39f8d3b018a358207cc0010a5e40bc6a4408d80b6000402482071a86025c045888524a64d0c69c84df0002025c32d805b0092081c6a1808b110a494c9a18d39011a0c343ab87551abe4a640328d3d01f2157c6b240f9809203e438981cd0e8103e602d80010092081c6a180970116221492993431a72196c046830d0e7a35949af8d3d0a924eda062c43f007502360f3915104de11cc6a6408b80b600040458d490c9e01241038d43012e196c3ac8753011a4dec6ae86e50d4212c46a8408d80b600040458d490092081c6a1809708721b9436c8d5103da3572045c0010092081c02d8d43012e196c31a94a30cea353422886cd0a62354202dc097011a022c226805b1155022e0469253110a1fe49ab87f3250a025c0248207018a03e404580fb0a5d022e04580f981f207340ee8e4f1cb6226c73541dda952528423084590d9a19da07cc4ed03d2077407c41e98cb607cc97881e908d2394a0f9d43f03d907a697884690db23ad2062c0970092081c062852f01f60d7c05a40fb81f61b9421840fb9cae3aa433486cd1d890316024808d0ff24d5c3f99285012e081c062808b8116117c22c8e928117022c72786e51d25022e02d8031071a022c27b8e571d521b3407180fb1d890316024873f011a494c44280970cb6081ca5485611c9e3a3c26894c0811b016c04b8049040e023422f846108b21134062835f03d2393c05a8e5683d34d0c94c81e9016a3a3c2688ea0816b02d489f41e99d8a3aa407dc4df1b5902d6028838f06fa02d207cc6310c663ba476381f31d71031672d92990ced023602481cd012e03ec07c81e900b60124103809701f60314442929926863a846d584df011a3a3a0f4c049040e025c07d80c501f222249ab8db300620ab474640f9a9525282062c65b00b636cc0d68e4f0c6a0734735867500620fc44438889250a4d5c1c6803b011612546e3804d05ea049c07c8795018a02946d393611af107363ab875305ee403207dc0970092081c29780fb039a19a43648e66839b073472994071cd6077632787570ea60bdc38841cd8a5e016c44292e7039a399c33492c51ca507369708da7110a4b9c32783f90cb6016c9c8830d1b66099c3ac85af072216942ce81b3114e37b49af81371cda10346358e5281f7016c04b929901f6456407d80970a5e016c0248667039a228ca0481dd03d21b649aa824d04d638043728d8c84d71b94761424d8c9e1d643a982f703923ba46ce84bb0d5107a604b805b01f650140e641dd8dca3b2a0e6c52f0cd21b9475440fb8a5e01449594097809238ec0008d59040e0e3c1be835f012e37fc0e681dd1d36014489f80fb1d62112c2238ecf1d7e02d614680b504c107766ac805b0802114c22b94ab1d7e3b3c39e873f1dc63b7c18b86630dd64e443fb886d0e321dbc70241cd86be0d840008d5900b6081c72f87590eae06cc0e681dd1d3600c404587a70f4a4a1492992991dba07a475883fb0cd218b4317864908123b6c24c84d11d7d07a6438815d1dc61cf476741dd9cbe14bc89f80fb1d6221c4771866704e107360778ebf02ba3b3c30281a8812f01241ac835f1c7600046ac82071cbe0e3c1c280971d3600c412681cd03ba0ba474680e303d236c4135829685d30fec0008d5900b61d643ab81b30f4e1e94942925325323b74334862d0c72074c62441dd88a6115c75f8ecf0a9240b42c88611001e07720e6c0010092081c1ac8d5906be025c12683fb1cbe1d643ab81b3039a18b433482718da23b720f4c0e303d109366ac8e9b006238ec72f8eb12956199412682711b6221ac07187f926ae3a32138c031273e09ae07784d71d7d093671d8e5f20ce3b7204bce3b071e0e14297913f01f63ac404b873d0cce3b3c14b8edd089622c40f4c8a71b61025e71d80fb1d62014402d8e5f071e0df477180971b2a098401580e912263b3c05a8ebf088e502413887a51b624b9c44c8529276d025e07d8eb10a5e194c02883f900b6397c0d98097051a3b3c8a588450ff621f40f487ef1b61025e72f8ebf01de111c1388db100e6025c01380ff1bb600b49cf40fb8a5e397c3348edd01f6365412b871a81f714bc3348edd1cbe0e3c1be80a104c207cc042c6d31d7d01260008385071609ac198808501f6085c71d804906760ba4758824d25e211ac42c424d87f6012477183110eb216bc3ab859d0eaa06cc74d84c7039a093c12682b70c5a3b6c2628d950cd2127c6268edd0d5e3342263c83b01fe35d43a385490b210ba619880851c7603ec1358001042e012477193a50ff24d5c188838b070a0cec02d841d098e3a6ca55803105d2283c0b08529191205346ed8197009a36c406e8ea71b29131e04280fb04d60cc400082171c76012477193a50ff210749ab805b0a5e19cc263824d1b2a00ac50780eb01ba3afc26b8db0898f1d0c6ba883a8093012474d84c700923a6c29786671dba169430681b30b3a1d642d7839107f231ac75887290e4220dc41dc1611bb520de4588db100e603fc775404980921ce442c40498002100441d8049106e3b6a41dc4391c2a52aa024cedf0c7e18341be838b1106012418280ff10764e1c6ca483b8062127c204883b0f56059c97a8ecf1b62152c99e40498d0e3b7c20085af0b3a077402680491bb6365426282df0a36) (ReplayFast.packedGroup 6 0x281a0efc3bb0f9a1ef4402882905060a041f2821d03be0d141a6898727ea26f217ac08b292a2832174c3a90e210a362ef855884e30f3c97e426ba4aa4b7a045c0130872006c048808a849b10fc8c4408b87f20fec119808a83cf1e3c0f34233a772112c230845723ad081e21e84491ec1022e1fd83f901164eea0f9c1ed14a2293a0f6c7850f12295a045c08b07f610f40f441e78f0a280a0f2ca370f0a28fa045c08b03ba0fe42b98f5e83bb020c47e408b87f20fec0f281dd0116079c21e844b1a8e05da0f4c4551ed9079e0ee808b07f20fec0f281e71a9605da0f3c1dd01160fe41fd81e51b4205da05ec4b504aa02f20eec3f907f607940ee81e702ef0ff41ff817683cf0fec1fc81e71ebe3dac21d8f7283cf0fec1fc81e7088e114c8ea41e787f60fe48ef844123f507761fd83f91b42354a0eac4fd1189073627e8902838f172c9d341b18bc22b920bbc6030bfa16ca045c08b07f60fe40bb41af88b251ba0bbc1771eb6110c7ae4177889e10f47b4408b88ae022a0a9c2c7075e460207dc0c528f503e600d8013012103be0d781b106e503160568f90816b214425040978fa2216c28f408d8eaa178c935408b87f60fe422e844b23a5021601f93c080b7184430d86a4805f017401787e680b317340bb40518e52155a024c0510c9e4ac201dd2830bf100c6018844708823a4a018cd5108763522015c3390eae1d54336842680030e3c1c2838b000201240fd81fd006210e4015867100fa14bc02c805b1ab2114c22b8ebf00763b3a02dc43900fa19c41c783850716116422a84511aaa00ec6a84059887201f4338838f070a0e2c6a48e9b08be11847498e9700774a448b8854715d100ae018802b00023534758845f08c211647548ead00b63a3a018c059006200ac01d8ea9009207ec7298eb10eb21d5c3a986d90d9a3ad475b86490d4208cc27f88e680b300c4015803b1d5201240fd8e531d62022c3ac875301d2362436c8eb50c9212d4350403b8366012405a8649006207ec01d8e5f1cc6395c36084d11ccd00ee0d98049016a07440e986490ce200c404581fd0076021402c804903fa022c01881b3016a192433881d303a200ec7178e78810b39cc0ad8dfa807700ec75f86d91d8500ee816803b00b31b6436684d11dcd00ee73c932f1bb100c60458049005606cc018864d016a07f4738815b1bee058494f8dd28063022c02481fd03f606cc01d808d0ce202d4297862f03a6074404286d71cbe3a6c6ff80ef0062126402c88ce810b4cbc0628085012e1b7c7278e6d1cd6371c37581d4818b4cbc6ec80978dae39e2046c03b0d0e0234045802b009207f40fd8e711d62394ca5b8887250a056c6fb816702c23ab46e980971d1e00c47e740978b5e167445492f1270e130a01dc08b005601240fe81b30076014432780b51ce2056c6fb81610ef6374a01dc097011a022c02481fd03f6031432481d303a239fc74f8e631dd252dc44392850076056c6ef932f1c05031604b802b009207ec0d980b50dca394a05ac7590eae0feca054097805601243ac875703663ac476d83fb0ce21924316408d809207ec046802b009207ec3ac85af072216942ce81b3012e1b9432b8e531cda398c1fd864918d5025e015804903f61d5c72f8eb11db61b4c1fd864904663b72046c6df0dae397a045c02b009207ec00087590eae06cc6ac8d431a9a0fec338862d0c921b646ae402b809200040158d5903f61b8c6a140858a96022a02dc47525e100ae20e800100b620cc02481fb00b6397c0fe8e7900ba10743ac8757012e0fe4327930d1dba02d442287ab011a00ac6ca8859051a021205ac0970a5e194c9d840978092016c0fe8e7900ba107474d8031011a1e94973805d2622108c33085291dc6022c717408d809207ec72f81fd1cf2283c07780e302ce056c75f8db11d9e37fc0cb8d7c80b701240fd87590eae1964226805b07f2193c98684210eb21d4c9bd808d012e1b347628d5b1dcd025e3ac87531cc6356c72b408d8dca1b2c733405b809207f40fd805b0dc6392a02dc05d205e016c751816102b6374494f8df481171d5c3aa866f066e1cda02dc44d0cb20174237404980020124103809700b6389c69f808b1c62116405a8e33018a221c942808c818b18d49a3408d80b6025c0008d3f011638c422c8049040e389c05a8e33064238e439f808d1c8902d622c80b51c721cfc722873d1c8e4d544439285011902d61fd87590b5e0e442d2859d036602d47238c6b0c9252e205ac4590c6a00c43ab87530cae071c44f88871b864a1417a936f201a3912046c03b1b860bd4003408b80b601241038e27012e022c719852f0cd20232045c05b0092081c71380972966016c0248097040e389c0008d3f011638e4226841d0a5e194c1c78385016a00ac0168d731b8612cc6d28e45111a2214973840d2296223c2948e471bd2199c194829702a636da05ac05b0092025c1038e27000234fc0458e39016a03a40718d731b4612cc9b08de4816b016c0248097040e389c0008d3f011638e429789131c8e199c046c6cd1c85022e3728e3708ea07b4a5c405b812e0124103800100b60d7c0468d4d018a352404592ff0892354405a8d548117016c0008097011622140468d4d00d23142062c05b000201241038d43012e022c4429253268634e40468d4d00d24a646af80f90cce)) (q (ReplayFast.packedGroup 6 0xfe230bc50b0ba614da306c38b0ea60df400083010e21004e00992d4837b004c0de45d180264bb209cc0130271169e00993348b4b004c35c4583802639822a5c0132069138e009873089c3004c44b44d58026498225fc013104512ee0098e2488d3004c6ee442780261c82211c0131149101e00993ac87fb004c98d43fb8026160a092c01302490fe6009862c804f004c01343918752109a1a7c5e91d210bd61a992c085bf011420a42dd85ba1a343458c0485bb329c3478c0a851f00041478e131c460b7c6df428fa5f60b741718dce83e700fc9fe41eda9021f920f2d2e925c9077608c8184838f003c9a5408d811a071c7fe84991fe5071e24e849f23bd023690c9009093647b2018c56f185d009642d884e8027023400981a880371cb42d24013811a069400d8013004317c496b401385ea00c404681dd00360fec012801307fa00840f68315017611a40f981230cae07943de856f023221dc2fc85d10baa0a3c27081c70a0e15e47d642f5811a077400d83fb09da20d417a4281869e4b020e6c3cf057222d2018c08d03ba07cc14084ed039a00c40f2856f0b7a006c1fd83fd0f0a24244ce89cf22d60fe425d41f38f0a0e42018c1f3227200c474e41f3811a07ca1fcc5d127410e460e6894e86ab0e8ca4a41ed839a07b2154c3cb24d10a3e2ea85d3148d0a0e1d68e40850312fc31286170d4a023400d83fb050207ce0ee81cd03e50a06896935883cf079c37086c92455079e91286cf247906c6222845f1eb5023600d81b10c0a02320eac49b2015071e518894f015a24220c0c35d0e1a4fc207cc3a90721022e2b782808063189430b82a90d49006e01881dd039a006a018c01b0116181414186010845006e0c0861f0c4a1afc07c82670c2e0fec1fe801b006217842e581c709c60a4c1478e4924d61d4c351822b03aa1b9c00083fb07f2394c7078e4f286a389a0eac00107f60fe471b84071d263aa40f58665007a190c6da403181f207540c0401b8116189430f86bf01f2060448486310c1a232c1fd80250036004c1fe83f90bc2172c2bd857709c6239c04888f702960a3c09a8e4924d600c46fb418181f2022c0c081e70036004c2bd809106aa20e427d854a86ab239c47684ef0a95079e0f981818c4a187c0c085e103ba169c2cb86bf03ce1d4c3128617004a18a41e783ad26b21a9411082b907260d541f741818c3e189435f80f907fa0fec2718753051e392493585cd0c1a069207cc08b0c0a13540ee86390c6a10e407c850703da0fec1fc85cf24d61eb40c0897e8c6b077431a8785143918d60ee86250c3e13b435f808b0ac613fc2348635079e07cc1d68671068a069416a812b03ca195c3e887bd0f8e21dc0b685f9023217544a7465783ba1e1432b46718c3e189435f8663879e4a0232bc9091462253c51f864d82324f6231cc1dd0ea607b231ac1e703b9031e1d180c68c1b0fec1fe85ef01b2138a045c3fb07f218d4045847d011a07740e686350116183404681dd0c4a187c00980210d7e13fc0f38a3101760f3c4a780ad147e18e416a877b0ade04647d64639811a069231ac08d0c631e140ee460d811a07743c2860c811702340ee808b039a2872306c08d03ba07344844271857209c225fc6250c2e0ff41fc9465097e1304154c5cf0d4507561fe83f903e6173c18a9465097d0736012801b1f8617c41ef84230b6a44f493392d729260a747688713039a173c16a8021002602ec0128123055224ec49081d5126e174c2b593be85530bd41548a3511ee289c08c8a488553174c2b585f910ea217c154813713b6236c4eb80ad05010aa682f8fbb22d20aa405688f2839b3f0c1ef84230b6a44f42f8802500363b440cf80c30c1a1e2448181cd22d621044cc460d8f122522304c16120c10bd627982f48bfb16f425d45a586b24df22b0c3a91ca10a0e2f683fb00360ff401082828a970fec1fc854b272e10fc2afc44d1eb9152e1fd83f923a606bc8fe4171a92a04640b8453187664a1a211c17b084514be2b785f910ca5252263c7bd292913161ef829c898704744d444bb8bf2219411344758fb217e2239c137293911be08b816c88d316f42dc893088630f1c6914427a82a0fba211c75529351086a5e911f0a4110361e9829c87ff04cc82c4391869e18221c6c5cf1d390cc6163834f06530f3419c42f786be072418342f589fa23b2154c11914450a0e0a892f885030464a3e41df8d7e22fa0bbc5cd21b102361fd83f9011a036e281847c811b02342f08607011624b4009801b0122239c1fd83f90042172c5069485140e02ec08c80ad1f523eb47d38faf06423bea046c2810116077c4f5892d0342259430180db02ee02343a98a1d143239941d387db0f7a0bd206dc2810116077c4f581a106f60e0c045892d11ce006c010836107de0aec15e80db130e51940558d668503022c49680130036024447383fb07fa0fe41ff80210186178427186030a02281c05d80ad1b1e0a040bb8d351b0e360c1908d9285030fec1fc8d371b1236141908d9483bf022c0ef860305060aa40bd896511ce03244d2815105010a0e04581df0506239a154c177011a1d4c50e878314310a0e496839b09da140450382b5248e38f2140c7871439077e04583fb07fa1784271892d11ce0e6c06181b10d5a0f8400d80130122068c0cb9149134a0aa40ef8e3d256a) (q (ReplayFast.packedGroup 6 0x252c1ef8ed105aa0302032c023002204840a485cd0c320e7c19d837304ee045c47792b511d2106c03285710d52238a032c1b5036641c483e949d02e23eb485380650162100c86443838a12147a1b9c8c703420d3446e433b80460044090814904ee0cec95a837303420e0c056883a86e709dc0db81b303460dcc1d682bd04b50e0e0a48023002204840d0830f068a06e41a6811713a227c47d688090ad227d21b9c6270c32068c3529276867709dc1cf85cd06e6045c7d280ab015a0e0c18a8951067617941f3c5050c0d0e0e2e68967131206841d9894313da1e1c5164373a56a09dc1cf8753036e06e40d98373015602b44b38989143e05ec1d994bd0726096c3de81a1076e0a8441483e513d90dce30c8011256a106c08b82770b9a3eb47d386a9022e004400c80911df602244b08a0903420d6428a89e7106e274a19dc0ab130a263c04483138ae205c213bc011003e02e418a949084df0ad41f24269924652f44f8414984d209bc1a281b503720524396833b101209dc4aa4149868a26dc0a483ad061d09de134826f068a0dd41db83130f9a49341b981b50c4a4f744e5812b293d09be4e1826f12322704134834512aa09dc18987cd249a4e3c4db86250552272a189c919138209a41a28753036e06e41898393292e26e41e68373829226da189c269068a023a13bc375072a0eb44dc83bd04ee131c3ed42778bb606d40dc938f032650644db427582322462134c0110046049c4e08275123204641348277062a0ecc148c011036e06cc00f81a301760fb412d4277923204643a98011003e260446a81a3017202ac1f383ad1ad249ba13ac9c1034226e446a80230022048448c826f292e04643de8269105209d48a38787139509d639d872d228226dc148898084df17342f286071386235448c80110032007c95a8503137e02ec4dd8091015a15b40448f0284d3426c2e689c10ad215c44e189bb0bbe19da0a4c08f10d609a40a489b904de49bc3aa875304ee272a137c27504d221ac0a489b9123209bc011801102420f7c4e5874f07b6267c1dc839b02e606d40cc819d13820464a4b907720b240443e68313145109de3c189c884eb068c0a4c86b04d2246413780230022048404781b7003206e413a839307a205244aa813310da416213ac2750ea627243aa8383139509d600c8023029225540998df284d309bc011801110d60484047827504ee248c134926f0eaa1d4c170c94b0efe2512134c2c3036a006401181b3076e0f441e783d30292242c48a894b02ea04cca17874f20b2436c86687db05c20fa41b9826921c909de13a826f0046023c0db8019037209dc1c9878712960f7c1ee8149121624540998df106320a8416b42778eaa1d4c4a58783128909d60db808f0372008c008886b024209bc08b8dcf072606d483b839f02e60b0c00c827707fe09d40a49059026604dc18b89790ee225ba13ac3b7036a41dc6e683db07be06744da901104ea09b41b98e5887ff0ffc1e883df13fd0ffe00c802302924164099897907a6257213bc11700460044435812104de06dc04781b91b9e0e4c1db8dcd073e05cc161878704ee0ffc41294790f9a493440f942f12d606d4406907684ef09bc011801110d6048408b8dcd036a41dc0db808f0372373c1c98787076e0e7c0b982c30fc21bec3b385b50b9a43743e6924d1172205440f942f04ee20361e883db033a268413a901084ef0edc0da90770032008c0a4895d12e641641e785d5062e09dc4a947e1873e045c16182e704f220344f8924d07a250bc4b543ff8032008c4fd83d102920ffc4ba47718e4a4282137c02310d6023c00c826f02920c3c1e8926f0ea61d541878349139627241c1c1a10f02271a187c349069626e2137c023002221ac090808f036a06dc0dc8383061e0e4c1db8349069626e41e783d107a6267c4aa89cb02661774a1790550fc20c441f488c120ae09bc3b8430f9b860c3c6dd4383869221ac4368918811f004400c802302f621ac0908383029221940478955123204cc6dc886d82322702047c023003205ec1c18149036a06cc4368e2b1c2237bc6e5831705c63a247428739011d21b60da81b310da0b6c6f3830f1c1521b66e0830f1b712196011801902f60e0c0a4801110d604844ac891d136e045c6e58db902be04d46eb945713b90e0e1c1817b036a006401181b910c921ae0088023037206cca2f48658672336c19d485993920d344fd483b869a27b241cc2c3132920de1a38cb681cf31e40738ef91e1603a47cc4835815e02b45994833a94e2a543458a9c9047208c79990f102c2417a411c8231e3a056c84c482382ae05547aa47f7840e3d6a3f7c015001602ea3f3c5e7085635c23ecc74d0b821f023d6c5c70232077420187d30fa2214442d84a30b1e147a296d08920ae14b484247ab8c521de23d3c6ad09551e96a25800f25c51dd62eb93f68e8f02ac0f082408ce74e3433992688e6315e4390c42b284117a639287070ce217a238dc48d27fd1c662f194928bd317a43ba46b98b9a1aa628193e48cef140c30346758bc617343bc8629253910862e1811f08410a2e09a828a8ce7216c3ee46718d6e1ac41fc4657810623e231ccfd1206118d62f687688c631d9c2cb859f0ef249bc25d462d87662e0c70692870d2a0fe2314c667250e19ec09246258e4e4c0a30fc67b0cd2) (ReplayFast.packedGroup 6 0x1cfc39e876706ea3bc2065cb6f0efe2dc2023c0470196048a315c2b71ddd18a6057821d054a500434846278b8e385a2a5c3d3075a173c2a546218a021aaa30fc61f1a221e24689461f8f0a1dfc68746198bc214043d445e98bd2045c08e8b748bd32d2c08c8c988ba319eca4145a785c61fac0e245a58c8a19f40da45838c661c12008c0111131152e00887aa89c3004444344bf8022187a25dc0110ce1109e0088628884700443164407802217a21ffc0110ce906f600881bc87f700442e84139802204e21fcc0110b4d0f6600885a486d700442c143338022152a194c01107b10c7e00884e0861f004425f42e180220daa148c011097509a6008842683bf004421141bf8022101a0dcc01110e506de00883fa824b004409241b580220fe2013c011004d06ce199876680cb05640b290e4803f05640b18f2a802300441484019872e21b2009c39b0f9e525a008c019061e00440094019803200460a880108033195c187870104d100460df81b7003e0c3c0df83ff05c2007c008830f0c4e188430c80190c5606e40d9877100ca0ebc18187e106521bec085929511c221c41e081df11ba27ec4ae89f1019217040da81330ce6406480d89f506221c9481041df8c561864313862111c21e2c47f89750192077a170c1bf061e195c3c4878f13f506fe15e8010803f004415e801f035106de1878268803f0c3c312806504d20ea41ae886a80271e243c28a5280230c3c15f83ed07d606dc0df83e90026189c3108011003e02e417086bf063e49bc451899714a602ac3578d9a9147004c451878d8f12020a18fc30f0c32189c3518011003e02e400986210c5605ec00288e10f1a228c346831e91470afc380c3ed07d621aa0dfc9b1136a1e0443589aa836f0afc1f58013061e189c3108619002218ac00f81b7065202e4470878d037e25f4351868d000906fe15f83eb036e18ac30c86270c420ca44708011003e02e4009830f054206fc4a8890f0192359c38086a31dca0c7a0dfc78d0c4e18640d981bf121603246cf8d67046a1a8c002478d9362265c4a28975015603246b341df869604cc80d4013861e23fc0ef88dd0f1a004c47c41df87d20fac0ef486b90d60192450c5430b65077e18788ff0c4e188430c82bb057a234c35188cd0d1a00140db926f03be241244fc3db10f9226e71e8241184d22661d681388ed7173c3b54897842e010c1084559a492229c2ac4881801e002c0a74617a13605547ab460d8eae1832238c5650c2d07ce23881f283bb170c0ee42078896081a0d7c451035d0e761d5948685030f3414042f385e6001a13fc3c904fd08e61ce82388e670f04399436b8ea6220213ec36b04f9223e0be8fd2911b3224a214263a4fa098a165c389059520c61cb88308d230e9434844bf86a612fa444c3c31811138e1d9894287b30f642714887875a0f4c3d5c7ab25ad220e38989ae836f06dc0dc875507a60e4a43ec753168521c64d8878b134109d61e9932084d309d4134477190e227ec3c4877113f121c63c5878f06be019452543ff87fe2742436c3bd16c24e3a406c34725b50c3e40681a9101a0c3c0d248438bae210a432c39f1c7921667ed86db1fc120ee064883789ee491ca0e480da42a0192187c17b0ea60c3a3f0c1b903660ebc180477186be0192380c0ab015a2622009c3e10026068a2c3c3090e7e0c02011c73d0e720c1a009c27507be18ac1f080650eaa186431081b902f6004c060801900463b447108587052119de2858420898f0a8c1f2432982f60ca216bc2a325b50a4616b829106be01940d444738e7a451a1ffc78b13c10dce055818286871f9c28943298eaa0f7c937431f932e1e244c9430f87a20eb4937428f8af61d2a13bc3610e9509d63c5878714a509a64fd877f13fd048626793c6811f06340d1406580ca186400881b7004618ac0dc826903420484388830f07da0fac1f4808f07261d5414789cb1382272448c89550796177413a939d025604cc13b89b6861f09a4148c36105ad09de0da81b9065109a61348065147209a43c589f084d3019430c8011004618ac388812704ea068c134830f07ae499c18f834305220d3437f8276868706d40dc89c910b22514520839f0ad25274095835906710cee2b48472861f019413a81a304d21e2c0328275034609a44e48859128a23fc4f0839f292e0ee43de882904dd09a64dc892313f609a42e186ff0fa2216c9c689f5063e274418782c310490c7e0da81b907ae051c396834285231e0c4e5427786b2427a13ac119023a2462032c0650c0a15ec008801901220a443108577086e18649e88023024e09dc4dd8275063d09de302857b0022006404886210aee10dc30c93d1036a06cc08e831f11c609dc78d8f191e223c4ca1a8f1c84ef15ec2bb861900224f4400c8621086e0244302811d063e284428588e30ac6021c19d892904ee108437d8701228226141b980ab1f550dce0da80eb1f4e35047d0433ba15e03ac13b8fa8863f0c7c19d90af08a6428a19dc441088e429218fcf1b1e3210ec78e429180ca008c00881270af600644e08a09012223bc044893304ee045c1488efa8293022418f406582920192148c0ab015a263c18a8a1e829309dc0c687530c4e18640db81b303460eb493b92b50d4a096c14883e9011e49ba032c0230b9a0064032890b0bca181c0d089230f0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfdc1f983f5026a14fc43088670f821f8c2e4886a88cb11940c48a33147a06dc51d81a10fb225b2232c465031212a45198a0b11ae1c140d0896c88cb02d44f940258b7e128c012851e831315dc0c44463898a257a07ac3c10266032407a4189816a12a40c489e9256a27bc23184f111bd118e0c480b511be062405a92b513de02d425489e908c615c44f94463816a12a44f483f107ea24942e380ad08c61df425141898d72177c25483f707ea103423284ed0c0e16d42e681a10e0205cc0c488c9120e23c448085dd0e9e386c985418989e2258c50b8a1b248217741e583a703111c06469892a88cb103435c83f107ee0fd423281a11186232448381730b8e17743a787c31096128434392770efe2402232c40d0d72068439a92770d0e12a41f883f307ea1c0450d894d0112171c05684a1109e215442387bf08ca1b8c07b47018e6a49dc343849509520fc4380892b242a49f449a8007123615c408e90a68e031d3c0b980ad0e0217744b6896311aa1eb239ac49507e20fdc1fa87e10e6a251c52a897702e602b43a785dd0fd51cd63bf894d01f70fc41fa80fa8d73177c25483f707ea068495a8a05125e25a447581730d7204cc4ea88870e6a1664517860714421d3c2ee84ed0ae2170c4104887a56a06844b486b90266275409585df22dd1ae695a88eb034225a42548a050bbe1ae4443840d145d221e3a785dd0796511444387df0b6a212430384ed08c5233e10a83ed04252306a3c85c91c351f863f089470b8e28aa338c3f707e619c241eca430ada285a3dcd2d30a6d1ae62b88a20816b4fec41e80b50d721ee42b18a21118224ba3dcc0b5095228143dc856d144a13143c38a2e8f7302d42548a05011213ec15a87b9119e180c49780ab13161e1c3c58a2f09c628aa35cc6b92569233e1f883f311b51ae63c3878b0ac61ae40de88cf129921ce2f0914901b24c0431086bb22e24ad241ec83d10e5237698088bfa626188241ec0b511d614042e588bf21b12086410884908c503d641e80f491b73dcc8fd90cf23bd23662b48a1291af15c42b68a3291ab15c44b148d389e2230a467c8c11479118e1f883f30112118a466c4150826002ca0648cb882649f43258762918f44d428f48bf8ac622fc46147b981120fc41f980f708c6211c3dc477d908e213a05ac0b5018b06349fd40b589520fc405a80c5118e173449588c311960ad40448787129a138c488868f015e1df2465c4ef09ee2392463c78b016a251a062c90d016b031405a88738f0e241a05ac0c5118e21cc1ef80b490e71e2c4398976816b178c3bc878b018a24042e687271d3a236405a88d6918f12a427788e490e712a44b184ef242a18944ab895b016b0ee42e383f107ea43743e787d30dba02d23e7c39b069a1f3c86e46b9928e230451d45598e2604dc41844a98a0612a42bd85590d72251a2acc57b0952156443986b912ed21ce2bd84a90bca21cc462890090e717942bd88c50bca15ec25486070b9628ac4398a3a918b173430340c589ee0312460c3f107ee22aa45fc3f107ee23c4455c5c30232025ca4b44a98f1612a2292c2c7101112a629281a1095119c633888610a6d12a625485591191149646f84a98ab2140c29284a912be0f7c492857b02ee27f44f988a30ad20a744fb48a38b920fc41fb8119012e4c2a254c5591132178c2ac83f107ea228c2e481a11156181c2e58969015a51ec3e988510d1612a2455c559074e158c4b688ab116b447ca4a48ab8b920fc41fb8770914706dc2ac88a28a4b156443888ab0a4a228e0d089768a4b228c0d0855912da15642e483f107ee4c2c08c87d110b6149428f86fb0dfe158c4ab835d0e9522ae50088710efe27f2452c57b2569228e2ac889983422432062c3f107ea50742e380c48ab31564438c5cd0f5521b62ee83cb24d215a443847eba54e128a380c3f707ea171c05692ac8ab3140c2ac87eb0e021f645228a3312724c2c3e6924d02a2269c31283c713be04cc0c780c911e91f663a6817507ee0fd42ed81350fb228f449a85c90f86221c3e683c30c4a22623ecc5db02ea0fdc1fa85690fb221b23f5c5590e021d340ba83f707ea17743f58135146617043e187cd261624e23f5c5dd079615ec380874d0fd6221a2acc57b0e021d342ef86070b3216d42159421025615641e585dd110d15662bd85590bbe181c215924901861664a10812b251a1c0451e894d26161cb43e689e5249a0f0c0c745598bbe156244cc91f26162762443c17507ee0fd42ca87e303251c062bd87011486177c28186070b9628ec5158947120221ce08c85b507e20fd405693d90fa6214427b84a28e0315ec35485db0b6a28ec2b485810e022182438c7dd0f3e1602436c8610b0121ae46193f7122e1af49bb45598856140c35481510e6a16642ac43e78b960f9a3f5c5b50d5106260ba83f707ea16543f187d7032a03840c447e18b92171449747ab8af61aa23d4c3f707e604f429b88670fc64e3a3b8c1190a3d1c162ed858110ce1f8c15447018bb6160443387e302ea19c41b792688b030fdc1f981350a6d0f5637d8058866b07bc1ac83d5066a4ed414f4527856602ac34793311fc21f4c1f687bb1fd603dc0b390088a47148c2c085268d7f015c5844691815a4fdc06482ad24d919d686e9453107119c61fa83f70f81195e28092a28c671a4c0da462d8b9a) (ReplayFast.packedGroup 6 0x3cc3da87b7249a213483993f687ab101c1ea4465877631f2203c789080e1e3c67d4407880e0f521fac2b907e9103e9ba947b1845101e3c4840702a20694207840688c70af4863440f98f6499c66b83c10be2524c389827f09fa2e4c2de840f196619d40958e21018645ac4208c32881f499ca1683d106ba21045c9827f18f60ab427e8c33043a0e8c9de80c709521d1c0618d1f03a23f5438786871c42085420792be880f1e1469843f18f1234c21eac08304fd0cae68b942f189d0a8e1d983fe84ff0cac56e840704fe0a8c3c58b050b9a0fca151ca9914d6101c13f8625159e0cac56e83b90bc60f5455f834705462ab43c583dd26ee1acc582877905220ac409f92db15e50a8e1958add080e09fc3128acf068e0e6c1dc82a307ca20a43de94bd15f50f561958add080e48543c58b04865729ac13f83d504fe2104203827f0c4a2b3c1e081b7160a0e9c2e481730e9a2a6410e868d018e0a9c579832b157e0b0c456432b86c2101c2e5827f07a6178c1d4832b091a1c3c0e882cb060509fe5358b070efe2c14203827f0f0e2b7457d9215157e52f43e6924d057a2c1c3bf8b05080e1e1c56e81a11506177465c83f084ff2c1c54c827f0f0e2b7213fcb070efe2c141d684630efe2c1457d8407242a2afc53594bd0f9a068454186af043a0a9c4038acf06ae09fa231c17f1559101e58184a108c62c1c1e98407160a119429ace0d095317b4195446588ca2a62250c78f15b911962318b0707aa29ac2318b07080e2c1406381bd15e5118e3c28b02880f1e2458143f7984a4b621b5c00f0a250cae3bc871d06d5053e1ed928e80f30a7c195810500f2053a1fac35d24f10fce865842287e34b6456743d582a22ab21a7c4df1c410ca621384bf0aad05d61d98315082649f43258764816b192c2094025804a0ca405a83d502ea02d42de817307ee0fd41a7874f0baa1f0c42b856f07e50d3e194802502ea29541a7885d0fae4c2a1a7c025065229543a68175069e046439a434f816a05d42fa83f286530ca4012834f0fa21f5c42d83f1147a02d4338840687e305d405a85bd02e60fdc1fa874f0baa16521a7c025016a0d3c3c28a3c869f0ca40128175016a16f41f883f5297a0d3c4e6913906ba3a7438686870b9e28bc998899b1c1a1a5427984a1109e216c20385630aca1d143b88a44880f05d405a83f38232159a1a7c0b50ade05d405a85d502e61d3c1a74329804a1efc05a8a010e9e17540ba80b502e627cc194834f82321192194c6b9016900963df80b502ea1e240128529081a0a741a7872509520dfc1ee89a3219606f44f780c7130638342118407186212ea012c0b50f121efc0ba832907a60fcc2548a3308c61df474e913906ba1c349ef85970b9e077c3248a251c1a0c1c2798991021602c401244638d7a02d21f9c7bf016a1e242b5855308c602d41f984f30a6a25dc3d487af13c514d63d781bd12d21ea44ea43f38652118c44183f28653154c23189f712be0ca429a89f68aa7118c05a91470e26154c4fb89fd0c6a16041f94635816a13cc0de89ee8aa7451c3898463016a154c31a853507e613f448045358ad602d21f9c175016a16f41fb83f3007614d231ac76d02ea02d42de83f707e60dbc33885350f3e21e42fc84fd09e623aa2a9c76d02ea02d42de84a906de19c45128a3309e604642fc85530acd118e05a81750ba6175c254846312e227dc1ef836f0c6a05441b58a25134e3834063899088c7103423147bf8f1e02d23beca33138a02d40ba94bd023e1f4442d85668ee31ca438f81b48e6b05d40b983f707ea230207dc67d250d02d605a80fa8e0b065c2724175816a05d44a047018bd606fc0cf417582ea15bc49a46bd8ade15ac51946b98ade27ca199c3df066519c62b7856b147a1034519458193ee15944f9456787e20fdc2db851e8a3b07d40da44a9948610344fe4175895205d449244a9816a1e3c4a04175816a25040ba8939081a1e144a6446587e20fdc1fa85b7118d05d60ba893487ab28ec3c08a3c86df17c42a54175816a05d44a041938e7e1d9a0bac78502e90626022915e82eb253405a89410b6e174c0ba890d07e20fdc1f991470e2614d4430879f0a5621e428f85f9023a246c0c4894707622e9c279892e831302d43c4894082eb02d41fb83f502ea176c09a858110ce1e7c3f1819306de21a42db894081f7020c47d40b58312119405a80fb09520f5444c893910da2532254c465031212a446b88d887ab03ec05a81a10a3a0f544bd451d88ca170c0b9851d07e20fdc1fa874f0f86215c3b843d58a3a03ec0c48a45026a0f5228ec0fb031214742ee85db1489147607d80b5034206244b885d912f503ee05a81a108ca12a40db80fb113223544518976804b0fc41fb83f500490f5623285c302e602d41f883f707e614dc33888610e9a14ac52a83d50a3902d62328189016a27dc25489e90ace0fc41fb892502e6170c08c851f10ae217492687d70d7228049858355030e27f44c183630b9a138c934895e8d730fdc1fa874f0bb21f0a232c0b508ca27ca194c58110ce1f8c93483c702a2268a07dc7190e2606dc0c484a907ee03ec521883d026a4abc1e38151136503ee255818909521ae4509893911ea172404486bd134e13ec06482ad01ea03ec8b5945913be28944c880a106521a7477246b98e321c4c2ed874d02ea)) (q (ReplayFast.packedGroup 6 0x100c576452586a6149234bc56f16010ade34e86970369096e11082b704b50c26184873b0601202ea0986a085db0004176455fa72e06bc2af91d2900f0c7c28884dd28411fae21987290ab91f861a5834d19151f2630e86110e211f0e0e5825e8f7f435ca1047b580e2202a3cdc7850f122fc23cbc7850f122c32093c3d10c51005e00b800b024d1dde0b080f68c771e1469446358f0a15bc6944101803a04049824629857a0a0a310d33f1f99154e801876f20091286349826888cb0d3408b94288657068c0b881a9065606f4250827f056a173490a87ab10e6119431044a1865609fc0b881a9062a18a490a8c9316da173428087ab19ca13ec0d18007022e21cc15f9086865706a4250832b04fe05c40a885cd0f560ad431a8d21077e154a31ac2b50f0e2e5468680ad0c6a5072310c787196a34a46868397069a04741f287c902910cae1958171035209fc250862118d20eec2a9d21519462e043e785c31a290cae250878704fe128431084f70c760cac5ca8c7d10762fba195c4a1065605c40d4921504fe18842e6862507e60afc05f82711aee1e5c2a98b4118822fec4068c4e8aa71ddc064883716a22cb42a98b5e8f2f1f8458c463b82e206a490a827f0c42128431d8465172a32d42e387ce8c7705c40d4827f0c42173406083df09c6189425482bf017e09c43858fdb1f823f7c28182d50c0a134426b863b11024b8c7cd8fd91fae0c8477f467d8cfa139a250c4a103451e5600b843689431e5467781a902e209fc06c83db16da02b42e69215192621943e987bb094218a494986bb08451e560b881a919de09fc3108b6d015a485464988650fa61eec250c5cd0baa1282148ce0d05211dde1cd839716a10f66706842317060f6439187768ea31c741ec4745823a05b2399c0af0d1e08f234dc69b0d2a06d2314c2b3056a305a310c2ad056a316a2b3c61522b50216042931e8aa7087406483bb068e1ccc49f4465877e1192189c7851729092e121824b072509c613880af015a2cb2138cc2301562e020c2c4fd1a3905c613f8171030a0ad415982ad19f630cc3a88c7a830b05c40c2831319f5061613f83d502e2154c0c281a117da054469883cb0bba2294685808909f64aac06185e12602188435d843700fa0054005827101721f8a2a9c1710aa60c4e0c283d504fe1e1c69885051a1602243128cd7069614146858b931a4e0e6c189455382e233ec3a28bed18f609fc2a98d311a2e1f6c3de80f106ce2e4ca4a8d268aa705c467d827f0e8a2fb40c283d518f614143128d0b0aa6335a0c2c17104fe061467d82b502e2061467d862902a2159a314c3d502e209fc0c28cfb1a3e31ec1dd8b93073650743de882907ca0d2c66b86250acf1e1c698418582e2347c13f85670e8a2fb45c980ad0b8e061463d81510c5234c20c2c2a1078e03241528c330756046c66b8133031e1f6c3de818521ba042c659835b0b2b07241c8456782e2347c13f874517da159c63d83cf0b2a34c45c985c70c531d4461993990f9a4934a1788bb19ad16562ca8b928acf159c69886291a2d159e1e98567172518a63ed87bd172602b40ee8d268b2b159c0a88c7a8acf02b406486fd01921ed43db944d0f7a0d9c71e436b86d64f42012c0250f35002601280088a4f00943cb4407804a1e521dec22307f505c63c5817086570ef41dd8bb482e316541ea84070c520cac13f81a102a24ad42b1857b0ace0e9c3bf8d0d1a52022427d930b023205c43e883450f8e0e740b58527025604cc06182bb11223362293c5c90efe45ac61a432b87aa18a41958406881f0224a2a432b83421efc13f85e10a02123495a857b0f861f8c0508e35225e1f343e9924d0f76103c19583570a4e0cac1e683ab057a0fba3f1cee522be4a6a3e1c5e100164bcc46e47bf8a0a12ac2f183d30342172c28084a91b222104293d32d282e22fa207cbb517ae0ab42ea432b8656336463e83c31d81101e203862907aa1d1420781510f7d103e13f815128f61f4c42887cd249a02b42e4868b09ee1dfc3ec8bef0b164b6466c8357073a1a9c05f8c3520021814293440784fe18a41ea8745081e1efc05685670efe101a207c27f0b920f4c2f187190f221c4c3e18c6917be33341e380c90266063c33a87db19461ef42b082bd081d1f0e13f947b0fa621443e6924d015a178c3c885c910821f0c3f0cbb5018e2e923e1c7c30b161f66345946a8f874fdc96c8c4e8f7f1dfc69047a9822e046465543a18b821bfc1d045579dca155c94d477d843a0a9411e462987aa09fc3bf8b950bc618a45c081a116321df43d447ad85662cb2314c1a1163218a43d4c151168118a627b80c90c522104596477d8f2214145af855316ed1d160d083d48e6b02b427885710f590e0e2468fcd0b6610041c146bd811230e22cac59503451ae61e181330ce304649ce45058b96141231ac7d30f7617522cac59507a9141628285f58af643622cacb6d0b2a1dfc67e45d5811252922cac27f0b2a33bc8a3871d0eaa17940bd85cb04fe140424692b50b6615ec39e85430a263394007810309f629344114595a8f602b427b868b0fa61dfc3dd885119fa1294200815118b60ab407b8081011233942bd8503090d101e69084f718fa348415685c50d16101a2c0d26d1cc9159e3bf8bee8aaf4bcc8af4553855a022427d80f489431eac67244078192) (ReplayFast.packedGroup 6 0x13cc933831d04e2174c2b585f910ea21dc43d885f0f7a21343dd83bd06ca45a409581371c422c8c48980c3056603ca1b2cb5d06ca2caa1dec91912422982138c47500ba00b47e185f1024e0c74279914707a209fc5968b8904e21eb4347856f11ce03cc07b80c301020a0c15d8e2103f2233c254870b0c92519a18ec76909e616e418e85d30ad617e42fe887510ee1ef42959331077a246460393d92272042c7ea81de863b16e413f86971856031c0a88c7085b3217c18d412787a214d2018c78514e100b623a805d0c6a3f0c1e885b9024e13cc3c2831d106a15542e985f9006221d443b887b10f21a3c159885f0f7a1ffc426852b0f761f1c253823b0ae603cc07b9331091606ec0d580c301022e3c812836105060aec10a812b03f20c6c23887430cc20b64016431d8c6a16e431d412780ba049c7e1405d9f860f442dc847500ba451c38984f30f1221040b885d30ad617e443a887710be2134933831d14de2d8c5988365815e04dc347891e863b16e42e9856b0bf221ec3dd88770f7a21d440a933111e22a74608856111364f64056813705420d8c1b28777063901762dc84750be601742e9856b09ea17e443b87bd0f0a1e241f89331118630ea31dc63b0626210c13f4689822e1a2231ac56b0c6913d627a879687e31e245cd405d8f0a0fc2016c16d02de00b4087805d11de4c4238bc1370e2e0c6a491c11d19a5248609b9168923f52bc25342ed86f20fba134c6ff186d02ce1d7817b07ae0d4c163916d28e60c0ca09941105da09a4059491d823232c216cc6fb05b11b7e36f8dc492371004046409d813a08a46448e20923329a49988a9691ff04dc09a8a788f5304dc3a246318f522d4408e8b8887f70ebc3aa870d2272383434a8630877b05cc285949503ba046447f4223858e0f5c0bd887d04460ebca0983fa84b7072412d40b3877a02ca47fc51f06d23932283c11d11ed125e24b851e87f70d4c386941128e609a41fd923e88eb44f42838475081a1e143c4819b1a49228e86e83551941203647f8b288a0f13cc2f981a908ea066c28346978ade210a2aac5b914e22c0434b880c8a0f237c05f81510be61a9c3cb8555121a141c0578579114615bc3479008806316e43c280308aab10343cb88df121a02bc35380bf0d1e40022a4c5550a921d023a2c3490e8900c641a8b33185e00c4406491786b6198a452c785114924362f987851219245652c80b114e5244e53080af164524463c28b1c92031e145cd48f1a1ba4cc460548db82660f0c4784475a27a103423a88db0f0a31ba46dc475227a16e446d878518ee15bc5598843168d236e23a88878f0a1e246414475a6d244f42068474908713d4056880d8232022c0ee858b0b121f4c3e8885110b6129c480852088eb237c3c2913d122211d457c8c2909fa346c2b7821d054a2e1c9cc87470fa21ef4343885b10ee519c2fc86fb0b12346c170852088eb44f43c288db110e0ab423a80c7015e210c58e93790d1e0f442b988e716fa1bf407b85790856030c04094b106c22e440fc880c88eb237c15688db006230bc23a8bab07a202fc59988350e6a04644898c1f0dfa03dc2bc80c301023eb421594b101fe4c3c24148878f0a237c44349138f6e1ef40ee8c2e92231e1448588df0f0a17cc3cb890d018e243e3c68b9a921b1e3461d49018d0e2402485c7891a49242699880b103c1241e0c68fc2920b4b243db490386c2234a480c6fb28cd23fe86e8c0491fb02bc98e402f8c6e113401748fb8d161a3c5d448e38e0e06d23f4c7e9015a02bc58f47e98fd2297241ac83514e202c454f488794e21f660638a9e8e3f0ecc38f473385661cca2e2c5c50fb11b7e15a88e2897f4b4425f46c78dbe1b1a17dc39f110d0bb617d82ec91f311b4867462b844218aa090c5e702411bbe32586ee86330d1c18c48f78ad64e5247ac5e125151d1e1d1874691b713d446d48f387760efc63748f1822e4e72477c025108923b60588a9091d71e1464a48e9823232422b9c5730d7a239e2dc87b70f76213443d84a70b1617e2472c68b1875238e15682b317e520be417870f036912fe99c84be842f0844895821691bb222c46e942091c317cc7cb441b808a106a46fd13d0be6230a46ec88b266d1f163e287c70a5621e48fc85f884bb1ecc931825c91b713cc57c48d9a06e03947a6408b8b7a022a071d1971eea038c82548d78396512246ac01727a919ae109866b252d12ce259825e91870eac1b082bd28e91c7e38f88c291a723243a5461f8be6187a461c7290e76230a464c47d090a231e022943091871a6c3b248c1a0763d140b381651e29226632388988db3184481546cda6521b1c90f86cd244d1b1e36386d9244122fe0be92a0915b3ca412f477591164c9c2ae45d78fde4f2a23ac5d708ea1dd2452c78919bd228e3c487851a59227e85b8f7302aa443244cc5d10d4122463b88748910f0b0c08b8b969107118422a8f5c8a5f16f4297486d8f1e1e143c48cfe90d70504168486988fa01142424861a69a1dea131c4130c96098a170c1191a3503ee07d82e090bb4bc412f48578442227a26cc4d90a8921565328ae7297a2ae2427c7851601212e06083df05a9211e0be89ac907b11ec534811715790ff6130825f009a0ff241dc88b0429208691292232172478428d863f0dd6169a406c2151152120a34ecaff15ee))) (q (q (ReplayFast.packedGroup 6 0x187c27f800709fa1b5485c470d8f0a2cca37cc02112211bde0108785171d1ace0108785185d1a5e010878518ca04fc63e469580421e1463b46418042213a2e9d1d118290dbe1a386b285fb505c9e54021a27a05447e1836f1f86451c3899267081a0f842f981710ba613f43c680210ad62d8c32082c3078204dc1a4869705f9174e3c48a6f0d2a2b4a1b7c36f004115ae2b585d30bf91ace1cb927e8d371e145be458d8b1a022a34bc81b22d11a562de856b0b4515962b28676867b0cf419f837703ea04e2349c8e90d23045c08e8b6a8b4704dc27a458d8b1a23aa07dc5a301f5170627b86908b6f170ca44457d8ac615f2125c001049509a62e08268898f0ad441b427182f6215a084c10904e10ca61949286866705ec403417d8b6e1f1207dc59b01f504060be8100807300e4263413f875a04fc868869306651a268b991eb1c3e43f2341c68d1a4919f690f91e1093e3ffa33ad02327e608d2250c5cf0e7204fc25087628cc320d457c4641968a0dbc59c42c587760efc5a3409585560252103c207058918ee4728c2885fb1e245c642f191fa2c545d0423385fa0bc20f4c1e91f8507861d181e128a1081e000830283d317cc0d481e905a60aec01641e985a600b41ed856122790616a0781850466081c0f44609888e48122fcd17f11b241222f7c04324950b9e08c82e68bdb073ca1d459782f61a0a2c2c3a9122d152e30a86110e6d13a63048f3487ab1d542f684e886a70f4c2b04289854a4d12141c353059d00b60168fc2813b05940af939c812b0ac458f402d812a0274141802d187d0a0e04a809d05061e146234283812a0274550913d0be617c42a5878d1889027604a809d01160e34443409da27a210404e42718dee0b420e8c0ad0156301204ac1d1012a210489e41d1812a17c40e8827105062adc010854b0f122b0a141c1d1012a0f7c14e85f10be60084156913d0a960f5414182890f1a302a144c5bd0ad6174c2c282410f7a21dc36d85f885071e245aa409583a244f431d83ad011600442e790d10ea60f440bd85ef091a16cc141861d07a205ec1b085970512065c1c9810905a2144c39680948b2f40942cb85430e9118ee0e886358be61e5c3c2878d1975165e81285ef0e36199c9328816866715e444842d985b252520e8d13d03a221042cb41d18b2e44f404ec3a90be20f7c3aa840d0f2250b406084a90d6202747ea81d1119e22fca258041066516362c6886c8b2f165c045838d0b7717cc2dd890f14e116ee3c089008b1b173c2c645978b2e022a2dcc2a50b09165e1c687970be6165c46f85b907a913e604484f901ed16e6156890d09fa09043e987bb015616f470b80f7018602243f3861e8b4f0e2c18145978ad6174c2de8597121a09043de887709fa17e22cbc8e110d9164e08c8c748b1b3a744364585843a1d1a2aac5550afb15f4441825a8afb113c22d845d1ec115ce7ba92c308923da22aad04f1ee514d603d814a89c3055485d447f81fe4c3a172c2e510c6164a00fcfed003e415c0ae8f1488eb220499743d98a2a09e2173c3d90fa10b962ec871684730e8c484423587464cea116c3b907320f944148173022e0b0c40787bd030e060c17282e70b0a08d4116823888e315a4a4e43fb89261c021fcc8270b1a22f21ecc85b0a450a461ee83d90b2e4dc43bc86b305210fce1d386ff297a225411843f185624b6a094ce0d0766432c29a83f306fe0fc409488e30ec90fc62cc86950d361d8414886f8831722540c542b987620ffa0f8c047072106ce02c92770c8a0eb42e68753079e0ae41108e4903661a6c1fc81f103990ef63b392870c8a1a9433d867c86cb140c2ba847e85ab13242a842998212144a12dd1e1242e115c7ba41a789a60a620c2d40f04661fda093c20528e100ee1d7825a8043022c0168475004206140d387af05aa00ec1ef91470e261e3c2de856b197e04dc0938c8f07f633b460a9169286e0d5216ac78f0f1233c20d3c78f16d106163c78cee824f43743e887c709ea017465f403b834e0086045802d08ea0fc47e185f1228e138438985b500422e0453385d30ad6499c27e803b06c900861f8808b1f8617c427085b5228e1c4c01083ad07a61d5401684750be6499c0c281270ed20ef4386913906ba077c323864927c21d2c183857d117e048c44080411c420b544c643bd8ad6174c1de87cd0f7a217c43b85f902a211c42aa8137078219d48b48ca08aab13f4565418588ea00b404583f11f86499c2f884e10b6a0f4c2f988df04fe06146668d15184615bc8b5824101861f4471087c7025622043a284a90ef63f5465143f1805a15542f9847507aa15ac2e985bb005a1e2457b84fd0bf221dc3de88c307e115563c48b8489eb0d24279c68921b90d965ad836516fd131e32085a6891704dc09a8bc288e313f4554446f85c22d3408e8b7e85c3045c08c8ca0811700b43c2808b0f1e33ca045c785005a11d469082e119a2242c68d83ad026e15ac2e985f3170e11bc6548af909fa022c055948f185111be1cf834929390b8601687851a3611d4690856b0ba617cc5c382e1034a2be427e808b0bfa23dc0558ca90df602cc61442d985b21f321f8cc2727322bda1dec8a310190d9609b831a863b0d341cb83e484e30f8489e40f387320eec263405d869a11ba016d13d08ea3f0c02e802d228e1c4c2f885b9024e) (ReplayFast.packedGroup 6 0x5c494b832d03f204d408885931b7106562e582bd05764ad41f5829882632d143a88ab118da1a9c05f84f70d1e4cc480087d30a061eec35e8c62813f063410382bd05760a841d68059036e49dc2e685e1013e2acc0988195077a140c63281b718de02bc5a381df920a1af20cac1b70576027c55982bd040e063402c9277026231bc27b82a10186189c5a3413195661bec95a812d0ac64cb45a3929b080231dc17392bc813f173493b81b7031a0af415d809f025a4bcc99687ab0fc504b624685010bc2077a066c52b0b6d027e15e927700b2191435285e10d0e17341d68753040e0aec150809f07da02fc06683bd09da140c302821b025a2cec62e93310f9a1f4c92687bb288a03dc0ad815d1fcd04b604480f70f6e1ef4426812d2662506c59f412d967a4af463340cd8922188c2f0818d01863a0473287df0f76103c0668a150c0e01dc6c585b30a8a144a066c4ed0a0616043f48c5c813f49dc02c86450d4a124433f867b0d0e17343a98aa911a217741e585e1017e297411c9331043e1f349269445032a49a40968131018609fc066809f26fe211c3d880270052101a103c0a9057a0aec1508bff151606dc93b85cd03422e741038bf709ee178460083ad163e1fa42c080c3077a140c5fa873517f1081e60085dd07961784280848d0f562fd427d80892556030c0efc657097e139a054c2bd05760a843ad80a90bc206843bf8c010eaa12ac1e98ef10d6e081c2e592b50a020fac14c856703be364499694170cae151c2fa8436840f2a2c58f875b0eb21a9c05f8bf709ee1fa4a3d90010fa6140c3dd85d517e9062e28085cb0c423b92054c2bb0efe06842f0875b01522acc53a8791081a2a8c0b885db14ba1ae455540a985760af40d0868d0eb60a841f680a9000e081c0c5857702e1062e3ab80ab0b924dd40f0818b0f9a0db466e4207a56a1a9c05f821b02473ec47f58165201102a615d82bd0efe06841f683e907d60a842f0875b040e1a9c95a85010aae1a9c24686f31c6a19ec054934127c60c1c3aa8f090203040409142078d1a001410380bf265a505c2e592b50a024c0432b8fcd08d64c4c025936325e2169c26c42079dca081c10dc7e90ec9081e2f0868d0eb61ddc77882070f2210341858b3702e204dc7df42079fd600141d285c926ea513c0f087d30df6086c40082071f8e08ec16481bb060e21840918fbf0082056c78247779dca2d1c6378c7709ee1cd4800850318c9062e5d98b1103162eb23b2c0ab1679155e94d93330c324c0423585568ec3505c98986568de7184497744bd8aee0b3a25cc5cb1f990a6624685011dca12f47769017265a12e41c993150de60a623acc68d0d162fda3abcb3f11662cd23a8cab1168a02ac5ff4747a21e47140ab90b88e8b430488c815723991c6e3bf857d0b1a0e34063864089d31c6c274816702ca3c3a38dcf2d21e6058c82c4683906a02ac5c3463b8c761a3c341471796521a345c2470d91f62e843468be08df30aec72446f79bf23752372c38b00020c02369c13f0f0e15e2363c77f0af110c615684308cf31b1c36686d30dca48e2338c5db026a19c2144c0c9078e4e649f382888043008433c46bf804251fa359c0210fa91a6e0108ad08d2f0084557469580422b7a320c02115e918e60108cc48c6b008457e461f80422f9a2fec02119e917de0108ce68be7008456045e7804232b22e7c021153516f60108b2e8b7700845bc45b980422d4a2c6c02114d915f60108b088af30084585456f804234422b5c02115d50dce1d183728acb1c4c189455596de02b4678452fa3d6249c8b14523a0fe438c0ac917c8a4334243c38ce28a0f0b845c38b690f062e1227fcd0519c21e0c68144fda0de013c3f144f9882a4d9c0228f0089b71dfc5e744238efe33ea210c7570eb206d21eecc0f28f50a961528312868f1734211431387ba3bc2152c75126ed096e0108adf15a20d1c560418b83160e82120c071086d089e26d854483d315542be81e904b6114c8f541e988be4faa0bec5e10b65052601086be80af008402b40838042020c557413f8042020a045c02115fa2b6c57f81b7160100c608e8117171d00b615a82b1152d00863c78021005a16340108030805b07a404583ad02fe0084016408b804218d4018c151005900862f981a9004217cc461813f0e1a0a942f988c3027e1acc2b783ad0042022c2e787670df600c41cf84210b1213f4297413f854a0eb4010808b0b9e1d9c37d90d10d0e0044113803106c205fc27f856f120e090437c83d109fa1e14283817d06261ca409f869b029202241a4816b16ca04ac19e4241854a00c41d6817f0042022c868868709fe173c3b386fb0be60d84a3a82a1015609042dc85650fa61a5c3dd84f889ff1bdc2dc8694844f045c08e86f680630a941d6875300420b4c2f986410062516c41e808b0ade089c18a80110b9e1f443b3885b0df61594291852104fe100428485890bfa0d842769475091a4d4c21985e7282e18e42d942a580421e5c2f985bb120e1e6c461890d054a221c15d817f06f215ac15984fe8ad716f401085f7229203640958eef09ea229227fc0210b761e5c11387d30f7617cc461890d015613e430f82a5110e0aec1b0856b01ee05c40408579043223046ba8276854b00843cb85bb0be6230c48680ab044e1f4c3dd811701160b4c2dc82a509f2)) (q (ReplayFast.packedGroup 6 0x42f421e90a8848f112417542199f5e3eb42248fa883f3085410c828703f1076e0ed830884870e1c003882f06be51ca114c197008d0896570877f15c507961ad8300824b1c14023c149008e035e2bb93c4808f0524060902501ae03448a481a105a20e3c30c86030a0618142ae83330452089402387290249011e16881490c3206848a4902501a2035c06086030a0618141c784cd066608a41128387008e091c1218067845600a42ae902501ae4524294826327a61dc43ba862f0852481491791630cba079403344298c46148403392090d82481a033c42900d2019c8704521907e4a94972916484c7098c290855d0fd61cec0dc882f000e164c2de85ae8b2705942c945afa13a057c83145218aba14a43f587710e7620bc31780070bd209943a286c32185099636a82652169098e2ae81490c321484027804504c616bc2f4862102ba418c36a90648c433c943648f208b5f16bc0ae846102c6418a2d7c5af1e6e056479045af88921b547b745218ca21dc2023c5eb108e0304023927d0d4219142d7818d0bde14842fa918b0a2a46a22fac5210d9246bc28a918c8bdf467c36491a2831b063402085ef049b467c12691908bdf17bc0ac908b089242122f7d0e7089243b22d7c3fd030a17bc02085228b570ab415a8c588a47148c41e86d10dc6430a291c2b5055a17d2023c5ab008e007c1fe87c326ce06121fed27324ea148a023c04707f916ae9e591248a472b5c3c38aee84530e1c15f82290c2619fc209928727a6148c3ba88968b4f06042af8d190f06346a291c6df057e157439d85a70a46007c1af80068a4702fc2f7804109fe17a429181811f45169e05f818d0ace17bc02085230302141c84586c9211d148e419883d21190b460a485eb05a216ac2d793ed09d618140cb9420880b13dc0c08faa85df42c485e82eb887e429a168c1490aee05ec1c985eb0c42065c9e2855d259a1bd4175872d05a10bae310819702924f140bd83930a06036406b8619080a1dd47e482d304660bac17793af0b4e188c29186650cbe483a311c6550cb2196c8bb462182f60e4c2f584eb204a12449e78dbd0c131ca4304460b8bda4942304c82f1f91073e14f829b276619bc10086a7039e1dc441793890ca117d659c8c590e6a315a2f3d0a502ae43ea2eac5d50d92470a2eac44925d620fc9528853204e448445891448a5f018c214883f108a4a943fd885322521e4c8b341eda09a4814297806303d916f622484552145169e2d385bd02be059482d905d20a644c483145bd8b7a42f485890712262429a2dec15721fa442488b90d3087e182a2d3c5a723921b248e545a78b2641a484a9097226242722c9c15921ea1b2487b4581907a06042374573828e21aa1f7c19702410f1645380e6847f04642f34149827e05220c0c0ad015e02520a4c14928721acc34a4149898a015c2bc8181071a1dfc0a4418183523e5c320858d0b9e060464080c70d2d06062e781a907a215e411f858d26621f4c400877f046a15f40c08696847f0ea41a283ef0e36020a0c0c5790d360f140d4858d26621f341d181730e9e099c0418ca506e24cc43e9880101620e8c347823f037606022b3cfdf1fba11547eb455f99da02b45b545578d3218ca1a8c6d30d29054e1a881528a8f177c2e68e7c89cf1e1c5f844bf9f0e1b6c7ba449b8af61212235c465088a3dfa232c319081e116c2218f6c881f117c22e8608863315cc9618461089647f20d8c787173506be18c855f035e06c21fcc54708d639721f5cf191e3a114479043bda372471c24d8fea86871514914432d891604cc5ef43198abe0c64229843b1ed90c667b0844723ad0c4e129880a85cf457c20a93630ed50a6624e84991fe909be2b4867684770e6c232423982a21b7a10dc5770435087e1ab874884370d5c167420786be1d220efd17323de09ec82041959f063d0c13d8f0c831b31cc0c6919108c2464a0c6c44b089a467a09ed27d10b904c684d93d51ead04461e5945c812b16f404a8b0f02222ccc0d08787164904462de8095161e068459281310b7a189459183b9012a2c3c2628b2d026e451c38983df242a0ffc5908395107220644158a5b01730ee41a5826e812b025459280b91666177452d8111164e022427d8431163e1dfc0cd8b30822316f43bf8871166102e604a8b25081a02e45964095812a1e1c59940958b7a178c3c8811116462cb47e58b1f012a04b4590921502631e2c598412d82660dbc1fc8318822316f42f1879116460f0c2ed9427249a209c3c58b31242a2c841fb831d0e260c4c04a40b98b7a178c3c88b230bb64b643ee879f027a524c389831b165502a63bf857c813f03dc9228182813313dc69740838576020c15d82a1040e00740d08a751622026405585010a062ec40ef8bae8133081c15d801d0132068453a809f162202ac90a8bad1766001c08e8fab0dc23eba04fc2bb0132068493b81b7057a02fc996812c8133007405482bb03422eda00ec20701520af415d82a1013e026409885cb031a1784280848d02223b940c58eed1f9a38d432b804b26724b4433480b9084200742d9834327a104466418ab1168a04b40618e650fb61ef495e8c7481330aec054809f031a081c15e82a10eaa12ac1e98ef10bc6199c5a281310b961ac495a8501032a4e6c35183eb0d0e364499694170132195c2128547119e) (q (ReplayFast.packedGroup 6 0x4a43c38cc88307045c1cb82af0156060c11d87d306da496c0d28801047a0a9434381fb8e163f0201cc519007107b63c38c8c839717a4a3c8c9c834b0ee41df8cc882931b848d2413f827e02a2080c13f0ad5015e02b80a9835202a408081a5039617cc42085790d3605241fa86970d5e0b9431a40a98352069493385790152069408082230d65040608081ed0afa07ec0d48083197107ee0d2810103da15f493385790b1a173c0fd87870d2907ee93385790d5e0f24153821d0e9e0f5c1d1817306ae18d406394950c821f340088805103e1cac13e41ed834a040493386c68203040435981010d36173c2c6869504b60ee43c5857d06a20fc40de8640820306940fd85790be20f7c0f68641071a15f43c5869507520d743b485610182020c133942d0eaa12ec358870f1faa182c08041ed8b9e163406381ec83f7173c0d2858d0efe15f40d483d1071a1afc2b080c7010507b60a8869683b752f444a83a083b3171c29587bd292a04642b4850b06d2125c3e041d387b61c020a4c14904fd073e43f82fa83970b4c35941bf86321194207846b1ed506e6196848b199906768d286c5234d05f62e5848d02f9063611586830cc1035e1158263152602ac5b940d181a2058c0ac8efc81a33e740ae8efa80cf1d4c023c2250f161e1c586400d8292003402384e5033218143df4047833a00360a4800d008e034418f81bf0a2215dca104047801a17ac1fd84ea801b011c1bc8377029218640bd81a101ae140c30280c1031a072c0e983af0766003430984910d0a0c4c12c81ce801b052402381d303960df406b8229001600341bb861902f61ca43968771252e0764033823704a2084a033c04706fa035c114877103a60764317872d0016072c394929702920ebc00383b3031a1c4c06086050a0613b40d086190bd614a40e7825300ce04ac0cb84eb04ca122410c8247008a06e410a8345050d073e003813d0486001c0e78ad70bd23b647d141d383960634023837d01ae08a40a486050c06140c0d083790c3202fc36f82bf03a60ed435393d70c11074e0a481a1072a18641d8800703a6065c0a2801f008a073c76c8ad683a7001c0a486190bd613ac24887710e16074c3b1927d00a602040e78ad716ce026467041cf800e091c2b3824d107a15c42af41cb808e0df406b82290292180c28183790c3217ac06c829f05364ecc275866f03f6080c05f849103960ec4003805324fa06e43b141cb8bd60364275849101ae052430c804706fa08a49d981a106f2073c1da418d83da4ecc0a480d70c0a083c0c6874a80cb019482b815f210106361a2820f0292011c0f683af000e076c1be80d704520304302850309da068430c81cb04660634121c52307f906360f6814901ae030430285030342011c1bc8619031a4f5c033418d875e001c93e8253031a17bc2f485f5211508ce3968149000e1c4c06081a10c3217ac095819709d612242488219050e1dc2107c04706fa035c114873b041d08a60a486050c0605ec1f7855c841f076c02381ed075e052406b86050bd6143c388864b03b218bc1bc8d3327ae001c06085030342002c1bb86190a521d244048713264e019c095819704ca086412341ed83b6052406b86050c060684023837d06f218640bd83b50d4e4f5c0f68147032e048410781cf0dbe0afc1af88c1008650f2107c04706fa052406b860502f607b430181970242435c0a383790c321a9c9eb81a1076a140c00585eb27aa013417981cf057e237410741ed808e0de40a4861901ae1a9c9eb81a1076a18141be817b0aba07b411982f30e9507b67ea877083b7052406b80c10c0a140c0d0800b008e0de41bb861902f60ec443e8007017e076c8a4855d27a61b7c15f9327003e0514022822903da1cec0bc4229907a06043c382e1170d07b68449091210a420c21e851524b1076e023837d01ae0ec41bb817b06f221f40a48619017e001c06086050c06140c0d083950bd604ac0a3819709d6048424887710e16074c3a58763068a49f49b680530dbe0afc629808107ca20ac3e3816902de17a441e85670ae2060417c41459fba3e8c0ac8fb281af0524272819701ad04960c085d301562da2028c6930d222d22023c0c105a20e3c0a4857702f6011c1149469024a04842f5850f21ae01442758491036a124c380802901f61c4c24481a10a0613b40a2814702560e1c30c824303b6074c0f683450e760864143c2eb050e0bbc56c8af70f062be2177c2ef06122adc3c38ac48613171c279857106032bfc580878315b50bbe55c8aed07e62b9a143c28709fe171c05693d90fa6214425184a708021a1c32842eb85d60a1c5318a6f0f0629c2175cb7b16ce1e0c5be4287848e02240228620843317a4283883d04320a1c348811d056a20c45ae428796921e2c5aa42198e6a1a4c08b878b195d07e636a86c91f1907b62878051036a18bc294874b037216940fc93cb043208ac94988dd04ca091c283828703da05947598fe883db48148be866503d90a1e311828705d610fc297904085d73fe4903849f23a90a1e31181650ba9091e12390a32166115485842658bd2099480a90c320fe22c48594219843217a427f826304ca3eba131c1811525086610c82630ae20a1c28382ee850f0604201883323d9098e2d38a6915e202c454b42198246086416e8507022e1a3c04a4247848e) (ReplayFast.packedGroup 6 0x2ac53e414780321bec0cd40c5818a051c0b8418b83422ee20a3c40d03160402062c10102721f4c42887cd249a05c42bb840d018a06cca1783c325b204cc6898aef193e063c2c580c918ca4ad41fa8d05106a171209cc7cd249a04040a38139034a05c402ed38f055201720d2c10103421f4442d813917b2051c5eb826917a901760d9862500b904e60a387d110b61f349268101003201640d086fb02722f5c0cdc5b717a904e608081b700ba06841d68013288a04ac7ca801b079a0d5c09c872b0679051e06281b3020200643e888110aee103417d86fb00b2051c0c5c1a117b61dfc5ec41478fa2204400c82fb0df61f3440a88890e261d02062c21b020100762e187ce8027040400987870f16344c02e85df0aee231428080c501ae2f6a009c1010c4a06cc009921503362ae400e814724e60dbc41587c702020f842b1857715ce1ea41954013820218940d9878b03160eec0a392731a0e0d2c00980188337040400e81010c4a06cc0a3927307c215dc316832b069604dc0cd8129057e4394302888125c622341e2419b820218940d992150c5a0d2c0a3927307c20c5415f80070bd242020c5c147018a2ebc1ef810107c21e2c8a38c630e4a1c9c1ff832b036600641ca824318bd060e1cd8242828f03140a887870336051c3c3815102022f6c577801900ba485464f8c810305051e9fd81470f0e4f6c0c5819b8f16344a0c5c101062a035a0a3c78702a2307a066c501031649743b09300816f1a7c1d9925d1f9a02dc173401b81ae006490a85e9019a338c64c8bd51a0201640db839f0b8e1bec6848187039e0f2c3e681b328ba493400d81a4819b00640a380cd034652f43e8885b0f9a49342e1927700b206dc34386fb039e30dc0d98cb90542066c0d28bdb18ca39ec68241a583360d5c0d284bd17ad069668b9445045231820cdc1b715de29f413f82292889033690a875b191a325c5dc8c3d036e327c2ee85c10199051e90a8147033632320a3c019297a1f34926801b83362f2c0a88ceb05525114a178ce50256006c0d940d783f6006490a81a10bd2001c06b8c8d19c6338456b839f0b7e219405687d30fa2200442d81a518aa051c05f8c131f4e101415987330c0a02641b88fad02ce0f620a3c1a1242a32348a0834704e21bec16081cf186e09e40d98ce5068a051c0fb41a583422b5c90a8c8d10ca1f4442d87d30f7602b42df86750dfa304c06191410df6073c61b81b31c3a339206bd215000e17a400c878701ae342402e8d05193e2bbc2df84c7056a1f3c0618e1d0349035e2e68625003a138c23981b301ae02fc1a58fa483db325ca5e8d0081e748540f640cd95da485455c405d803234342b780cd1a26173490a8c9f073e34242b485c3292a19dc2d187d10f7a1bec0d987c7105201648a0876719d6307c1bb834d00ba03cc0958b9918c90336686878b19d6091c0668c9e849b15a408c8d2b292903362b781a117b603345774247a97e1f4442d82691a11090e09b834b08e1033609a85db0ade161463293a30fb61ef41218d1300b21bec0668d088487161463283c706b64dd49ce8c1f02160af42ca423f99c20f745e5423d8b32168211dca5f03022d320e8c1d1228507ee209927d03f508de178891514fd08ce1f58233214a117c854423388b2114c85c422583022dfc0558c20843f03447d6421982ba418a010c021047e16e2107d0ad20f20c5c82d41a9893e127485240d781ae36a20c8d4671f8206a200ec01902ee00740948501032218940d983c1242a0d2c10782ab045a1f3c2e38c18841f300c16b8c96832306dc0c881291825064631281b3036e485464682c30782173410e881305f61bec7e0876706ee0dd49658ef10e46155c0638ce0803b06dc00e815118a9007690a81b70b9a189400c81a302a2138c61e8aa703062fd200cc01d16fa08642dd801d16fa18940d9819116f606dc5b3820f162648545a5812d00322cec7e58b76843306445bd85bb036e2d9c15882ab164e0a4459d401d841e2c4c2ee819116f616ec90a8b4b04322d9c1d68b7514ca087c2b184c30366046c15e801d1716025210fc21916ce2dd41078b13079608940d9821f041e2c4c389872d05162dda112c2250fba20642dd819116f648541078b1316962224389927a845304cc10d81b2844b083c58985bb285e0aa40d9821b16ed08669fd820f8b7606845b3820f0f0e2df2107c5bb03222dec0d08b6714ca0ad490a8b4b098a18948a38b770ab206ca0c8c219041e2ddc3c58b670b761c6438981a1162629942ed8135044a06443ee879f06362dd2112c0c902a22cea111d2f12065083e10782198efe2df2107c78b081a2d9a0d9c1b3181a2b241078cbd0c72086466381b7199206845e08223044a2e2c62542258c724ad42b181b719922f042ee83ad0b9a1d4c11293010c32030c37c841d09ba089c732850919863e543dc42258d7604e2111c639041e32f40d08bc1159206cc6068b590432331c93b80590c8a330435285c709ee031c33d867f22d6312c061801d20d906ce1078cbd0c72086466381b7199206845e085dd16b22b2418a8cc103661704625421996b2083c65e8ac90c72172410c8c4b044630349ba87cd249a06845e08d1705121e9c66442238efe083c65e8841199108663bf81511991083e107878b198d083e31c9215190a2b245ac8183181a))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c3ae86030c0a1d8c7bf8229195d04e60108605078a0b7c93e81f90d5a1b547c082af02710f16044883c866316642ad81a285030cc470a828082df0b44044816e878347148d9829123790efe178828924190eee26f8e151c410c661d5811a862f0c6418b829105e246421dac3752799041e0839462874b02241d243b38c0a0e9611483a487633e2c1788f66874b01747af43a387464104822829120990e8e1d1903d05e2411a1d1c289055e410a1d0c397200e3fec1448ff4872f0e5c7f982911ff10e5e15782f11fdd0e567f88fff05e23ff204dc5e10d56026c9844379884a0de21c7c38f055e0a248fb438fa4660a448f8425b84b61dfc9c0438d9dca04fa1c3c2d106550e0e09f8603099d0a3611e828c86f301f419f43778af604fa1b9c605027d0dc688786db22310dbe7c49223054e48421b6cbc90efe2f1a1b4c1e324b90d9e1b3878708450d9e698878b19f90cf60d080a8862b177435c41ed8aea10ac0f641e1886e030a032d3fb179a2a0430f836103c22fac2f181b70e321e4400d884117d22c5c5e28be51746172418583151766020c2c28bbb000e0acc03285a2862b4fec5e6861f03c22fac58b81b717d22a0442094bb174508762bd83e683c31d3c9fd8bcd06c2187c540877f17d20eb493b824702fe1a1c5dd8bb307921abc1568b1702e60e7c18a8ba3015648ec10e87fd112607845e2857f079a0cf218ac2471776187c9fd8bcd00b21bec15e831519722f740d78bc486c719a4a0f4355874e0e9404a4351a22e43f41798f34867b22e44028c2d103d07de90b80d70dc64654101917923f601a490b865903ee07ac31b833d110a50fa0fbc86908fa193c0fb813e867b4b9c33282fa86670e6c15a8098865b0e9c04c4321854a0a448f3431fa2c64554144914e8633462c8c98289233d0c5e8c482af23090c4e353863b031a3f82184c43908110bee21c93108027119c00942f988ae004a179c45900250bc622a801285df13c400942eb89f6004a173c45300250b86228801285af117400942d18ada004a15cc44d00250ade2258012855f112400942a7888e004a152c44500250a762218012853711040094291887e004a144c43d00250a1e21d801284fb107c009426988c2004a132c45f0025098e22d8012831b20d40c6425b8aaa2b82033c75500cd07961d481e4827b4d9c09e40fb8b6203ea129c37d0dc9015e15c8056848f485402b422d869608b2121c42109a906a685d81a91f5508fe19581b702e108ee55b878b158502360b2808c8467113c00942298ae2004a113c32b26b205c20f6c50324921aa20f4c7f10af6140c23f8486837f177c2bb83e708561eac28192490b3207a2044c0890025067633c86cd03da06720c7c18f037d07de99293e483db1b3436586d72355039681c8f4f01ca465a0c7c18f09d107a62cd946109be1c840cb8903034506360c68c2883a3089c21b41cb83a208ea0dfc4e90c2e05640ae8f16837b227c0de815902c63cca0ded0b720be057478e41b383d2121c00941af8b8e073a0d2c4ef0025063e0ab815f02b63c7a0c5c49d259d06160188b56828f08cc00941399f1a13447b741018c8e4bda079cbfd083103c608b8119180d035e24281bf002503161de8fe309323f92061c481035e004a047c185002501762018012803314f42c4853a8027004c02e808f19d60064672801b9cea0a7200cc01300ba023c67585f70c4a031424a805d0026006c67480190366030c11f8ad68187004c02e808f19d603048a386ad0e26035c009805d011e33ac0628019003633a41d38e3d015a1f343e9885f0f7621443d084f70d161714252858b0b1e054462a82ad0dfa026437480c31c4204ac29c83210a7d035e009805d15ad031602e801319c2004c02e85f70b9614a400c801b19d217241d3808f19d6178c3aa850119c604642b494950fa2216c062826902f60f7c64683d507064f7c25490d91de2144c32481030045031602e81a280370314009805d003617da062c01300ba023c0de8cea811f017400980c500ba004c671810119ca15a400c81190bee1734078808f1796179456b921501ae23140798007062a19dc60986fb01561d8c25a8fac81e30174009810119ca023c5e5801919c6170c56b85f70ac61804078801b01e60c541cf85a30cee52f460981b30df61f4c05583d709421d8c89d88010d0e0ddc3be8b1b18a90406078805d0026023c5e585f70aee4ad406b40f180260174062c77f19d1023e047805d8202068402e80c510aa03c4062805d003217a49ec837303da0c5460d94bd180503c6062805d0032072c02e8019297e52f468340c5818a485408040c5818a03c43bf80c500320174078930b1a122b9c1e993750ac20af460d40f180ba040400c8aed1a0e525408c835503ba0d8c9ec8c1d0142340c0788d130e3212ac38986670516342c397813881e3017400c949506ce0d5460e83f501e2318a062c05d003203145ec930b17a904e615b8ee4818b017400c8bd502320d545cf831517a64f6453e405d820204e406281a11772040490a805c818b040402e85cd1d3a040402e81b702721f349268c9f288a0aa41148c9a80bb040409c87cd249a0314294805d031604043e6924d018a14a402e87d110b606845ec814703362e7c2c2818f175d066e1ae82bd03924fc20c7c019074e1f4c400868d2476) (ReplayFast.packedGroup 6 0x6be0d7921324060b8413291dd24863dc20d7c1af054a069c1488f3b008a47a20d7d225054e0a1c7c5924323ed069e15282b91ef9033609f848d0a02172c2f08369019a505c0f186f321d5036e09f842b01b50696281813e83370224023418789a2069a0bfd0fb220e0a448874173a15243fc0ac91ea825b0fbc1f5411f85d6069402b408f8906023a08ac79d052d044609f86050af60782086c7ab027d041e94d813e81df09a48c940b7826e0db2054d0e90dc243b2050c647083501a656d80890bfa05ec17580690b96140443980b716d616ac67b80a701421f8c94d804f008a354478e817d00a20bdc1af87091eaa208c2a181651ee5029e7a0912e80d333b403485ab014e33dc1238b6b0abe0144648839f013d029e2d5832d16d501a62fe93db19f201a4045c77f19ed01a68a480d904420f6c2e68271068e2e0c12386bb0ae601e2032c50b0ad222aa012ccf10f0e3492009c0130152015c2e3802500ca2b3455a839f023e06840c383f314f21f34569924d036e0eb456a82a9288a09fc095817f015215dc55180c70fd60d1c5474065804a0d5c054862500ae171c0d080690eb6016437d808b04fe01940538b0102222af2053c56903b219dc562406580ca09bc53b408b843602a2034c0a90c4a01a4053808b097a09fa053cb010efe2bfa045c08b0efe0762012c0a900ae0ea40d0835d048e0094312811b01de09fc03480a715fe076458640ef815215dc14140a7879a0ea43bf868b074e0a8416385c716024c2c3eb88b70ebe1bec8b6830303760c9c1258a85153d009612380a90342004c5668ad314f24c2c3e6877f10be2b5438c801b0e2609fc47f85db0635004e19e80250026015c2e3806516021dfc57f942f048e1f6c49e8abc804b02a40d08024813b135c269800c81172b141f98b0c80d32a243bf8a86804b004c01282470b0a022c1ae83a900ae01a40cd82bd03921c3c0f888ac81172acc53a8315156101a63ec80c714e60c5454e4025802602a402b85c700d2009404586fb0dfe0d841478a87045204cc27a408b835e015a034c069000e11ec05480570b9a1eac0fd805d21561b248544069800e11ec009830d0152015c0348375079e02742e6935900b2109c04592d126721eac234841300ba083a04ec069076e1ab400980570b8e02a4012809d04fe15dc0e786fb04ed0276172945d151101a6003847b00260c340548069029a15dc045802506920d8484d81bf0451022e0a685770bbe4d342e6935900b20eb42a386450e0e50c42688329020e0d940474069815201a42e6935900b219ec32286290d4901a6003847b002600941618361069241640998825150d009653b8ac3062a2b12009c057015206dc009802500d20cf45438a77246e21045394069804a02a40d08064804b006c13f83c30026015c2e3945d24d21f6c3de933110822a32009c01b04fe02a438c8713036e1db41f080570342004c0458a8707860a2a009c3d3015215841ae81a10752006c13f87190e26004c032930b0fa620044208083046a29ca009c3a70e9a04dc16981730786176c9c78671273a1f6c3ef87dd0216045408687bd115e03bc42488190f3e44bc11880a70df60c141608d6b064602740b08539003214340348665004a211444e82fb0b064fe40d2801280af02a402b8a7f045a2b64533812d15f206dc57b862500362b2c13f83c30ce22bc2096c12d1576091c3bf8af6845b04b455d8247084104b61168acb0586108c57b80a9025a016437d8af1069209e4533422d88462bdc0968af1015206dc57c805714fe299c0ec821b04fd04b656c822d00ae29fc56c842315ee0a8c054862500362b2c13f812d1af61594554442380ae29fc054877f15f2189400d8acb04fe176c46d8a6685472b641a6842280af02a40d08ad900ae08b63c38af880af02a41ef8057152a0a8c210405787be08b455d8057084104b6155812d0847091c55d44218f162bda116ca67056202a411686251595107e9c193d4879705547de40b195ee29bc0588a9c85371e2c66f41d98ad2170c08c850b0bb205cc09a83cb0552517414586730fb61f7438a87bd0a561f1c3cf81dd0a3e05ac29b81d90c7e00dc14d83090f321c0a140c07d0501103e7df900902be3faa0ead1f303aa487a1e2c3c5081e4834143921e881f0b8414891fe878b47cc8ec82a523c50efe20783bf078a0abc8ec440fa3da48b41489206881b133ca0f4409838e4b8a1dac3b50cc504e6270813882df04dc0b7440584ca48b2201d0bd02aa445a1ffcf21054a3c6a1fec3ff07fa0b9c1708f5887ff46cc7aa82f323890ff67a88265236d0fee88782e721fd0fd6772933326010fbe3c584e687d7136c5e843698b960da477287e30de6002c21b861887cb0b841798f7a87bb487c1738f8687b30b841798f7687ab01f410a43d187a20f5415782b91f010f567b78269240d0f467c3922d056e48321e4c3c71f023d8c1788f86878f0f1c8f6826923e50f1e17982f924590f161df91f2877b18f432191e2831707ac9c9803d1eb903161de818b0189025604a868f0e2d0e661cd8399012907e65c6811702eb32bc08c8b5481e303c404a40218042104c32582df24fa193c237883d01120bbc7bd8f7709f207ac3ae80ad03020b8c0ba8b54827348648ff917122210086209864b05be49f43278021078a04e47c38f3d1f12)) (q (ReplayFast.packedGroup 6 0x35641708d48871f09941738e9a870714d40a682cd23050b5e0be811e85ab10e41fd82f304ca43ea163c2c700fa460ca3642c1854e0ae488742b186fa05f214ecf551ea60a947ac41d18782074414382e1238107468db82a523610526373814882bb01c426c9312827f014415880f0800b04fc002815d1ede3ddc1528f8682bb057413282a72419057690f82b923fd04fe002837307a104e65ab878716910016002840107920dcc00283d907b9017e0098a710efe29ba01cc1e1045a3f32002c00500723b6c02f8297045a04fc24681e10a8a089a02fc0391db6001409c84c900be02d446682c105aa1d0202fc13900be0014044837323da05741689101070609fa09cc139007247ca09cc05f0072001409c88cd243e0b5c20281f10a8904e6466859b00be00e4219844522e241bc86081552231017e7c3803982723d8c0e88f8104c63ddc01c8f8f045a02d201cc1d11f02098c7bb8d5d000a00e402f822d05aa233201cc1d11f02098c7bb86eb045a1ecc79f81d11f0241bc01c8f2283a3092c6ae8005044e233209cc26503a20e3c09c88cd000a0a7209cc26504d21074002854102720dcc761817c827341bc209861106e604e21c7c26504d2486426886c924690a761b98ec3044f0e340be804b27a2185430887950a25074613283c706e6478a0e4c47905bd06be0d782a505c2428a0d7d0b3050e42a20d3c3ff1e3906260c481a7035e074417082a523b906be0e481a706e60e3c90541a7834e06bc16f41a7831207242138373034e3dc4132920283130724919921303123e2c1538373244906261139213039248cc0c491f7050e0dcc0e84227844e489436d805e844f07241b992328393158c16881c907621144909829d071e089c91244518ac60abc178826323ba480c113c04501460244036855d02e2078c11343b187623dc41578f8a87630adc134921283930b440e4808904d2058c17c815d04fe447486291f7258e15220e4c45308a207241d8445188a6158c47c807127aa115c0ac845b0a9e0594228820d04de115472484590ea6078c2d984c90435116e88e82f12209116647c807127aa115c0b284510346451c22c445188a20bc48e7445984520d7c0fc805108b21e0c5c744598d26045c3c18cb088af431417890ac88ab158c93d44538ac60b4493d832a8763358c1d88d6508aa104c83786111e4e05642298f3888ab115491282691ef9115613182d71f15072611684350391114e107840c88a346ec0af8165220a4afc856444f85720a9478e4447888e2d7a18ac045062910a60f0936681df03bc214444d8ea616ca225c44f08961132227c44f08964692227c44b0da248e2226c6e30d9246aa225c6c30dba1b548d34449841e16ca077c449056e03ba224cf49055e3d3a223c13702662c62222c2350435110e85482651e310f5612583770e7e4f541ea80c28883016c8b8927d01850c86190844105c20a1c9084441a3b60a948fa4421884242e221fd0f9087b0a9487f443b9f6e3eec1438fb888733ccc79782e11e6d0f967c483e51ec910ae8c78291230d0c8691183212401062e0c58c7f03d507469019225052247a203bc07703a110a68cf8f4d05724642213cf8524660ae490543e78dbe0afc18b43d387ce0f4a0ecc1d92316467c17c8f4e8847442487e8291222d10868578291214906a67f982e1200d023604681a8876f017411491de873f0edc1cf441b9e760bda1fac3ef21790f9e1f391c9051246da1f3c41d05220f9a1e9c3d3238109ee8be922f04f641321e9d1b105e246fa16ac20f05a90f3e08f921a81330e6c04c43b7879e098c1db43cf879e0a7411991d6879f0f3c8f0402587a600921f9d0b1214e0a4485e43ef87de0a2417890b287df42a415790a287d70784137821a87cf46d415791b087a71e2c3bf8cf2879f0a248fe43b7873e0abc17891d2876706343c18124873f0e7c8ef91d5054a47aa1cfc39f23f60a4490b439f850e0b84902413f897204fa1b6c3f5027d0da61d9813e843b087409f428d851a04fa1b2c49b027d026e04d813e83db07b409f43479f3e04fa0dfc1bf027d07a60f4813e867b4a2409f432d87ce04fa11fc23f027d08f611e813e82fb05f409f41fb83f604fa194c8c5027d0c9e1a3813e864713f409f428f851e04fa18dc505027d0c563f1813e860b21cc09f43038c5a04fa17dd0d9027d0bde32b813e85cb1aa409f42c391ea04fa0bbc177027d016602c813e858317fc09f42a3a60204fa14bd2b5027d09e693b813e84ef450409f41b7836e04fa137c5df027d092e2bb813e846b178409f42318bca04fa0d0c1a1027d08b6280813e8437181c09f420f8c0604fa0f8c601027d078e2e6813e83c3172c09f41d983b246241798f4c83b309a41788f46839f17ec09f41af827e06bc47c8656835f04fc28081af00ee06ec0e4c1cf039207647be82e11f15076617982e72449073e09f848d0a02172c0e781d903c63b849128ee305ae078491941e3827e123428085cb04d20994764921d1d9607862a2944083b304fc0e785011efa3e2c1318f850aee51020e7c13f091a14042e5800f039e3df47c58d631aca098c0be83431f09073e09f848d0a02172c0e78ee1244a3b8c0be82d7068648ca0e7c13f091a14042e5826904ca3b2490e8ecb068605f20e4d1f71ece09948f441bb827e3cec01f88f92535) (q (ReplayFast.packedGroup 6 0x5c436a86db23fa3afc299910f00964972057c24b0596161a04bc50b023207742e1809680730ddc002837306ee0004061906f034e4bc439f811f03d61b7436a919706de3dd41f682e301120d7c11d403386e600041bb824b006608340389313033900ce1bb80050db60ddc002837300021cfc0198039015e022436a91e124461d7434e40af8daa3dd2026c15521720bcc852403386ee00141258373119a00cc02682270daa3afa026c1c3045e1bda019c8cd1aa2353c113402b860a0332013c00106ee0d7c46a400980020ddc12583590f4900061b98009005600cc1bb824b004e030c1fe807d00020b540ab804d02b60b3472a80a582fa4e0c0819228800308bc8ab8543042a00040be402980e24c4c0dd82a2804f0024013807100d60bda013c377279600ac00481e126a500261b980af00120ddc013802b014a0ff40ad8157059a03fc3a1400986ee092c0048027014a00cc0d1914900e24c4c03e832b023e4f540fc8091026e1d1c10482bf005207ac115863725ca1f9492993490d9245ea07fd383000e0bfc1ea40af804e0294004802b06ee092c1a0866d02220ff40ad815727060b3204cc12d06cd01361fe838f02b63542013c00906ee092c1b9836303e2009c1c29425032e0e0a013c377001208d48ab8543045e13742d98493004e0134040837700120dcc70a824b06c64eac03e802b006607e497187a5257e0a8410481c707ae0cd40f582c7057e08ac0f380ff124e02643f2846f24a602ba07fd1e10d92479204cc22b00ba249c03487e524a602bc41e80990f0e2e3a057d099202641ec0309316809b0ddc08f402786ee00241b9824b06c601ec03e802b07fa0854013814702c2047c7ba86c91ef1009e07f804d004d02960158377014a0dcc1bb8009049601c49898379084a02bc03e810f21e20b8487a410fa7560ddc08782e121c6447488d83110ede335402e8cd0821f443c3649112815f0ddc1258009005643fc05280712626440c1b986cb21f502961b982d480130ddc1b9802b03a2002403f8157035e107c061407f82fe0a1c1ec90f880c7091c003402391021dea004c02b06e6030c1258009038e0ddc971400986e600ac1bb824b032e01fc97185d7083e00a40218003004607440d7846f107a0b6c17780091ffe3fc48988ff680130bbc0d580a5015a02bc5a781c1021e01743f2903f23a6018c004402386ee092c03f87a50f5e4b8c021841f0bae06640bd81f1039e0dcc01582470bda008c1298fd505ea054c0d785970e1207d42d485a5036a0f1434080950c76047c41985530232089203fc373018600ae1bb802b06e601fc16f93af20de00840d34223854a3cc2108c2c122160994883407f80560ddc03f8045083507261b886d5222101fe03f81c900560dcc1bb80070539072601581c9054d01fe015837306ee07c40e7821125e2092c1118023060e0a749e4807f26c61c240e381991102123c28e92c084470ddc108804f261e4fbc16482b1044507260cb82f6825b04d4096402b842200ac1bb81c90056092c1bb88cd03c210dc989861d0c220a8c1b5932309ba18343a14211806639520e4d2570e8500ae1258377119a01f40198e1507f2002c8af802b1caa089a015c38b070a00aa019c37704960724108807d00664bc410a403383920fec1b9837705aa07241fd837306ee00cc12383fd02ae056c00382cd90460a0678c82e11e4100ce10881c907f606841b9824b06ee05c401988ff05d6208c9c180b726264ada019c3770496084403e81c907f60dcc1e68281067e0ce4a45800707160b34411803305ad08460e4837301860ddc97881c907f60dcc14e92c7000e4c3c1d4942a83930ddc12581c9083e07e4210824b06ee07240fc841f07f60dcc18a806f04224bc41ff4315a796024402281af03a220f40ab83c9087605fc17080ed21d907e6038807d042d07261bb83fb03420dcc12582bd057641441b682fd03920ffc21282410e8608d4083861d0c2207e438841c986ee0c540e4436d8496091c0b882d307f606841bb82bb20a20dcc1048003057a080c1b682fd083e008c7ea8421135e4bdc1209127019a194c02d811f077a071405b87e521e2445486f901d24a6018498c442187f60dcc1bb8fd525ee06bc0e88157079205fc143c2e1050e442a1b6c3fb079a0db4a36820301f10db61bb83cd07f6092c1bc837306da40a40378091008a0ffa1b6c3fb06ee091417e824b06f206841b9820305760cfc828873900b20ffc1b681c8880b0bac41e43ff800e06bc0e8883d02ae0bac0bf43fb84960ddc1fd81a108110fee1b98377049606840a683cd054e0e0c06142a784960ddc15343dd806224740c240f182ea1a3407841f986ee092c02c82790e16016c35282410ba1004e00980570d1629ba0bac17505a604740fc43d9887a05fa1e4c1af0bce055c21f43c79e3e3c841578f1a83b30afc36f81d885f30f1c1e48ecd05f23a621e4c26905e63a521e3cd571aa60bc46a3436981120da205bc135016d0a7614e81a6854f4bc410a81c7029a0cdc9b18742853b0a74411815502c20a9c87742a59e6e0a94799429d834e0a7441181571e6e0a9479841a7834e0f1c85982a7217101fe3a1860d22c1012e9b38429046a0bdc039804b095e4f4403f861511410f1e0d3844f04ca42ba1e0c4ad24f906be0d784208763065c151438f871e) (ReplayFast.packedGroup 6 0x471c90c816502ce057c85d8f770fe2072204dc01900b2021e15e86a680b3015c00c808700b2020c18c81bf034202c404d40878032020c0d08087135e1ebc00d830b013706e40544087817e1a9c041808705660c4c42c877f0135016602c801901060bac05c800106c202bc06686a70186021a066c3ab04ba235c9fe839e8173016404180b881870acc8cb86d5233102e600d80b8810f30a43bf8c2680b3020c02c80570112034202cc0570032020c06880870186033407186db0dc203ac8d280e51fbe137c02c40e3810603348cb86d523321a9c8d684190456467431786470c92062c8c387ed25520c22061c0d10dce1b7436886e301d2487c91080e31ffe1b6435384190cf60684124864704ea52640618293022903467a586e70dc63dd2053cfab2026037c8434025869e030200cc0830002029c01287af003603fc068847d03661074040823f034615a4060914707be39a438984a91c4204ac440877b00323f5443380090f9605aa054c0a90dce1b8c88740d1814e020c01280ff0002006c02b823f034615a406080d101ea0d9426f85f881eb11b405081f70db60522068c00111520344236820d11a5034600082fb03460f7c060859f00361ebc3aa8365085e137c0a884a91c420afc41d84110c8e1dec1928fd504a20024a3b90bd0dae42fa064c3b3013502e600082df073e0d0412082070f921d02053c00100ae02240418025023e006c11f81a305a203048a383bb1ee60b7c1cf40838106009400d823f0f5e015c053878b16d232fc1d38137034a022412680fe814f33c43d78ccf00ae2e141cd801b047e0d2c05c882b0f8e06940b7408381060324081877f03422f8a041c0c900ae13b40418d25170a17740d28089086231b42c288bb194e333c08b834901f9020e02b80c906e613b43bf8b87010632a4a5f87d30f7603d466880d106ae015c0538319073a0a849b58c6e814f2e1c02b818d18520acc05340f580ae0d2409980d10509020e02b84ed0106176c0b881a501120a0c668858518de0ab407a4083970e015c08080f91a364c2c3e6924d27ee020a080ccd10d72346a064c37300ae13b495b89af0f5e006c389823f0202068418581b9021e176c420836102220d4c26b8083019210c480d8167203d04461aa801b047e176c3d7811105b204b446d8cca825b02fc35381cb05ba3efa088cb5b07ee2d32087c7af003606e44d7830b10821a9c05f870d046e3efa080c101020706845f041018f5e333c00d823f135e1c4c1e1828b1a3103fe676878b1a31039e04d877f031903460d28088819b033436786e1234d03368cb86c9233501ee03d80d6816306840a640af87020bb2055c23509d610340cf40a58f66084a04dc0b1013606040558b84813702c40c08c26813335646a482f11aa901fe168805500da43f4884902f222d01de696878b19f1019e20181630431016693880c2807f00fc809404f8772183a026cac714c62b8456d83a70675012e4768a628073034401c403f9e0e03ac7c94039843e0f2c7814033a10e03848074031a2160bc487c402b872a06a413182331fe900a62cd821a804f00041944003852e00061b980010e7e0ddc001875303c6064c02c824706060644031837b004e07ec01480510f0e0f72014d15f0016003c32392f70782069c0e78343096d009e000873f0006018c0c88277048e0dcc1bb824b004e00ac0148405035d00a6120802900b500ae0158405050100ae04082e7080a110a013c00100061cfc031819104ee0dcc1bb824b004e020402680c305aa0d8c01f83b10881009e001800103c6064c1bd873f00c609dc181824700b21d4c1b98377004e00041bb820d06e61cfc39e82fd041607ac89388210dc61b24215815d2335009e1f28f5d1e3a014428d8787006232c2001c003004e00e403381a1000211cc1b9824b06ee012c0cd80471aa205ec0f881cf00561b643539171086e01dc9c187ef033e039c78e837f06ea093c2c380088057092c1bb803322be012c1b98001034211cc0cd8d5102f607c40e79353091a0294015825904ae013c78e406786ee000401c84730342066c03383770496000c013803322be012c1b980010072047c1c78473034205ec0f881cf26a61234052802b04b2095c0278f2080cf0ddc1258003004e00cc8af804b06e6000401c811f071e11cc0d0817b03e2073c1709353091a0294015825904ae110c027c0af0011012e12080290db100e601c81a2807f0004125934e80730d84000403386ee092c03e8373001e002c9148437262608d4308861b0de61b6415185ad03c24d4c246832325e24bdc01981a3039a4bca019c1e106ee05ec0d084dd06fa019c0578089001234ea013c003004e0dcc1bb80010186457c02781a7006606841af800880670dcc1bb80010186013c0d392f10e7e1cf412581c7006600e41ae8357135e02dc31840398012026492f912280670844111402780060dcc00083770202009c1af8361035e00260ba878b00a1000e0198039007e00041bb820d06e61cfc12581710012009c1af83590416097c001804506420f1403f81af09821d7416e81371245000e0008377041a082c12f835f004e0dcc39f824b1e76000c1c682df078a012c16e403f807200cc01f404b86420b8c0d7403f807e0ddc1b98f3b013500e6000873d06ee00cc0c483730496030c00281f10072)))) (q (q (ReplayFast.packedGroup 6 0x2e002800b001a08341b0835f001e003411682de801f08a40078001062e005c20f805107dd005e3c38b01056a33e2007c01b070d00361168001000a023c0fd800d00160b44195801b045201da006c0050002023c1ae8d9707a209e4009808920de00841e3400b801a002c0028361045a003a00ac07f0195003e000820f011e365c0a883d11196011c04486d51efd00360058205041a0004002836106be068c1ed800d204a0a5495f92e30442011418b813f07e5003606a8f3b27aa01141f9803d062d002e0028001001600348288f3b013a011400a400d845a0014000808f20de365c0008005011e02d40c8800d001e1052006c0050016005c00083d109ae027499e800d0081005e000808f25e608b420a400d811e1ecc044802f00cd002e116800b0002001404787b3002e0fb41af8359034607ec05a84130042365c8378741001a42fc000801b109611d436a8f7f2462458c85e808905c608ea006d339001a152a00bc3610002001400580ef0032023a005c00b000a08341b08205045a0004139801726724c1c18b83a3055a0aac136805715b601748b940178002006c00a8045002e0242005c3610002002c105820d0052028c16f80530dbe467c36a91a080530d7c002800100620c5c1d183e70036029406f83a127964e0c03683f30aba1c7c004400b800a0d7c1ac80a9001600a410782bf046a000401b8035011e08b426585b30212232c2658235000200dc01a808f01061bbc3a088990092102c1288773267101261e886d50d1641347bf900701ba2ac2014c001011e0124109400b800200141ac808f040207f433580ef00161b7c0148053896212ca014c415011d006609e86de800b0004002807d0032134c1b0832b00a600a426882d10116026c19582d1015300040d180c1014a02247bf86c91f05029655287871565026e13d81df05e60652045c0050032132411a835f000208343da82410682003c724861d0c221d0410787110a261132014c019045a00a2029c0050032014c11688cc80a70064002807d06c2061c106822d02a2000402981e30125014e0008019000a01f41b08187041a0be426884c9046a134c0d1914907b6385414f8c430e8100e60b880b705a20d4200cc23500320784000821a8033000400c81b3005300144664019800a000447c807104824f2c9898361046a041c19580270db20b441e7400584de006c1b0835f00a600a400288f900e24f2c19e800100564f54013801900720bbc05683b7171e2e343c1855e807320f4180805d0452429a002c00100a606cc137802706c2022c05a936720de49f4002809b0a9200e400c409b800215240de408b8002014c1f5402984de014c000802880a70d8472a80531c2a134c2648361041e15440d183852961014e04580010e82134426984c9086608b41af8361000e014c05a822d0036000417c81a301261d4c19382bf07b6078c0554093808e00641d2807680a7022c0008741045a10cc1b0801b00a60c9c05a804700320da403b4053811600043a084d3045a0d641b080bf0126061c06981fd016a068c02981d28127076444580a4811700043a0822d09a2134c21a843306be0d8400d820d03e608149ea81871c92083c225906b0ea60c9c09086df028a06342c0908f0ede424a01cc49d007101de03b87870115021e120803080ff1e2c0d840758a1615a428f406f8cfa0a640ea406b916a16da030d051112e4b8c3df405583fe049c93d872d00e901067c186c11efd00bea5386c124123e0c0179166806f3b3c6aa82b91d5900d601b8035055e0ae46a940379d9a355c15b8eae806b3aac1348d4a8063021c1b98015802a0a8404780a9006a0cac0b883ad02361e9401b83ef02b200c4157828902e500de0478035065600541508171075a046c3d281a101520fcc2118157088e0f4c08b835b177a04cc643403585a2023c01b840901520fcc211803502ae0d841e94035811e00dc204842301520fcc00a82a1006a04d409b8bbf056a23fa01bc0a905a20fcc00a81a105a2023c01b87a50846055c1e9835f007b014415a883c806f0a8401ac08f06b20f4c3a48157084601fc19b8216802f4d740d14015810e026c000808f01720cac030820905a2023c9ea806f257e08341e98017006a005470f8689052245d201ad109052243f200ac08f041a0f4c95f801727aa00540208035072e02f436a83be806b1fe404793d500d60e8c0378055012600d48ea9175006e06b40978526806b024c3fa93510fe64a941489173229a06b431b8035080e4b9409d822b019e099c1f34017811e4f54037831f240a47ac88b917d0c8600f443787f3254a0714169801680c302e41958001011e026c168820d0412080c1e980cd01861024971819711020e8c1868061214e0a44858406181a247548a991750a2e196c03093a881a30a4432c827d229a45cc1359390819b023c902916323d60fd48be851702ae1f9488b925325c64544186888081730004047809b041a0f4c05c81a108120334061911702ae0fd2066c16507dd030e06182912162055c88440c3a1fa055c85340b9800202a620f808e8137021c1b98316810f00041cf405980b2006404183ed0136021c00080a90db6047c91691cd02ca057c86081e906e102a600091c5242e05940b3815f217212fc3f883708137006402c808300020fb436a86e10136) (ReplayFast.packedGroup 6 0x1bc003811f00660f8c78b85d71f4900ce037804b0f6e1eec3de884d105a018425282c500ba0c745a74027802a011c004805b0736018a010d14707be12a43d78001052e04a402c80c1003600ec00b906b0c961cec01083bb0061008600381a51cd2232471085910f4600a200bc011025200040048007052e01643d7801b002e009c0108c89032e220405d804d007e083403a805f006500fe01f804900ae3c72026c04d1f5500ee00083af007601ac1ef87af00aa451c25480050e76075c0d2800d004601b49278ed080d7004401d832b00020a5c1238059002a011c030839b0f7a20a4027803901661bec03580768077000414b824700b2004400d8525002a01841cd87bd1052011c02780398f0e0a6a00fc00102f60a5c00880d922920f6c0a8812b003e00e4123830f002a016c03087d30fa21eec3e3803b03da001408f806f00960a841f1814f02d21ad435d810b00f500ee00082971102322405d803a807308841ed914901b200e403e832704e21aec03c407d8072007c8a4815101b2004400a805b0c5600441958001052e11d44408c89017601dc00485691f5900e600f914902a203640088c8103da0504037803900e2005201cc2770de209c200fd14900020a5c0088059003e091c01c82710ae60caa03dd403048501b6036807a80071934001403f807e000a03ac0a7000501ce064800280e30ccc00140338066000a037c0890005019e0c0800280c7027c0014061a83a000a02fc0ed0005016e056800280af0384001404d89ee000a025c0f70005012606e8002808f0ad4001c01100961db4024804703c6091c0008ab714c6045c1728adb0006000402b822900ba001c00790a6809701240088ae3009a04a4025404d80220124531800300ae2b843458adb009a076c55b404d8022012456d8a6315c2006c13f87af158e013453d85db0d710156254870f004d013602480110f5e006c13f83df09521c3c01383450099005e0d2801680a700440d1404b802201245488a630092000c02b80c702a22a92024c04b00921e1c580404980060124123804b157a0d3402b87af159a0ee40298a9707e229a2029c1290091012e3c3804903c6000c02b8001048e0b9400281fb00ba08a48da834b069a2b143d78ab480931e2c57f823507c201243c580470f22006c569818304fd01263c58a6e808b08a41a6909a8087065c39840418ad2025a01ec001090d005e00080168073078c5c1402b83c614c2013c0010e95009600088d280270494025805680230d840098011004a08d40008011065a1d2c015818f118e004c06d81a5004e232402c842d1006210405f86a7005301bc3708028805708d400086ed0e921d2c008832d0026001c9c18da503421c3c17f8585264e08540898e8101b60694172881d0976508a012c1bf0161004611a80010e9200ac13c80271b2e00dc1938011004900de394866d0061009611a801300021d2c01583ad0cc6009c13c8d9700c61c2c12381b70342078c3a9874900b602fc352880301f619fc4238d7f006e0fa41c982f9286600e42c080251ad900e66dc8dd702be372a01bc0010e921d2c6f581790aa20154047402b80021d240098003001e00dc01c81a1005500e61a08030805700040098749000600dc2eb800f003600ac1d080e707560e7415e8055015e09840798060805708d400087490e52006c0098003006e107c2eb800f0e963854038854d0122010c01c882f04a607941c8849107120af42d980e7041e00aa01cc0010dda1d2c699846301ce103c078802e806f08d4007800103660be40478e291c2a132402f81a1007202242a68099089100d6000874880270004167801280530234062401380020a5c0098245017d004e1228012804b05640ab8fe68027068401287af000200a4085806302e21a9c073840f002618ec04a870d05521f6c3de93d900b100a611a81a1004a1ebc000818f005209e401380a300b60694043402f9f4a3e740af8fac805305c435380e702461c3409a8fbd1f3a05947da4025838e0f340008297004a08d400081a505ca00bc01383470586167429a83cd0f5e000412280290e961bb4447933905d100be000807302963a041ce82bb0b0a07bc0bc874a804b0e0c2048025082e023a014c2bb03de0ed2012c3cd00021d2c3a4864b065e023c0d981a523050086000800d0e95007e0a88529046a452406c80211102322405d801f00ae14a40d2800505a21e946e480590f0e091c3f04021a292015c0a881430042069400282d1011201643c38247170e32a41a681170261008611a801f804e016200cc235004d005e002874a801f001400080b50e950036006800f002e00340d18001036610040028231004e086c10e8015008e01dc2da805902324f643e8885b00ea11dc19540178002003406b800f004a068a007c00106ba0fb4003801f0dce06f2006c361001a006c000817702e2001418d81a31c42030404284df08fa22a4050820d04be0d7c0038009047214b2006c359000a00340f1810c801b0004006817100160d8414b8059008e000403b856909ee4432006c001047a1c84002400b810200141a28171016e08c40d0821d008e005403b8059015a15a408c948c800b0004002800b01ae0e7c0068359008a000416f93d126c6078430a86110e820bec39b400d800a000400580d7073e0114048806d0519)) (q (ReplayFast.packedGroup 4 0x414b8011000e0cac00481a5003202fc3538059002600340a882bf0dbe2162006c0010032004403b80150ad2246c020400980020a5c0078011000e0cac168806f017e004c7818005010e00c43368034800f014c0008297002205ec05f8013000e069411e800a800f000414b801b0022003c003801700ed001e00280110002078c3a982470032001c0288fad1f4e00bc14484cf1f51000e0008297002200240298003000a00340078069002e007401a40178452016412d809300ba175c7f9400d80020a5c00d80c1228e0eec0078030800700040298009052e06941728019047a16d402c800b000603041ef87af228e1c7425d800d00da008c4408c891da202ec082801f002e1cec32591ad0051007e38781d727d100360d28001052e409400684df0049000e00c80590022096c00180768017010c0f640038022006400a80030fa2216c3e38119065601042b4938d08021bec147803d068a0d64005816c803b00dc193400980a6000414b8011003e00ec0108007003a0694172801900b2005402380770012016c030839b0f7a20a4027803906620cac2b48065216e42247d6849904aa42fa00ec0050022000401388f3008e1e1c6548b87003a346a013c06f023e009c015868700661e1c03881848067001c019805b0f0e04e40228b8e8067) (q (ReplayFast.packedGroup 3 0x2c0f18247021a0014037800d0f0e346c6548229069a047484d88d51ead00360008297017e000400380090016091c0f1810d052e003c0338005001a3fcc7f3805d069a1e1c658400d800e002c0f18019021a0044033806f09da0b44114832b005a012c1cc80530f6e1eec04e87bd105a3874030804f16b9002e004800700020a5c00886a700b201dc005800f00ba08a48f687870c75002e000829700b21a9c0048011034a08f40d180bf001601cc006832a8013001c00082970022054402382bf0026069400c800900b1004e008801b0656432c0008297001e0b4403780871e99002614b86a7034a02fc0338858800f) (ReplayFast.packedGroup 0 0x6001c00082970012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32987 : (runProg 6 (evenMask 217) (s32987,get4 s32987 0) p32987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h64 h72 h76 h78 h80 h84 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7011,(R u1 Z3 1)⟩,⟨(R u84 Z1020 84),Z4551,Z7773,(R u84 Z1020 84)⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨(R u80 Z2474 80),Z6274,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z141,Z3773,Z7227,Z141⟩,⟨Z1171,(R (R Z4777 u72 72) u106 106),Z1171,Z1171⟩,⟨(R Z1867 u116 116),Z5580,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2719 113),Z6517,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4043 u72 72),Z7357,(R u65 Z440 65)⟩,⟨Z1354,(R (R Z4888 u72 72) u106 106),Z1354,Z1354⟩,⟨(R u103 Z2058 103),(R Z5754 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2966,Z6723,Z2966,Z2966⟩⟩,⟨⟨Z688,Z4318,Z7625,Z688⟩,⟨(R u93 Z1490 93),(R Z5159 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6060,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3267 64),Z6864,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7066,(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R Z4595 u106 106),(R Z7804 u116 116),(R u93 Z1070 93)⟩,⟨(R Z1786 u39 39),(R Z5474 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6382,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3855,Z7246,Z247⟩,⟨Z1201,(R Z4813 u72 72),Z1201,Z1201⟩,⟨Z1945,(R Z5618 u106 106),Z1945,Z1945⟩,⟨(R Z2781 u120 120),Z6556,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4144 u78 78),Z7490,(R (R Z506 u76 76) u78 78)⟩,⟨Z1385,(R Z5089 u78 78),Z1385,Z1385⟩,⟨Z2159,Z5806,Z2159,Z2159⟩,⟨(R u124 Z3029 124),(R Z6758 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4378,Z7668,(R u80 Z813 80)⟩,⟨(R u29 Z1507 29),Z5213,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6904,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7130,(R u65 Z63 65)⟩,⟨Z1121,Z4686,Z7846,Z1121⟩,⟨Z1822,Z5515,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3885,(R Z7278 u116 116),(R (R Z299 u72 72) u78 78)⟩,⟨Z1254,(R Z4833 u72 72),Z1254,Z1254⟩,⟨Z1973,Z5663,Z1973,Z1973⟩,⟨(R u56 Z2841 56),Z6610,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z551,(R Z4171 u78 78),Z7515,Z551⟩,⟨Z1411,(R Z5109 u78 78),Z1411,Z1411⟩,⟨Z2217,Z5982,Z2217,Z2217⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6809,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4442 u106 106),(R Z7699 u116 116),(R Z904 u20 20)⟩,⟨(R u29 Z1564 29),Z5248,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6182,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3401,Z6946,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,Z7181,(R u1 Z100 1)⟩,⟨Z1145,(R (R Z4756 u72 72) u78 78),Z1145,Z1145⟩,⟨Z1838,Z5545,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6474,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z357,(R Z4009 u72 72),Z7325,Z357⟩,⟨Z1324,(R Z4857 u72 72),Z1324,Z1324⟩,⟨(R u103 Z2024 103),Z5708,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z6666 u116 116),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4214,Z7544,(R u12 Z579 12)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5133 u78 78),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨Z3201,(R Z6842 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z953,Z4506,(R Z7742 u116 116),Z953⟩,⟨Z1606,Z5283,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6220,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3465,Z6977,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,Z7017,(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),(R Z4562 u106 106),Z7778,(R u84 Z1027 84)⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u12 Z159 12),Z3799,Z7231,(R u12 Z159 12)⟩,⟨Z1177,(R Z4783 u72 72),Z1177,Z1177⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨(R u56 Z2747 56),Z6526,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4048 u72 72),Z7363,(R u65 Z452 65)⟩,⟨Z1358,(R Z4896 u72 72),Z1358,Z1358⟩,⟨Z2083,(R Z5773 u106 106),Z2083,Z2083⟩,⟨(R u124 Z2976 124),Z6736,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4334,Z7645,(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5172 u78 78) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z6871 u116 116),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7085,Z35⟩,⟨Z1091,Z4604,Z7810,Z1091⟩,⟨(R Z1791 u39 39),Z5480,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2518 113),Z6405,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z259,Z3866,(R Z7251 u116 116),Z259⟩,⟨Z1209,(R Z4817 u72 72),Z1209,Z1209⟩,⟨Z1949,Z5624,Z1949,Z1949⟩,⟨Z2785,Z6572,Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4150 u78 78),Z7494,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1396,(R Z5093 u78 78),Z1396,Z1396⟩,⟨Z2189,(R Z5842 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3033 124),Z6766,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4401,(R Z7675 u116 116),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1527 93),Z5220,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2322 109),Z6130,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3357,Z6908,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,Z7145,(R u65 Z67 65)⟩,⟨Z1131,Z4701,Z1131,Z1131⟩,⟨Z1826,Z5521,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6450,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z308,(R Z3983 u72 72),Z7307,Z308⟩,⟨(R u93 Z1286 93),(R Z4839 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z5671,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z6622,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4184 u78 78),Z7522,(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5116 u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2224,Z5992,Z2224,Z2224⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6820,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4462,(R Z7712 u116 116),(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z5257,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2339 45),Z6189,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3437,Z6950,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7204,(R u1 Z104 1)⟩,⟨Z1149,(R (R (R Z4761 u72 72) u78 78) u106 106),Z1149,Z1149⟩,⟨Z1845,Z5553,Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6482,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z365,(R Z4014 u72 72),Z7335,Z365⟩,⟨Z1336,(R Z4862 u72 72),Z1336,Z1336⟩,⟨(R u103 Z2028 103),Z5715,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 Z2863 56),Z6680,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4219,(R Z7552 u116 116),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1472 29),(R Z5139 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u12 Z2246 12),Z6034,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3208 u128 128),Z6848,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z959 u20 20),Z4515,Z7746,(R Z959 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5296 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2420 109),Z6244,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3491,(R Z6986 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7042,(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u116 116),Z4566,(R Z7784 u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6358,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,Z7235,(R (R Z189 u72 72) u76 76)⟩,⟨Z1190,(R Z4802 u72 72),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5601 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6538,Z2754,Z2754⟩⟩,⟨⟨Z465,(R Z4131 u78 78),Z7372,Z465⟩,⟨Z1369,(R Z5059 u78 78),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5782,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u106 106),Z6750,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z746 u16 16),Z4347,Z7653,(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5178 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2307 45),Z6076,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,Z6876,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7091,(R u1 Z39 1)⟩,⟨Z1108,Z4620,(R Z7820 u116 116),Z1108⟩,⟨Z1799,Z5494,Z1799,Z1799⟩,⟨(R u49 Z2523 49),Z6412,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3875,Z7258,Z267⟩,⟨(R u56 Z1216 56),(R Z4824 u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1962,(R Z5637 u106 106),Z1962,Z1962⟩,⟨(R u103 Z2827 103),(R Z6580 u116 116),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z517 12),(R Z4156 u78 78),Z7503,(R u12 Z517 12)⟩,⟨Z1403,(R Z5100 u78 78),Z1403,Z1403⟩,⟨Z2206,Z5862,Z2206,Z2206⟩,⟨Z3038,Z6770,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4414,Z7688,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1533 93),Z5226,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2326 109),(R Z6148 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3384,Z6912,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7165,(R u65 Z71 65)⟩,⟨Z1135,Z4708,Z1135,Z1135⟩,⟨Z1830,Z5527,Z1830,Z1830⟩,⟨(R Z2574 u116 116),Z6458,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u103 Z341 103),(R Z3993 u72 72),Z7312,(R u103 Z341 103)⟩,⟨Z1304,(R Z4844 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2009 103),Z5679,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6634,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4194,Z7531,(R Z563 u76 76)⟩,⟨(R u84 Z1441 84),(R Z5121 u78 78),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z6000,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6829,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z924 84),Z4470,Z7725,(R u84 Z924 84)⟩,⟨(R u93 Z1582 93),Z5267,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨Z3454,Z6955,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7208,(R u65 Z118 65)⟩,⟨Z1156,(R (R Z4767 u72 72) u78 78),Z1156,Z1156⟩,⟨Z1851,(R Z5566 u106 106),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6500,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4023 u72 72) u106 106),Z7345,(R Z374 u16 16)⟩,⟨Z1343,(R (R Z4869 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2043,Z5723,Z2043,Z2043⟩,⟨(R u113 Z2928 113),Z6684,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4231,Z7571,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1477 29),(R Z5147 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),Z6050,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3237,Z6854,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z969 84),(R Z4526 u106 106),Z7752,(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6251,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3498,Z6993,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7055,(R u65 Z26 65)⟩,⟨(R (R u84 Z1041 84) u116 116),Z4584,Z7798,(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1762 u106 106),Z5464,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2510 113),(R Z6377 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,Z7240,(R u65 Z226 65)⟩,⟨Z1197,(R Z4807 u72 72),Z1197,Z1197⟩,⟨Z1936,(R Z5610 u106 106),Z1936,Z1936⟩,⟨Z2777,(R Z6546 u116 116),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z472 12),(R Z4138 u78 78),(R Z7383 u116 116),(R u12 Z472 12)⟩,⟨Z1381,(R Z5067 u78 78),Z1381,Z1381⟩,⟨Z2152,(R Z5800 u106 106),Z2152,Z2152⟩,⟨(R Z3021 u60 60),Z6754,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z756 80),Z4364,Z7662,(R u80 Z756 80)⟩,⟨(R u29 Z1502 29),(R Z5186 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6086,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3326,Z6893,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7112 u116 116),(R u1 Z43 1)⟩,⟨Z1117,(R Z4666 u106 106),(R Z7833 u116 116),Z1117⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R u49 Z2527 49),Z6424,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3880,(R Z7266 u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨Z1229,(R Z4828 u72 72),Z1229,Z1229⟩,⟨Z1968,Z5646,Z1968,Z1968⟩,⟨Z2831,Z6592,Z2831,Z2831⟩⟩,⟨⟨Z524,(R Z4167 u78 78),Z7509,Z524⟩,⟨Z1407,(R Z5104 u78 78),Z1407,Z1407⟩,⟨Z2212,Z5960,Z2212,Z2212⟩,⟨(R u124 Z3081 124),Z6777,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,Z7692,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z5237,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),Z6170,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,Z6923,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7177,(R u1 Z90 1)⟩,⟨Z1141,(R (R Z4751 u72 72) u78 78),Z1141,Z1141⟩,⟨Z1834,(R Z5535 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z6466,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4003 u72 72),Z7318,(R u103 Z346 103)⟩,⟨Z1316,(R Z4850 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2015 103),Z5697,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2853 56),(R Z6654 u116 116),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u12 Z569 12),Z4206,(R Z7540 u116 116),(R u12 Z569 12)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5128 u78 78),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2237,(R Z6008 u116 116),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6833 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z928,(R Z4487 u106 106),Z7736,Z928⟩,⟨(R u93 Z1592 93),Z5275,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6208,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,Z6973,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7217,(R u65 Z128 65)⟩,⟨Z1165,(R Z4772 u72 72),Z1165,Z1165⟩,⟨Z1859,Z5572,Z1859,Z1859⟩,⟨Z2705,(R Z6512 u116 116),Z2705,Z2705⟩⟩,⟨⟨Z406,(R Z4030 u72 72),Z7353,Z406⟩,⟨Z1349,(R Z4875 u72 72),Z1349,Z1349⟩,⟨Z2048,(R Z5737 u106 106),Z2048,Z2048⟩,⟨Z2942,Z6713,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4250,Z7605,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5152 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2276 124),Z6056,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3260 u128 128),Z6859,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z988,Z4534,Z7761,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2457 u16 16),Z6262,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3505,Z7002,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,Z7012,(R u1 Z5 1)⟩,⟨(R u84 Z1021 84),Z4552,Z7774,(R u84 Z1021 84)⟩,⟨Z1723,Z5433,Z1723,Z1723⟩,⟨(R u80 Z2476 80),Z6276,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u12 Z146 12),Z3774,Z7228,(R u12 Z146 12)⟩,⟨Z1172,(R Z4778 u72 72),Z1172,Z1172⟩,⟨(R Z1868 u116 116),Z5586,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4044 u72 72),Z7358,(R u65 Z441 65)⟩,⟨Z1355,(R Z4889 u72 72),Z1355,Z1355⟩,⟨(R u103 Z2061 103),Z5759,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2968 u60 60),Z6724,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4327,Z7636,(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5160 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3268 64),Z6865,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z7082,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4596 u106 106),(R Z7805 u116 116),(R u93 Z1076 93)⟩,⟨(R Z1787 u39 39),Z5475,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z249,Z3856,Z7248,Z249⟩,⟨Z1203,(R Z4814 u72 72),Z1203,Z1203⟩,⟨Z1946,Z5619,Z1946,Z1946⟩,⟨(R Z2782 u120 120),Z6560,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4146 u78 78),Z7491,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1386,(R Z5090 u78 78),Z1386,Z1386⟩,⟨Z2160,Z5810,Z2160,Z2160⟩,⟨(R u124 Z3030 124),Z6759,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4379,Z7669,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1508 29),(R Z5215 u106 106),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R Z7131 u116 116),(R u65 Z64 65)⟩,⟨Z1122,Z4687,Z1122,Z1122⟩,⟨Z1823,Z5516,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z6436,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,(R (R Z3979 u72 72) u78 78),(R Z7279 u116 116),Z300⟩,⟨(R u29 Z1255 29),(R Z4836 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z5666,Z1974,Z1974⟩,⟨(R u64 (R u56 Z2842 56) 64),Z6612,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z555,(R Z4172 u78 78),(R Z7516 u116 116),Z555⟩,⟨Z1412,(R Z5110 u78 78),Z1412,Z1412⟩,⟨Z2219,Z5984,Z2219,Z2219⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6811,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),Z4446,Z7701,(R Z906 u20 20)⟩,⟨(R u29 Z1565 29),Z5249,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2336 45),Z6184,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3405,Z6947,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R Z7182 u116 116),(R u1 Z101 1)⟩,⟨Z1146,(R (R Z4757 u72 72) u78 78),Z1146,Z1146⟩,⟨Z1840,Z5549,Z1840,Z1840⟩,⟨(R u49 Z2590 49),Z6476,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z359,(R Z4010 u72 72),(R Z7326 u116 116),Z359⟩,⟨Z1327,(R Z4858 u72 72),Z1327,Z1327⟩,⟨(R u103 Z2025 103),(R Z5710 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z6668 u116 116),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4215,(R Z7546 u116 116),(R u12 Z580 12)⟩,⟨(R u29 Z1468 29),(R Z5136 u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R Z3205 u128 128),Z6843,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z954,Z4507,Z7743,Z954⟩,⟨(R u64 Z1624 64),Z5284,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,Z6982,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7022 u116 116),(R u65 Z19 65)⟩,⟨(R u84 Z1029 84),(R Z4563 u106 106),Z7780,(R u84 Z1029 84)⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3800,(R Z7232 u116 116),(R Z164 u20 20)⟩,⟨Z1180,(R Z4799 u72 72),Z1180,Z1180⟩,⟨(R u45 Z1880 45),Z5597,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2748 56),Z6528,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z459,(R Z4122 u78 78),(R Z7364 u116 116),Z459⟩,⟨Z1359,(R Z4897 u72 72),Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5777,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),Z6740,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z696,Z4335,(R Z7646 u116 116),Z696⟩,⟨(R u93 Z1495 93),(R (R Z5173 u78 78) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2303 45),Z6070,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z6872 u116 116),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,Z7086,(R u1 Z36 1)⟩,⟨Z1095,Z4615,Z7813,Z1095⟩,⟨(R u103 Z1796 103),(R Z5488 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2519 113),Z6406,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z261,Z3868,Z7253,Z261⟩,⟨(R u56 Z1210 56),(R (R Z4819 u72 72) u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1950,(R Z5632 u106 106),Z1950,Z1950⟩,⟨(R Z2786 u120 120),Z6574,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z512,(R Z4151 u78 78),(R Z7495 u116 116),Z512⟩,⟨Z1400,(R (R Z5095 u78 78) u106 106),Z1400,Z1400⟩,⟨Z2197,(R Z5845 u106 106),Z2197,Z2197⟩,⟨(R u124 Z3034 124),Z6767,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4402,Z7678,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5221,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2323 109),Z6132,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3359,Z6909,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R Z7146 u116 116),(R u65 Z68 65)⟩,⟨Z1132,Z4702,Z1132,Z1132⟩,⟨Z1827,Z5522,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6452,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z3984 u72 72),Z7308,(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),(R Z4840 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),(R Z5673 u106 106),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u56 Z2846 56),Z6624,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4186 u78 78),Z7523,(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),(R Z5117 u78 78),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6821,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4466,Z7714,(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),Z5258,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2357 109),Z6190,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,Z6951,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7205,(R u65 Z115 65)⟩,⟨Z1151,(R (R Z4762 u72 72) u78 78),Z1151,Z1151⟩,⟨Z1846,Z5554,Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z6484,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z366,(R Z4015 u72 72),Z7336,Z366⟩,⟨Z1337,(R Z4863 u72 72),Z1337,Z1337⟩,⟨(R u103 Z2029 103),Z5716,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2895 49),Z6681,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4226 u106 106),(R Z7553 u116 116),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5141 u78 78) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),Z6035,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3209,Z6849,Z3209,Z3209⟩⟩,⟨⟨(R Z960 u20 20),Z4516,(R Z7748 u116 116),(R Z960 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5297 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2421 109),Z6246,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,Z7045,(R u65 Z23 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z4567,(R Z7785 u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1759 u106 106),Z5454,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2507 113),Z6360,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,Z7236,(R u1 Z195 1)⟩,⟨Z1193,(R Z4803 u72 72),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5602,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2768,Z6540,Z2768,Z2768⟩⟩,⟨⟨Z466,(R Z4132 u78 78),Z7373,Z466⟩,⟨Z1374,(R Z5063 u78 78),Z1374,Z1374⟩,⟨(R Z2133 u106 106),Z5788,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2999,Z6751,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4350,(R Z7654 u116 116),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5181 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2310 45),(R Z6078 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7100,(R u1 Z40 1)⟩,⟨Z1111,(R Z4651 u106 106),(R Z7821 u116 116),Z1111⟩,⟨(R u103 Z1808 103),Z5497,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z269,Z3876,(R Z7259 u116 116),Z269⟩,⟨(R u56 Z1217 56),(R Z4825 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1963,Z5641,Z1963,Z1963⟩,⟨Z2828,Z6582,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4162 u78 78) u106 106),Z7504,(R u12 Z518 12)⟩,⟨Z1404,(R Z5101 u78 78),Z1404,Z1404⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨Z3043,Z6771,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4415,Z7689,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5228 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2328 109),Z6150,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3385,Z6920,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z87,Z3677,Z7174,Z87⟩,⟨Z1136,Z4730,Z1136,Z1136⟩,⟨Z1831,Z5531,Z1831,Z1831⟩,⟨Z2575,Z6460,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z342 103),(R Z3994 u72 72),Z7313,(R u103 Z342 103)⟩,⟨Z1307,(R Z4847 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2010 103),(R Z5691 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2850 56),Z6636,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z564,Z4198,Z7532,Z564⟩,⟨(R u124 Z1443 124),(R Z5122 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2233,Z6002,Z2233,Z2233⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6830,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z925 84),Z4474,Z7733,(R u84 Z925 84)⟩,⟨(R u93 Z1583 93),Z5268,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z6200,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3455,Z6957,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7209 u116 116),(R u65 Z125 65)⟩,⟨Z1158,(R Z4769 u72 72),Z1158,Z1158⟩,⟨Z1853,(R Z5567 u106 106),Z1853,Z1853⟩,⟨(R Z2626 u116 116),Z6504,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4024 u72 72) u106 106),Z7346,(R Z377 u16 16)⟩,⟨Z1345,(R Z4870 u72 72),Z1345,Z1345⟩,⟨(R u56 Z2044 56),Z5724,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z6692,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4234,Z7590,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5148 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),Z6052,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3255,Z6856,Z3255,Z3255⟩⟩,⟨⟨(R u84 Z970 84),(R Z4527 u106 106),(R Z7754 u116 116),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6252,Z2435,Z2435⟩,⟨Z3500,Z6994,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,Z7057,(R u65 Z27 65)⟩,⟨Z1042,Z4587,Z7799,Z1042⟩,⟨(R Z1763 u106 106),(R Z5466 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2511 113),(R Z6378 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,Z7241,(R u65 Z227 65)⟩,⟨Z1198,(R Z4808 u72 72),Z1198,Z1198⟩,⟨Z1937,Z5611,Z1937,Z1937⟩,⟨Z2778,(R Z6548 u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z473 12),(R Z4139 u78 78),(R Z7384 u116 116),(R u12 Z473 12)⟩,⟨Z1382,(R Z5068 u78 78),Z1382,Z1382⟩,⟨Z2156,(R Z5801 u106 106),Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6755,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z757 80),Z4367,Z7663,(R u80 Z757 80)⟩,⟨(R u29 Z1503 29),(R Z5192 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6088,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,Z6894,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7121,(R u1 Z44 1)⟩,⟨Z1118,(R Z4667 u106 106),(R Z7835 u116 116),Z1118⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6428 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3881,Z7267,(R (R Z295 u72 72) u78 78)⟩,⟨(R u84 Z1232 84),(R Z4829 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1969,Z5652,Z1969,Z1969⟩,⟨(R u103 Z2832 103),Z6596,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z525,(R Z4168 u78 78),Z7512,Z525⟩,⟨Z1408,(R Z5105 u78 78),Z1408,Z1408⟩,⟨Z2213,Z5964,Z2213,Z2213⟩,⟨(R u124 Z3082 124),Z6798,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z883,Z4430,Z7695,Z883⟩,⟨(R u29 Z1555 29),(R Z5240 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6172,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,Z6924,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z7178,(R u1 Z91 1)⟩,⟨Z1142,(R (R Z4753 u72 72) u78 78),Z1142,Z1142⟩,⟨Z1835,Z5536,Z1835,Z1835⟩,⟨(R u49 Z2579 49),Z6468,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4004 u72 72),Z7321,(R Z347 u72 72)⟩,⟨Z1321,(R (R Z4852 u72 72) u106 106),Z1321,Z1321⟩,⟨(R u103 Z2016 103),Z5700,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z6656 u116 116),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4207,Z7541,(R u12 Z573 12)⟩,⟨(R u84 Z1450 84),(R Z5129 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩,⟨⟨Z929,(R Z4488 u106 106),Z7738,Z929⟩,⟨(R u93 Z1593 93),Z5276,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z6212 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,Z6974,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,Z7219,(R u65 Z129 65)⟩,⟨Z1167,(R Z4773 u72 72),Z1167,Z1167⟩,⟨Z1862,Z5575,Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z6513,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4031 u72 72),Z7354,(R u1 Z408 1)⟩,⟨Z1350,(R (R Z4883 u72 72) u106 106),Z1350,Z1350⟩,⟨(R u56 Z2049 56),Z5741,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2946,Z6714,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4251,Z7608,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5155 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2285 124),Z6057,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3261 u128 128),Z6860,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),Z4546,Z7769,(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2468 80),Z6264,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3506,(R Z7003 u116 116),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7014,(R u1 Z8 1)⟩,⟨(R u84 Z1023 84),Z4555,(R Z7776 u116 116),(R u84 Z1023 84)⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨(R u80 Z2479 80),Z6280,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u12 Z150 12),Z3793,Z7229,(R u12 Z150 12)⟩,⟨Z1173,(R Z4779 u72 72),Z1173,Z1173⟩,⟨(R Z1869 u116 116),Z5588,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2731,Z6522,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),(R Z4046 u72 72),Z7360,(R u65 Z446 65)⟩,⟨Z1356,(R Z4892 u72 72),Z1356,Z1356⟩,⟨Z2067,Z5760,Z2067,Z2067⟩,⟨(R Z2970 u60 60),Z6726,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4330,Z7643,(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R Z5163 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2300 45),Z6064,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6867,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7083,(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),Z4599,(R Z7806 u116 116),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z5476,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),Z6402,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z251,Z3857,Z7249,Z251⟩,⟨Z1204,(R Z4815 u72 72),Z1204,Z1204⟩,⟨Z1947,Z5620,Z1947,Z1947⟩,⟨(R Z2783 u120 120),Z6564,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4147 u78 78),Z7492,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1389,(R Z5091 u78 78),Z1389,Z1389⟩,⟨Z2161,Z5816,Z2161,Z2161⟩,⟨(R u124 Z3031 124),Z6760,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4384,(R Z7673 u116 116),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1509 29),Z5216,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,Z7138,(R u65 Z65 65)⟩,⟨Z1124,Z4691,Z1124,Z1124⟩,⟨Z1824,Z5519,Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z6440,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z303,(R (R Z3980 u72 72) u78 78),(R Z7281 u116 116),Z303⟩,⟨(R u29 Z1266 29),(R Z4837 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1975,Z5667,Z1975,Z1975⟩,⟨(R u56 Z2843 56),Z6616,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z556,(R Z4182 u78 78),Z7518,Z556⟩,⟨Z1413,(R Z5113 u78 78),Z1413,Z1413⟩,⟨Z2220,Z5988,Z2220,Z2220⟩,⟨(R (R u124 Z3101 124) u128 128),Z6818,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4447,(R Z7706 u116 116),(R Z907 u20 20)⟩,⟨(R u29 Z1566 29),(R Z5251 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),Z6186,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3433,Z6948,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,Z7183,(R u1 Z102 1)⟩,⟨Z1147,(R (R Z4758 u72 72) u78 78),Z1147,Z1147⟩,⟨Z1841,Z5550,Z1841,Z1841⟩,⟨(R u49 Z2591 49),Z6478,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z360,(R Z4011 u72 72),Z7332,Z360⟩,⟨Z1328,(R Z4859 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2026 103),Z5711,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2859 56),Z6674,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u12 Z581 12),Z4216,Z7547,(R u12 Z581 12)⟩,⟨(R u29 Z1469 29),(R Z5137 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,Z6024,Z2243,Z2243⟩,⟨(R Z3206 u128 128),Z6845,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z957 u20 20),Z4511,Z7744,(R Z957 u20 20)⟩,⟨(R Z1627 u16 16),(R Z5292 u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2412 109),Z6228,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3488,Z6984,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7029,(R u65 Z20 65)⟩,⟨(R u84 Z1032 84),(R Z4564 u106 106),(R Z7782 u116 116),(R u84 Z1032 84)⟩,⟨Z1737,Z5444,Z1737,Z1737⟩,⟨(R u49 Z2496 49),Z6354,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3801,Z7233,(R u84 Z177 84)⟩,⟨Z1181,(R Z4800 u72 72),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5598,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2749 56),Z6534,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4123 u78 78),Z7370,(R u12 Z460 12)⟩,⟨Z1360,(R Z4903 u72 72),Z1360,Z1360⟩,⟨(R u45 Z2095 45),Z5778,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2985 124),Z6741,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z724,Z4336,Z7648,Z724⟩,⟨(R u93 Z1496 93),(R (R Z5176 u78 78) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2304 45),Z6072,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 Z3280 64),Z6874,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,Z7087,(R u1 Z37 1)⟩,⟨Z1101,Z4618,(R Z7818 u116 116),Z1101⟩,⟨(R u103 Z1797 103),(R Z5489 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2521 113),Z6408,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,Z3873,Z7255,Z262⟩,⟨(R u56 Z1211 56),(R Z4820 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1956,(R Z5633 u106 106),Z1956,Z1956⟩,⟨Z2787,Z6576,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z513 12),(R Z4152 u78 78),Z7501,(R u12 Z513 12)⟩,⟨Z1401,(R Z5096 u78 78),Z1401,Z1401⟩,⟨Z2198,(R Z5852 u106 106),Z2198,Z2198⟩,⟨(R u124 Z3035 124),Z6768,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4403,Z7680,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1530 93),Z5222,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2324 109),Z6140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R Z7152 u116 116),(R u65 Z69 65)⟩,⟨Z1133,Z4703,Z1133,Z1133⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3990 u72 72),Z7309,(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4842 u72 72) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z5674,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2847 56),(R Z6630 u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4187 u78 78),Z7524,(R Z561 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5118 u78 78),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2229,Z5996,Z2229,Z2229⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6822,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z922 84),Z4467,(R Z7718 u116 116),(R u84 Z922 84)⟩,⟨(R u93 Z1580 93),(R Z5261 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2358 109),Z6191,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,Z6952,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3737,Z7206,(R u65 Z116 65)⟩,⟨Z1154,(R (R Z4763 u72 72) u78 78),Z1154,Z1154⟩,⟨Z1848,Z5557,Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6488,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z369,(R Z4016 u72 72),(R Z7337 u116 116),Z369⟩,⟨Z1341,(R Z4866 u72 72),Z1341,Z1341⟩,⟨Z2030,(R Z5718 u106 106),Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z6682,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4227 u106 106),(R Z7555 u116 116),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5142 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),Z6038,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3211,(R Z6850 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z962,Z4518,Z7749,Z962⟩,⟨(R u80 Z1649 80),Z5301,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6248,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7047 u116 116),(R u65 Z24 65)⟩,⟨(R (R u84 Z1039 84) u116 116),Z4568,Z7789,(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1760 u106 106),Z5455,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,Z7238,(R u1 Z207 1)⟩,⟨Z1195,(R Z4804 u72 72),Z1195,Z1195⟩,⟨Z1924,Z5607,Z1924,Z1924⟩,⟨Z2769,Z6542,Z2769,Z2769⟩⟩,⟨⟨(R u12 Z470 12),(R Z4134 u78 78),Z7375,(R u12 Z470 12)⟩,⟨Z1375,(R Z5064 u78 78),Z1375,Z1375⟩,⟨Z2150,(R Z5796 u106 106),Z2150,Z2150⟩,⟨Z3011,Z6752,Z3011,Z3011⟩⟩,⟨⟨(R Z748 u16 16),Z4352,Z7660,(R Z748 u16 16)⟩,⟨Z1500,(R Z5182 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2312 45),(R Z6080 u116 116),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,Z6887,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z7110,(R u1 Z41 1)⟩,⟨Z1114,(R Z4652 u106 106),Z7823,Z1114⟩,⟨(R u103 Z1809 103),Z5498,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z6418,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z270,Z3878,Z7260,Z270⟩,⟨(R u56 Z1221 56),(R Z4826 u72 72),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1966,Z5642,Z1966,Z1966⟩,⟨(R u103 Z2829 103),Z6584,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4163 u78 78) u106 106),Z7505,(R u12 Z519 12)⟩,⟨Z1405,(R Z5102 u78 78),Z1405,Z1405⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨Z3044,Z6772,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4418,Z7690,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1552 u78 78),Z5229,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2329,Z6154,Z2329,Z2329⟩,⟨Z3392,Z6921,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3679,Z7175,Z88⟩,⟨Z1137,Z4731,Z1137,Z1137⟩,⟨Z1832,Z5532,Z1832,Z1832⟩,⟨(R u49 Z2576 49),Z6462,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z343,(R Z3998 u72 72),(R Z7314 u116 116),Z343⟩,⟨Z1309,(R Z4848 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2011 103),(R Z5692 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6640,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4202,(R Z7533 u116 116),(R u12 Z567 12)⟩,⟨(R u84 Z1444 84),(R Z5125 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6831,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z926,Z4479,Z7734,Z926⟩,⟨(R u93 Z1590 93),(R Z5270 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6202,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3456,Z6971,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7211,(R u65 Z126 65)⟩,⟨Z1160,(R Z4770 u72 72),Z1160,Z1160⟩,⟨Z1855,(R Z5570 u106 106),Z1855,Z1855⟩,⟨(R (R Z2652 u20 20) u60 60),Z6506,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4027 u72 72),(R Z7347 u116 116),(R Z378 u16 16)⟩,⟨Z1347,(R Z4871 u72 72),Z1347,Z1347⟩,⟨Z2045,(R Z5733 u106 106),Z2045,Z2045⟩,⟨(R u113 Z2934 113),Z6696,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4246,Z7598,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5150 u78 78) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2273,Z6054,Z2273,Z2273⟩,⟨(R Z3258 u128 128),(R Z6857 u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z971 84),Z4530,(R Z7756 u116 116),(R u84 Z971 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2441 64),Z6256,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3501,(R Z6995 u116 116),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,Z7060,(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z4588,Z7801,(R u29 Z1044 29)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R Z6379 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,(R Z7242 u116 116),(R u65 Z232 65)⟩,⟨Z1199,(R Z4811 u72 72),Z1199,Z1199⟩,⟨Z1940,Z5615,Z1940,Z1940⟩,⟨Z2779,Z6550,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z475 12),(R Z4142 u78 78),(R Z7386 u116 116),(R u12 Z475 12)⟩,⟨Z1383,(R Z5072 u78 78),Z1383,Z1383⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,⟨(R u124 Z3026 124),Z6756,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4368,Z7664,(R u80 Z758 80)⟩,⟨(R u29 Z1505 29),Z5208,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),Z6092,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,Z6901,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7128,(R u1 Z45 1)⟩,⟨Z1119,(R Z4671 u106 106),(R Z7838 u116 116),Z1119⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R Z7272 u116 116),(R Z296 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4831 u72 72) u106 106),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1971,Z5653,Z1971,Z1971⟩,⟨(R u103 Z2833 103),Z6604,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,(R Z4169 u78 78),Z7513,Z531⟩,⟨Z1409,(R Z5106 u78 78),Z1409,Z1409⟩,⟨Z2214,Z5968,Z2214,Z2214⟩,⟨(R u124 Z3088 124),(R Z6800 u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z900,Z4432,Z7697,Z900⟩,⟨(R u29 Z1556 29),Z5241,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2333 45),Z6177,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3397,Z6925,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,Z7179,(R u1 Z92 1)⟩,⟨Z1143,(R (R Z4754 u72 72) u78 78),Z1143,Z1143⟩,⟨Z1836,Z5542,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z6470 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z354,(R Z4006 u72 72),Z7323,Z354⟩,⟨Z1322,(R Z4853 u72 72),Z1322,Z1322⟩,⟨(R u103 Z2021 103),Z5701,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z6660 u116 116),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4210,Z7542,(R u12 Z574 12)⟩,⟨(R u124 Z1452 124),(R (R Z5131 u78 78) u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2239,Z6012,Z2239,Z2239⟩,⟨(R u64 Z3169 64),Z6840,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z934,Z4490,Z7739,Z934⟩,⟨(R u93 Z1594 93),(R Z5278 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z6214,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3463,Z6975,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,Z7220,(R u65 Z130 65)⟩,⟨Z1169,(R Z4774 u72 72),Z1169,Z1169⟩,⟨(R Z1865 u116 116),Z5576,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z429,(R Z4032 u72 72),Z7355,Z429⟩,⟨Z1352,(R (R Z4884 u72 72) u106 106),Z1352,Z1352⟩,⟨(R u56 Z2050 56),Z5742,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2953,Z6715,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4314,(R Z7612 u116 116),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R Z5156 u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6058,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3263,Z6861,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1017 84),Z4547,(R Z7770 u116 116),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2470 80),Z6268,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3527,Z7009,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R Z7016 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z1026 84),Z4556,Z7777,(R u84 Z1026 84)⟩,⟨Z1733,(R Z5436 u106 106),Z1733,Z1733⟩,⟨(R Z2482 u128 128),Z6284,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u12 Z152 12),Z3794,Z7230,(R u12 Z152 12)⟩,⟨Z1175,(R Z4782 u72 72),Z1175,Z1175⟩,⟨(R Z1870 u116 116),Z5592,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z447 65),(R Z4047 u72 72),Z7362,(R u65 Z447 65)⟩,⟨Z1357,(R Z4893 u72 72),Z1357,Z1357⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5772 u106 106),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2973 124),Z6731,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4332,Z7644,(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5164 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2301 45),Z6066,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z6869 u116 116),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z7084,(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),Z4600,Z7808,(R u93 Z1082 93)⟩,⟨Z1789,Z5479,Z1789,Z1789⟩,⟨(R u113 Z2517 113),Z6404,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3861,Z7250,Z256⟩,⟨(R u56 Z1205 56),(R Z4816 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1948,Z5623,Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z6570,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4149 u78 78),Z7493,(R (R Z509 u76 76) u106 106)⟩,⟨Z1394,(R Z5092 u78 78),Z1394,Z1394⟩,⟨Z2162,(R Z5841 u106 106),Z2162,Z2162⟩,⟨(R u124 Z3032 124),Z6762,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4399,(R Z7674 u116 116),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1510 29),Z5217,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,Z6907,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R Z7139 u116 116),(R u65 Z66 65)⟩,⟨Z1125,Z4692,Z1125,Z1125⟩,⟨Z1825,Z5520,Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z6444,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z306,(R Z3982 u72 72),Z7285,Z306⟩,⟨(R u93 Z1281 93),(R Z4838 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z5670,Z1976,Z1976⟩,⟨(R u56 Z2844 56),Z6620,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z557,(R Z4183 u78 78),Z7520,Z557⟩,⟨Z1414,(R Z5114 u78 78),Z1414,Z1414⟩,⟨Z2223,Z5990,Z2223,Z2223⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6819,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z908,Z4450,Z7707,Z908⟩,⟨(R u29 Z1567 29),Z5256,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6188,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3434,Z6949,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,Z7202,(R u1 Z103 1)⟩,⟨Z1148,(R (R Z4759 u72 72) u78 78),Z1148,Z1148⟩,⟨Z1844,(R Z5552 u106 106),Z1844,Z1844⟩,⟨(R u113 Z2612 113),Z6480,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z363,(R Z4012 u72 72),Z7334,Z363⟩,⟨Z1330,(R (R Z4861 u72 72) u106 106),Z1330,Z1330⟩,⟨(R u103 Z2027 103),Z5712,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6676,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u12 Z585 12),Z4218,Z7548,(R u12 Z585 12)⟩,⟨(R u29 Z1470 29),(R Z5138 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,Z6030,Z2244,Z2244⟩,⟨(R Z3207 u128 128),Z6846,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4514,Z7745,(R Z958 u20 20)⟩,⟨(R u80 Z1638 80),(R Z5293 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6238,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3489,Z6985,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7041,(R u65 Z21 65)⟩,⟨(R u84 Z1036 84),Z4565,(R Z7783 u116 116),(R u84 Z1036 84)⟩,⟨Z1750,Z5449,Z1750,Z1750⟩,⟨(R u49 Z2505 49),Z6356,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3809,Z7234,(R u84 Z183 84)⟩,⟨Z1184,(R Z4801 u72 72),Z1184,Z1184⟩,⟨(R u109 Z1905 109),Z5599,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2750 56),Z6536,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4130 u78 78),(R Z7371 u116 116),(R u12 Z463 12)⟩,⟨Z1368,(R Z5058 u78 78),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5781,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z6748,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4342 u106 106),Z7652,(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5177 u78 78) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),Z6074,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6875,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R Z7089 u116 116),(R u1 Z38 1)⟩,⟨Z1107,Z4619,(R Z7819 u116 116),Z1107⟩,⟨(R u103 Z1798 103),(R Z5493 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2522,Z6410,Z2522,Z2522⟩⟩,⟨⟨Z263,Z3874,Z7257,Z263⟩,⟨Z1215,(R Z4821 u72 72),Z1215,Z1215⟩,⟨Z1957,(R Z5636 u106 106),Z1957,Z1957⟩,⟨(R u56 Z2796 56),(R Z6578 u116 116),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4155 u78 78),Z7502,(R u12 Z516 12)⟩,⟨Z1402,(R Z5097 u78 78),Z1402,Z1402⟩,⟨Z2199,Z5855,Z2199,Z2199⟩,⟨Z3037,Z6769,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4404,Z7682,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),Z5225,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2325 109),Z6144,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3382,(R Z6911 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,Z7154,(R u65 Z70 65)⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨Z1829,Z5526,Z1829,Z1829⟩,⟨(R u113 Z2558 113),Z6456,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z326 u39 39),(R Z3992 u72 72),Z7311,(R Z326 u39 39)⟩,⟨(R u93 Z1293 93),(R Z4843 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2008 103),Z5678,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z6632 u116 116),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4188 u78 78),(R Z7525 u116 116),(R Z562 u76 76)⟩,⟨Z1440,(R (R Z5120 u78 78) u106 106),Z1440,Z1440⟩,⟨Z2230,Z5998,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6823 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z923 84),Z4468,(R Z7721 u116 116),(R u84 Z923 84)⟩,⟨(R u93 Z1581 93),Z5266,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z6192,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3452,(R Z6953 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,Z7207,(R u65 Z117 65)⟩,⟨Z1155,(R (R Z4766 u72 72) u78 78),Z1155,Z1155⟩,⟨Z1849,Z5558,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z6496,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,(R (R Z4022 u72 72) u106 106),Z7344,Z372⟩,⟨Z1342,(R Z4867 u72 72),Z1342,Z1342⟩,⟨(R u56 Z2042 56),Z5719,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z6683,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4230,Z7559,(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z5146 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2255 12),Z6046,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3216 64),Z6851,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u84 Z967 84),Z4519,Z7750,(R u84 Z967 84)⟩,⟨(R Z1654 u128 128),Z5302,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6250,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3496,Z6992,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7054,(R u65 Z25 65)⟩,⟨(R (R u84 Z1040 84) u116 116),Z4583,(R Z7797 u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨Z1761,Z5458,Z1761,Z1761⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7239,(R u65 Z221 65)⟩,⟨Z1196,(R (R Z4806 u72 72) u106 106),Z1196,Z1196⟩,⟨Z1931,Z5608,Z1931,Z1931⟩,⟨Z2770,Z6544,Z2770,Z2770⟩⟩,⟨⟨(R u12 Z471 12),(R Z4135 u78 78),(R Z7377 u116 116),(R u12 Z471 12)⟩,⟨Z1380,(R (R Z5066 u78 78) u106 106),Z1380,Z1380⟩,⟨Z2151,(R Z5797 u106 106),Z2151,Z2151⟩,⟨Z3018,Z6753,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z755 80),Z4362,(R Z7661 u116 116),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z5185 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,Z6889,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7111,(R u1 Z42 1)⟩,⟨Z1116,(R Z4656 u106 106),Z7825,Z1116⟩,⟨Z1815,Z5501,Z1815,Z1815⟩,⟨(R u49 Z2526 49),Z6420,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3879,Z7265,Z292⟩,⟨(R u84 Z1228 84),(R Z4827 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1967,Z5645,Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6588,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4164 u78 78) u106 106),(R Z7506 u116 116),(R u12 Z522 12)⟩,⟨Z1406,(R Z5103 u78 78),Z1406,Z1406⟩,⟨Z2211,Z5956,Z2211,Z2211⟩,⟨Z3051,(R Z6773 u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4422,(R Z7691 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,Z6922,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,Z7176,(R u1 Z89 1)⟩,⟨Z1140,Z4732,Z1140,Z1140⟩,⟨Z1833,Z5533,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z6464,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3999 u72 72),Z7316,(R u103 Z344 103)⟩,⟨Z1315,(R Z4849 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2013 103),Z5696,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u56 Z2852 56),Z6644,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4203,Z7539,(R u12 Z568 12)⟩,⟨(R u124 Z1446 124),(R Z5126 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2236,(R Z6006 u116 116),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6832,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z927,Z4480,(R Z7735 u116 116),Z927⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6206,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z6972,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7216,(R u65 Z127 65)⟩,⟨Z1161,(R Z4771 u72 72),Z1161,Z1161⟩,⟨Z1857,(R Z5571 u106 106),Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6508,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4028 u72 72),Z7349,(R Z379 u16 16)⟩,⟨Z1348,(R Z4874 u72 72),Z1348,Z1348⟩,⟨(R u56 Z2046 56),(R Z5736 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2939 113),Z6704,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4247,Z7601,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5151 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2274 124),Z6055,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3259 u128 128),Z6858,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z980,Z4531,(R Z7757 u116 116),Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2452 64),Z6260,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3503,Z7001,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7061,(R u65 Z29 65)⟩,⟨(R u29 Z1050 29),(R Z4594 u106 106),(R Z7803 u116 116),(R u29 Z1050 29)⟩,⟨Z1774,Z5472,Z1774,Z1774⟩,⟨(R u113 Z2513 113),(R Z6380 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3854,Z7245,Z244⟩,⟨Z1200,(R Z4812 u72 72),Z1200,Z1200⟩,⟨Z1943,Z5616,Z1943,Z1943⟩,⟨Z2780,Z6552,Z2780,Z2780⟩⟩,⟨⟨Z478,(R Z4143 u78 78),Z7390,Z478⟩,⟨Z1384,(R Z5088 u78 78),Z1384,Z1384⟩,⟨Z2158,Z5805,Z2158,Z2158⟩,⟨(R u124 Z3028 124),Z6757,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z776,Z4370,(R Z7667 u116 116),Z776⟩,⟨(R u29 Z1506 29),Z5212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6903,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7129,(R u65 Z62 65)⟩,⟨Z1120,(R Z4672 u106 106),Z7844,Z1120⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3883,Z7273,(R (R Z297 u72 72) u78 78)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4832 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1972,Z5654,Z1972,Z1972⟩,⟨(R Z2835 u120 120),(R Z6608 u116 116),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z550,(R Z4170 u78 78),Z7514,Z550⟩,⟨Z1410,(R (R Z5108 u78 78) u106 106),Z1410,Z1410⟩,⟨Z2215,Z5980,Z2215,Z2215⟩,⟨(R u124 Z3094 124),Z6801,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z901,Z4434,Z7698,Z901⟩,⟨(R u29 Z1557 29),Z5247,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,Z6927,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3716,Z7180,(R u1 Z99 1)⟩,⟨Z1144,(R (R Z4755 u72 72) u78 78),Z1144,Z1144⟩,⟨Z1837,(R Z5544 u106 106),Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R Z6472 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z356,(R Z4007 u72 72),Z7324,Z356⟩,⟨Z1323,(R Z4854 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2022 103),Z5707,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2856 56),(R Z6664 u116 116),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u12 Z575 12),Z4211,Z7543,(R u12 Z575 12)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5132 u78 78),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2240,Z6016,Z2240,Z2240⟩,⟨Z3183,Z6841,Z3183,Z3183⟩⟩,⟨⟨Z936,Z4491,Z7741,Z936⟩,⟨(R u93 Z1595 93),Z5279,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z6216,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z6976 u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R Z7221 u116 116),Z139⟩,⟨Z1170,(R Z4775 u72 72),Z1170,Z1170⟩,⟨Z1866,Z5579,Z1866,Z1866⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4042 u72 72),(R Z7356 u116 116),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z4887 u72 72) u106 106),Z1353,Z1353⟩,⟨(R u103 Z2057 103),Z5752,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2965,Z6719,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4316,Z7614,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5158 u78 78) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6059,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z6863 u116 116),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4550,Z7771,(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5429,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2472,(R Z6272 u116 116),Z2472,Z2472⟩,⟨Z3528,(R Z7010 u116 116),Z3528,Z3528⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32987 ok32987)
