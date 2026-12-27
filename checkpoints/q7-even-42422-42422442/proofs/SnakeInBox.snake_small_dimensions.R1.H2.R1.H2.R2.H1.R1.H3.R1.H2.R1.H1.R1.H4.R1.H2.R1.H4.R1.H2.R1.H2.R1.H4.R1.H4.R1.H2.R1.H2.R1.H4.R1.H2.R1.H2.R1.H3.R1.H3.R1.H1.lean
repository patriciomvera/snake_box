import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s32314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 6346436645261274316816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071978771065159822) (lf 9371900848231422787630) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 62129856946281) (lf 1044943972181000200) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9740205152083120300036) (lf 819744752043212816) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8855301943827497320616) (lf 6420223629252828135454) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1843401) (lf 109964048269376) (lf 1843401) (lf 1843401)) (node (lf 69827109511271) (lf 140749300678670) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 115460667555987) (lf 810743601377476654) (lf 115460667555987) (lf 115460667555987)) (node (lf 66524279119913) (lf 8855392005370522796062) (lf 66524279119913) (lf 66524279119913)) (node (lf 106994141370981130044981282) (lf 9372063014101892137072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1720444884832141406) (lf 1098975077108449316) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 8412526037914533249156) (lf 1080969471201927232) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 7084360466799689891884) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 108859906113592) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440925) (lf 140753461166136) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 9150359758868735950864) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174948497) (lf 105565196386356) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 6125057699778824273932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 1143993478645309456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 9150359766565317345310) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 8855401031261475225664) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 114361021104148) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302683) (lf 1116999921649516590) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 7822194198753371848744) (lf 1564827) (lf 1564827)) (node (lf 1876069) (lf 134148673929224) (lf 1876069) (lf 1876069)) (node (lf 141304358969537) (lf 1153051257985663012) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 127005875314855) (lf 14362001443) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430052551) (lf 8855301941074556616748) (lf 14430052551) (lf 14430052551)) (node (lf 9150666052579048063144) (lf 1071984265065775208) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211559) (lf 1153049061915164752) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2483134469) (lf 2483134469)) (node (lf 131403519221927) (lf 9150395787665754980368) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200348022960848916) (lf 8265096207105371308084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913395) (lf 1044912086343680012) (lf 7986913395) (lf 7986913395))) (node (node (lf 96216999387271) (lf 1008913529518686238) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675319574692) (lf 9150395795362336374814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376054815) (lf 8265105225299742343240) (lf 6376054815) (lf 6376054815)) (node (lf 66528306077753) (lf 127555160834070) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843359) (lf 1144021519816441908) (lf 1843359) (lf 1843359)) (node (lf 1548469) (lf 100066832859176) (lf 1548469) (lf 1548469)) (node (lf 16443547845) (lf 1044920335231418382) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 107763951239224) (lf 3260675) (lf 3260675))) (node (node (lf 31338833158153) (lf 1117009263874179139) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 9371954890327439704108) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057873069) (lf 114354578178056) (lf 132507057873069) (lf 132507057873069)) (lf 3375413))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 132503030849709) (lf 8265042144118633463824) (lf 132503030849709) (lf 132503030849709)) (node (lf 14967038151) (lf 9150485880549023481910) (lf 14967038151) (lf 14967038151)) (node (lf 136905641320629) (lf 1062927584632946702) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361882121) (lf 1144006675268616232) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 9371810767442782191646) (lf 135801968418983) (lf 135801968418983)) (node (lf 193520556818512) (lf 136355548954736) (lf 193520556818512) (lf 193520556818512)) (node (lf 1153058410315284712) (lf 1071971067906097174) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528894308389) (lf 1116992774085738550) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926223011896) (lf 117659019165736) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375)) (node (lf 3244303) (lf 1107999869354557520) (lf 3244303) (lf 3244303))) (node (node (lf 127555161366692) (lf 1144046255204073539) (lf 127555161366692) (lf 127555161366692)) (node (lf 14027415751) (lf 7822284274044454305838) (lf 14027415751) (lf 14027415751)) (node (lf 132507192090799) (lf 127555160834056) (lf 132507192090799) (lf 132507192090799)) (lf 3440961)))) (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 97318390292621) (lf 7084306408210998558736) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192777) (lf 8855446057362144362542) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 1107999865461932040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11476787339) (lf 10939924496) (lf 11476787339) (lf 11476787339)) (node (lf 8855301943827363070096) (lf 92369580261406) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 66528440148023) (lf 1098956382189060110) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5704425477) (lf 864786790262095907) (lf 5704425477) (lf 5704425477)) (node (lf 11511308769138242404392) (lf 8855401012569777553438) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1876163) (lf 85221680726024) (lf 1876163) (lf 1876163)) (node (lf 140204310388927) (lf 1044925280483213348) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 25841275035655) (lf 1144019866924613667) (lf 25841275035655) (lf 25841275035655)) (node (lf 97926681115941660810297348) (lf 9150395803058917769260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404873) (lf 134148673929272) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359007) (lf 8560226106682844512324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488437388) (lf 95667175669776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 8855301945472603127860) (lf 5839167571) (lf 5839167571)) (node (lf 132507057660081) (lf 792724803277864972) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 94567463469188) (lf 774708756708950046) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638579221) (lf 95668115193886) (lf 31339638579221) (lf 31339638579221)) (node (lf 999920077649821850) (lf 9150593972437638709312) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 140204310323383) (lf 140751447654420) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 156134677839884) (lf 819754099167117364) (lf 156134677839884) (lf 156134677839884)) (node (lf 855787295240175770) (lf 9371720700947792756776) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 7315693637) (lf 738675560435449868) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 1044931881714122790) (lf 17249018097) (lf 17249018097))) (node (node (lf 6715398561535624495238) (lf 15033720928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503777927) (lf 116559775957036) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052578913616040) (lf 140753998143606) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326247) (lf 1153056758496673872) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 105015105872015) (lf 100065222246416) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832804037) (lf 9371954894725486215220) (lf 14832804037) (lf 14832804037)) (node (lf 16443662515) (lf 1153035863212032012) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 774711505823563816) (lf 96217938911371) (lf 96217938911371)) (node (lf 134153036538020) (lf 100066161770526) (lf 134153036538020) (lf 134153036538020)) (node (lf 15101321375) (lf 9372062992111659581512) (lf 15101321375) (lf 15101321375)) (node (lf 1693419988264484920) (lf 17180327958) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1843393) (lf 878307492667850806) (lf 1843393) (lf 1843393)) (node (lf 12953575583) (lf 9371765736944066543656) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 11812167700) (lf 1892455) (lf 1892455)) (node (lf 3449251) (lf 129754184122424) (lf 3449251) (lf 3449251))) (node (node (lf 10920724715757726105608) (lf 1008923977362178134) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490512069) (lf 6715425586424339398702) (lf 13490512069) (lf 13490512069)) (node (lf 16175177901) (lf 90163711868936) (lf 16175177901) (lf 16175177901)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607919) (lf 117657408552976) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150857) (lf 131953610063926) (lf 14430150857) (lf 14430150857)) (node (lf 16712114405) (lf 792723703900438542) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956877) (lf 819749701120606252) (lf 9731956877) (lf 9731956877)) (node (lf 135252682399922) (lf 8265042151815214858270) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843421) (lf 8855446078252865290324) (lf 1843421) (lf 1843421)) (node (lf 17248985309) (lf 792724804888477732) (lf 17248985309) (lf 17248985309))) (node (node (lf 99517413531813) (lf 1144021519950659638) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 139649252048936) (lf 17248559295) (lf 17248559295)) (node (lf 16040911047) (lf 107763951951940) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 1108016362028974190) (lf 3522833) (lf 3522833))) (node (node (lf 11745468587) (lf 6198817656675055681552) (lf 11745468587) (lf 11745468587)) (node (lf 16040730823) (lf 9371810776238875213870) (lf 16040730823) (lf 16040730823)) (node (lf 17114734831) (lf 107756703383560) (lf 17114734831) (lf 17114734831)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3490133) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 7895963147455695224848) (lf 103915728511141) (lf 103915728511141)) (node (lf 1513271053890756680) (lf 9372062977818008420398) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107217) (lf 140753326931976) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1140957195) (lf 954852740864573456) (lf 1140957195) (lf 1140957195)) (node (lf 3691405331) (lf 9371702681051725103134) (lf 3691405331) (lf 3691405331)) (node (lf 1007711) (lf 136352327729216) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 1153051256509267982) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 47830836371475) (lf 954858789453594670) (lf 47830836371475) (lf 47830836371475)) (node (lf 417835) (lf 9150593953745941037086) (lf 417835) (lf 417835)) (node (lf 1892547) (lf 10402332680) (lf 1892547) (lf 1892547)) (node (lf 1153061708313116862) (lf 7674737337554715590692) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88858040197222780681601030) (lf 13422362659) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 8264961094718503436332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 140750642962500) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 1153049061109858372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 9150368766067990708240) (lf 61026049777679) (lf 61026049777679)) (node (lf 14295916691) (lf 7896107282434980642868) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 891809492638416908) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 17043571204103) (lf 819744752982736926) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864357) (lf 9150368773764572102686) (lf 64325255864357) (lf 64325255864357)) (node (lf 761941) (lf 9372062987713613070400) (lf 761941) (lf 761941)) (node (lf 9372063017957968363702) (lf 936838887815544854) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 954862082686738484) (lf 1302559) (lf 1302559)) (node (lf 532541) (lf 8264925063722461151272) (lf 532541) (lf 532541)) (node (lf 6778560549) (lf 936833944040112140) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 1044926379994841126) (lf 17248952513) (lf 17248952513))) (node (node (lf 8486322024707295297670) (lf 16107044931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 136350985551916) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 140746883694600) (lf 16040943819) (lf 16040943819)) (lf 3391789))) (node (node (node (lf 107763146522757) (lf 3391859) (lf 107763146522757) (lf 107763146522757)) (node (lf 8781505959783715651750) (lf 9371765723749927010320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 7822284278442500816950) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 738668406630432782) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671480967) (lf 11275624488) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 9150404802561591132190) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089183) (lf 139652204838996) (lf 2089183) (lf 2089183)) (node (lf 16712130805) (lf 936857579513495574) (lf 16712130805) (lf 16712130805))) (node (node (lf 352291) (lf 12214362166) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 8265006128515753967656) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535)) (node (lf 3383707) (lf 17181311032) (lf 3383707) (lf 3383707))) (node (node (lf 97318121824421) (lf 1144031961552699459) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012103) (lf 7084369475098456277038) (lf 15638012103) (lf 15638012103)) (node (lf 69826572574827) (lf 96768163627016) (lf 69826572574827) (lf 69826572574827)) (lf 3309881))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (node (lf 132503030833321) (lf 139647641436176) (lf 132503030833321) (lf 132503030833321)) (node (lf 1843415) (lf 8855392018564662329398) (lf 1843415) (lf 1843415)) (node (lf 16443547861) (lf 1153011674090078222) (lf 16443547861) (lf 16443547861))) (node (node (lf 114910844559503) (lf 954857689941966892) (lf 114910844559503) (lf 114910844559503)) (node (lf 35737953558581) (lf 116558836432926) (lf 35737953558581) (lf 35737953558581)) (node (lf 2105569) (lf 8855446079352376918102) (lf 2105569) (lf 2105569)) (node (lf 140753864851676) (lf 1153012775078117412) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 125906229469349) (lf 12885450816) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 9371954888128416448552) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 127555161251944) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 936856480001851448) (lf 3326229) (lf 3326229))) (node (node (lf 15772016811) (lf 6715326490739862650896) (lf 15772016811) (lf 15772016811)) (node (lf 13624729743) (lf 117659421818926) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 134148203675656) (lf 140203773485231) (lf 140203773485231)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 130304007577741) (lf 6641602564839673528336) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948553) (lf 8264961099116549947444) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 639588116658765836) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3020005381) (lf 1116971880478433296) (lf 3020005381) (lf 3020005381)) (node (lf 12148170899) (lf 7822194193255813709854) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 8855392024062220468288) (lf 1810635) (lf 1810635)) (node (lf 140204444672215) (lf 90163711868948) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777031044682629126) (lf 1008901984982138926) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548459) (lf 9372062969021915398174) (lf 1548459) (lf 1548459)) (node (lf 1925283) (lf 114359611817992) (lf 1925283) (lf 1925283)) (node (lf 17249067233) (lf 9002947946860493013028) (lf 17249067233) (lf 17249067233))) (node (node (lf 100617059377319) (lf 1117002671837872200) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664485213765386246) (lf 105564659515436) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136905372803241) (lf 140750776918086) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 9076734941847163109446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 1409359877) (lf 1409359877)) (node (lf 1360147563759845390) (lf 7379508356586416799760) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8929188018558074372242) (lf 123157382692916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107209818288) (lf 1098975075497836556) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961376916589078724614) (lf 10603749406) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338135) (lf 131954818023496) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 11811618838) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 1008913530995081268) (lf 12819095695) (lf 12819095695)) (node (lf 12953559221) (lf 98967321215016) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 85221680791566) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1153049059096592422) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 9150548925446248644652) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 1044913185854963720) (lf 62129722712109) (lf 62129722712109)) (lf 3457327))) (node (node (node (lf 2617319431) (lf 3342711) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672326) (lf 9150449851752004452406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306044981) (lf 882783596853772302) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1187857) (lf 1080956280485314600) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 7896071241543333707806) (lf 65424633258023) (lf 65424633258023)) (node (lf 1585320401457348688) (lf 139652339056726) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 1098987168514752534) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 9371810785588483047582) (lf 109962437656616) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 1062939682415673380) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 936857585956028486) (lf 3293449) (lf 3293449))) (node (node (lf 96768366002340) (lf 1144037461594194016) (lf 96768366002340) (lf 96768366002340)) (node (lf 1044949476249747652) (lf 8264961095818015064110) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503521126143666995246) (lf 11811618824) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3522875))) (node (node (node (lf 9740205138888510980100) (lf 774708755769425936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 132504104607913) (lf 9150666003643397701648) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950549) (lf 9150593966940080570422) (lf 16711950549) (lf 16711950549)) (node (lf 2023543) (lf 936845489046421518) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 1144008871808172067) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023607) (lf 136350046027806) (lf 66524816023607) (lf 66524816023607)) (node (lf 827459) (lf 9372026971011221946454) (lf 827459) (lf 827459)) (node (lf 134156258083004) (lf 936845490522816548) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 125906229436549) (lf 963875879145463872) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 7895990184446622285868) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 135251742646390) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293463) (lf 1098992666072973368) (lf 3293463) (lf 3293463))) (node (node (lf 33538124849165) (lf 7822131135164449013776) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845455) (lf 139649654702126) (lf 16040845455) (lf 16040845455)) (node (lf 16040911023) (lf 1044942872669356040) (lf 16040911023) (lf 16040911023)) (lf 3211591))))) (node (node (node (node (node (lf 90117) (lf 3424585) (lf 90117) (lf 90117)) (node (lf 11068532865973856059404) (lf 6420223621556246741008) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978771065127054) (lf 8265105211006091182126) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 62129856946257) (lf 1107994367903711240) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739467) (lf 864780748316999696) (lf 1006739467) (lf 1006739467)) (node (lf 8855234388183685070992) (lf 6715371534432717832222) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2040033) (lf 8265042170506912530496) (lf 2040033) (lf 2040033)) (node (lf 69827109511255) (lf 882783596854050830) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3556941843) (lf 878300895061114926) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 9150539910550412492830) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 11812429947) (lf 1892581) (lf 1892581)) (node (lf 1720444884832075870) (lf 1107982276363206692) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8412526040113556504708) (lf 1116998268757737507) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 98967589650476) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 127553751547960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473693) (lf 7674737355146901635140) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 6715398548333900709904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178546321) (lf 7822284277342989189172) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856689) (lf 792723703766220812) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 79174300680324) (lf 1143993478645571600) (lf 79174300680324) (lf 79174300680324)) (node (lf 8929043885775664726162) (lf 9371720695450234617886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728715) (lf 9150548936441364922432) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 114354578456596) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7895981175048344272936) (lf 1466539) (lf 1466539)) (node (lf 7852597349) (lf 17181138952) (lf 7852597349) (lf 7852597349)) (node (lf 141304358904033) (lf 1153052357497307172) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 100617059360903) (lf 14362632278) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 9150449846254446313516) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 140753058881640) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227943) (lf 1153051260938453072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221903) (lf 9371756716550672252944) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879316) (lf 8265105214304626065460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 111830139851395719213236274) (lf 140746884055052) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956871) (lf 1080971123556745246) (lf 9731956871) (lf 9731956871)) (node (lf 134153036538034) (lf 9371756724247253647390) (lf 134153036538034) (lf 134153036538034)) (node (lf 8523603999) (lf 8855446071655795523656) (lf 8523603999) (lf 8523603999)) (node (lf 1693419988264583272) (lf 135251742343190) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 15100797073) (lf 864791188308672547) (lf 15100797073) (lf 15100797073)) (node (lf 1548461) (lf 7822239234749645635624) (lf 1548461) (lf 1548461)) (node (lf 16443547813) (lf 1062934733740933134) (lf 16443547813) (lf 16443547813)) (node (lf 3285391) (lf 108863462883384) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999397) (lf 1144030864524427348) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532530700077023300) (lf 9150666019036560490540) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15906726061) (lf 127550328324104) (lf 15906726061) (lf 15906726061)) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 106114751783081) (lf 8855337954478412857360) (lf 106114751783081) (lf 106114751783081)) (node (lf 16577650887) (lf 9371846809433940754486) (lf 16577650887) (lf 16577650887)) (node (lf 16443662549) (lf 1071934784021905422) (lf 16443662549) (lf 16443662549))) (node (node (lf 1224988445433233416) (lf 1144021519011135528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802505322663) (lf 109961766567966) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556802128) (lf 139654083887216) (lf 193520556802128) (lf 193520556802128)) (node (lf 1040507) (lf 1107999865461932054) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 1116999922186387510) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 21475369020) (lf 123156577386536) (lf 21475369020) (lf 21475369020)) (node (lf 15638257863) (lf 1062940781927301158) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 140751448440912) (lf 3375377) (lf 3375377))) (node (node (lf 1400875) (lf 1144046259834699888) (lf 1400875) (lf 1400875)) (node (lf 16040730827) (lf 7896071250339426730030) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735783) (lf 134152230699016) (lf 140203907735783) (lf 140203907735783)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 130304007577771) (lf 7379454313390888255504) (lf 130304007577771) (lf 130304007577771)) (node (lf 53331750363153) (lf 9150593962542034059310) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792527921232) (lf 140751447654408) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13624270987) (lf 9664225296) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 117660629778496) (lf 761939) (lf 761939)) (node (lf 69826975260759) (lf 140747018272782) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5704687637) (lf 864786796906020910) (lf 5704687637) (lf 5704687637)) (node (lf 499763) (lf 9150548917749667250206) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 90170355646472) (lf 1876131) (lf 1876131)) (node (lf 1153061708850118878) (lf 140748494667812) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 56628003282983) (lf 1144019869408149568) (lf 56628003282983) (lf 56628003282983)) (node (lf 11953940565910645915652) (lf 9371756731943835041836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 17181139000) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408159) (lf 9076734940747651481668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 7718215763) (lf 9150449850652492824628) (lf 7718215763) (lf 7718215763)) (node (lf 141303419314385) (lf 747674507715854348) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 94567664820356) (lf 783715955963707422) (lf 94567664820356) (lf 94567664820356)) (node (lf 29140480991253) (lf 7822203200455068467230) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 9371954901322555981888) (lf 1810525) (lf 1810525)) (node (lf 140204310192311) (lf 140753058463764) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 156136825651220) (lf 864790095440904244) (lf 156136825651220) (lf 156136825651220)) (node (lf 1548349) (lf 6715398561528040243240) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 96767426265100) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 1098975077242667046) (lf 17249018081) (lf 17249018081))) (node (node (lf 8486322024707362447522) (lf 15033172035) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 117659287601196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 747674506507681800) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 1153052362060709992) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 9372062981116543303732) (lf 16443482325) (lf 16443482325)) (node (lf 16577880275) (lf 1153049057351761932) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480971) (lf 878297596123529256) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 7896026205547059920926) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 117661971955796) (lf 1827031) (lf 1827031)) (node (lf 1693419988130267192) (lf 891820483057057814) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 123158188507280) (lf 900819985864613942) (lf 123158188507280) (lf 123158188507280)) (node (lf 17114341567) (lf 7379562412976084877352) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 129752774836244) (lf 7449944167) (lf 7449944167)) (node (lf 3482023) (lf 130853695766584) (lf 3482023) (lf 3482023))) (node (node (lf 10920940896786378440740) (lf 1080981571400237142) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 128106595147973) (lf 98967723868206) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 936838887815544840) (lf 15906676909) (lf 15906676909)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 132503030849681) (lf 123154966773776) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868629) (lf 136351656640566) (lf 16711868629) (lf 16711868629)) (node (lf 16712114389) (lf 738668407972724750) (lf 16712114389) (lf 16712114389))) (node (node (lf 97316511015053) (lf 864785690750451747) (lf 97316511015053) (lf 97316511015053)) (node (lf 135252212596902) (lf 8855337962174994251806) (lf 135252212596902) (lf 135252212596902)) (node (lf 15101305041) (lf 9150593983432754987092) (lf 15101305041) (lf 15101305041)) (node (lf 17248985277) (lf 747687701855387684) (lf 17248985277) (lf 17248985277))) (node (node (lf 95119098552453) (lf 900825483422752832) (lf 95119098552453) (lf 95119098552453)) (node (lf 17248559293) (lf 8265096200508301541416) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 108863463579718) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 140753461706862) (lf 3178773) (lf 3178773))) (node (node (lf 11611234443) (lf 6346391609265000529936) (lf 11611234443) (lf 11611234443)) (node (lf 14027382927) (lf 109962840309806) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735727) (lf 114354578456584) (lf 140203907735727) (lf 140203907735727)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3539285) (lf 548883) (lf 548883)) (node (lf 97318390243469) (lf 8855193839290336739344) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513271052884049936) (lf 7084369478396991160372) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192107185) (lf 140753461166088) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3020005387) (lf 963877532305375248) (lf 3020005387) (lf 3020005387)) (node (lf 7717969971) (lf 6715389548831227346974) (lf 7717969971) (lf 7717969971)) (node (lf 12765696389844770111562) (lf 139650862661696) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204444672243) (lf 1153056754067488782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832446984211) (lf 954870335063883822) (lf 47832446984211) (lf 47832446984211)) (node (lf 1414197357230571562) (lf 9371954882630858309662) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1892515) (lf 8254849032) (lf 1892515) (lf 1892515)) (node (lf 1148553160883421374) (lf 8560226089090658467876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88859811084653856798556166) (lf 13422362691) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 8855256905078282829868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 140750642700356) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522847) (lf 1153051260133146692) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1360112928808026126) (lf 9371729694952907980816) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 16309215443) (lf 8265042163909842763828) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 936845488912203788) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 25840603766799) (lf 878301993499017246) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864341) (lf 6715425577628246376478) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843421) (lf 116561655005256) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968232630) (lf 96768163627030) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 157232243326990) (lf 954870335466537012) (lf 157232243326990) (lf 157232243326990)) (node (lf 4094074925) (lf 8855220874082240544808) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 1044920335097200652) (lf 15906709733) (lf 15906709733)) (node (lf 17248821441) (lf 140748628885542) (lf 17248821441) (lf 17248821441))) (node (node (lf 1384489) (lf 16107724912) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 139649520484396) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 738668406630367240) (lf 16040943787) (lf 16040943787)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 105562780467216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003799) (lf 7896071254737473241142) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 747675606019391502) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 954855490918711336) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 7379562407478526738462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826975) (lf 123159664394326) (lf 1826975) (lf 1826975)) (node (lf 141303956300009) (lf 1044943972181000214) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 417827) (lf 954863182198366262) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 8855301938875533361192) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 96768030367780) (lf 7986864231) (lf 7986864231)) (node (lf 3178761) (lf 891820490170613828) (lf 3178761) (lf 3178761))) (node (node (lf 128104447402149) (lf 1144031966183538774) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027399365) (lf 100067235512366) (lf 14027399365) (lf 14027399365)) (node (lf 62129856929839) (lf 91263223513096) (lf 62129856929839) (lf 62129856929839)) (lf 3359035))) (node (node (node (lf 40133315338247) (lf 3539327) (lf 40133315338247) (lf 40133315338247)) (node (lf 132504104607917) (lf 8855391997673941401616) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761481) (lf 8265105215404137693238) (lf 1761481) (lf 1761481)) (node (lf 16443547829) (lf 792724803412082702) (lf 16443547829) (lf 16443547829))) (node (node (lf 11879456909) (lf 1008900885470511148) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813353) (lf 117658348077086) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248821457) (lf 9150593984532266614870) (lf 17248821457) (lf 17248821457)) (node (lf 140753864851644) (lf 96768029556772) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 9372026945722454507560) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 129754184507500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162391) (lf 1044942872669356088) (lf 3162391) (lf 3162391))) (node (node (lf 8633859947400709554314) (lf 7084261372214724771856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040681615) (lf 123156980039726) (lf 16040681615) (lf 16040681615)) (node (lf 16040943791) (lf 17180327944) (lf 16040943791) (lf 16040943791)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 6715389541134645952528) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399313) (lf 8855256909476329340980) (lf 14027399313) (lf 14027399313)) (node (lf 141303419363537) (lf 96766418649100) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887652990688889487364) (lf 1116982327450206224) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16308936883) (lf 7895981169550786134046) (lf 16308936883) (lf 16308936883)) (node (lf 1810587) (lf 9150539929242110165056) (lf 1810587) (lf 1810587)) (node (lf 140204444672183) (lf 936838887815544852) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256777044239291965458) (lf 1008913530592428078) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548443) (lf 6715389554328785485864) (lf 1548443) (lf 1548443)) (node (lf 1990851) (lf 127553751547912) (lf 1990851) (lf 1990851)) (node (lf 17249067201) (lf 9076734923155465437220) (lf 17249067201) (lf 17249067201))) (node (node (lf 96218610196615) (lf 1144024264971190339) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736542807803314182) (lf 7822284272944942678060) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132506789159081) (lf 1062963871671484496) (lf 132506789159081) (lf 132506789159081)) (node (lf 3260709) (lf 1153035867104346182) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 2483101701) (lf 2483101701)) (node (lf 97318524510375) (lf 98965710602256) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 131953475846196) (lf 1744981) (lf 1744981)) (node (lf 9445818464106941382832) (lf 1107982274752593932) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 9961448974183116652550) (lf 13087522846) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 7896017198347805163550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8523620447) (lf 136352864600136) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 107763951239190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 999903581552459918) (lf 1116991674574110772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559213) (lf 8264952085320225423400) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 747682759824424974) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 1153051258119880742) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174537) (lf 17046683715) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 9371909854331165917228) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662957) (lf 140747017928712) (lf 62129722662957) (lf 62129722662957)) (lf 3195187))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 9371810759746200797200) (lf 97318524526761) (lf 97318524526761)) (node (lf 12617996332616565440534) (lf 9371810780636921724982) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528305913909) (lf 891790796242731022) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 1080971124227833896) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348688) (lf 131956428636256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018101) (lf 1107994367903711254) (lf 17249018101) (lf 17249018101))) (node (node (lf 1466531) (lf 1008913531129298998) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 8265042157312772997160) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 140748495216676) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1044943977013116998) (lf 3326217) (lf 3326217))) (node (node (lf 1044931881915957412) (lf 1144037463741677664) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1663051) (lf 9150404811357684154414) (lf 1663051) (lf 1663051)) (node (lf 13503584176538450182190) (lf 107763951239176) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 783715955024183312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030800529) (lf 9372026932528314974224) (lf 132503030800529) (lf 132503030800529)) (node (lf 1843413) (lf 9371954895824997842998) (lf 1843413) (lf 1843413)) (node (lf 69827109511283) (lf 1044931880103510030) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 936845489248256140) (lf 1144008874291871788) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 66524279136297) (lf 139648580960286) (lf 66524279136297) (lf 66524279136297)) (node (lf 843843) (lf 9150666047623862812768) (lf 843843) (lf 843843)) (node (lf 2089087) (lf 1044931881579905060) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 8264925065921484406828) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 17181311131) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326231) (lf 140751447654456) (lf 3326231) (lf 3326231))) (node (node (lf 59926403915789) (lf 8855148803294062952464) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978771065159878) (lf 7896161322331974303790) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 17114718383) (lf 1107993268392067080) (lf 17114718383) (lf 17114718383)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 11068532865973856010252) (lf 6641584550441164013584) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1071978770662473870) (lf 9150548926545760272430) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913489) (lf 140750776483848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722763) (lf 900827137522073616) (lf 9597722763) (lf 9597722763)) (node (lf 8855301943827497320592) (lf 7084306415907579953182) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040009) (lf 9150485886046581620800) (lf 2040009) (lf 2040009)) (node (lf 69827109511223) (lf 936826793187803150) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5704425491) (lf 819750793317302307) (lf 5704425491) (lf 5704425491)) (node (lf 11511056563710617616424) (lf 9371900839435329765406) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1925349) (lf 129752774959212) (lf 1925349) (lf 1925349)) (node (lf 141304358953199) (lf 140749300858916) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1368103) (lf 1116998271643877440) (lf 1368103) (lf 1368103)) (node (lf 11953868501719538221060) (lf 8264952087519248678956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108807751488355205487591464) (lf 129752774836280) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490077) (lf 8560181070686570725444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 7084333429808762830864) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 7896071253637961613364) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347153) (lf 7674584201973245181964) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 774698310208405636) (lf 756694358199435294) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 6641611579735509680158) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 9371909865326282195008) (lf 1728667) (lf 1728667)) (node (lf 135805995245751) (lf 127550328602644) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269899) (lf 1144009971319988270) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 8264916056523206393896) (lf 1466523) (lf 1466523)) (node (lf 7047258181) (lf 17180876808) (lf 7047258181) (lf 7047258181)) (node (lf 141304358904001) (lf 96768163774502) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 9371810775139363586092) (lf 15503909063) (lf 15503909063)) (node (lf 9150634525732254580904) (lf 1071986464089030764) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260711) (lf 9076897076931306881104) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 7084369458605781860368) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916741) (lf 8855446060660679245876) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 1153029266142167052) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671497359) (lf 1116999920575774750) (lf 10671497359) (lf 10671497359)) (node (lf 134152566751396) (lf 7084369466302363254814) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843423) (lf 9150593976835685220424) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164280) (lf 108856349229078) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1581201) (lf 864791194952532022) (lf 1581201) (lf 1581201)) (node (lf 12953575607) (lf 8264961092519480180776) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 140747891392526) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 114361021104184) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532526851584983048) (lf 9372026947921477763116) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16175177957) (lf 747687700647411720) (lf 16175177957) (lf 16175177957)) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 97318524493969) (lf 9371846788543219826704) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108007568553951430) (lf 117659958689846) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 1098956382188781582) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023080250851340) (lf 783720904101576748) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 104465887019174) (lf 7822320294045380313118) (lf 104465887019174) (lf 104465887019174)) (node (lf 1843423) (lf 139654620758136) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 140751447654422) (lf 1007731) (lf 1007731))) (node (node (lf 88255274378863047984037892) (lf 1144014371850010678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369016) (lf 131952670539816) (lf 21475369016) (lf 21475369016)) (node (lf 15638257831) (lf 11812429880) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 1108013063494090856) (lf 3408145) (lf 3408145))) (node (node (lf 3154485291) (lf 1144050653250650179) (lf 3154485291) (lf 3154485291)) (node (lf 14027415695) (lf 8265006131814288850990) (lf 14027415695) (lf 14027415695)) (node (lf 16175194343) (lf 135251742343176) (lf 16175194343) (lf 16175194343)) (lf 3506497)))) (node (node (node (node (lf 286727) (lf 3391829) (lf 286727) (lf 286727)) (node (lf 95119232770189) (lf 92368640737296) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 9371954891426951331886) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 1108013059601661960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 8855193846986918133790) (lf 3691421747) (lf 3691421747)) (node (lf 1007709) (lf 123158187999296) (lf 1007709) (lf 1007709)) (node (lf 69826975031351) (lf 1153035863346249742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 11678277678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499755) (lf 9371909846634584522782) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 91269867290632) (lf 1925351) (lf 1925351)) (node (lf 1153061708850118846) (lf 7674728330355460833316) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 30239724199943) (lf 1144019866924638272) (lf 30239724199943) (lf 30239724199943)) (node (lf 1026937276696404162) (lf 7084369473998944649260) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 17180876856) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440927) (lf 1153035866970128452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 7895990169053459496976) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 9371810779537410097204) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 96766418944012) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1171471) (lf 878297595452440606) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 7895990176750040891422) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 9150666030031676768320) (lf 6510321749) (lf 6510321749)) (node (lf 135805189939383) (lf 96768029392918) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 156136825651212) (lf 864790088998453300) (lf 156136825651212) (lf 156136825651212)) (node (lf 4362575925) (lf 7379481348182792060968) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 96766419492876) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 1107982276497424422) (lf 17249018049) (lf 17249018049))) (node (node (lf 8486285992611741450374) (lf 15033983072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 123156845821996) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 96766418583560) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1153056760107286632) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (node (lf 131404458745999) (lf 8855256889685120040976) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 7379562420672666271798) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 1153051256375050252) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 819747502097350696) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 8264961087021922041886) (lf 31339772796967) (lf 31339772796967)) (node (lf 17114587351) (lf 123159530176596) (lf 17114587351) (lf 17114587351)) (node (lf 141303956300021) (lf 936856480001851414) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 303139) (lf 900827140072210486) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 105564391079976) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 11812429846) (lf 7986815079) (lf 7986815079)) (node (lf 3514795) (lf 134152230699064) (lf 3514795) (lf 3514795))) (node (node (lf 10920940896786378440712) (lf 1117010363385823299) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14027399367) (lf 8264952088618760306734) (lf 14027399367) (lf 14027399367)) (node (lf 1080994218402152620) (lf 1044925280483049480) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3178809))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 131951059927056) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761493) (lf 139650191573046) (lf 1761493) (lf 1761493)) (node (lf 16712114357) (lf 7674584203072756809742) (lf 16712114357) (lf 16712114357))) (node (node (lf 11879456911) (lf 11544059948) (lf 11879456911) (lf 11879456911)) (node (lf 135252682399910) (lf 9150485867354883948574) (lf 135252682399910) (lf 135252682399910)) (node (lf 17248821457) (lf 9371954912317672259668) (lf 17248821457) (lf 17248821457)) (node (lf 17248919773) (lf 7674593222366639472676) (lf 17248919773) (lf 17248919773))) (node (node (lf 125905692598437) (lf 12885426211) (lf 125905692598437) (lf 125905692598437)) (node (lf 17248559281) (lf 8855446054063609479208) (lf 17248559281) (lf 17248559281)) (node (lf 16577781959) (lf 108863463317574) (lf 16577781959) (lf 16577781959)) (node (lf 3195157) (lf 140753864360052) (lf 3195157) (lf 3195157))) (node (node (lf 15772000427) (lf 6420178585559972954128) (lf 15772000427) (lf 15772000427)) (node (lf 16040730767) (lf 8265042160611307880494) (lf 16040730767) (lf 16040730767)) (node (lf 16175194287) (lf 127550328602632) (lf 16175194287) (lf 16175194287)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 9150341744470226436112) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078722576) (lf 7379517383576880857140) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363561) (lf 140753998102536) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1140957189) (lf 1080943082922598416) (lf 1140957189) (lf 1140957189)) (node (lf 92487031301390908245950482) (lf 7084324430306089467934) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827037) (lf 7896161332227578953792) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 114354578178068) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47832447049751) (lf 963865983540641827) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 9150666011339979096094) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 107762541953032) (lf 1990891) (lf 1990891)) (node (lf 17249067257) (lf 8707800041680603316260) (lf 17249067257) (lf 17249067257))) (node (node (lf 88859811120682653817520134) (lf 13423370312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 9150404810258172526636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474212521) (lf 1044943975603830854) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178789) (lf 1153056757691367492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 1360147563759878182) (lf 6715425569931664982032) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 14430134419) (lf 9150485879449511854132) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107210014896) (lf 1044931879969292300) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 25840603750411) (lf 900827138461597726) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 7084360459103108497438) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810645) (lf 117661166649416) (lf 1810645) (lf 1810645)) (node (lf 9150697582724241866934) (lf 891803990382395414) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 157236471259158) (lf 963869282075697204) (lf 157236471259158) (lf 157236471259158)) (node (lf 499765) (lf 9150368779262130241576) (lf 499765) (lf 499765)) (node (lf 16443580645) (lf 1062934733606715404) (lf 16443580645) (lf 16443580645)) (node (lf 141303956250817) (lf 8560172046994641551398) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 31338833174565) (lf 16644333688) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 8855392013067104190508) (lf 57729796874311) (lf 57729796874311)) (node (lf 1071986469458493610) (lf 96766552817672) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359023))) (node (node (node (lf 1006706695) (lf 3211639) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 7822284257551779889168) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65427317907479) (lf 8265006136212335362102) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528306159701) (lf 96766552883214) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745353871) (lf 1008898686447255592) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 105563719991326) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114587295) (lf 131955757547606) (lf 17114587295) (lf 17114587295)) (node (lf 17249018103) (lf 1062958370958917654) (lf 17249018103) (lf 17249018103))) (node (node (lf 1351843) (lf 963870381587324982) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 9150449844055423057960) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 90170355810340) (lf 7449927751) (lf 7449927751)) (node (lf 3211529) (lf 936856486444400708) (lf 3211529) (lf 3211529))) (node (node (lf 128104984289447) (lf 1117015860944044067) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012101) (lf 7822239238048180518958) (lf 15638012101) (lf 15638012101)) (node (lf 62129856897071) (lf 1044926379994693640) (lf 62129856897071) (lf 62129856897071)) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 756694357259911184) (lf 40134926016521) (lf 40134926016521)) (node (lf 132503030833297) (lf 9150539902853831098384) (lf 132503030833297) (lf 132503030833297)) (node (lf 2040023) (lf 8855401025763917086774) (lf 2040023) (lf 2040023)) (node (lf 16443416757) (lf 747675607227482126) (lf 16443416757) (lf 16443416757))) (node (node (lf 14026940557) (lf 1116987273641295907) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 123155906297886) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 9371954913417183887446) (lf 843877) (lf 843877)) (node (lf 140753864720572) (lf 882802294994272292) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 130853696135278) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 140750776483896) (lf 3211543) (lf 3211543))) (node (node (lf 1417261) (lf 7379409277394614468624) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 131953073193006) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 891820483057057800) (lf 17114718439) (lf 17114718439)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 94567664025616) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 9371765743541136310324) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 140746883760140) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 95117487743115) (lf 1116971880478695440) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 8264916051025648255006) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 9371900858127027437632) (lf 1827027) (lf 1827027)) (node (lf 136905775440055) (lf 91263223513108) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044238822162438) (lf 1080971124630487086) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564851) (lf 7084324435803647606824) (lf 1564851) (lf 1564851)) (node (lf 1990819) (lf 129752774836232) (lf 1990819) (lf 1990819)) (node (lf 141304358969585) (lf 1153035864822644772) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 127005338443943) (lf 1144024269602144328) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 7896071249239915102252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835670185) (lf 140751448268880) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 1153049061244076102) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 4630585349) (lf 4630585349)) (node (lf 105015240155303) (lf 7822230214356251344912) (lf 105015240155303) (lf 105015240155303)) (node (lf 64327135043605) (lf 136351522422836) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818463007429755056) (lf 140749300662284) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 96216999387275) (lf 963877533244899358) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 8264952079822667284510) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338079) (lf 139651399532616) (lf 6510338079) (lf 6510338079)) (node (lf 66528440393785) (lf 108863462883350) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1302673) (lf 1144013272338382900) (lf 1302673) (lf 1302673)) (node (lf 1581245) (lf 9150395800859894513704) (lf 1581245) (lf 1581245)) (node (lf 15906676933) (lf 96767426281486) (lf 15906676933) (lf 15906676933)) (node (lf 3219847) (lf 1153052357631524902) (lf 3219847) (lf 3219847))) (node (node (lf 57728185999399) (lf 17047249022) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 8855446056262632734764) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639371844329750628) (lf 11811340296) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3277107))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 106114751783085) (lf 109960827043856) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856248672278) (lf 109963377180726) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724918087124272316468) (lf 936826793187524622) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 44531361898509) (lf 1116985077504344104) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437512781245968695334) (lf 8855301933377975222302) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 193520556818524) (lf 136354475212896) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712114409) (lf 140750776483862) (lf 16712114409) (lf 16712114409))) (node (node (lf 1351717) (lf 1080963973643681827) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 9150485872852442087464) (lf 175926223011896) (lf 175926223011896)) (node (lf 6912794663) (lf 96768164585510) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 1044949474571255888) (lf 3244301) (lf 3244301))) (node (node (lf 127554691580068) (lf 1117024657037197379) (lf 127554691580068) (lf 127554691580068)) (node (lf 1925323) (lf 9371765740242601426990) (lf 1925323) (lf 1925323)) (node (lf 140203907735787) (lf 108863462883336) (lf 140203907735787) (lf 140203907735787)) (lf 3375425))) (node (node (node (lf 9740205152082650513412) (lf 810727101253836816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607889) (lf 9372062961325334003728) (lf 132504104607889) (lf 132504104607889)) (node (lf 1745097) (lf 9150666024534118629430) (lf 1745097) (lf 1745097)) (node (lf 66528440377431) (lf 1098975075632054286) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1543675923) (lf 1144008871808360492) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 7896161313535881281566) (lf 35737953542185) (lf 35737953542185)) (node (lf 843811) (lf 9372026976508780085344) (lf 843811) (lf 843811)) (node (lf 14093884496544902529118) (lf 1062946280089419812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9150368781461153497132) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 17181311099) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 1071984262045827128) (lf 3375389) (lf 3375389))) (node (node (lf 11068316684945203691532) (lf 9150296708473952649232) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 999913480043151502) (lf 8265096203806836424750) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9372026984762366017710) (lf 140750642249736) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 6715371526736136437776) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 9371909855430677545006) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 1044949469739221000) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11476770955) (lf 9663963152) (lf 11476770955) (lf 11476770955)) (node (lf 8855301943827497287824) (lf 7379454321087469649950) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1117015867253227720) (lf 9371846814931498893376) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 66528440279095) (lf 1044913185855307790) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 3556941829) (lf 819750800632234030) (lf 3556941829) (lf 3556941829)) (node (lf 11511308765289750364200) (lf 8265105202209998159902) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990885) (lf 85221546491912) (lf 1990885) (lf 1990885)) (node (lf 141304358953183) (lf 936838887815708708) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 30239724216359) (lf 1116998268757762112) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940559313576148996) (lf 8855247897879028072492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 129750627352632) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522845) (lf 1153030369411907652) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 7379481334988652527632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898621072) (lf 8265006135112823734324) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 141303419347121) (lf 1153011673955860492) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 94567664820362) (lf 878294296917508126) (lf 94567664820362) (lf 94567664820362)) (node (lf 31339638579237) (lf 7084333437505344225310) (lf 31339638579237) (lf 31339638579237)) (node (lf 1663131) (lf 8855446067257749012544) (lf 1663131) (lf 1663131)) (node (lf 140204310323415) (lf 17180327956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 4093812749) (lf 1144021519413788718) (lf 4093812749) (lf 4093812749)) (node (lf 1400987) (lf 9150359772062875484200) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 698136016963354636) (lf 7047258149) (lf 7047258149)) (node (lf 141304358772929) (lf 936845490657034278) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127005875298439) (lf 15033172003) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430036103) (lf 109962706092076) (lf 14430036103) (lf 14430036103)) (node (lf 9150666052579047833768) (lf 140753327317100) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309863) (lf 1153055658985029712) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971407) (lf 7379517363785671557136) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 9150593965840568942644) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 9002947933666353479692) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 1144021518340046878) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675319574692) (lf 7379517371482252951582) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17114603743) (lf 9372026963314640552008) (lf 17114603743) (lf 17114603743)) (node (lf 1693419988264583224) (lf 114354578456598) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1843345) (lf 864791188510081078) (lf 1843345) (lf 1843345)) (node (lf 12953575599) (lf 9150404808059149271080) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041038983332) (lf 11812429844) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326211) (lf 127555160834104) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 1144030866671910996) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 9372062976718496792620) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823917) (lf 96768029392904) (lf 132507057823917) (lf 132507057823917)) (lf 3506485))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 132503030849705) (lf 116557896908816) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255893) (lf 123157516910646) (lf 15101255893) (lf 15101255893)) (node (lf 134706483601589) (lf 1107963581577740302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250851336) (lf 810742501865848876) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161190) (lf 7896107270340352737310) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248821469) (lf 8265105231896812109908) (lf 17248821469) (lf 17248821469)) (node (lf 17248985325) (lf 140753058463766) (lf 17248985325) (lf 17248985325))) (node (node (lf 88255274414891845003001860) (lf 1144014369366499382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 136350717116456) (lf 12953575601) (lf 12953575601)) (node (lf 16577847527) (lf 11812167736) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 140753059053672) (lf 3457297) (lf 3457297))) (node (node (lf 90068884478223274941366282) (lf 1144050657881211000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966988999) (lf 9150449847353957941294) (lf 14966988999) (lf 14966988999)) (node (lf 132507192058031) (lf 17181310984) (lf 132507192058031) (lf 132507192058031)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3424597) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 7822176171160722800656) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 9372026949020989390894) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 140753058463752) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 954842291477176336) (lf 1155085) (lf 1155085)) (node (lf 7717953587) (lf 9150341752166807830558) (lf 7717953587) (lf 7717953587)) (node (lf 778323) (lf 131954281152576) (lf 778323) (lf 778323)) (node (lf 113039213253971786519593014) (lf 1153049057485979662) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 30238650327059) (lf 13087653934) (lf 30238650327059) (lf 30238650327059)) (node (lf 1007677) (lf 8855446048566051340318) (lf 1007677) (lf 1007677)) (node (lf 1990887) (lf 11812429832) (lf 1990887) (lf 1990887)) (node (lf 1153061708849987774) (lf 1153029267752779812) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 56628540203047) (lf 1144021520621748288) (lf 56628540203047) (lf 56628540203047)) (node (lf 954873085387358340) (lf 100067101294636) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136905372803301) (lf 1062957274601717828) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 9076843027138708570180) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 8855220860888101011472) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 109963242962996) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 882802293383659532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17043571204107) (lf 810737553727979550) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 8264925058224903012382) (lf 31339638464533) (lf 31339638464533)) (node (lf 794717) (lf 9372026958916594040896) (lf 794717) (lf 794717)) (node (lf 9372063017957968363734) (lf 891802890870751254) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1279072875734794252) (lf 900818886352986164) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362575917) (lf 95668786282536) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 85221546852364) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 140749300875302) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486322021408760414342) (lf 16107462768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 131952938975276) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 76969572139016) (lf 15906726091) (lf 15906726091)) (node (lf 3375405) (lf 1153056760509939822) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 9150404794865009737744) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269653364932) (lf 105565330604086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 1153055654421626892) (lf 16309182643) (lf 16309182643))) (node (node (lf 96217938911367) (lf 900827139132686376) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 8855256897381701435422) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967038111) (lf 131955623329876) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 1044942872669356054) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7896071247040891846696) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 129752774836246) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 135251742343224) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786378424328) (lf 1117010368419266646) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128107132035271) (lf 9150395804158429397038) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 140748494503944) (lf 1957999) (lf 1957999)) (lf 3277113))) (node (node (node (lf 108862792384647) (lf 3473791) (lf 108862792384647) (lf 108862792384647)) (node (lf 97318390276241) (lf 136349106503696) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950551) (lf 8265096208204882935862) (lf 16711950551) (lf 16711950551)) (node (lf 136905641205941) (lf 8560027918612425900046) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14026940559) (lf 13087637548) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161190) (lf 9371846796239801221150) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843409) (lf 9372062998708729348180) (lf 1843409) (lf 1843409)) (node (lf 16443613405) (lf 8560036937906308562980) (lf 16443613405) (lf 16443613405))) (node (node (lf 99517145063557) (lf 12886237248) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151792) (lf 9150593959243499175976) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577781927) (lf 114361021718608) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 140753998577782) (lf 3277077) (lf 3277077))) (node (node (lf 11745452171) (lf 6641539514444890226704) (lf 11745452171) (lf 11745452171)) (node (lf 16040681671) (lf 116559910174766) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 129749620293640) (lf 17114718443) (lf 17114718443)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 9371702673355143708688) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716473473078722576) (lf 100067638165556) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192074449) (lf 792711609138135052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3020038157) (lf 1080971122617221136) (lf 3020038157) (lf 3020038157)) (node (lf 12282405043) (lf 94568603549726) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 8265096213702441074752) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 96768029392916) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10256632915856606773254) (lf 963877534318641198) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548467) (lf 9372026940224896368670) (lf 1548467) (lf 1548467)) (node (lf 1925315) (lf 108862053597192) (lf 1925315) (lf 1925315)) (node (lf 17249067249) (lf 8781587017975575740452) (lf 17249067249) (lf 17249067249))) (node (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9371765739143089799212) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 1062958374113345606) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 8560226107782356140102) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3342691) (lf 872488965) (lf 872488965)) (node (lf 1360147563759878158) (lf 7084360451406527102992) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16309182611) (lf 117659824472116) (lf 16309182611) (lf 16309182611)) (node (lf 8892402629997261095088) (lf 1062946278478807052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 25840603750407) (lf 10940039198) (lf 25840603750407) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 7379508364282998194206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826911) (lf 123158724870216) (lf 1826911) (lf 1826911)) (node (lf 9372063017957162926262) (lf 936839987327189014) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 157236471259150) (lf 1008905283517022260) (lf 157236471259150) (lf 157236471259150)) (node (lf 499757) (lf 9371729708147047514152) (lf 499757) (lf 499757)) (node (lf 15638241477) (lf 140747891376140) (lf 15638241477) (lf 15638241477)) (node (lf 9482770504547611443392) (lf 1153035864956862502) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 22542605918217) (lf 16643981379) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 9371900847131911159852) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 78069083783176) (lf 1941613) (lf 1941613)) (lf 3408175))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 8855301925681393827856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 8855301946572114755638) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306159669) (lf 78069083848718) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 6420178585566483398790) (lf 1008913530189774888) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 7822284265248361283614) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843297) (lf 136353804124246) (lf 1843297) (lf 1843297)) (node (lf 16712130793) (lf 1071965570347876374) (lf 16712130793) (lf 16712130793))) (node (node (lf 1368227) (lf 963877534855512118) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 9371810772940340330536) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719)) (node (lf 3260681) (lf 1044942877501489220) (lf 3260681) (lf 3260681))) (node (node (lf 128104984289445) (lf 1117015863829921888) (lf 128104984289445) (lf 128104984289445)) (node (lf 15638077641) (lf 7896026214343152943150) (lf 15638077641) (lf 15638077641)) (node (lf 69826572574767) (lf 140748628738056) (lf 69826572574767) (lf 69826572574767)) (lf 3473723))) (node (node (node (lf 9740061023700435124228) (lf 878294295977984016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 106114751733905) (lf 9371900831738748370960) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101239497) (lf 8855446061760190873654) (lf 15101239497) (lf 15101239497)) (node (lf 9150688575524852891828) (lf 96766553161742) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114910844559501) (lf 1116987276527599660) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953558569) (lf 131951999451166) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 9150666042126304673878) (lf 942181) (lf 942181)) (node (lf 140753327849660) (lf 891809494249029668) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 125905692565637) (lf 963875879145439267) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 95669054717996) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 134152231018612) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277079) (lf 1044949469739221048) (lf 3277079) (lf 3277079))) (node (node (lf 24741897609229) (lf 86871082516496) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040648847) (lf 136351119769646) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 936856480001851400) (lf 140203773452463) (lf 140203773452463)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 7822194185559232315408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206673) (lf 7379562419573154644020) (lf 15101206673) (lf 15101206673)) (node (lf 141303419347177) (lf 96766418665484) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95117487743109) (lf 1116999919636250640) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953267) (lf 8855211861385427648542) (lf 16308953267) (lf 16308953267)) (node (lf 1827019) (lf 8265105220901695832128) (lf 1827019) (lf 1827019)) (node (lf 136905775308983) (lf 11811618836) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044239291965446) (lf 1116988376039227438) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564843) (lf 94569274638376) (lf 1564843) (lf 1564843)) (node (lf 8929278100447367282850) (lf 129750627352584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358969569) (lf 1153049058962374692) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 100616656707719) (lf 14227767363) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 8265006130714777223212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9150666052579048063176) (lf 1062977065811017832) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162407) (lf 9076843033735778336848) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 1409392645) (lf 1409392645)) (node (lf 97318524477583) (lf 8855247882485865283600) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879364) (lf 139650057355316) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1990771) (lf 936825693676175372) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 1008895937332641822) (lf 9731956875) (lf 9731956875)) (node (lf 103366241173668) (lf 8855247890182446678046) (lf 103366241173668) (lf 103366241173668)) (node (lf 8523604055) (lf 8265096218100487585864) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295481) (lf 114361021104150) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1581215) (lf 1144013269854871604) (lf 1581215) (lf 1581215)) (node (lf 12685058221) (lf 7379517376979811090472) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 936833944174329870) (lf 15906676901) (lf 15906676901)) (node (lf 3227907) (lf 1153056755678101542) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 963886874261880899) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 9150593961442522431532) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175177963) (lf 107756703105032) (lf 16175177963) (lf 16175177963)) (lf 3309875))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 97318524526737) (lf 7822320286348798918672) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134471) (lf 8265042165009354391606) (lf 14430134471) (lf 14430134471)) (node (lf 16712114419) (lf 1044913185855029262) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898505) (lf 1116999921246863400) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512781245968695318) (lf 9150449838557864919070) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1585320401457348688) (lf 139653010145376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018089) (lf 1044949469739221014) (lf 17249018089) (lf 17249018089))) (node (node (lf 29140078370853) (lf 1116992771199516707) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223011896) (lf 9371846801737359360040) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040927463) (lf 91269867438118) (lf 16040927463) (lf 16040927463)) (node (lf 3162383) (lf 1098992670099800144) (lf 3162383) (lf 3162383))) (node (node (lf 127555161366694) (lf 1117024662070427760) (lf 127555161366694) (lf 127555161366694)) (node (lf 1663115) (lf 105564793733166) (lf 1663115) (lf 1663115)) (node (lf 16175194347) (lf 114361021104136) (lf 16175194347) (lf 16175194347)) (lf 3408193))) (node (node (node (lf 9740205152083120300038) (lf 810737552788455440) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7084346957107568115856) (lf 6346436652957855711262) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 2040021) (lf 9372026953419035902006) (lf 2040021) (lf 2040021)) (node (lf 66528440377399) (lf 1107982274886811662) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 3422740499) (lf 1144021519279570988) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023605) (lf 8265096195010743402526) (lf 66524816023605) (lf 66524816023605)) (node (lf 942147) (lf 9372063005305799114848) (lf 942147) (lf 942147)) (node (lf 1720444884832141422) (lf 1071953479344177188) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412490009117514285188) (lf 1080969474624847936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9371729710346070769708) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 107760394469432) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 140753058463800) (lf 3391773) (lf 3391773))) (node (node (lf 11068532865973856059428) (lf 9371657637358869921808) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1071971074081079438) (lf 9150539919346505515054) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1974385) (lf 936857579513495560) (lf 1974385) (lf 1974385)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p32314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209c26e485b86620d823a4c74910b50e1e1b983869dab21843fb4ed3829a0592505c3bf14153b461b9852507760e1a765c75d0f313b161578527008a059a3e6c3070f3e21843e64ebd83d2022406b4eb78cea1bd2267c4cf02753ad626a83570e21029e053801901553abe73184dc9d2b1334355870e9ccf19c4331851e9ccb137c731c3631cc320b441787e48e4f0d2c26387270e1e159c19e84b30dee16b47284e5b898e396a72fc1e904ba095272ec4b50cd61be272dc7271caf0d2c3884e5588ba20643c64e5387ba13442f78711063e16d2728c6f50dee191429d851e9a731d5439ec0150e7a1cea41ec6930e1e127432847f389be1c0c3e7cfc7104918be1aa87128b7b14dc1c643cf8a72074c2d140738a4e0592006c0e100ae016c02a83cf1da2396c00683ed1dad003602b83cf00b63af40708ed100e603640068ec50b7a3b742778631084d16f602b805b00a6016475a80551cb608fc8208ed30d823b6476e83d31d961b9c76a85ab0c0216f2006c057079e016c02980591d6a3af402a8e5b047e4104769854b01c23b4406c800d0c5e3b723a1c3510e1918be1b68631050d003602b83cf00b6014c02c8eb51d7a015472d823f20823b4c0708ed11a7201c403980d9001a00040e88eaf1d8a149c2c1883b107a1cf43a187970f9e059418481f503f60d6c14286291da90f3e070807100e6015c02c805500a60f3c75f8e5d1d6e40bc0ab8571208206b476f81d11d623b1c3f9862f07ee3b823f9c37d00a61afc771846307560f2476687f31d2918be76f854b0a4e3b1c00680010b0620ec39e879702ce0abc74a43cf80ae016402a83cf1ca513ae2b69032879f0f3c02b805507d60fa473143cf8ae2015c02a80531caa0f3c82084eb07d618ba275ce5500a6055c2b883cf035a07448208d3900e201cc06c805700aa003400083eb1cbe394472b854b0a4e160c41d883d0e7a1d0c3cb87cf02ca0c240fa81fb06b60a143148e60879f39542b8805700aa014c11f84eb0d7239940cc83cf0c5f397c7338e56879f18bc1e785a69ccf0df435f8e67079a3fe623183aa9ccb1ae42b88157035e075472f8e651cad13ae72a823f0ae201c4039805309d606641be83cd075611d45ae44eb9caa15c40ab807100e6036402b805500a613ac0d781d51ff2397a72ac05700b6015472a504589ae052a820c1570aca07540d647f3855e1fca813c089048a035a27bc69109ee160a76dc29f06513aee14b82e69cb321143e74d3985960384038807300ae016402d805500a6003400090271a723b4472d8ebd1d6a08fc0ab81b10352140c28685490ade15940e88edb1da63abc76285270d7e160c41d873d0f2e05940fa81fb20823b5269cc2cb00ae016402a80531a723afc75b902f202534e616580d900ae016402a8e5309d70df402b805b00aa014c0ab8571202606bc72c83c707560f841f583e71caa34e413384eb08bf117c2544e599cb23aea821c37b02aa013c01950418c52173281fc53d071940f6431876ca0770ce40a544eb89d6109a81bc545009e0e42813d0270596038402b805900b6014c81b8ed120263ada81bd027059601c4039805700b2016c029903b1d6a055c0d8856f0ad6159476d8ed71da640dc762503b8596409c02b805900aa014c8098e5387d6394a81cc8630f2d40de35f8ff8a067191435a502785960384038807300ae016402d805500a6409c817903307d60fa47298e6302ae15c40d781d51cbe395c7fc86b91ccb1afc3608e671cca191423186b4811b0494046503581b2052a11ec23d04760ca2813c0e100ae016c02a9026a067396c11f8eb4a063152c2a68f68a05f397411f8eb6a05b15a42b88250a04b05ac019501b87d640923c4d01b0f1140ae2e782548ea31e243a89029904a137a813cebf1cab3af41f58e54a04b0fa412a4e59847e3962811c1b10ad615bc389502182ae06c280fc64d0a3d40762fd80d504a9406e4348824a03335bc1f58d6aa02f07a412a501589a217ec388501382ae15c40d8475d90ae1d727fcc54b1ff11dbe3b7810ca0231494294860aa01f1c6438b8cda908721143b745bd801e00042948387108616f2806c4b306821bda805c8630fd940262b881ae9087210c42b87eea00f209440ac869102940163bf88268f6321943d8481b905e206a40cc7491031400e131836e8fe7003c00680010a620e1c0b387f310461e72800c13f15f53ffe19d8fee9ffb1f1442e87809ff704fc6494ff9801e000429283870b063fde3f688631075219e0af8efa9097212c30345a983d209422d3c5a70a0616a2426c5670d61212e433886910951d2e3a5884c9feb0bbc7f9c32304b13fc60ac815b06513fbe0f482249fdb15ec3044feb8fbe1dfe432877e9fd305a419f821e8f8721943e14fe786fe0e042544fe58852110a7f1c2971fc307a419f83289fbf1c147a74fdd851a0b7a7edc7951fb321843cf4fd7811e03927eac8730fcf0d7c3a7c74f0fcd1ee642787b88f6b21a43da4fd382de07727e8c3631f9f04dc7e6c7dd1f9721a43c44fc990e21e4641787909f8f21a44334fc5867e08827e1c3631f83219c43487dc9f7f0cc41b180970f0b1f94096874d8e9a1e127dec0971f7704b47dcc0e50efe21943b24fb79762025c5374fb5895e0cc409544e3897a04d2270c4e3091213827d9c5b5064e12a27d8c3dd07f5) (ReplayFast.packedGroup 6 0x14c00b80211e0e427c0dd90c70dae01f478d8759217201fa84fceed1e0e3ac477c909f0ab6155c78d8f170c3242ba869c56321a542be2b183d108c6167c28390af0d5d427e0dd82d11df2053c2b19053032a036406d879f1c4a21843a9807d007a3c3429b90d50796167c13880a08613000c1848f12986303cc11347f18a1a16823b9c6450d5d1dbe3b990e089eb14cc2d6860d0b990e6627a90588613372c7888eb106123c1c02990c707aa1214239847d1e1a30c48638f0706ea014c2b28e9b01fa0e6478d845705aa427a1ccce9b1e0e43bc1cc87f11e322114159843d0edd43be74d83991e3214b421e8388873314d432286770d6a0a5c1a082be86133ac46e58f1106123c1c02990c7073230c677681bb00fa414487643999e0e159484a8f191df23a6c16282b307321b5c23a8f1b08ae30c2184c1b31d62372c7838053218e01f43ac88230f4e0c24876c2d1219d000e0018dcaa013055c80450d780fe190434890d70f51438e34f82eaa1b70dec1c947738176425c3fd407190c21dca001cf1300e2000a82fc5630a42075486d90d520bd430e1688194a1470dec0268390a0bf3c542948f0c80e31d84038407f829e01fa820c05b21cd211e1688eb08fef218c39d80ab81220052038c0ab20be02ac03881b31df21fdc1e883988fef430478b856502ae06cc0d6822b1e22430c8718555108e3c52055c0ab00b201543fb8eec87330e6c2d340aba18e02ac1cc8f108fef3be410b8e6c87330e6403e4217847e4102055c0d90fee085c01a90a31df2086405550eb8a22144c01947f780b61fdc78d8f1521d63bb475890e986ea0b6c84e90cf0fff42e43ff42178fee3c6c02d821721d143ae3fb8f1b0ab2016c77c9041218208ac8718f17108f1ffc2d58823108e176c2ec86fb0bfe3c741b684f10e6d43a62ac9058a1cb0df4299804d07960e423fbc7f721d1434e29b90d2a18b132c25447f7a1ca3bb402c90c521cd085e10b87f6a1cb4394874cf111ff30df42b083d11ff1439602d90e521cf431c03e50e580b61d6c3ed88011df2438e8608f1721c3155482c50df8d26147a86ec4d10e25436e0ea86230b4142d617082e306510c2685a8eec80073c4c0018308a1b30f2c2d150d78fb62162861c5330366430a0d7c157035d000e3b08002a1ab158c1e585370b49000e00181b307a2169c1cd8ef8a0bf3bb40dd8f068ec31b7c78e400380063c1a1cdc62d1e39000e788805b06ea06cc0dd8eed1df2055c2b281ad218208fc1158f171cda15541cd87f70ff6218442b87530ec202ec00180788103053c02c807f8ab6417a000c07f00020202869c3cb0b3d434678c82b31d35430e2d0861f1e390c2678990c30611432e3bf878aa09b07c419447eda09a1fb2861ceb100ae01fc1ccc75310c21dcc2b1837d07a20eac2318f1b1d620e6416a8f068733158c1be83d107563ac402b8451023a03f474d43099e223c4c02d90c700f61d6441187a721860b2c8678eed0aca0c2435c875b0fb620041ba8eb1213a3c6c86585551e2e3c74382861521a206642d08507073143461ba85fd0a2a0e661cc84510d5d433e0a7855d0329430e02d90c700f61d6c3ed88012186416c77650cda15e3c5a184d0c706123c6c864c55920910c268648eed00b6431c03d875910461f4436b90c305963c1c184835b2196155478b8f1d09e21c1430a8736a197431c82450c38aca055c86150c980b6431c862807aa18f00e474d5053829e0b44829807e873b0dd40a7855d032a0e7416584510d6943163ad87db1002416a861d0b5035d43061209040a17f0b4436082b30f9a412a85ec017004e15042268392842f21843a9807c8413085c1048328a177402c3fc50b990461e9a85bc5150bf942d60ea8ef8a1671d6c3ed880120b142c6159810ca15f1c1478e50ad86ea0e6231fc54d038e1a44183863f054a19da855c6450a82147a84fd09d213e0472002c057023a001403e50a9807a01f2853c2db209542961d683c90b06149478650a3807600dc71250a186ea0e7408c909fa1221ff284ec55908ae0e7284dc07d05db208c3ac42eb85d60c7417650958a6a1b742d24ec5829a3b12825c14f212916160a782d3037a06548258584a1331e8c84bc8570ec142562a880630329424e0a780fd05a206543d2c11d0f4a42464228776859305bc162c2c9062e0b12847cfc9026940260369008a11b13442f4870aa02b0d5480a508b892a42261a8870ea10f1a6c3a1508582aa012c0bd5083897a3aba3d9c84f0f65420620183fb0116035a83fc1e5046d41f62a2818283630d3c1a981b0a0f70d3417250798a3a00ca83bc50320eb14142fe50738fb62102838c8610fee41620b2c14d008207ec0b2506f810a035a052c085014941b67f883290c9a0a8a35bc6450ced1ace359850f0d6d41ae0ab856f0361397e1a38e5e8fb321cc18987e90fb11f2e42e87caa0d3088411481eb0145419e04280a2a0cb04940515063885e1942429c86310a53b8e7718f5ca0c305640f58032a093016c824505f85a6065282ec0250a3d416e2ae905986ea0e6a82bc297065141560ab856b0a3d414e0ca90519fb21d4a827c07b0f2f1e5c826c8630ea9412e7ec8838a0930dd41cd807b208f1fdc4308752a05f07a4127480f90ba203a771cf5f0d763d82770c5fb01ae0ff276ec3d50b3d3b662af85a09daf)) (q (ReplayFast.packedGroup 6 0x1cfe84b873e8fdf1f543f745858d7e161272dc4d5027538961a68ff49b97372c17d82f31581372e568830115650e661cc838696873fdc434c5250b0121062b483aa8fff20cc3ff884088a7114c41948658b261b5c36e88638ca2147a430c49d09460ff242ec34d05cd21661ef8032900302ec84c819288a72004229819290af0904428c56b0359211624a8844909f15c41d548498ac60eaa423c0b50e79211624c83fc873b019c1ce4837895e137241ac065214116162a88584905f06ec829482d866e3ef23afc0590ebd208e0ab902290430dec855481f80ce43a2408c375213901ce0a680728e4f1c9c72d480b8a6e3b720b1c14d02c5059e0a68166870b0dcc1c2438b86e60e2a3f4c2f11fb9065e0a781968323053c0c84193829e064a37fc6e30dfd1c0637187008dfb1b8c37e439f86ea0e7a381c6e30e051e4e3f487928f0f1fa43c347698fd21da2402c82f10591f6e41788108e8f1f6c3a3475b8fb61d6a3a2c8230e891de641187789007213c40247ab909e1eaa3b3c84f0ecd1f5e42e88028f8b21743e2464390ca190a3dec8650f791eee43287ba892721a424947c990d21f223a0c8450e811f5642b880a8f5b218c3d6473990c21ce2321c8510c85140641b85008f7f20d42804493903e124a3dec82109250c4e3eb83128f771f5418942958f7e0a523d6c7bb05291d063de829483cf1eb40f340158e82005239fc73f00291ce639c80148e8b1d1400a47478e8e0052420c067219d06c60ab81b08a57055483e41658a560592419c06720b5133e09084ce901b070c76247d186f640fa2dec37b0b790f3e2b283ce8f9b01a48134101824604020f9c15903e506b60ab81ac8357055c0d5418382aa060a0c0c155030105f60aa817c82ff05540bf41a982ae06a21c7c37b071d0e561bd839487570df41d542a382b60a8a21cc381087105ee0aa817a8277048409d439186f60e421c6c37b07190c262688308842f01a410b47a986a23a523bdc06d20251dc61bd90368ec30c8c18f82e6845300cc28881ac8447088c18c82288eb3126420046918bda18da31fc0830175176e29e90a288ab0d347f144538fb61ea2201c56710650e6e2b385ad0a3d001625184648007000c6e58005038e3c1a002cdcb07363c1c6e58e9b007200141d68003077e3c341dc8f110eb23ac407e840308a2118c78d854d05aa1dc408e877b0ef21f6c41188590fa21a443208f190a823c7436d863e880700141d680031b960ee47888f071d360efc7868eb10bb60dec2ba83ab0a9215b42b88f1b05d63bb40ee82d50806424c3b0845308aa120c23f8b45168612b426d843f104e1e96432880c8eb30dec00186c10d7e3c6478d90bd08c615b41d544f781da035a183cfeb06b900166e580030f4a0c1c22884631e363ac478386bf05aa00142a684f687130dcc1c44307860e0e6c6e543079e0e0c1c8738dca860f372c183839b80ae3ac20cac14f03290c1e3ac88230f4e1d6c3ed88410f4a0df40018eb10f9a0e6c776806d0ae20c1c1d58f1b0a9a42921cdc14f0aa2430a183c7a50ada3ac43e6875910461f443ad87db10820df477c800300da0eac852854b1e2e090480982cb060e0e6c42390d08f9b1d6441187a70eb61f6c420837d00061b0435f8f191e363c742b687cd10920b2c78b904b0a963bb403683ab07923c3429285810c021b9c78a4b4786820ca23d2c7a51e21212600186b90d823c64423cf1d0c8a20ce38286ae8f4b372c02d87a50fb61d6c82047f381b601ea3e6c0030d721b0435a86451e311e9640080030a9e416227bc84110b213da002c7db0eb61dec002476d819a00ca3b0cf0706fa000c75885db075615b42b88f1b05d61afc16a8b468bb7000c03690bd1dda42fc78c439b8daa3c721c9c75b20e61602184c5fb0c5d02ae3d485010fb620da008c3f50951000e789876100223bb47838dcb00b202ac789839b00d6000c29a8f1906123c6c2018e9a86133c4c2998f150a0e3c1c75880111dda0b4473681bb00b202ac2b184630d5e1bec866814f0aae08c42d581950612176a001cf071b9602ac1cd8eb100223bb4168806b1cda06ec02c814f1e26158c00183ad0b4a167c0ec85ff0c32188c78b8f150aae08c42d5839303290e6e0088eed1e0e372c78980ab0ac60df400183ad07561144423839b1e321db47fc8f1a8edb06ec02c855b0d7a435a1cdc0ab00060eb47898563002214d42d2859f073607622a9c4bb0fe500463b68dcb1e2602ac0368f070ac6000c1d6837d075611447fc8f1b1d620b5402b8ef920be075486090d50b4e425478b8f0d0c463c641b98f150c821af42a980108f3f0d14174440385661af43af40ab8eda02aa1ffc3ff093e100a3b6c7611e251d7e0dd82d30f9a01fa39dc8610ebd176602d80fd05b6115c3d290ce815702ac6e543938bb20c263d487db109102ae78888331dda3ac4789800307663c3429b837b1e0e06ec8638067029e0dd41d690ed0f421e7c43188610e761db43a9830900ee0e4c0268e9b1c4a03f4055509f89a23f9a419cf130aca000c1d68ef903aa169429b8f0d0766372a3e9c8690fa60c4a008c5ab0d22215442c88630fb620cc3bd8501002204723bbc777108a1d5a3b8c2d5089a0c2478c87710c821af43ed88590d210c2621d844d1d363c6407e90b080073c4c001830900da3bb40358e6d1b96) (ReplayFast.packedGroup 6 0xe0e6a38383093612946bb844f23ad478e1c180512085478602b8076a3bf14d436e859ea3bb1e7417690d6a3b7042c23e8ba8a3b30e1c3f6807aa3af10f45d451d5897a0c328e9c46305d1473e1be8404a0870c6c19382251ae634ac8218d5303f6474a821cd2b1ae60c6c1938225024604940aa904323aa00cc6b481b306fa14a40218d6b11de025c8eb83870fea343c3ad91cea3af0ecc68751d5824604940bf81550a1200ca8e9c123024a23b44778032a3a30ecc82451cf80b601ea75bc4b506823ada8e6c36123971f2c3f045b18b6212a28e4c1ef04a9471e2e285bf0a3d471633286730a3d470e25d915f0f9e13728e0c67f0caa1b1a8dfc4b9097632928dec50f0a0619da8ddc4af235146e625791a9200a13728dbc4af236b46a48d9d00509bd46c627080e50ed31da4418430d826e08163c484dc840308141868200a35f3f1c7e5917d026e173c8d6c0ad080946ae2658005080946a619b80970259469e25d84bd15c13e261a483570e6d381e7c48e0707663e5a8d2c3bd0776383a8d1cf8d1bfa0f047c851a181860e9c1ff515784f6455a8aec32f22b9467e2a181828337066c0ec46998bf6094a12bc699099a1c3a129c257063e094a8cec0c70bda09ac12a519b8d320c228ccc19905d5465e39191958bd6463a630c67905cd30d635582e8982b318461a82f91829318617f82f118c1464e3b08250a32315d4361518f86aa1c421afc35f1f821c028b8c4b322e146362b781aaa31710d4080518982be0c042bd8f08a30f0cf437b518580d206a28c1c1e5030e08d28c0d00907fd45fe2eb917d89861c0a8bdc57b1ecd45e632d857b0d9545de2668e56a2eb3d243738f4c811b0f7c04651738a7e05fa8b8c7330ded42de28790b6a2df1b8c342828d0fb21c02325c64b087140ae056902aa2db134472b516b8a7e05f28b4c69b0e1d459e0c38232a2cb057c0ff83110571458e2eb86fea2c305f42a1853f0df1457e25d90fea2bb0794101515b833600ca8acc4210bda031c20051578b3207828aac72b22a719b437a5151834641ea8a7c7450f7d45362e385c10a3d452e25f91209efb15ec165818705f63cc48958f7c90bf1364402885ea29305a414c82bea25312cc1a184c70e320d4437b870f0e22170c89451238686448a04ec09f0139451e0f4825f018e17ec1aa8254a28b0a5c8a1c169057d45062eb8702813b0274019513f8a66088289ec26f227705a40ec5139852e0b0a89bc57b1e8d44d629e90daa26719e41755131898643fa897c4b30de944b60c282dc8f1b1f2c3c651238966448a895c56b035544a62b38e50a24f3f1c381512588620402409c1b71e511e1e3c38812a2471cbc88451218d061c0288fc21f0a7e060288ec57b0c15446e0b4911722331b9c110511782d20b0288ac3a50a3d444e0c382dca2230c74161510f85f63d1a886c6850af61b12885c0690065212e2eb884aa213172437b5107900a1362425c84b0e0544163808fc9026d33de342868d19ed440e1918220888f111c25451018d1a1c0287fc6850e0104be085812ea1fb15940d5481b903621c287dc54302f943e633c82e8a1ef066412750f58a7205f2879c7670f1d436629b90d88f2f42843cb8000968f19dc14b8b46a06f01a481b503f8a4e00ec3aa875320723f640398167207e0ccc0f28312a1af435c03e43138aa2016481f831303293a6e3db823686270a3411b87b90625214621e8e9a908f01a44284117809605fa038c75300e23f643aa814f213a0b4407e84fb0322211c08b4545855e058a230c54508c143c600b8180a1df074c0c050ed835a11540d750e9809a0e3a39dc545009e0e52366c037209113f62d981f2817301e43aa87531daa1cec82c90ad017213f436650e78a2a141433b40f1847e03c23f9c03700aa1fca870c0ed06da0a1a86bc00d0001118602790da872700dc2a580e10c0a0e4c03d445f88c2117a421c84302cd428e1e390a2a1a314c476981f5014941c68388794a0bf074c82f50cf8a6e42aa008c3f10021431e15890c6a19b14d436c859ea163155c01b80db2161431e2978166a18b0ecc82c50c38a620e1a860c555006e038482450bf852e0ba285ec0ed141903c607882829087210c08650b98aae016406f90b1846201ec8288192a15f0f442d250ab87960e42852c5710359411e82c904700f1428602382af02cd427603182d1032942662a18180a1270a5c1a682e8a0fb0cfc7f750738a7205fa831c42d21893a562af8e94a0bf159429c905b835e06b40c0845502fd414e2a28180a0970c7c11250418a8a05fa421c8430f3540fe2a881bf032540de125856b20412146125885096872d0c7585027869e0ba2811c4370c9a040208bc0fd022d404e1b6814a9fef209426e4ff5868a0dba1ccc043073120263d98312882713743de88268733104c404880720163b541cc4fe38c0a3bfa7eec297057d3ef62b781ac9e3b0a7c8314f1b83e2147a78cc49d0946100278bc1b11e253c5625084a707f93c4e269813a9e23157c299860d0b413c3629985a0906b03f441a4f078c323b6277cc22b05053bb629a85610d9e168276ec35106513b4625986f09d8b1dfc7da46cd82221cf2201c6450d9a100a2c1c5230d82160a758c0431da13a6e29683888e7f134c1a7813a81771cfc05d47ff85a21ffa74ac6150b3d39b62b086cf0ee5))) (q (q (ReplayFast.packedGroup 6 0xf2e68e80590a6e00dc07080b91a86023c03d87531daa0f2c1c88a5d002e03b400443cb879620cc6cb480d9a3a00dc07080b91a860ef48618d730fea085c3ad8d6300b206dc03d4801963e283205ccd1d015a101c253808f0942200405c804300da0ff205cc0ad080e129c25084011b0a200401b80dd0106023c23580b9036607440ea87f31ab2367c3aa9039101a352a05cc24100aa34646cb8d4f06ea02e2400cd63100221060dd8d849003358c02a80dd0106023c4008da508d61fcc82891dc88d70eb41db83c1077a365c6cf8d8f0a6e42ac2de80170012210430c846b21a5477604180551ac6353c0a780370fe61d548ee819509f61cf407e8d4aa3bb0b446c248018462155c4004b1f812e2c7a852c4c3026d1fbe3f783869a7f129c2508d1907f534c67e683609a4f35c41dc8d6a9a3301b48524d098f661f8a683cd091a0e036c06e8d189a0f341c06f8d309a13342469380e11a7d44d6090814aa20b0d6c0a550eb818603ea417cd631a9e365c6c28d9b0aba0edc41748658a6600940138325094a157c4324b439686346a84ec5330b451fde0218d2b0fee34f406d8d0e8fef014c03580691a1e35ac6ae8d4d0aba053c1ba80371a8e359407e81bb213a1fdc3d050d786fa0ff284ac37d07f51a7e34f82e8a0f31c5437a5043935a147a3aec75d0b3d3f6e32f86509d97130c882479987a61e62694c5630809345e18d849b0b4e1b7484a409b9d96026a68acfdb03251d7618d849b0eb9340e01d80371a512d0e68b83b11a2920e63aa80768f3311341c64383806e435a189c5ad20a907e66b481678a7a0e4203cc5ad0e21010e03c8d71008621d4687404380f235c4021852503f200d46958313075a343c1df83c1077235a46b78d6b009e354c1c691dd02ce1e741768382862701e46b88043006a34ac0048d0f21ae0c4c6b245258a4a149c6b4804f1aa5160e0b9821e86270bb441f87552072402c1898d691d6235bc2c1854b0a9e35d41f48d6a8b07160c3cc8d768627013c6a9880d1a8d07e602180090a7a14fc028404383f201e46b88009062635a40928123107200cc6878d2b0f3235dc0218875838e3592021c37d1ad60ec468780431a8e410c428483980f235c40aa8d5302ae35740dc81db11a10e1609181250a3641e2189c53d07a60e420fcc0791ae2340c6958009064e048c18d81251ade0e14019815502ae142c28c821f1aa6357402085270aa206e45a1887521d6160441d8839107e40e47ec82ed1da6059c0fc81f723ba44d41e48d0f1ad643043f98312a3bb11346a382b51aed43ae1e08d0e90eb002403c8d71024a048c1c280330a16146418d832702aa087c0ab8d5d0aa2354c0dc8b431ade17641928d7b0dce35dc43a83ad076a15e486d8d6b0756351c163846b056a24ea43acd6f1ae218140aa8d5302ae35740dc8d2b0082340c68781db01c2016443a807b01f602b481f4b439ade34ac6b483bb168617fc2e643859ade01e46b8837b06fa35a41dd83d9132901e66958123024a0e1403c803321d635bc68780e1111a03ec0568d7b024222ec27891db935a0c3625e84af061943ae1c285d90012188418d849b07ae478c3aed1df212901e618d832702aa087c28c80090a6601e42e645d98246049487543859a1e0e140d985d91ad234ac00484a70942476c6b780e1077a1d741e88d6b00b60e642af83fa873314cc1cc85ff203616823aecd0f00120e148ed81b30a661d7425384a10abe158c1fd51db836614cc31083d70b4647466b2856503763572821c7f50eb6435a3ccc6e71af50e162ec8d69006a34ac1938321070a15242af85650ac609446b58d0f0f32474259cc3ad07a20f5c6b590c11add0e162ec8d69006a00242998d2b1a8e410c30685ad23b60eb41e883d71ad635bc687805100b603842e6807b02e605ac3aa8b392016042c1c250439a8e17646b48035001214cc6958d7523ba343c80d91e31ade03841de90c11ad60f442d2904303a635728f1c5330c420f5c2cf51dd80a217660048533009e354c68782ef07aa176403c901b0b3d476e00e801f0a660c9425288658c1a16b42cf88650b45425636f86f4a08701644248ff91a9a11446bc80fd23c20b6c3bb811c8bb3351c68785650ac615846ae85d91ad51e66092812101b2036c06b8d3c8ebb168c03cc61f1af5002682180791ad2013c6a98d0f00120bbe0e08d648013410c6b98d2b00f235a40278d5303f6343c01a81650f321e743ae82ed212a35c41778d6f01c20f0404d800900f50bbe6b88d5302ca1e741768d0f070635ac1dc82eea12b013c84a45d99af217646a6509587aa34ac6b98d5303f6351c18d8327044a0c942de844d1aee0b1c15a8b82a0371b7c6bd438387d6353469e80db23c10bbe8ee816480f334ac6b9904306360c9c1128529070607ec6a98d0f006a425403c832706420c941df83b3077a35c46b58d6f21ea0fa47fc83eb03a6406c6ba8d7905de34f46b28d5d04620b4c5e950959a1e0c6c192816f23b60efc1d98d711ad6158c84a82c2a3b7343c01a8079870e1fd43ad809700f2475e02b8d4c870734ac6b98529208600d418d8327044a478c68783831aca475c5c1816f163e071c0dd8d711aba159484a8ba7070e1fd43ad83d107ae35ac6b7805b01c201e284ac3ad2129475e6a391db02162e9c5d483bf076611b46b888491ad5) (ReplayFast.packedGroup 6 0x35bc29e90a280a700040788009024a01cc00b805320ca02a406c81f5043a0e4a039c055078e059c0398055078e0df400080f1064e0c841288d5d1ade35d402c85250096076c1e683eb0fe22cb2292c0f1024604948328033015203640aa81f507270e4c6a94073878e000402a807302cf0fa46b7407386fa20340258327064201cc12a81e11a3101ce1cb901880ab00041e3852700aa0134039804b01e2354c6b485251a8e1e5c6b2407381e2036406f8d691a7a0fdc6ba854b0c0a21a441d903910ea029a02ac3c706fa2034293800101e20494054906503ea03640b380730f3a0bb403d805900aa03a469d4167801204940b3452780021b3400443c7800200241e385ad01e200240928d6b00b6153c42186cd00f61d54176900b207220fc43a80a9009a14946b48d470b0221442ff8d770dce149a43ac0f1001207d410e80731aa51b3609286cc9087016c09280d9108600d4051484381b2049405180d910850f1e00083c701b235ac02d9065006a210e2a780f10096354c05381f520e201ca420c1f501510f1e00080f1001204941e386cd806a1b323ffcd6b02ae01a48248123024a00d401e803306f635a2366c03b02cf354c10e80a88003059c6b5804300a61fdc0788d710772153c366854f077242cc0008d2e8aa316b4382860f0bf90f1e6938d6b1ae235d42a5904885df1aac232416785de010c036855100d6005c078800907d2059c3ff8d5c82cf0f1c0b347ff9aea340c02180530fee064c3d382ed00f61fce6b883bf1ad1064e2ab81930fe308c469e4551808601ac036805301e20bbc1f485511aea35a46ae8d3d1ae234ac1df90b08aa30f1c3b842ef8642010c035832700da093c01280f10012357469e8d711a5635346b78551006e0f0485c87f31aea1d543a982ed0b5a15a48058fd9107e3ac48538d691af220846bb85230b0217fc2fe87051af503c600480f11a1e0bbc2e0c8751ae10bbe0d9831b093617041778f110da61b3c37a42ef9aea06cc17787991a1e010c3f8806d1ad617043ff85610a660eb4417c6d70b491ffe2aa81b305de1e646878d2b006e010c02987f7208d170668791d10b811fc66ae81bb1ac9170617781b30f32010c00b90730a66009c25384a10b823c442d291e307a20fea2e0c1550a660c9425286dd0ca2147c2e0848521391e66025879885df343c1778d528a5f471416140f181e20022235c0690ffd0f2e10c80a681e306cc18d832501e220bc29f821502fa0b0c297883308d60f2a297c6230a5e1b743f848339086346c68681bd1a210f2e25380f1105e06cc27b801709420f2a417c0f10366129c250886308d620cc6888841105e346a419c0f10366218c23584a7094220cc4178b1e906703c40d9886308d6129c2508833105f20bc1e883fc90c734546858d0d036a3442078c0f901e20484277814b06da348a078c6290366341429f84f7042a012c00b817d03660a0c115828906360c941618d1d108603c442b886306da362a431c1c71a6635046d080db0106015443183ad079a1dbc6ca4863894e128443184049087210c46c4d1d87ae1b742d34d05836634141eb882f1a2b34540e081bb1aa134566af81b71aa934164198b1f9b0607146aa4833838e20ca46ccd83037e357a431c1b306420c940e381bb1ac215c4804806d23a60eaa421c1c703763582420c1c3038e342a419cd1b0382355a417c6230aca42723ffc125024208fc06b47998a7e08740bf452f8c4614cc2e645278636126c2e6853b0de913de10a917280e314bc15a8842801335cc0048d9b024203e403840eb8a821e6205cc3270636049405180a700960882038c4ef02960db46d340099b0a13dc1bd80091a6a01343ff880d1ac6347429380eb1a86015406f80b91ab200ec6a78d4b00e201da406c123024a055c036803289ef13dc3ffc0eb0942129c20383fc89ef02e46ac8d8f0a6213dc06c8d1d077a149c6a587971b09149e0d980eb0172356420384a7094206dc6b98d6300da0f2a27bc407094e363c0758d43017235640048d35064e0c6c25080a720ca07d411080171a3a037c1de8055072606cc0db8d630797215c20043938a6201248278ed281d702e46ac80091a6a04940908d7301d6029c0fa83cb00d60e4c06b8d8f0456090c11f80490a6236946b185571a3a06dc02c8d151da50f2e0048d351ae603ac05c8d59080e0f2c68e80691ac606dc6cb8d1d076e353c3ff8d848797129c25081250242035c12183fa8727002469a804d06f635cc07580a7017235640918125024201ac06b80330bb2090c11f826104b636946b190d91b3e06e430288d88173002469a80b9042635ca05cc04b024a02a2000c1c700010026203808f0172350c1c984f70796358c034800903a211aa27bc3931a3a0eb41de87711b1d0f2e68e88410726347407080b91a86101c04783cb1b3e13dc00481d7217913de02c818500d620ba1e5cd1d01c200dc02c807b0eaa402c1c98eb11b1e1dc423e873a8727347401b80e1017234146ac83cb1b3e0f040e2852709ee358c02c8393207e01ea27bc0b91a86023c092812100d2002411f84f688d708fc03488571a7d0f2e05c8d43011e0f2c6b1821700d2010a1e5cd59101a363c2358d1d036e0f2a235c53706f63474253849b011e128419284a5075a0edc23583910b7a365c7d98017003a158c7fc844d10c5)) (q (ReplayFast.packedGroup 6 0x8bc16e476d81a61db2067c12305323f82064c0cf019143460b982c4a19339dc8c28f24a18b057415f50c38166352a839c55120e606b2860c7b30f0542f605681daa14742f48518b6ea17b0c0c17b8c78a173444c859c311046542c606581f2a1573d2c792822f0fa5429e1138627043d369e1308d0b1b4d428e17c8b44a1433fac1b1509d9f9a0d8a84dc7df06c9425e0598b0ea12b2dec8238b90a113032c0194823904641ce03481daa0e305a4162505da06e04ea828cc6717e6411c5b1504f830e3c92824c1e306511b5e36b8580a08f061c17b8f24a0831344387503f8ffe052a813c32306320c9c6bd501b86460c6416040c9819200ca80cc37f239d405e6c28f1b86460c641614eb18536194241ec29b0cc220f272dc66f058939561ee85b49b4f07a419f85a904aa41f41108157010a01a405c816902e6416c7f085111b4b0a640194da192b60bdc46b4d9f8be217dc1aa812109aa3f9c6cdc33f1fc23fc46cbc29b0a3d363e2f48d8e9b2b08cc16b81329b1f3ad40a54d4f8d52353a6c5c0d5029536161288d7704a9360e191829904b201ac0194d7b9fe23c6c1944d7780d206ba6bac355202d35ce14d83289adf02cc09b4d6b981602cc5884d698a0e140c35a4d2f9a5e0b1a6b1c3291fe207b428f4d6186fe42526afc175044535760c38f2e9ab30c4411a4d57811207ca6aac4d506ae1c4a6a8c5f70a3d353e351851e9a9b1a6c1844d4b898204da6a3c34f0651350e13881691a83149415f4d3f83da16d269dc115098204d269ac297108534ce0d282e69a5f0c8c1134d2b82ba0802693c6950d3a147a68ec7b50fb9346e2ef85e50a3d345e14b90269a2b09c4688c16903c1343626584009a170cfc13081751a0b07a411045e18bc2179c28f45538dc6154a3b7c0610edd340e02d90c4986b0d4461a4b39867e445a2a2c0450a8921a602090c2852b054c14a46438dca190a3a0c1530e811eb60a987ac83cf05440f3485184b621a22a5c4c30e010f2e1a0854a878f13441e340f781ee0f2a023c04710a12c7e29c90ee9023019440847ff89a61ffa0c9c53f032520361be880c91b3013c8204875867a45c2427c06d109d14ae027852a87370d2c72b839b0e1d21a61aa85f7033a16a2279c4f3084d21961a086750585210e0cc907a908312fc880483f898e422241dc32f06b920be25891a8903f130c7e58fc7026a0b5438047ff86a6035409d47f3897613723f8c29909e91e8e3928e568f2f12e441b475d9caa04d216ccfc70dfe0b643e94755863e0c5413782208d9b0bdc1b24697826e43cc073463f897a1b8c26f8553104a173c7e58e5f015a04da302c4dd0bb71f3c38045d9869a43da2c0c4d506ae1c3a2a8c34f05c9152e33686f28a4f17a475a452586460c5c0b4822089eb094412a80852215129e19f91030581114e19f81692206445a1e3c5f50d2e1c2a1cec06920d50e6625784de872717bc28f43858ea204da0fcc69721bd076e1ab8e5a8327012c10e818282cf14ec18940ef8ac220ba02ac123024a015203fc4630d6501ce33586f480030004687405380d2035a004c02720b90006029800101e200240b38d6b032603bc6b7807f00e635d40ed804303f20e4a0edc05302ce03bc25384a120ca03a41fe4073801201fc03980ef1ade014c0b38d6b0326016c07881250aaa430482490591a56036406f87f90bb6028469e90391ad208748688d5280ff00dc3668d2a80e703bc6b7800900a6059c6b58193000203c41ea8d69007a01cc2b083930bb101ce0778167094e12841cc807307f6009401380090636126c2d681db1ca101ce00083990dae01fc1ea8d69007a03bc004805302ce35ac0c9805b01e2129c250838500e601ec3a98fd91daa0e746ae83fd00a603c40b380091ad6064c0778073078e35d42aa87fe878f0494090824b01d2035a039cd6f1ad6016c25384a10242036406f8d3d20de0fec115824b00e635721ccc0ef02ce129c25083fb01e2059c6b5800900a6064c0778d6f00020f546b4803d07260e646bc855900fe412409080d901be34f4125906e87330e646bc43939af20e4c06f8d3d00d20e666ae881f1a990e4e8648d7880ff00041ea8d69007a03bc6b7800900a6059c6b5819300b614cc07883270636010c3fb8d2b004e009403d8b390eaa1d4c6ba900b1fb216b42af84f5070e147c1cc821f0a5a074c6bb8d651aba191403f8d7883f3157c6bd81db894e12842a880d307f903be00083d70012059c0008621094e1284277842701ea03bc02188650809064e1d683b303f1059e0ed83ad02ce01ac69e837d00a620346ae8059000203c400488651aea064c11887a3212e0e4c3fb863f1a550e4e1d6837d101a04948728d69077a35bc3108d17015208740ec41db82ce01ac69e837d00a620346ae8059000203c400483d110ca35d485881931a561e9c36682ed00f60364832416786fa014c4068d5d00b200042b180f10012048c092804300661b3487281551ad2354c298816700fa1d5481c88411da5059e29983ad077a35bc310875c80a700040048017008601346b4805307660ef46b58d6f0ac6406c8f14053802e010c6a3804b1aa601346b4803501e235948eb805321361e72039c55d08a5014e29890a0800300240008053075a176c3f9405380a635c202ac155009600ca029c001078e015402980091ad2) (q (ReplayFast.packedGroup 6 0xb5c0b4825b058a08843738ea71ea10b5e0e480790df60364851913506ca1f843a482d70e6e3d440a583531fc213dc162865319b6319c66e910d16c513de1a0817309ee0af437942d7a26a07a41a085c904c2342c110907d02aa05cc0a583531fc20a6c6d380a3005a17820e4c07905ae072285cc68522c540c62e490de85af0d040b482bf0516319c16b8bf306ca1f7419887c91f8e1b8c66e87d30d0a20d611786fe839343f485180790df603649058c6721460d943ef877f0fba3f1c7e5883522e6072241acc0b0d0a0cc48fb41c9a1460d943ef877f0fba1f247e38341066248440e482bf058a0a2c33a91130d0a47f467541c982ba428c1b287dd1f8e21043f187ab0fbe1dfc90881870396072403a90b901be484c1098e9f1e4a4024895918d1e8640c441a8eb8a42738b472186311c7d48465b7868523ef47dc09650fda14601e437d80d921fa482e39b9212a1fb428c04785c921fa319c5f9836502ba1f8c3d590b901b62d8c0c381c8a1731f745b190b919b9480e46c82c496d71f743ef87d30f620a2c5b552018b9e1bf2885d09d22e543de0b48271044543163ef8087865e0d8a03cc08700f2337c38a9014a16317dc2f88d9a80f3021c03c9095852e41ce336904f86820b0a6d0c3510d360ba203cc07919bd363e0f2809706620d8c7df87df09561ec437c85b7040501e61a080870cda1c541e586f5092a36846c782c5058614fc18e80790b99363e06c80870e2a363a6d0c0870e2a0f2c2e185cb0cda0d0437a8495058a0b0c0aa8169042a0c7438781f9231a246c4ad8da1209e235a82ec66f208705c41624e8983e23952741c5cf0471367e1ee85ef0b6935d60598e8098133f2c05982459b2a124409b4087810e302466f8297068203640a5834d02421544194824503b530260438297240221946ba920b01b2302414b834102960d440908eb50652076c2d990b09aeb48040438cdf181203640a58341052e154475a81db2286211a604c0d91aea1cdc0a58351052e0d0409085510652076c0c281e3015a0cc41b187dd0fbe1ed43bf87b1045a08cc6044d758e6e03640a5835106820a5c090855109aa3fc419482e90ade07b48398b391acb1ba47f391c48d8b3f9c72841cf8df2194c3624087810e3a9c0e74b6ba18a07f2428c16f057d0b5e17c8cdc839f0d94064c0c90fbd058e37382c281931dfc11687b10682480c5d68675012e0b5a043d201010e032480a8cde81931cdc0f4833f01b2073c06490a310a23fa488d852502b60a6c2e186e70b96147c868802d0145032639b8355019e0cfc06c8d6502963f847f8829b19b603240b188510a4a170c2e590428193135419f83551fe2033c33a84b521a20b147f380c902ea367c6ba41cf8e6e0d54067833f01b2096c85191351fc23fc466d81630cea12d486882c509ee1be20b1ccdd06620d943ef877f0fc61eac0f480d916c626b4666857b096204b4095808f039e058c0a541cf867e48420b1c15d02e60af439d81cf0192036c744843d1d05021e900816301b20a14043833121423adc7a8882305f22efc4178cea90472e444178c6e8f332ef44178ce8845b12d4901408797e61e6419883630fc61d2c3ef877f0fba021c41182f9172220bc8d481e5045a31ba411cbbf105e46a40f28ceb045b123411640878e6e03641428d67029613541ab8b6b1046021c5c8882f03ca08b46374c0986822dec04b882f17fa19d416bc6f9058a16dc69540878682021a116d05d0fa5021e0ec8f251aca359c06c816f05ae38b405080a5010e39dc194822d21b10b5e7928d672216376407086090b9e3ae416b90aa96d730245de81e5105e1f4c82e8ce88f330cc41b187df0efe1f741a0873701b20a148518d670296403c7928b6b212a025c41791a91c5a43dc33a82c50f3212ac37c50f797fa061c6374b6b96622c940f2882f0fa62dac82ec28b10c9403e1ab84d51045058e9008cdf01b2052c87b81690366403c75a858109aa0d5c82e86791d6e058c753ccdd05f2319a0b1c33106ba1f743ef877f17e6319c66689a7135612c40968f33031a1f2478581f5054a024404a81630f2a1ce414882df01fa3a9a87bd00f01b243da909c2871ea14846113920f8dce0b12807c33106c61f7c3bf900f02d2483c09684b1199a19d4162520f82d2023c83886e721fb0cfc113905186460afa807c0d921460a1c8078cdd16c641442bd90fd1e8d48362f490f2a3a703648e9520b978233b4904c4b11f7d481e0a581210aa20d3c19482e90ade07b400481aca40b1c5c80a5203999a20bc5d6520181b247fc0a5852719bd47fe38b8cdea3fb12c40965131a2622a2a85cc685217147ee5f680b315d147e659880b3151547de2448700a3eb0e841ff47f1863a0c8c3f851f3a1f2152a8f8c551029547be2cc8634a3db0a6489251eb83fa47a60ae82c4a3cf056c6d251e58bd63ad28f1cb45103e2a2a815d17d205642928eec0d9207d475e18e82bea3a744d422a51d1815a3c4a8e7c1ed065136567e587b51b2a1f4a8b9c4c31add0b6616c8234a2e30c7418a82c28fcf207c3f351178d364102885c57503bd44063dc8238a12f425c60450f7850e428c7a84e5b82ea396a879c4d10e2143be2cc827ea1cb04ec844c0d121113f3608a84c106ba3f3409a50b98f921ed40c382f72171437e1388524a1b30a2c3e9422f8622) (ReplayFast.packedGroup 6 0x61463047998166079419b80970f3233f467684b1105e20b43be87830f6a1ecc11b860304051e668b9878b0efe484c3cc4c0998122c4458981c9161e2b343be8fc7217130260f2833718121df44178799242633b2166c731059a0dbc13c81e5066e025c932877d0f063f2c3da87670f6607f457a80b322e608cc07181b716e10b361a280d9014e079419b809724be47e4932877d0f6a08cc6048b13159a1b8c16687d298133f2c604917318f549964178ccca3f302cc6b58b13159a072437182fb0efa47e43e98279059e387a930d2590cea19b448c891b17fa4984931c71b226e45b2930c82f0efa3f1c6058aaf181a152c33c868517b21e7e14b879ea4bf0d9c716525b8696483292cc0531759493e2b786b08e9b1d344384c35852e30d269ccd3900f9492e0c281d8a193061c17d90c8a4930d2c9244dd5812e2f026e2cdd31b8a070c6ea52498e4a48326dbc0e11b6d491604b8e16a47713547f3523183ba157c922522d8d124876214875d89821d728ebc1e904b6088289bc5ef24594466837801720cd235680484049027235477d88131bc1235646a81bf038a3ba2887c5890c6d41262698fe69e230c8c15e82209ba3160475a84d50ace1b12029c0531b3701e46464d41890a109a46bd20f0441014e029833f04da235c1b78169241e05a419f8d4091af05a48eb48d59b8e06e46e84833872a1cec026821e80a70cfc029834704ba0dbc38d80cf03d204fc824883311ae23545b88a8b1f921db412a856b0be6471416182c5064a05d46cd483380a6097490e805303d2097419f834706de412409f871b0e621cb406780d910663c440ad829b221e15ac0d78021004e496c18980a320f9443e12e81e9068e397c6c285110ed9412619f817322324342788c1e90b524124788910f1f9233fc89b8cfc9e230cfc76c8f1102ea0882824cd0f1f922c4417d8acc9a1f33fc17d8c7a906707a419f8329000216dc11081751066412468748338b523b644194d298ad617f2029c13f16c6014c1a5871b245634a4633921702ae26b4917c4d10e221c3c2f78d4e9a53014c38d833f06960dbc13982cb242a48ac694923717e6336c0c38cdd05f615ec798522d8bea4712915c33f0ce6172c379405395ea014c1398bf319be487e9098cdaa093159491d4e738aca1682694c66d079631de10a82c480a7014c57a478f843a0b02029cd292456014c9168b3080a734a4915833f1ce61cb41b48c77052e014c60689d913b633fc67e80b30af6485c92781ad245e01a4160921f2491014e14b833f01b2485c0c28bf3016645cc029878f0f724122917c673067e47142d08d71239d48ae19f87311ce70dbc1a28c669a5303647398b3116e245cc261879110e248bc46a88d7067e1cc42e48da706de1bcc8c38b6f063e1994339849509321a1411082250dfa05cc2e790671a5139ce1658e73030a1dec0d5912b231a46142b2924b016648c2880c7310b9218d2739c2cb1ce6496492f910105f61a147a78ecb212e15ec7a3856124561ac292fcc0d247a33fa880ccfb1816061c8805259867e19b4396911106dd39ce165833f01b21cc42e48da70dee0dbc379849509320c7c3328673044208940aa81730146419c0168e7318160bec694884d24b23d3a694c6350b6a34a428f4e738596061c739525d869e052a6f2cf4f1bca071c7b251d7867e475a91fc3a307fd45368a691fb9caa147a739ce73247e3c9492e8075038e47ec2cb8f2898e731e43418c72a21f2c3c5668b110af6443a6bbcd7703b537fe1d88dfea4b7005c010833f02ea496a92ec1871ba10b5e16b8de6a4b7028c10f52598d0a303292bc297249e06b292acf29038e37426dacdb51c2e038473c5253892a12642025049a09208ca916d22d16d948ee91d85a0a4a318ac30a83fea4770cfc91d52499b6a492473b4d0f8b82343a927c56f05d149366da8dad01ba377a925cdb5219249260e38e7aa48f162c28f52458ac21c4a921cebd20de0892920c6851d9548fe8fc80b31ad62b3491ec18705f63c928e9c4cb07f536e68e98dd69b6736cc6db81c31b7148ee0ba8535058135166a28d2301b634da91cc84703b548c68d59230a46f168476c85610e1948d620685790c1131de63b8bd8a46710e4254439389a20f1c1c98710a4632f646018c0d155e423e2608841022a423a63bcc77159a484c63d522f96622db4545922da4262dc2915c5070b4148a684482990651489e0f68e54a1cb134c87252259e66375c0e08ef0a447173c38852218cf21bf290fc1750b41440605991730bae44043c7521d81b2115490dc0010fee34f62db80b880a704940298d3ca4330d141725217852e0b927e4c1e9049e16a405685cf1f92429290ad12b231a1c32909c5d722e63f267e4917ca1630d5485852118d361602905c4bf2281481e1a98fe0a3fb132c1a886ab221947de1a8920ca3a7373c0dc8e0ea2c70d5c38e920ca2631aac389510d8bd21c4a87ecb6f22622d1286fc7b30f1d3a9e12c81d104a903263ee836480f301e419880c906c5072654e882f15fd01e68ee81c90cda41c40e48da700f2036414390951d4d428e1a091389d4f319c5b18bf305ee061c66d8f250bae44ac7a54da78b921ca41e54d0b8fbe13de3bf812a85af38f406d8e80839307248e9834103920a5c15f8169058619cc33280d9240d07260e481e90682))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc3bf87b10f7604a4946c2ab03f94a2e0cc8e24a5131f7441d5193869a066413192890f2221c42a5917d0cf2173c8c9528984c642940569285a50a1762943c0d92209445e1a89116a50b0c8c42151e38c9a478a218c1e504661eec0c2828b0aa110be14e8842848f10c421782a28113091c04443118efa1e0c3e987b306220a9c0fe52838cf244b2940c721202949fe08181070e8d49f60d1824ea4ef0a74194527583d23fbc110804b0a720602892c29d224949868fc9260a10b057c71e90851e09499e7e58fc718c20c8c8155265897e1bf2930c47f19d9496629c82229cdf070473751cd88fe2ff23f4d1cd0fd147e619a84b1021604aa8f2c84108ea310a829c30118f11f1675a824303b51e360279052856f1e043e282b685bf045426082df0f1a04d28f1c01b054543f6134834706dd43068608c1905fa3152860c2f305ee309a85cc2fd1ea140761a3825d06dd405e7fe82ba9d0b35141944e3f844a088402590989bab00ac00e80a29aa3012c15f4d378e2e479267fccff18e631ea67fccf319fe1a2467a4cf38d0a1a346794d0f812e2e7a4edd0c10fb9208e71f8deb01b63a123b1c32f03fd07be1a9901c839317c46a84163880a0e84213405381b2014c93a814a80f30d0400f852e80a701e4029808d8e364052029c079039234d403c834706820724131836f027e014c06c87630b6e1b9c00082c91fe2410c0f7808d13b64984161408d81b2014c03c834103920d1c09f826306de1d8c37382c9208607bc2db80011fe21bb40b183230532208c046416380f20d040e48347027e098c1b781630ec5208e460895b211e49da0f7c2630b6e00041a391f903de208c0528d730626093a3b1ccdf00a613f43b14823805a007c050476380a62eb406c8053014e1d944118e2c8393014c03c8341068e0724687829724fa1d8c16186730dce34da6c1c4c3026934de27e85cd1a6e41323b1c05309fa1d8a687c297022d1d8e02980d9014e1d8c716836d1c851d8e06c8053014e0d040e4829710ca04fc03c83470ec60db43fb8dad0652078c92c833724ca1df43c192670f6607040fe476386820a5c1a3836f230e126c11e9216839342e402980d903920db43b18b711baa343c46ac0a71c591d8e0e4836d24fa01e41a387630dce014c03c82c50a7e173428685ad202d1d8e0e4836d217204fc3b2805301b2029c27e8e2d0ec6208e932877d15ea207c6334765868219d425a86f88ec72e4459282fb177d072685c813f2502014c06c80a709fa07245b88d0f1c85072602984fd01b2029c75b927f039216dc72192650efa1e0c3d982010382478a0e4c05301b2029c27e927f00f20d1c1a0836f230e125424c849b1c86014c27e80d9014e3adc19b926503921df43c18fc70f661d8c0f181fd038243f23b1c3411fe21bcc75b8329057a19cc33280790ec63a2446a80ad019a08fc072840707f635846c191c500a20e8c1c64763a49a230440f895a83931d8c3b2877f0392207c411528180a6036405384fd1b6149fe5c88b25177e0bec72150b98e5a014c1a0866d0dea13f492c84ab079642e43c191a8a17316dc85c527d80f249ee1a38731068209a41b75279883216241d183d8a4ef27242658fe691ab235412c52758ffe01e2939c1bd1bad49c691b926f8a7214d4162526d8b9e02b41295181a302094a28ac5150a1a1ad28c7d18f0e1a1334935c56f0d691c0e7ea8702a4d305640ab8250a4cf2dc46308a8aa4c30c8c14c808ca4bf1334389515b838a37620bfc2bf123605fa046c76d049e02348ad474d8e9a1c0a926c5f30bf2147a8fcd1f323f1488e7e3917ca3f30d1c19c80a503de09528f9c04b058907be19181ef10a202828f5c255049e15ac0d75079868219b483c44fd812e2eb2044c08909f936d69268db501b6037c71951e9814e38f28b4c77f2351206e40d8458a22b3f0404350d98f6a08cc0c282e49b3705540ad82c09b1f10041ff83dd22291a7e1a7869e9a8f26a44d68032822f246c08b82be98c33f1c8f94bbd86a245a248dc2bf0a860b0a3d7c67908c90b3614b8d4680f30d04166805301b2246c03c8d9b177a0a14630809703ca1ebc16181e5012e0cdc06c80a71a5a4362630c91b18c12ef61a0871718c20cdc04b81e50f5e0b0c1458d8f0fa61b8c655407980f2246e1a082cd17e6366c38d891b066e025c0f287af05860a2c3e986e319bd246e6cd891b17e6014c5de871b1782484c877c13f1539366e0298bf306820b3475b86f30b6e366c5d650c19f8e152a85cc7b323d2080248dc341059a1cc475b86f30b6e246c92c8d9b866e025c0f292651a574304101491b859a0d0439886f5092a3adc0298b7b012e49943be87831f961ecc09f891b181a17a43d1491b859a0d0439886f50de616dc0298b7b1236246424c84950b8a2abc2618137015a366c69582c09b370c7414d836f1a3618a420042d98f6a0b620c7c18f031a453a41acfc70f9220d43e94cfd83ca07f237fc6790dfd1ebe19b87af23d50b361668d9a80f301e45f24c6180a601e45cf4c098c7243bc31946618cde198468d48bf8d5642fa166c13f24b249841668c09117e23049314c098e360d2c0f2867501661e643be92648f333f2c3da8137046e12dc91142cda4b249840f286750cda0ce402982cd18120a5c1a2879916260724587877d0bae3f1c3da82350dfe) (ReplayFast.packedGroup 6 0x2fb46338cdd06ba1f7c3f0877f0e923a6c947835709aa076c25a89ad02423fc436386530df2085410585c30b960ca412384a907e6355432692310a3d4a3e3448ca69edb0cd438a80731ed920265f98809066a0d5c0908ff12142337474d89ad05fe12d41ae87dd0fc21ed43a48e8324b61be4930c5c30b96353a92dc65324b53a0e0ed80ad1d0537461ab81211fe2374437b525b8cf21b1a925d21f19193a0e6aa8e8305d5487e101834b014a1c6c5b191e5867609b41b74dd18b8637428eec4d10a3e353c2fa87129d07061474151d18e420dba101c20319bd193e32784350545080e1018b62a1df172471f86f298130cc41ae868513b5080e877820320692fb65f68c27181230625f6d1d118122fb28e8cca905ea31528e6c29f05cd1d6624a875899e7096c0cc834d0b5131ce6798c72a1370bc484d42038ffe080a8b7c2a1065144c628d80310545442e014801b014543be10180a5027e43bc1a38053221630e412d833515ea33743d08c66a25b3f2c7e3902aa217464c57a50ef84b60cec1a38c78a18b192494842038406337a673c32d1539080e5f98ce7014a014c10191731f961f7487790c522e63f2c3ee833519ba2a7464650efa2e61e2c3bf8053243e17243989187096a438e74d8c388407080c57a4ce799ce10c2862cc2719d30cc41b14ce7814a080c5f9833519ce32348858af499cf0d0c39680731d361df47e5917315e906461468190823f194c363411ba3f2405c669400b823e002c08d420399be04fc101805318720cd464683630fba1f7c7e3877f23f23374666914b194f11b4669420399d204fc029820318f63124655833105e2329c1ae420399d2339c101501788da3332673c05306620d8c3ee87df1f8e339c8f28c1899cf1dfc8fc8fc708fe31bc420847519cd34763bf91f899d3337c5f9834f027e014c80b8729191a431426790e3015a11b40c28ce9188a0cc42eb83631a3a08e2674c32d06c61f743ef87b50efe08e42eb91f919d1405e80b80a4a18b014c8628c4518860cc47e1920aa18b0cb41b187dd1f8e336c9058cd2a02f04fc1a1805300e6323461c9003865a3db61b187df0efe3a6e8fc8ccc9afb05ac0f04d4987da3c4a653c7df0efe4982039c4b500e531e6396836e981b042c80b4b0f853a0ba20c8c6e30d0a20d2052c0d9014a06440468b0e978316dc3034191814a06448ee4a9d85fe0d820c8c1911782014c5c28335164a029419e834704c630345c8813f05b22a743968bbf0f431a143d04c0d9782464c8774c0985e20be46234bed85fe31e212ccfcb1f8e42948be80ad04b106460c880d9161f2c3c0a542598b9e0962587c7ff01491e8617a828d0986152c765916f10da02b40f187cb225a093a0c8cb6301b2029458780a7027e098c04b872d00a638b40c88c3919ba0bd4633419184c638b438d8191157a464c6244191833238a4165822b1c36042c08382b3055e38e471186e70a5638dc71785291b5a01640c887a120160e2a5f2c6450d612c3e052833d05b22d8a46ac5b7230d0b661a39002814b2eb405280d905b2052a3d9c6690de11bfe1a8913085b30b6439880a517e6014c92d8c3903ca1ecc3c58af522e6337a16cc05305b230e232cc1a105d50b6616c8bf28caf195c32c850085b3029437f871b0696134438885cf05b202cc57a46ff99be079405287b30f6e1e2c435833722e62c3c2eb8235030a1bfc8d4848922811bfe371877d0fa60a2c1468acd068a1bfc17340a5814a2eb2116c3630fba1f7c7e3877f2282122409640e3880e16dc60440a5814a04fc1168be501c60c4460640e380a62f3446a82ff05e2302c5ec847f17fa20bc1a791d101c51e0e18b82e881c7025c3c1876701ca038c3c0880f00a62f3423f8bfd021612c4242847517da300c1de84290881235641d87dd0fbe3f1c3bf882f17fa11fc2368c0b2296300a116c22d08611a7e33586f08863014c61c43118e2e149a16cc1e50f663a6a116c20303ca1ecc8624203827e3232052c2d9027e0364142805306222cec6228053179a309c04b80a50862306417c8c470e2a3ad42e790bd03ca025c19b80530d3e08dc417822d0f6e31043d8866b040616dc3784431866e076c056869f235212341b187dd0fbe1ed421840a583ca0364716883b0fba1ed4052431185b204fc06c828506222f94653809701b22352653c2ff05e2302c5ec88098e2a48423d9c0970efe4a3c24691a886230b6409f80d9050a0c4234fc1e5012e0cdc3be87830f6a1d9c3d980e503fa080c301815d249608e2188c1e5012e0cdc06c869f10121e0c3d981fd055e0c42404c097066e46a4094848d10111a7e0f283371ace38b494787b70fbe0d8c5a880a583b602b405282330096492a16cc13f00a60b646138c4518922f3419b83631f7e1f742448fc722810b6609f8d490e6e0ccc16c8be506c61f7c3bf882f23990b6604b833303ca0b648d48489091a4a3c43587df06c6329c8a08caa85b31df43bf8fc70fbe0d8c6538cab0bae1b8c90582d90fa6327c62a828b0d3d352619980d9050a025c6a48be51ea20d8c17f87df18161dfc417812917fa0acc3358f6c9a93036414281e51a92079404b8333235204a42468f5110130abc154880903f9352604b8d7c86233a7c6a483109afb35f41888f50a3d303648f4431186660c42949c56105d54a4625a8676a51f)) (q (ReplayFast.packedGroup 6 0x8123c4c7890269081625e820502693b7604b89f69cdf0a5c76e4dcd971a46e45224dc5897213720dccdcd1dd639bc0dc81c51b893bae6e681c7037a3712737cdc9037e3baa6e6cdcd1cde06d40e08dc49b9b3c2477781bb1b9948e62058a0ca453048419f8ff1040e05cc9145211867e013469751ed82ea14d425351e3866204b2860d0b924aa3c9285cd0b91bc206f46ec50b9837e06ec7a350ab9f7e2e9a84bc299020141d629f82c4a0a701a490b50419fe236966d28328a05712641fd4f618afe1b2a3afcf611bbe3c9c7ae8f450d7e1d7a80fc4bd026d3f4625e8fd09fbf0c0c17b8ad089230cbc0f2808709223aba7eaca8515be0bec5624a9395260be455044918fba12443e94f7d88162faa7b3c8310e9e0d92798c13701933f2c0644f2fa3da4222752c80509c13a7625c84589d37146c28886b49d333f1c7e581e904be0d348154e879faa452a741c51b0a1219da34fc4b50d3d235624d88d501e139d60af8f049cd70e942324e41896a399c37a42b782160adc8fc4dcb9db2157c83a4db3828a02945354d778cb6496a37ec5d709860a34371820303ca21ac3c586fc8f8b0cf47fa47998332031c12746fd8f6e1bf4855823485130d448794009a462002428f421181b6392208dd0c1168a2cec1788b50814b03643e2814b014a06cc108811b1d6a0d5c14492390f3135ae84c81810a7e1bca3cccf2f1ea206cc0da81bd1e0a23047b3428982363ad42c0856706ae048405281b30f8a08440298289242243046bb834313923f7c3cc8c459e4a4a5c77947998f3242e40fc495b86760d2c1b748c18a7248da3e2c21102360d2c144833b06dd1e6628291cf23c6060235bc0290046035a108c8c1014a06cc144811b01b21e64108821512b6014c1a591870de6125425a85430d6e1c3a3ccc0d90f8a1e640a5486385fa0c04654479982360d2c82087c502360d2c14480a504ba23040298db30f32218c2b390f290c7046c0d9834b242a499c19d88631cae173c6228d6b05e6414a431c495099a40cc37a479982360a2412e80a503660d2c6d9921511820cec93387c500a6036491884d11cae173c2b385ef10c6126c62287990de6172c10583291d06407a3ccc4b51d361df406c9119015a029402986530dde089c0f18e411b960bcc3cc8bd89c8302940d9921500a63a647358e40988b06cc6228c19188e3df45e64e6b9d36042c3be879917f9390655e8acd248e2bfa6d9c11b014a06cc14486a911821f1412e92671c82036473580531b6635aa431d18710c616dc0788ff09ad739d484b8d6b0af63c24737cf31036e37b2735c6a90d460cec1a592312232134472b85ef1cd6089c2e592610013002401680d69cd70c8c172486390c61b12720c0a50366014c06c81ad0042005c03480a31c8236ce6d98d6b06022af40598bcc9b6736cc0e38e6e9c8339ac84b8d6b0af6390406d8dec9cd739ac74381c51b651f1605281b30236036409f87c5050d3a6674e8ea503723a6273ace751cd606e474350b9803e0602460c11b01b202940d988c112b70a1c3e2814a91830a2419d811b069602940d98053217227244608215040e06048c386f30036126c32f893985460ca2460c11b06964104144833b02360d2c05281b31392097409f90b9242a014c33c869310c63fc446089390725230608d825700a623041c9493992720bcc4ad49c98b9626b633486f29183230449c895b135a272285cd117023513f618a86f48513029485c805309fa430406c81b305123d4294bc1b71bb113f685c80d909fa052a94ace291b5a06fc71a44fd8236484485c80d9014a06cc144805309fa029c7168c8d06060bf4623526786960cf491b85350a661bca85cc11b06960cf41b7811b01b242e4052524b86023c2285cc1b3202a0a0a6acc16f03b1343e32682a2935b0a3416f412f866a04ba218c15f16a104be258812e845b061c17d8d592225046e66f8431045a03640a587ff045a336c646832d06c61f743ef8fc70efe2fcc905811a845b08b419d901d027e336c4d68af48f430cd43d049ada4262fca34bc0b30d2d08b60298d0f135a31145c2832f06b6014c06c814b012e08b43ff8bcca10b0d3493349ad9a1e26b406c835b051242e40524d0f886226b402980d9014a492c1448b9f1a1e4212925cbad135a02940af8053067a4a3c06c809724954a3e87d916b0de5492e0538e2698f30cf41a28c78a48f0a3492d521f867a01ca4d6c1b3135944c61188f2e85770cb415d50ab85b604d241ac32d065e2e12156c6e3106901be1d3806e848f0cb41b1420383ca0ccc3dd41ff815a0ffa0b1c4cb02c634320f7c7b10f760ab40ff40a596c6487c06c814b014a080c12381e904b607ba801c3430cbe1bd27efc3431fe13a0e8988d6786860ca24d6c203202a091e5b180a50686091a3f4c2f10fd1091e90f80d9048e052a404c591248d091e9258247040602940298c3917e60cc4801871506c61f743ef877f1d36337417f8809201e319c146928f1ace3f7c855480985fe0cc41b187df0efe26b474d87e10e921f743da88091d05400e6e884b520054a462cc81dea4b70cd492d4247a43e0364123814aa4b730348fc52318056009406b4f6d86a213448ee85ef0e2520261ab81211fe2498425a925b0df115de2ea85770c11091e0298c390406029490f8053066a492c404900f1eda) (ReplayFast.packedGroup 6 0x1c5c1668845014e34646da9040859b0d040908fe70df219cc3328d6520aa056486082cd07e9233e269808908020ffc31b84990ac60d0437c8673215d21366b286f88cc30cdc104c4bb1cc904e67b384e08113082430787650e6204e425782090c3a18540448d11108e4304307833f11a6173c38b84d70296032c0688485119e1984868884c919f21dc467840b0aa6238a09cc4d70e2e082430785e50bbe0fe4044833f0c3a234c30a8d11108e43041fb861b0296048409c8d65242e43443af909716b2495c74d8ee311bd234e0aa90aa919b183c3b2484da3ce0b0a1fac8dd11a623341fa88e081131ca439880888ebf0f6439d92b10729022626b814b0e2e0d0410480890c3a186c30a812102720b346b99037109a077c15284af0ebe11cc5dc4da580d23f52104c4d704122846398814a90030c8c14b8d848413082423f820921ee04e406880d504123cbc81884d31ac236947ea90c124522d6427088251f8e1c5c05683a308da2004508522988fa0822853c15502b2429a87bc6250ec940c631387649b4b3f7c6d281e09e5f082430f87649d13028c0b991031aa136960b78f2e96cf29bc9198a70859b048416643a38b921d92104c2090e6a135c0a5813904120e8c6d2863116ce134c6b092289b4b08241d1833f1b4a189451680cb067e05cc051822506461b6c1614da5827208241d186df0c6e2d9c2698d6101a2032c09081551b490826398820896830b1c8608e888413135c0a583a30412098413886310c5a1c5c19f84d301a204e46b09229095e0afc7ea81b9052e2d02104c4d702960e8c26b87170b920cfc104812109a6032c0688139090e40c431b83eb253e425c05190690a12144492b90f720b6485a94fc33f02e6434478882bea4af0e0428d851124731ac42325031890e413c19f812102723fc426985c90c5647b46b0800521ca40c442850ab82b2088282bc4ad1911284650a8a17229628421d1c72907453ef604b91b08ebf1d7c8608b589aaf16dc00043a38e620d0410483a32566135c053814b09a6355c3188d61254a425a6abc73109ae0e8c0a5813901a20354090834104123ef431581df03c205bc84b85110a2e40846ab9056a12f052c09081391fe24394243904f886a425a7dec731095e082438b8fbd143a0cdc538929f14a53ef605384af0e623ef427088270efe46ec418874f1c663a84093836317313ef620590ab19010e8e10483a30c5618c420384d70e6212bc0a580d501a2135c0a58139015a3ef47ea9041a18228327ead25723093ef6270882b0ece2004073882d00ea2e9a248c4ad14cd0e8e39883a304124acc39880ad09ae12bc053814b02420354068904100a205e400286370dda1b9c077904f1f7a0a2c8608b5910021242002c0050b4a158c59140ef890e3f542659254800b121c7ea84cb24de0fec077800496b348e45ac52b38ee20e34958c54105893c9e7a28ddf03763c9a919d1c31491345629a853905810fd625691c2841308242cd8d15090a0fd28dfc6850d1a328a1fac4190412166c8df847307ea09e438b834107b22c8c9198851095e0a5c5dc51bf890a46fa94fc4bb1d5d46fe1d0820907ea09e438b84d7253e12bc5dcd1bf0976137441288311f8e1d3c95891c3108232440438bb8a56312ec62792af86623aba8dfd2af237e4ac417c8bc71f7e29f28dfca5b237e46e45d252b186ca1f9440284dd09723362957cc5b14a23efc5cb529f86820a5c15f81d123e147ce8d48aa287eb1064104859b07ea0f6431b91f3255d48461a283470ef50fd620c82090b3618dc1f883f5074216dc00083410dda1b9c95851f382de0782824c04f24213a268ea8a90841347cc19f8e890832082459185c90df219cc824839507b1412619f85c908322c8c37c86650ce618b42c48f1120ce0cfc112907d063e0c9c0f68d6320920022788c33f1e2148ce1a092af0df219cc1ca51f39d12106426b87312083052c1a084d3019603440bf8d6123cd3a26104841920820cfc0b98e89253e0f62820c4d70412106474483d9009e1cc40a580d5058a09fc37386369d13082420c8b230c3e16248208e8920554106591801909a63ec4815c01d003e362e1a091c50df12c8e24a902a94ff2c6c5948b23211e29fa1d1c4d71b1609fa104d2b30c4e0e841d1806b07ea0fc41be84d704110b1e25d860484130db40a581210272035406583411fe209fc91482092082479c0f691c5058d08261a08ff100364ad4028820923e61ba491952b586820134908822703da47125b3c6db05892d065b48b6723862d02959c3a107ea0fc420c834107a218dc2db86ed0dce0004958c2c3053248ca957c5c5072948ce14d92328923280c504849114014ab60aa815703b94aae19892a99cc613827efc1551fbd4a9e3b882c4a54b05bc02852a3a3aa2292950c8310e9e0d9456a4a8594fe2a142488a80945b088c110906906463542511ca231a7628b2225c3312105006600c801701ad111e2258446900320048d8529f809a41448534d63867e358a94ec7a5087d4a6e8ea8a83218237647a38f4507822a1a94ccb4d05f6313a94bc351242d1e163c28362a4cf316469d8ca2a4b7356489d80a8a4ab00141fd4fdf82ae07627eac3f108be121a6d2c33f041e05cc6d24a839faa3f7c54782f915053c261a886a323993bbe1f0845f074e02e40214eeb822a))) (q (q (ReplayFast.packedGroup 6 0x1fc614d924d0fe1181e303874b105529fe17f813894473a943f249c98e5a487a46fc58b0c6d233e394869e90a30cb417f8e868fb31b8c0f287d922811d7e19a812a8cdf19bc1df83b91ea505f60d581a90a0643c20bdc17b02fa005c28181ae8d9b09cc880462786862722193c327000216dc18d8224807700ec00144f5a4d213d230ec4c3235d129e19f911a87f30ccc8b24249866209221acc12322dd05e625d8bb909b905be2b68772817f0cdc0964089897612f45484005800a18742ef85e50c2a02241ac80c3017e0fe40bc92ad03be34440f0903702de0a5c253460f852e0b0c297c31505d1129e0548341008635941614179800a18741ac88470c2a43041fc8089017e030c06285df0bca17b40748341015a010c25792a31aca0b1425382c3003e05e46cb43598e52001430e8089084203ec2ef85e50bda18541ac92ad03be34440f0816f01520d04010802d2042471489c4359800a187404484210c2a17b42f285df028a1c5c29790c10c1e0d0409e80fb0b9e12bc1ac84cb0c4e234c467837f21ad189e08b828b150a12f426e88251f8e45f45b4452f8682055c89581ad052e009c29743598112001430e84210c1e135c0a287170eca12bc1a0813d01f6177c2f28615090e0d64469809f11be1d7a1acc117052e0d6230fc173057d129e05682c3063a479c7ea91d52182229a002c72900090b3624284750755001604484210e2e3bbc002862704f609ac13a82cd094e03b41ff8d1908c60baa253c4a7059908a60ab8228894f1d9426b80ed07fe1d6468c8f2f0cca288c35782ea859b03b409e82cc86b33b5c1ac42cd8eb23cbc33983ff06fa1d942578f190682135c51182cd02fe40ac1ee8fb31a1a12dc1acc4dd104a20c47e58fc70e9e129c1ac8a7f010e2d545ab914b169d129e418874f104a3f1c7e592a106ca499c645914b19250e765d291c317190d661ac86cd060631aa1acca832532499a124c3070259032606490a481df158492a400589ae1c5c1a080890842187c077829712360afc16181550e761b9c33286370492132c8d08473209e35846c780bf01d200cc0218851000909262438e6d24f2166c1e882eb217e49440348249035903be30f8089027a135c38b8eef068210842578f5709964684239904f1ac2129c1ac90190c6e16dc37686e70b8a00046cd82c30536363c05680bf01de00cc33c839d05922d0280cc4732566132c6b0904f234249bc80c80bf01d2010c7f88005254a00ca80cc47307fe03ec5118d0d0ef616941ef925a894f10842658d61018e094c8c0819d22b20ffc0ab83dd094e47141644f57895e135c38b80890842121c76b84dd1eae0d0431b86e71b360b0c162829b0e7649e41ec837d238d3d5e2cd83d124a202b48ea8a832541187e044813d1dde10843b288650cea11f425a861f02b60a5c14d90f7215e0e0424e8f19238e0fec056857103be12bc94d4eef828a022276bc4bb097a12e45864b5990621d3c6744a2d8792121a511c3ff247e0e942434a118166475242cc4bb097a27fa3c4c4bd1dad181625e86048ccf288c4f646258996101230dc84f07fd151e25e91b88113022426b8a10894f0df468683a710b10fd63c484de859b056c191829b23f502261fa83a3094e189430e83f5067e183c46985df0bca186c30a84d301121c5c6888b59108a21841fe92b306fe0b3436d86d50a8e3ac468d44a78c4a187430d86150c1e0fd426980891dde199c1fe83d906fe11342534667867e234c1be8a2d02ea346c14d866705853bbe31286150c3a0fd430d860f16b20f6439d8a2c96b3187419f860f11a6177c2f288df86fa233e8e284a7867e234c25382c302ea233a312c08916b21892337cf5707663d6a2a3c66f0a8d2336824838e8a8f05d42a3484d8a3e07b48a646258112134c80c83f5067e135c46686250c4e18c4200849907463cbc24386730cca363c6ea90a68c4b134c426840507fe0f7c312833f0746121c2678e892095213626981210746172442684870c6e3bbc37488de945b0cfc516509789762372426c5c9067e18ac31685630802234c24c83dd1099233604484d307ea106491f840109320f741ef833f09a604842e4884d2056028c85343f587ea233484b50f7894612648574ddb9bc2376c1d88ddca12f0224269909707ea1d9433a84b50c4a100425190afa54e113a855c5030755425e1fa80890832134c3b28675096a183c20083ff09460f2422743f581120fd437388de87eb02245ac83f4a0830cdc09543f58112134c1fa836d0c3a18c420083dd09324064316812109ae0d0479786730cca41046b28d8f247e121a820c121255a3fc41a9827ea06312bc9574f2f86821be21fac08916b20fd2789d10710e1176e2ed84de9d8b0cc474dc3631d8a1f7a5dcd12710492d6636d88dfa2e23c4a46ec3311cc9233e14d8d1a87eb233c1fa862b03be3f7c30d841909a6048404484d70ffe2374202848709320f74426856f2355237639f877a919f04fc1fa862b0c36106420380890e2e135c1a084870e7e133c3ff84af063a0c7c72a84e1057e05fc4188155002e01e43a781a9074a43042b9867919d20b1c5ab43f581120fd47ef88cf0c2a17942ef81df09a60484426884500da3c5a467c3f51fbe134c090808908020ffc31b849907ba158c426c34110990fd646785df0bca17b430a84d30112) (ReplayFast.packedGroup 6 0x3582062c9690fde279c34689ce81530ff48aa84e509d213c40628027003e00b48918fe701520c6c02186130ded0ff62e7899d07f9107e05691d487fb03146ed89bc8763057c71143819bfa0ec470242438b9e05e2062c243132e0e048aa84d1132a0dfc1be840707fa02b425780c5083d13268ea88c2883f475445d438189ce21d41218381096633ec18d86f687030e0420f887687030e04264889f22a9139e20f83810486224c273915510ee227e27088270efe23bc8dd813d1119224e8d7871910ef45544b986d7117521d61c0887487630ec4707441f828a107a43ac5170a12173220fc3810a2e142420f85cd10e9107e1c0915509c2209c3bf88ef237622321c0c8770702031420f4709811e03ea20fc3810486107c8aa84e109a20dfc1be83fd104a3f2c056901f11750e0643b841b10ee352420f91550486112c43b837d07020d0c26885fb1faa1c244bd84871d061194177870512661bca20fc8770486131c1be802706fe107c4e983fc90ef224c43b915509c220c43a78ce912e521de2e7824313664554225890f113e1384415874b20a23fb443b50518e360d2c8f2490f848617ec48782430696173c4d9915508961c6c09f9155095e479482884e110561d2c304857b14222312828ca11114d33ee2598cfaa057455425788c3112e4752384c24322aa112c1be838106421c247ea91169a93009c8284997848613bc4cb84e9235d265e263837f06fa0ff4013899713a703a42748cfb01da010a4e3c5b70c0e13824cec4af02f1263e3e7879692d31fbc342868913a513168d291a28487090c26285cf22aa12bc0bc89bc849b0d048a942438a22145c2fe898f2056173c1be837f07fa090c06390a71fce12ac2599155132a09348aa814b16d225a44ce424d8a22145c2fe898f06fe0df41fe80c70486429c7f384b322aa2654126902b0a120eb40a5833d1f2e0dbc396859e931f13bc4c784270a2e14442fe85cf138e35227eac37f06f60e042239106938f101c8aa84af12d31384413877f104a3f2c288851b027e11f4242847316d2271c46386af13a63f5469d909312d135264c785110a2e17f40a583531a9145161be837f133a187445a498f8b9e263a88bc465090d263e20f8407028a4554257915509c220c43a7911719d2263a88bc55322a9271e2a989c6a1af12ec25e88c6a0930cf438d836ea0570df41bf84d301aa0ff2770c25d20552da62578552932b435c4d94897a092225a4bdc511004e25ec8109145035925ee2258ddb0a2214241be837b227a16844bd89951f2e03e4337497b86fa0dec20d83d892930df41c084649267376c28b85090b9a00c42258e830a360dec15183290416083c4a48f8d1d523e9c4998002929314442258ddb0a120df41bd841b0b3e19bc4ca48dd86720dba0f9c1f312711b5e2578b6889b746cc8fc44b7896e1382225c6d7027a11d4257814509b622f4225897a89b712144ca86d7027a22ec25c84af0dae0514770840909b620947e58d3b095e102444288dd12913b866ed89b296d30cc47774385897a0e1236bc4851bb6135c36b8427132f13441be802706fe00b477083fa910b1c5488b46d79bb6121444281db0dae265c1f69164932f3ad436a8d54910b221444b840b132d2216207840911092d5e5ab8b68a2cb26547cbc37d06f63e5c70383b1213f0ee46fb46d78dbe1b5a7cbc37d06f63e0c6ff8f969bb71c5c6ed8495232a0df4013837f005a45c26edcddb0e2e427c8b286f69cc339841b0509f8b6e18a4000909ea43f1c5c90652198e2e47da177c4cd06fa0e0417751fb85f20d928b8c5e9080a45c429380d6a35f048491d51718842376e1be837f09a2376a46dc8e31196229c43b921311b53f96258865b1fc945be1a185c90de544261a19108a2cb0c54906478786060d72221d1f90f0e110a8acc7df107545560188027003e00b46a3514d8a12146c33b9143896a449e39885c9230d34162e48d04a2371cc475b4da1852e3682883c4b5089d440639b80a485bf0a3417a868905bd43de14b9218a1af103c44650a985ee0d72264c4b306fe0e0426450a7804e007c83280429fff09747ff505181f203d402144c982421322824c8c301662472817c8c70166249a815c347205d40661a385a8899313242544fd59282042c3af4933887a0ad449943f5897a0fd26b0c4c51ac137fe1df8dfe9f6705a419f90511fd137d61e08df49eaf0a5c6cec33f2285272e0a881530f75224e27784f109ca13a46ce8fe6818b0df41bf84d3018a0ff225bc4dd097612e425e84b7080e0df41bf88bd13a60fec1fe85e9018a272c20788929bb717a41fd4cfb898e3f9a662c5030a1a17323b7c08301b61dba337c66f1bb5330e33a9138990b32145468579151d32162be857f16292db65b68b6f19f615f46624b6d990a2db42bc8b5a990b15ec2bf8cc2968312cc5a0408183760202626ced51a05305602b895692c730546268c1f05ea321203dc03701c201ea4abc3bf21511fbe4b489570d06258a20bc5290fde105a5a0c33d16813d4e2eb85529ddf12f47324ea5868212cc8aa4d9b8fca201441b4d9785f20d726b2c32506420b920dad225037606d46e74d0d862a0c5c42782e4977312f426f87cf0a952da6536840b1971176e25d85da96af10242078a5c96ab0c7c1b74b4f867a1bca5a0c7330de92a162bd82fb0d95)) (q (ReplayFast.packedGroup 6 0xe4e00483929187002487248bd8012498a45ac009245d1db6004876c9167002484448a7801242c244bc0091af5224e0049026911b00246a744f5801213d20fcc00903f10c4e004831282cf00240b345e180121782434c0091a4d0e6e004839a901300248e347ef8012471204ec00901391fb600491288f0b0024830472780124152386c0091ccd1c1e00487268c7f0024728451f8012147a019c0090065189613582528b8300247ef880880f721a43f6807a8aaf080c3ef451b8a061aba288c331095e1e12225c40f1cc90216004822504420214812412580120d340f4829708aa033c09283271aa200cc829927c87fb0d2c92f437f874a46aa1bdc32306320afa100c15f040107fe004853f062501560048055008502a66468cdf1872334c4288cdc801307fc1bd800907fa455405488bd06fb12e481841ff80120ff40ff915485df1f94402879681530ff48aa851101520df41bf84cd13a60bbc8d691d485df11cc28882ef07fa45546ed844b06f6002446288b5118622cc20482f902710c2e18583608a2f0c0c1b2414d829a14c4024914e83ff1b5c1fe915501520df420384af03fd1446004833107fa4554257837b21ae3aba1bdc14106f626f48aa84af001214265ac87f2896f40143cb437b8282455409e8009015214442848ddb1d6a112c4ca837b08e60bbc2cf84f309c23e5c418894d13321d3c8fd437b82824554257800916b212da1b8c683045312bc1634197852e3182062c679058d002600489728157103c51140619d6e0e8c39b4031895e3d9c3f9402d881e138200fc1e904be0952004c145111a04fc3f7801f001209743968cfa80130ff48aa801f0896435c6b080a90a2e1444284837d0a360024018891d081e12bc26f872d13922094413925312263f1c3bf824d23f200b2018c3fd22aa35844ca8d6107fa455400f844b0062230c86b8897026e3f2c412839880630ff48aa90d7081e00c446384af1ea500c61fe9155016604dc7e58825081e0e6200fc3fd22aa007c6b087ef13be231420784af121e279c31f8f53124100b64818941004f12ec8a0401f8d721fbc054802d0cf200c472f80ad027e0c24030801f19e603142658948803f0ff48aa840f01521fbc456813f04ba0d1c19d836f003e238c45384af0c7d007e28880271ac2142435c85a1003e15ec6b8905b12f501861fe91551ac20c344614031805a19e435c8d6107fa455405485170a221424013851b0b8216840d6813f001200c41b6870d095e236c72b90d701520df41b8837b081e15ec26f8fab1f223e747478f391efe20ac2ab8061205e053c11882fb0e96065c33d85d1202202aa018c02d0cf217041fe91550c4a00c425782288c4b144401381ad1ac2142435c85a1123a232c2bd90b91e51170601686790fde0ff48aa80a90a2e1444284837d06fe146c136813f001200c42578229124e1a0c312891684530ff48aa8d610a22145c28d8509001208a444b902f0993103c7a9422987fa45546b085110992103c73c8e770d7a1afc73e8e7b07ae477a018c0a906964372016c6b90fde14440188027003e00b4383813f0b824084114834504da479438d889307fa455425783fd22aa435c28885170a3614240048d6101520df41bf83ff080a101c26584df0d5e20947e38e7f112e450481745c18e0e1fbc19d80a9068e097472f81e90b8233cc8f289e3168635e41944b438062007c28d82a320ce3fa24f1c6b90a22146c38d86b08b8302a43f78e5f015a07a412e8347027e1ae46b0833b06de278c38d8511004e06bc6b085090b4204fc3f7833b07fa4554054837d06fe146c1bd86af1b0a132c1fd8473216a101c27085c1104a2d0c8a249e38a22142435c85a10612361474188c31d96278a741c57b1ec936164718ecb114d1c1e05487ef115a361435c8d6107fa145c288850906fe146c09f80090e0e0db48b681630d5d395e6b083fd20551c1e09f80a90fde22b444987071b0937d61a590488e0f144428b851b0a1202a43f788ad00121ae41be837f1bc21c1c31286ae8e0f02a41be837f0e0e10126f0ce8122623daa456c34704ba16a2449cd6107fa4554054891d115a103c2578bb91126249a6c2c6b91ac21fbc28885091b0a09b412e85a11bc2232c48e857b06da3eb26f0c5110a121fbc6c2825d0152145c28d813f00120db47498faf04623cfa6c2c7ef0152145c28885090a3604fc80c80091bc2361473f4de18a22145c09f851b0a1202a43f79019001235841fe9155123a22b420784af1ede39fc5dc871b205d361679682311ed135863f78273067602a4284801f005a1b342e4873122de36148a681451ac13616139833b028a3a246a44d618b3206048344d49a0960dba67dc7ef06763fd40548511068e07a416c8d8493a70ff42579154939f3c4c8af41ff83fe47524d9c71b1cad267639683ca932f132c23241c59b7206dc0e28f3892f70db477d8de103823d1a47fc36d03c11fbe1fe9155095e05143f7888c91df45a441347ef827e0ff48aa87ef080e23bc48788fe91df0ff48aa84bb0fde101c26f88270efe46a44774969897646da47fc8ff118e12f48da4933838e070c6e7490f8152224a45dd12d20511c361a5870c913f031c12948938e3645b243bc6dd169d21d625d91b88fdf0df405483ff015a0dfc1fd84d311760ff48ed44e7876a37d21fec0a909de) (q (ReplayFast.packedGroup 6 0x2132400c31d10011e6613287988fd30cb43f448d386a2240a03cc01d00f1232629991ec916b0d0c6e848b186a222d2452c4cd14461c3a44dc4cd10970cf41a5871b16b226ca3e7c4e10f9e452a12bc34b0e42095a3c8ce6109b91b5e38c897281370d5419440418082026c76943538a622522021c8d300850aee178828d05750d2619884bd0dae0d8c06e8fce855b12bc84b40f18662042c74d40a186863412012c0f101b200941a180a11fe244d4469836d04da0d22050c0d901420d9c6ea88e881430284012834302b205543c88353069e0ab444d88e1114a089c2db89af1372243425d884a913700941a180d902b2055444d48a581b23752156c025068603640ac8155055a226e2e48dd5044d0ab60788959014227640298937051a25f4196891905e20d743ee82ad0d0a275c47280a490bb0cb422540a1804a0d0c050834b0e3647947f8834991aa2342050c02506860d243c8402581b2007401580a100491476258810b05fe26f2012c0d90a32142c28e802506da0cf447383671fe2126c8c385cd0c5209a49188d068f2303c481a4025804a23b44b7802f895e3efa012c0f1003a0094017802b1a8d1abe4a2892b05ee24a228ecfdf1136362c46840f1829225bc06c84f11baa03c4891851d1136390a28ec4830a3a21743c8451d89e2055c0ad8d5110ba120c259850b0a3a1bd433b84670d5d21761a08d8e8f2322944b082f1127503c606c81410f220d0c6ea815902aa087c07888d104b60cc445b890d1a16130423889a281e31e441a1815902aa03646ea82270b6e087c1ad814102b606cc078828706520d5442e89b88f2303641ad84f11baa120c289850b02ae05544588791050a3f7c71e85a110262322458c4f10966146428583410b9a1bda3c8c1410f2213c480a83630fbe1dfc42e88fb105e11ec4e1485d89060cc41b187dd1f8e23cc33c89b51f8e055c0ac88f710ba09641a6894e90bb055c0ad885d116123de34288f38a9622da478c97f1216175c4c548e982b2055419e821f0085239e0908d7891cb1cac4d448e1881e26ba457c331115712f4454cd9b06c5229617f82f91251226e04b88ec912310a422141f78fba1f7c3e9877f03ee02fa263c4c7232d0d260908348910304549164879866221e243fd0a524da45f243dc8b722fa26e243cc4bd095e0d8412487dd0fca023c7e58805026e137c056840701f51e46196832f11cd0d261ab8ff085a7276c42d42d186920b441698eb885a30b6c1688f2486933d3c1688ec280870d2402183151b1d0d2602183490f220d1c45588a9115e0d1445888791fbe22923c8c043068e0d141a58791127a23ec4b2892310f23f7c470487982ae05540c3815f1dd11e460218347004a00ac1a4814501ae0d141a585130a3a21ec43c86b106d2052443f88810f2245cc6ed889a8f230a34371878b0f22080c43888f722be23ca440cd75110121e60a2887b00860d1c012802b0692035c1a2801d014221fc43c88e91122220243fc01d00560284473887f112302cc9224879828a1b8c14688e50f1645cc43c89c91bc62242472c203139223c243dc043068e00ac00e88e5120221ec48389c91222028404b8d60920f0d141a389070696144c28e86b11bb6247a6f0c5cf1bc1378e14683330dc607943e9877d23f123c6021834706960d2447d88e71152239447891f90efa3f2c8b9814510f1376e34282f51e9d363e0ad8155057d010e0ac815b067a010a6abcd571b8d362e0ab81551c5236b40db8e2280870ca40a280429b0b3c0479581b71bc535ee36982e69aaf06ec7744043803a009401580a10085234e0ac815b0676234c6ab83289af30d2419e8ff09ae3055c0aa8c449ac70bc41b2494585e60bf44a24d618216386a682c2611a091abe28981570a3a056c17282eb06a21aba6a8c31505c9232604b88c8893f16fc6a88711092a127c37b83190b69354618a831f0dee353e24c85b48e8722343a149998d4e2662695c2f1248d245e0b581d88587245c1938347019e07a419c83251aa213d416182bf02aa246c69544a5894212942324d2b8cca236a4bdc2550626093a48bc917068e0ce41b7897b043a483a4bdc347122e11547f081e91f8a1494025814520ce346c8f5491788aa0d1c7f081e906723fa410f817312f6245c06691ea94c3014c530497b867207a410f834720fa14fc6b98ff111b6397c03488ac838725ec69581c322b534ae6e38d27838e3bca68dc021002e028a685d09d1add33ee2fd8e5e8ed31da40734b598c7e1c3a5a1c4b9124d288e35386a10a3d279e25787f293c712f46b749df812e34ac8dd41ff83d207fa4e9c1e9003e097c0ffc24f1fde07fc10f49bd8662342c42d4999899a1c2a4cac3410de925ce26384b30e1e18fc38844438962042c221421b8bea17bc28f407b877a01ea107c20f04360ca2168c2d505a23cb2169cec305a63aca4a6c6f5092a126c3878ff103f1252601e83bd00b247624a0c3432006189c37b85c30a3d18fe2b386f70b5a18fa3d6c69b107d15a62d685690a3d0b3e07f82cf0f5a1dd408e4927895a1372200c4d107ba17bc20047f18d6a39bc357400980121fc2490c0091ac52136004884c923b00246c549178012479a489c0091c81243e0049260920700248ee48e380123db246dc0092499072600481c89197002489b48c78012363a462c0091a35) (ReplayFast.packedGroup 6 0xaa49ac29f1fb5203e4df844112691e0683c83cb068219b424b84950b8a16fc4a681b7063a194438585e30285110647491f902161e044078440925713041bc8375102a43e422c492986f2110a48ec33d0e361bd2489c3311f9913f638b84fd2419243e18c8e54921b10cc75845af8e22017c18a81b9837212a42d786f691e30a3417a8d7691db0d0c35386c5013a172c0ba8d2e91d3206c4d548e38bba127a46dcb5709bd18fe382863e88830dcc1bc84ad0881234e008846491a3178c4cc48cb85f20bfc4aa8893126922fe1ab88be918f0de41bb84bd08251f5e27087d7105123162318d98899f0d5c26748c3900a1fca45ec9c50d7b12e41b98379095a249c44d8493104e1af494e449386f20ddc26e8791104a0c3c24948b786e60de41bb8d93082522ce25a870c91631344386489b86f20dd474e90071685222e38c9014903b0dcc1ba85790785206e40d84811325206e40e88b1111626c444d872f103611c44d2481b9102206c4a891f71375222e44d85790bfe1ae427784f11166103444548b386e60dd47cd8f8d21a63e82458c47b133d116e260845a914b197c0ad489b890626da1c7c38f071a005c855488d871a1f442a086f09117051c445488986aa18b2221c65b0885206e1bc8375097e1a0c40d914a903b050445c401d84be00723c9c37906ea116e08a845b103a1e4c69d475d8d1204543ae488386a218b243dc4d1221921a6138816d0b220782426c2971236055c85f41bb9efe383c0dd8f389097212c7c883b31f39212e1df83b91f0d210e0f4826102b647bc71f482184b617623a9cc4d0ea520261a28263108646640cc83230cf2480412847ef897612f458247ed8bd2108413a85c90c711db65308c328e870c747f946d3881e46da127c5610da6167a00ec01d049d048e00e81228e1b00744254707803a226a36cc01d11491b5e00e87428ad300742b4421b803a086a362c01d144518fe00e863e8d5f00744a0462d803a1b5a092c01d0249021600e8084801300740044603803a21322f0c01d123914c600e89128a3f00744874519803a234a289c01d11c5142e00e88da839300740e4439b803a232a1cac01d118d0e4e00e88c4872300741c94353803a230a15fc01d117909de00e88b0841300743b641f9803a22ca0fbc01d111906e600e86c4836f00740fc415b803a17820abc01d10d1055600e839a82870074404409d803a1fba03dc01d013901c600e87ec808700744104041803a1c32019c01d0e0d00ae00e851e804b00cc00ec02500560d0400e402b808235c40a1401d804a0c5400e835b0082055c0a18155102601c40ad830305fa1abc6bd893a804b05540ad82bf003a01040a1802512e635c2012c0710e5201c400e804102ae050c0aa88130366144c285815b0b4235c436986d905fa0bdc16082eb1251007600e8145005601040ab814302aa204c038892b004a1b640a1804102ae05546b88d850562355a015cd8f06820c54020804302ae050c0aa881300e2056c49581b7004b01040a18985060235c200ec01d0056009444180a300f506de36982e70d5e35c2038c62d02850116022807082b30cb4104414380823f7c46840ed83ee0d7203dc04111d1017e19084a10e21010644485190a1606dc0dc814301f203cc076815904ee09bc13283910b9a222406c815702aa01044d7896f11da243419783630fba1ed403d8f3b00be3c8203dc1e50b76180c11a807b03f6373c4a48f0e80f7389c6d883531c89017e7488e111c9a3e4c02f807a87230074285839108fa0e52020ce4900063a347c68fa3010614c40fd8040898b468c2628fa1077e382a0acc1b911a1050e1b6888902861c644d4813d116e22bc4b74143836e22240ac887b028626a44788ce912dd23c63ee8fc7135e26e4013890c90f706e443d888882b306e4444815910f709944684159836e06e40ac887b11e20cc44bf487b92de23b488a887a92ff23c41b1890d0fba3f1c4d788b722fe26e20acc97f111205640aa8343186125fe44485190a16173413788d092e70bf4181893a8b4703f401f80ba8373055c0aa81b9036e168c0d985130a161b7c2d0462d82ae05540dac1b51e6625fc78545a38a1606dc0d9851302aa055c0e285a3090a16820dbc88904d6243431689b513462224135815702aa07144b986191316270c0db81c11e6518b63168155136a055c0dc49c382ae05547388ef1046224324dac88904f623424d1c0ed1111262e0ab81551e7a3c8c0db8e12838b07146dc8ef1037e3c7a4bfc1b71be525f62eb840f16d125ce0ab81551b72375c6dd86190462384a4b2c3630fca20144f34961a2be3f048fd49599f8e44cc2a54889804a22224a7c16d23ad2516895918d0e1524f631d85ad0c7924de3958ed0924703f402e87388177017404180ba80db01b482f407181fa01c248fc695053e0ba248cc2611fdd244629a85330de1204607e82d50239011e40890bb008d048e091809d064d093e1a681e9049e068c1a18911013a048c93b491186860d340f483271db6274a485c2ff0f21241e25d91209207042c7f249018242481a47dc1c7182923de1dd8dfe8f330d343cc449f8e2e127a479c33b2039239e1a28eba91270d0466147ad863e224a38fc71f0f5907be19981ee831f053c0c748e583664322470c355231d231e26588c6919b1f44466484d918a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc428845a99a6e052a05cca69120202e457988b317e102e62e4834304c2246405c85a919b124061888cd891570a5c480873f069e36942a847bf8622052a321c64319a519fe3d8832d03ca4a34101465599b22bcc9098bf0805b1dfc413802c8c87335464588ab14d1003600687be885704143a385010caa10ac33f8642924b0d5c26a85a29247047448ed091002923f638a842c91d3172c2e1802a919712ec2cb48c7881e12bc3a848c593b647ea43dd0850ef91c7665291bf18a517ae67c8cf718e916a60f483550bd60ca42d490150e3a21ec45ed0b50c9a49aa45cc0e70c16447400685790f7d22de19a812c8793278c7e583c8916712f41988d0a9157103c95548a983ca02cc1788d952511228e57989e317e122760c782dc913729a405387f11c7921563a2879290a7278c7e58825097a20da426c40b236d207619f8121052e0d3c8e7884c903735bc86591ba901f071c939465d8cba2c32401ccd919ae1a1463247f1812e2eaa3a8c4bd0ea2278a3ebc40f19a5001e00389228177001c05d414d800e05323dfc0071a71195e00386568f4b001c93f418f800e063a00ac00700291d1e00387468e73001c39c4793800e1efa280c0070a011d1600387448e7b001c39e47778af21b220ffc33b03fd1c8e391920c8d7b0a3488946af9ae61fc2347c40f19a90d261a485108cbb2c2c3428aca872313441c845a38e2a189c1c8c70f0d260e422cbcfc3228116268fc877f104e249a27dd16f0b9248ac33283930c06162431944f9895e3992249c02708833f1c1e4443f8b2e2122216c3c70d5d0b060ba82c08793209441b43c5866e22aa1bad0a506ea478a1bcc33d06ef1cc487e4375800e168c7da42c384ba0b0a1b9c6790f3d07fe13987351fe9004e38b9108800f004c1b9837513ba07fc4c38331000e23a409e8363015622721bac00706220dda009c377000e0c444d8837911d2004c4d284b906e90f0e047824880271144009899308e62692187c30f1aa90de60ff897086ef0ddc4dd437388ea0ddc1b981ff131a25041bac331115223a21b9c47511d20dcc33c89a5113611fc4cf4373800e1c542c0430f87ee076a003c007117107fe003813f1171004e474837306ea15e420487d70785001e0ff846d000d003e266842d096a1bc437b8671062a0c6c36c85b10e21001e47484af000e0c3c463400791d212bc25e84dd104e1dfc09688310e9e08148ea83c903fe13e432e871509f6001c4ba8d97153a254c61a8930800f0f2447484bd03fe12bc26e88270cba1c5c3d288c706e60de4220843f0ca6001c249892d1afe0b142398460800f23a425e84af09ba209c3d2837906e610fc3298441000e0c0c17d892d2146251a003c8e9097a12bc26e88270f4a0de41b9843f0d8204c440d814b01b220ac40181ff06ea001c4c0847312d610241e1400791d212f425784dd104e1e941bc8373087e1b04329844110621d3c415880303fe1144009800f000e0dd46cb811d21221d5c8f083c508e6252c851892e89f723a425784fa8cbb23a425784dd10621d3c41387a506ee0dcc1bc898d138a110421f893f0ca60d0489c896723f611d44f244f991d212f425784dd1056200c46381ff06ee0dd4396871b028a1cc41b689e51146278406e881d09f235b21e4c1ff08a223a425e84af06ea231c26e88b7118a0c3c6cc88271b52475410283c90efe1184096812b1ab6003c0038d8d1a4a20440e080db0eee478227fc343071a1f442a086f289f30e844cd441389a222ca0ffc4f911d212bc463830f097a07fc1bb847f13ca104c27dceaf130d13e647484af118e0c3c25e84dd104e1dfc09587a5104a20540ff837709fe0de427d83750d7a1e4c74e868f10aa40f442984f923f227144e0888512a513e647484af09fe0dcc009800706f213e4086865d087d1af61bb88e9095e0dd44e8880f139a1c541e588b71b320f243e841ff91d212f4257837306f207fc46384dd061e209c41887a50e9e232c45e86bd101e25e44df8d97087e23f44aa46bd91d212bc463830f097a137441388310e9e1e94412881506f20dd43c98e9d0cf21af44ba8953153a0d4485f89308d7b23a4257837306f21af4494843f128e24b447ec653214522f64748377131a22f44e848cb91d212f435c81ff095e231c47e84dd104a20541bb837906ea1c6c4e887931d3a19e446548fd91d212bc40d8375116e28b46cc48cb86ee27144b389290f3e24fa0ffc8e9097a12bc0ff88fd12f2232c24948fd83fe23a425e84af0f26231c18788fd1d5e251a47ec1ff11d212f43c984af118e0c3c6e288310e9e23f41ba8379104a205474e882b1006224c48e8a9d0cf223a41ba82eb08fa25ac42789250812366438b8980924b0dcc1ba896b109e0f0c35f8d80923b0c3c47484af1d5e24b247ec377131a259c54e891c83ff12d447484bd06ee12bc47e8793118e104c4b381ff123b224c49f48fd86ee23f20ffc33503fe247247ec8b113a107fe1a2833d11d212f41bb84af118e13748dc8413104a209c47e91d513a21dfc05680b3125604b4492829f011e09740ff8e5e923b23a41bb84af118e104c0a288a2882712d41b9871b123a11346c9437791d212bc1bc83770dc612ec20949498b0e050a4a0c8e9097212ec4e8493b8bde1b623d9c4b500821bc234dc69b177a127449a908b210e178c2ee81430f66) (ReplayFast.packedGroup 6 0x1ff42a98b36837f2d5c7b141bb8376203c6f981bf1e65233615e8328917301a40ef484384ba07a419d911f1ffd204609f800a901712bc1c2864e8ffb1d443df8a908fe71dec8c2912b231a46aa3dfcde10aa51e9e2d885fc8c9f2a445408f531519156e1b6800a8a932ccc3a88a8c8a4f089429f821e89b7193c194437b881e2fd212dc40f16c901de25784da808717d44cc400b88da135c0a5807704b611d452c84af00160dec021855b0a4e29148e18a5a84b7135c0a5800b06f6149c021855b095e132c23a807708e6187c12d916f0a92199433c86b10ac224041d283808017002c03b8a528017135c0a5813106f601dc44d800a8ef3135c81f437b8086001423a84d706f6010a3a6c4cd232901de23680768a9348ac8b791090cca125c735860280ef1524257874d0cf20b1c53884d70f7e01da3a6c4d7008601dc23a814b0a9212bc3a68d1716cd1d5e19f8d428e9b135c3df461f871a1504466407789ae073423a84d7029604c42a4804308a211cc5ab92b306f6382c7bd8ea91dca3e3402b803d01fa0464848875711f601dc7d081b30b4d0dee0a587371f12413c1a9817321a20dec339839b0dce39543628d548a93135c2a4814a891f123c493454999d215243f2880509c212bc3f984731085156e19f8297069e462c30f83528a930c441988e6309c201462398b568017002c02845458b9e1d32262cad723f22ad221acc4b23f233ba1cfc5390b3d0c3e7b18e8101be379a021c46d09ae010c0a542a18096419a021c04308ea0c441508a53095e29c43f9882710621dfc3a78a3b19ce0b6e8fc8a74854311cc25782a104b61384413877f18421d7c0858c888543010c18884af08ea0b6c270909705410b6e421840b197630bc17f80308543209c3bf8cd123f230fa14ec5c9119d010e236804283631be40cacf1d11d1010e23984d702961ffc0988043032a12bc26b8b57084e01441d284630b023aa4031806509fe3e34262843d23be3e9a0cac4d7029611d426b873700862d5c21384e1104e1dfc0d8829d0d56065214ec3430996355418785f508ca125c219821b11d21be48668541109506c652f91f91471065641388310efe1d3c0ca81b103bb47e451b41b1a3f229048fd8a34832b295453a91fb1495019653b8a731ea628aa031ca2714ca3d4c531404388e6135c5ab84e110561d9c0a58473084e11d426581310016014439b8043099e0d0c83381f9086a0404150846506461a9c38288e916463ec437c82270a8600aa028c473084e11d42288ee51f3601947548e0b01fa046484887fd073e42b42a4854f07663e844058f8c8087005c3ff847508e6132c39b84cf068602b402887050d561a843538b231f624084474802b0df205dc8ef804303ba212c87089631e8901461a184cb1aaa11942f785f5092e10cc01588e902ee1be42a08fd700a1002e3ff813108e6109c23a81f508a20e941d38463061e1cdc7728fa900163aa47058f7b1e6e015c408877b1e2e06c468c877505d2032c0d99039053a00942a2816b0005002e031855b05b6002c3bc87a7032a06cc45c49018bb632f246bc1ed0449026e0f4809a91730a1c7b148b3881e3382454c16904e23f12451c8471d75226e2078c8e835f0a8c28781ae91070cb484147e7904a1f9c418480f901e06ea3b4c76909c1212e70388f7213e3e0a421c40b1979200e26b842716ae08421c0c84b0701084670582111d19096e2058c808337096c0b4819a8faf103c61d47338b92246238fc2fb22250ff6895918d07f90736239842681b71a3c05c833d01b60b4487e81cc85a309cc7fa41cd8d1e1c7c06d8733039a1acc05c82730b920cf41b7831f044a346c0d482d118c91cce05c82731be91c7e0e680b901b6449c25a868f04e6172419e8ff523ca0c7c110816918ca30dc66b88f11995073634780db22de02e413985c9067a369c313865f06de0c7c71f859907261b3206dc68f017229a434980db11e6135c0e640db8d1e405434984d714d2036c27088251f96228a349c13f01711a3e05c873314d20db4347813f19a61cb4398871b0e661a4c2578ed701b6137c4128cd9210a2bca349c4af1dae036c26f88251f8e2bcc401854b19b11a3e05c87310e361ccc534813f0399195607e811d020e24720e6c1cd01b612bc32a468186f6235a32accd519b23d4c5f8442d8abe077a0e6ccf519e2300c9098b0681b71f5c3478cf0817302e406d912314d211ec6458bab2412332a0b0c1a5112d036e06d8cd482670d0c03940db817204cc4458c8b14d21a4c66b833119b20d8c3f187ab0fbe1dfc3ee8fc71f9626840a08af3214a152c8be80ad016202bc33c88030cf61a042e785d121264a2c7128c3716c2061417f857b039a072c06d816102521e94280413399aa29a464580b9096626845f88331113610b466b884306c60d0c3ee87df0fc61bdc7e5877f0ece1d2c2db814115e619540598d0b110604cc2448c65021e478c0488095117210342408cb4885b29a405c81410caa02e45348c8b17e205045798ea5186e226c19884b30e3e10b46328285014e1fc45d58d2d1151226e38c81410ca9210e142889a8d27120c05cc0b919a5190e39483430b9245bc313865f1085127e86f9172836f17a4906908d078e127c18a8693036e050c4d645118c4e06da05ccc8b0172142625785088173322c3218a690172)) (q (ReplayFast.packedGroup 6 0x180c1ef8433095212ac8b791430ca6138441388290efe1d2425286c30d9608543a883f505aa2f548fc8bc8842b0b5c047830f080e22dc56187bf154906fe26b81be840f0e942d241bd84da0cec10a8207037a461c379832902ee05cc8624163801609cc23a826d02c611cc2d341bd842a081c1cf8d6a82c7002c09f8163015a06bc014916d04e609b426b81bd099606ec0e6855a837b096c4054163801609cc0d784d702c6126401481bd0432461a0dec00b04e6135c0e6800b04e606bc01483ff0742200a0d7c473001611d401481af060a0f3c09f81bd0abe169488c88c8837b00a40d7830507da06f42e4863c837b002c23a8029035e0c141e7833b1fea40dc09f83ed16ae06f21e7c33b1fea40dc09f801906de0c7c1a59067044a077c2d6855f0c1a17f210fcebd20de087a1cfc8cd0de50c16005827308ea09b40d783ed08e6169c5ab813f108e00a40de41af860a06bc01483e30c2e0c3a182c00b067600a40d78ff5060a1fcc1e7800b027e06bc014839f080e430425787f30b9e1ff21f1c1af0052135c0e6830e860b06bc014800b07c617940ef90211a360c143088db487c7002c01481af079e41dc85b81df0ad60c4c8108d1b06090f3e00581af0052256a1cfc029061d0d661a5893a860b0cec112831f23c9084e1a28eda815f02c40578744837b3cdc7d08f7b037a12bc1828473079d06be005813f04e609b42e78475073e41dc78381af0426346c42b800b04e609b401481c507dd06be1f18475001609b4139839f027e06bc2e7802906760fbc83b8f0706ce06ec1ac8e8487df096c25780890c9e137c3a8882524462cda1f1c475001609b4139839f20ee3c1c85b813f035e173c19d82270b6e0c4c005827304da00a40e2825b095e02242a4860709bd0e7e265800b035e00a41a5870f0bde1b141cf910b0f520d2c19d87072456126c836439f8052002c136833b073e05dc0ba8d6a873f002c19d85cb044d0d663f98d1905c224aa0d7c00b04e600a419d81ed0416132c0d785fd074a159c45c86f6835f002c0148273063e07b413681af040e082c01484cb0e1e002c09f827304da00a423a833b09ae06d412d84af0de63bb42398427079e0c147d041af8fe61ea469440cd8dee1bcc25a91bc8053002c014834704ba07a419d921b019a3b6c04581af11d20a820d7c0290016097406681e90bb23b8472f808b24360cec1a38edb058604fc23a8cfb0bda23a485a92751c7e11b423984f316ae0e7c2708f451eba0224412892f125a01dc59e40d3899a203a066c00b00520f8c15080cd04ba486c1a381e908ea359c376801b86760b0c0f4834709b6132c00884a907e622b406990670036343c46940d381a6132c161834704ba07a419d821f035e08244218359033a48e21f1c00b0052397c2f6800b00520d1c0f4825d2436135c6b38e5f1dc215ac19d82c309b60fbc0e683e287df132c37688e9095219341f7846487c700a4005834704ba07a490d833b0586136c23a80cd09960f8c68d91eb1cbe17cc6b38ee10ad6173c110894f0096417c01580a30c9219341ef86f9123212ac4948b571e8a3d7421a892f8d7e1b047d2443589c2209c3bf855308690f8e72f825d1ffe1bb425483e31b6903360058029125e097490d833b01361c9426682c303d20c242fd80cd1a1e11cc00d84f30146149c2318fb10d8924be0058cfb0051022e0d2808a835f006c0b581ae854309740f4833b054124b6581912d19dd24ae3f991ab217e215c83b90f0923312d4831490191d20892464c53324b11bfe26686fe9173125c232480f8e0a1192014c4730051156e68c884700d242021cfcf451e4e1ab47ae85650b4a14e400181c11bbd00a6005873109e62d5c23a879b0052169c2ad8f5d1e8a204435684af0c9e0e7c3a886bf17722cda3fbcb5d16be457c59f479b8e36002a356c1c71bbd0f3e5968751150d0e7e59a8751151d0c166428751166a15e459940d7a0d640842b591aa81171ab4175402988e6002c26b833b08ea09b41b48029027e44643fb87312232109c077808b00d222e4949839e8117035c75e924301163b6c29386ed08be474c18988fa81df132c0e9830500d222e447d80ef073d0c160e98919210215ac47d402988da00a2158c32303da0ba4352802a805311cc00580290e6213ca10ec1690d01074e3bd89008053002c3988028806b0bac17481d3220500a6005826d1b6a00a4165808f095e11cc09f8369036611d419d835b03ea2d5c270882710521dfc3a4880f043a15d41e786790d4a1ab412788e90a4205b48348003006a3b4c3cd8e591192129436186c905620c121e7c2eb05d215941e78323053e23a4110421d84da36d41b4833b1afa23fc832816d043a083476d8b47108a1be2407c00b04da36d4014847306d211d419d846312020e941748323101e167c1e7913e901f002c1368db500520da423182e9053e0c94191847308ea1e7c5ab84e1104e1dfc04784af027e23fc0b68b471dc6129645b880e805311cc00584750e62346c1b4826d1232143c1d2892b0ac21594252891703b244ec051820d1ace00a4151492b86d209b419d8d7d11fe344483280a3041a00a449c49298742211248cd021073d24061cf856303bd0e7e0ef839f03b123ee0ef81d90a723a52042c7850109203e5e7875115810a867ff82a1044106fe21381be8ffb) (ReplayFast.packedGroup 6 0x155c41d46ed8e2e10d208cc91d02311b5e6c190a50a9603f405b868512451b3634288c48d6f142c91f46ab86861be43b28e3e844f1cec11346a59e2238fa351c3430b9614d437c469b8686172c4a7469999122204648437b86f628a2348c71711c6074c31dc5030c75190e33186710a3106d635181f7028606d231dc5e30dad177620789f68b03238c884916f0c4e0f8c24a8690886b3ad42f185dd0b0209d42e4916f0c861ecc32284350ced059e210859904f618ec31e893d0b8a055c370865f02ce077a34ac343052e473c30e46918cbe1c2c2f1802a886b150c29a84348c9f34ec5c6464d818e09940cc869885af0cfc38a866d0796189c2e182d68c871c5c8b788e30b023ad42b3809c8c5f45bc89388e3013a12542f187a28c3b0a5c1a8861c8c4b05a419f8351052e04848e7817503ee355445181da8c3b2ce404e86a903423aea30bc5cb0dce170c28f8f1d0a31181e0f487988b8f1a3416345b1a37e1a0c62c45ad9082452c56845a38b9218da2b2c683058d087e10f8d968ab71024640406d84d6031c2f683ff0d2201b4312424d8e5a09322a4ca6d23522eba2a0c8ef09c114f6317928304a5144e29e8541169d144645b875f020e040c05d44ff817a13ee060802489b71c5c3a644a5818e17b48c043f98f861ec40f783f88923031c00e446588420e4c31c4193832618da230c5c71abd10d611180f50c7910ce0f08771070110b632f802a82ef01ec4748225044607b43c28177005510667e384cb0c3a152c25187ae87fb2bdc2048ae287e722cc53743ef883213ea1f1c7150a210f7e19f9148879f13442d143a58e2e1fb21d0c3430e650e7e6d38642836f1c5c0db40db8016036a1acc7150f010c8634a8934861f1c5c34d406d901a01b2182c0d924350b5e38a894c854708ac47241c386da070a150c33713bd049619f812484b732f42048ce284af0cc42cb424f8686172437c424399761024670421f9f82457a10cc00b1439085638b88e30682074c04e84970de617140a186c51d61083e25783310f21081e1d084cb1f963f1c09b80ad23ea21842e7922108c9074e1a0809d0de9073620d91f4836b0d0433986f280c70274379403580f63fa2014c4bb139d006e5368a710bae28a2005c00b067600d412e834706de002c398801b001600d41a3833b03d209740b18edb0f36022c23a88e9054211b401a81e91042002c014813f10b2097425782c308e6236c412882710521dfc3a48063210a083c4fc406394fa290c50b830100c5006e005879b006a0b0c23a801b08da00a425781cd0369006e1a3825d03d20a842db86ed0002006c6b341cd806a002c1218e5e82c7000469e832680c729ec53e8a77148645e450b40358052018c0058163006a11d419d82731fea12bc5b341b594fa29dc52188f114a106be4fe91c313e1058e00587310069018e0059249006b11b4014803500c6058c0e68d19095e11cc0da4163835e018c01484af006a11d40e9847302c506be031800b0696133438883590f52002c1a58257006a00a40d78a15141e281c478922b1409018e2398029006a002c09f84af040e11d43cd81d309ae346480985a70386118426b8b57084e018a103c473005200d4005813f095e11d43cd81d309ae404c2d390c083a7284c50180ef142d073626687a91289018e4258062836b135c27f8b57084e3e347cd8e0b0766018a077c5d702f1034e3378a6480cb10247a9403588ea002c01a813f23ca0d2c01484af01a602b419d826d1fea019423980ef23aa10244fa4065870a0192077ca4d14f6470c53c40d388e611d4005833b04da00d47fa84d706de0c841a581d3084e132c0e6884510c241dc85b87a70b621c9c216406993921242032c9fb13da3d4c4ff4035801609b419d881101a60d1401a806500d207640ef816d0b1a44641034065902200d4005826d0676034c1a2806500d3068403487cd2486087c02a8edb11d10196005826d01a607640ef816d01dd00d623984d7084e034c0da81a100160cec03290cd006a085436f859e842b14cc83b87590df100d6136833b068a095c355859f0a6600d2032cb5709ae109c06981b5033e0684005826d06760d14408802911fe34440b680550562084c85a83950a26173c42c84af09be11b4412882700ca3f1c3bf820f22fa47e4521420fa3f227ba0dac00b04da034c0ec81df02da06d40774207837e1a9401588e911ad06fe8e68761120106d613681df0b1a07640b683d70742132c49491f510c23c543d387051e12144a077c24f05d5034e408800b04da0cec06986b701de01a43e6924320de087c81080551fd2143c1518369041d03be005826d03be11cc40880d3001609b426b84270dbe03ba069c4730016135c21384cb036a1dec78a884510c20ffc2d880d31a5106d613681df0dbe23ec0e640d78aca23a2014c02901ae23cc00541af8f520ff40dd88c10369058e2d381ba81af002c09f81bf02c600a406b9119067617246a440d7835e002c0df84730052035c23a912722de1b349298535040d073621381d307fd035e005813f0052479418f81630676035c88c82250b9206fe014816308e606fa06bc00b0052479419d81631fea0b5c68d80d72276073206bd21101ad073600584d7035e058c014830f05ae073443484cb027e023c203833b1fea486c8bb847503be245c2ba858b0146))) (q (q (ReplayFast.packedGroup 6 0x75e5888851160d073618e8323053625ea0dacc5f022a33020d8c15f1689063e3718fc70fa6152c33d82ce83171c5c75b80f90682238c37b86f3092a027438585610c66108c24341898e2e1084268908d1e321d641ff856d0b5d03fe47187170f6601042e287a7028503e638b88d1042903ce47187170d22422c35481b4800f001c09e8af4800f323466d800719be130c198859717e603cc5d6825f0922319c8478cd301f21c0c2e784750616337207cc2f105ee30e42f88b6281e7130c198859717e6021c3ee87df1f8e1dfc2a5867901e633748a5868519a6319c236909321c503ce7e38bf301e6319c420847519a503ce7e3917d0b9e152c33c80c72126389461c908523f203e466683ff08da11f44274007800e32348a380f318ce03fc0c483c719b906261988d970f5e1f7c669877f0086003c66684b123f204b461c808f079d03fe0798c6719b62fcc198871506c633743ef87e10f5e1dfc3a48cd308da333425891f9025630e4340847316c61fcc5b6861f0b4e061c79a843d150903ce66d833101e60d8c1a187df0efe09dc28285cb2456187487140f386621c541b18cdd0fbe1f843bf874901e62d8c2bd8303036233348fc879b187103ce38a8cdd04de129c61c82ff23f217bc6664007800e40540038c8d19b62eb404387e10e921f743e48fcb0e2a337407f8c6705f2062466d8cdd16c615ec6468c6705f203ca0c4cd3b19a609942668355018e17ec184853d04aa1a9c350828d03e21eb461c809d02e2406a07fc71519ba021c3f087490c9a2d8c2bd830301e70c2433c86c8800f32345d680870fba3f2c3ef832f134e2fcc0f284d1000e03fc6338d3b048a334c05b80b508ea337417c80f316c60a044a28d5c81e703640d98f511be6363407987bb1c860a4404c84ca81ff2eb45f981e5191a021c3ee87b50fbe0d4444290f319ba173c11a8185242e0b9461c828b05fe36341014007975a2fcc0f287e30f561f743da8fcb19b63234197871519ba001c5b182810af60c0c07f8c67030e34ec12291830396334c05685cf02ba1fcc0e685a7102503fe38a8cdd060615ec0f287e30f561f7c3d887dd1f960cbc4d38189091212342588137026a1eec66680b7016a03fc4498c3902be0fe414781fd039616ec2dc809909e9062638a8cdd060615ec3f187ab0fbe1f0c3bf832f134e04b40958093031e16ec2dc81fb039606140c4818b03ae4a5c61c41d78f4a140432b828f0571063e0f287b105561d8a003c71519ba1f747e58bad01b207bc2dd85b9000e319c69d8cd3072a0cbc0f287dd048a02d405b82f90b6e06cc3ef877f0f92269c096812b013207ec0eb8c390eca333408284cb1a2637246ec87bb03a20a4c0c78dd283af0be42ab828d02061e94372889d0d0e1402003cbad03de16e42dd81e50fbe1dfc3ee87b51f960cbc4d38351000e122424684b1026e04d43dd8ccd016e02d414580ff11260b9461c8185051e08d42ea87930a021d143d280990251001e1a88715175a07943ee8007068230d444990a3052e3f742a1866521b2146405684010836121a003c7df0efe2eb4197812b03de04b40fd8099012616ec0d9871519ba1f747e589a701b230e417f91f9020633342368cd30982352c09a80b7000e11f426587eb196e37246ec838b0af214ac0eb8df883df1c5466e81e50fbe1ec43bf87dd1f960cbc06c915d0ec6024c04c81ef18ce34ec1228cd3015a02dc15a812b072b12c480b42b58e2a337417c81b3134e036415a86530dce1bac61c839b0ce619948ba80f907291bae2ab81030996347a15ac15d0366269c15a82c518710ad62ab82b50206132c69041ef8fbe1ec48ae8099012607943b181b30efe1f747e5832f134e0aac0958489091a12c409b81350f76333405b80ff1126132c61c82ff03de37bc3738df0855705743a386eb0dce3f7461c82ff0556361c1014747a14630e417f82ab056a3624101403587be00d2383c3310e0d17de05d81368be3413c01a44f5831621520bac34303d208847f78355019e05d427a85f70be2229c24d85e08cb71c541e3412f866a04bc32d8c0c8c3b12d430e42c1852e0d0c35481f7013a0b02389c4b50df2190c377c1ed1b3d180643182ff16dd0aee0e78ffd025d00d612f81e90069073e08582ba83630d4426884b5039e06c22f7c35109a212d430081b18e2617d42f781b08c033d4428f8705039e3d243008f4a8d8b0d4485f41b1868612d432181b089971cf441c42459f96091215dc65b057510b61a182d70cda44420cdc31d20e500d60cd803487c71d1c149850080df03a4037807a879f48ac1e785ef0736086c362890c879f010c26583cf0e15003e1a1800f0b8614c21e7c6a111da23a491343c78c4e0d0c1e383cf11fa0c741f18e53085a1bca1f1c4970b8623a437783e30ca11efe1378fb28d030d0c0b4826f0d011ebe17c89128c3b190c37c44a78c3a0a5c0f684a68f4f07dc78e47a38852110a3cdc35109a2428c1cd86e9039e1c4a3ccc3031675054e0a881530fa5073e1a186790a3e073a3c8ce4f1c3a10f472247418e820052316c3410c591e062c386348617130c34282f91d961c04056886d10e6094c3e5874f030a0c2c16e4771816a1b5a3a6cfcb1f8e1b5e8a586d68e67057c71347278cca050a100c20105fa1ec48ac4707a3f20bf4183437786760dda2abc2f1051a) (ReplayFast.packedGroup 6 0x46e45d040e380a2038c6d38ba514b646ec3bf8827034d038e6d3805114a6001423a80b901c612ec2578441058e210433c8d171719038e25d91bb0a8a07948db80e3054107be33a8c770ec9014609e805083d70be460b41b78c4a3f72055ccd90d1231b2028c051179601445148051036e02aa066c6830bb502ae05580db17ee048406683570f2e20c43a7851723f62f4c34a8b2e819b12bc6e288251f8e241c5fc40ab805e2dda028c0ab00a228ea055c051019a07aa028c0ab036e03341ad81ef050a40c425d84b90172413c0fe8a7106ae30d41a9900f1ab2014427088310e9e021c28b8a0083fb413c5108a7d03ca021c1ab8c35099e1f741a9900f149e02b43da8d590466061c50a41ef862240c425d8a708157033425781ef06220cc47df836301562eba0f7c4af06623efc1b18bb311861f920f6c4b7237507ae2578fbf170506fe0f282a0836f0d6c19883630fca20140d3c475033f1e5c05c41918ca641c20b9c33109f105ae8dc8b7e81d3396c1c840cd86fa036a064c47f14e5030e177836281830d5c16b40479e9a3d0475c8e9f1e86011c7a74085a45609bc0b483430dee1bcc2928755092a126c33291cf0e221c3c2b3802a80e7097c00e84550182048a037c49b0942080c02f406d833a031c285825280231f441134007828a01cc14885c900da01cc148801101920e8c6d380851952325c0038c550186315409e806f15b6220464f40c380e60a446d38ca90746325c13a85c90686088c112813d02e62b6c4408c9f209e1e1421090ea800f0214008813d15ea0334039800709860a441d18c971b4e32a421080c3193e1a0c214914b10da206422c839701d221141ff824f0bbe179404e40c388421724827807b01860e9c8d088450bbe17942f040cd80e60a440088da70b9209d494f8297074603241a1832704460894230873b063e07ac0668421090e49e4875892121da06fc8118024819b0c7c82792170562069c3c240c984ea172445481ed08a50216003829100e600441d18da70b9204f43ab8af5134e33745f98ccd16c60cc43c384b106061f7412489bd01923f2c7e3803f0ee10046039829104ea17240fe807305221724008806d81420e84025842100d9004600880070df60bda008cc8d002230e41858ccc80230a44039801122de09d421085c90c7a16441a180cd025e439c01586490c8a001c88484970c7205ac0c8808f0109064637d80fb07ee265c054416b82d6027c110875505d105ae111822502d62c7c3b0412f8b9212d40eb824f0ce206da042cbed010900460cf8bed00e60a4413a84210b9221a40db81d70022023c042c12f049212c4666401180e60a442e48275084221a40db850f033e2fb409e80070df60d0c1938223044a03ec0b58323015a030c042843703221ba45f28011132e31cc7a7419180e60a440eb80070ca219e47658adb1622064455e419f8522108403982750b9221a40db819f03af12d4331824e836f180c1c988de833f01cc1a182910b9209d42108869036e03a40eb820d03de027c33b829f0c8e191415b86150202077c0cf807a856f18dc110cb1f05d507be37c849709361d641c98615053e3b6c32882e303bd075e434827504421d540ec81e10342166c92882b1109d06de148807310d209d409e84210b92001c1a1822501f60c8c18f80ad05d20b9433c81a11d960ac456d81d7157901be82787f300dd062e25a86aa800f001c148818b028a32aa0c5c3a500e504be6548c55192e2fb40978c26800f04f40c5835b00e6001c394858119bd062e0db8cdf06b6001c039871722de442432984b5031633746338ccd110234ac66980f91871062e039871722de238c2e481ef157a02742f1818a836f06dc1ad8007061e337a0dbc1b706b6001c8fe8cde836f0d6c0038cdf01fe03cc15c8c3881db12c419b87dd0fbe3f2c3bf90a51b06478c095805d0132024c12a4073975a04f415b829101da06dc84a872918ce11d41a0807315ea333466981150d1a487215bc1b701da0a441ac8cde836f051409e81b6831317a40c441b7991a337457a81b718ce0be46048cdd01da0a448ff8cdf1d6e03e4666888119a506de07689a719ba0cbc1a08291112603cc6668cdf09621b8c0db830316c634d45f981e52142021c5b5812b0fba0264049874c836f269c1978361049226f416987dd0132024c33c8fcb1f8e1b5c8498bf282cf09ac2f6889e81db2eb461c82bb08fe05146468167036e1b8c1998c67199a0bc414684b101da0ada0b3c145191a059c666430b8e0e2d8a0b3c29105761ca4383816716c506de14882bb036e337a15dcc39028a04f418582bb18ce337457a82df194d02f605e91c886170a4415d80ff05ef11b405442cf862e354215dc145057504be146812e857730e46468cdd0a3a333215cccdd199a1e8c66940ff8e2e238c31d80fe856b331478642ab852e34542d08e730ac2239a149cd690a2a1732148c145000d0a3e07e828b821202ea140c77f017e04a4246867e84ab0414491424586b618043cc8c46846b1bd437b853b04ed08560f280871a121d8a101c63f0e1d07b668881ed0cca17020fec7290c4e45bc0fdc65f08c907be88484b5054a45bc87383430b9209d421a8acd16222bfc0e782bb0f8e023c3ed8223044a240c2a1831f0db22c1a0c8c2a517da04f41968acd155e2bfc0c887c1039d)) (q (ReplayFast.packedGroup 6 0xdb476441bf8e363ada0bcc41b21d5043e0068197021e006c5798145095e284453440d7897a29c440d8bb28037043c0a2801b032e06fc0879249001612f488d8475095e05e45088219110e29bc533892723aa08148e18827016e035a0bccbb3237229c200dc10f028a06fc087819704ae12bc005826f003605e4538426f897a35bc0a6878b0efe152212bc4cd0696002c6fa871b13660a0c38786a104360afc82141bf821e065c0068145001606fc4fb8a97249221d457d41bf837e002c12ac4af049906fe0058afb13ee2a5c0df85b70e360afc5a7424d897603bc4fd91b9153d07167a2836d1ef5043e0878475038a22bc2368197038a02141268c9084a700141f7424da0ae12f44b68c8901f2249c6498a1123aa0814412882723860b1c0bc8a53015a02dc3bf8c4f0cf2173c110842112b20dfc5cc91a11eae06b20e2c00d010a071407c81fda06207be25d8afa83973b5c8184085810a043e006810f15e506f62ee84de810b11d4042414d881e1d42031c3411ca6018a042c1ef010a043e4578c8a810b07bc4578c8f03de07f40cb8c9108da12bc8ea820508e6156c25e84dd10521d24415874b0f56209c05a805d01de32246498c3508e611b40de80850c3e1fcc2d385771902313c5a68579021e0bec0c38fed2382072c79a85d3029906f62bb8c810af2182c30485d30efe25b46278b99021e0cdc05f80990b7606f409541ef801a2bcc00681ef038908be19888ca83f32c143f7825683df0cc41b187e5100a138423983fc838b003456a41bd87c610aa0cbc051179503a625e80ed124d035e3bf822080a3035c006805101d2065c6d384af17f22aa40a284d723aa05e405685cf049a35043ac41979552051423a9095090a28a425784bd1efa0fd41cc88270efe46ec5f8811516e903a602880d706961c84074805101ae1c841a588dd028a487c141905d0721014606b800d03fa065c02840ed895e12f441280ed104d065e23f842d095e03645548bdf08ea2fe484a81970f2e2fc20cbc6e3066212f441288270fce3f2c3bf89cb17aa2f5c27181371f6a478c088828a80a3035c23f800d01ae2aa402881fc81db3f2c3bf8ec509c604dc14791e280a303645ef819700a211d40764051895e425402840ed895e301c5fd8b79122a021c3ee81f901d9065e2578da108ea2fc4028c797040a20c408a805082d711b455640d7801a035c5548197028a446c2578731097a0ce426e8825104e3f2c3bf81bd02d628c40f782d101b634ec5ed416b895e12f426e88251f8e3f2c19c825302d60b4406d8d3b22962f720b5c4bd02d6452c5f841bd895e12f426e88251f961cc407980f90c5e09520cbc22f037a05140cb8c051822423c25782c706e62f6a0cbc1bd045e12f425784dd104a20ac7e58fc70e96065c06d8d3b2296303c5ee8a33081e0a5c6ce8b370af6447430485b70b9e0ce409b80ad0f3e43dc2b78d190ee6494c37c4197897a12bc26e88251f9605ac0cb8254837b08bc25e8145095e13744128fcb04de0ce438d834b00de37d413680db037a48ac91b8d3b04ee48540e28b2a84df12f425784dd104a3f2c0a28df5050609540e8c3391bea4a5c0e88fdc84ab12f433391b916f234ec5ba4253895e12f426e88270efe20947e58451001605ac8e182c7214a360c33c805d0f3e2f54482822116e908be25e814500162ddc8dc8a2883f312f47e5881f09c604dc12489bd021e07e2110c337017e024c095803f04a9087616086c483fb003482240518e9e014206bc00d155212f48188bde810b1a041379071227a3444042866501ad065e1a2819683f300fc05d405180a22f420b5c16b146501460438b74801b0034028813f17bd07be8dd8b7c801b0034028813f184106de25c91b9170d044e25d86d281c746e45c040c186e230aa006c13d027e094c02880e303f202e4117800d018206dc522847f14b21a24089819f141242f414f41b7801a07e405c84b9036e1d942db889b02260e64415874b191e4474305857908fa2d2a089ceb7067e044a0dbc9251921044e0f7821c81830cfc0db400d83f20d5c090819f054603040fc80b9001a2914344900f06ae20a43a486b905420a1c110400d86ae048415181f9018202e41ab900f03b602b42578dc510521d2441282b1081e02b440a86b90972135c3b491b1012a02442438c89189e25b41d684290d1207f4006811308b90ac662b868903fa0a845a942a38d2a22aa150c16907be0b141a9865323223f4a060c0c119210a7e0c388250f6a1f24859871e83fb1a240fe4253827e094a148c47d16ad094e071805103f202e452984b923722e62117c31101c508a638b8eb683f3002c09f8311050a11d445f900f099e02b482784af03f23564116822f04a60a44114904f027e133c0fc8d59117e0882148c2a31719094e5048227163908be62b82a316a508b652c8ba3044e32b2114c40f1059089e2078fbc84432914504923d14b1038e09e80e2840716c438e41a7804e210462b40e380a2038c09f81a714b612bc52c82c7238619e468b8a44834f069c64941fd8f921ed417d822d045e459a0d3c1a70016036c11486791a2e16c20d3c4af034e031468b41a78976069c25d84af2372470c5d141a7a3722e32071c13f00a2038c64981a7001602e440e84bb03fa124c52b41fd895e13242e38c56834f294c25d84af0992) (q (ReplayFast.packedGroup 6 0x23e40c788f480bf0cc4418874f23f61f9c5e34047805a12f425784dd104a011c08b805f073a00b402384bd095e13744128145068e001413181611765017e1a08297069a03dc6308b2900be2e9208bcba3178e05141a3800504c60582023c02d022e2e62016c02d0ffe011c25781af01171ffc0458359038619e41638afa81171ffc90281cb00aa2be457d856515e501561a091390cca0a5c48d8fdd22a20d3407b8005011609ac02a889683970cdc57d8af9043e2b220d7d27b15a900b601681af0ffe080c23a81ca835f00b402382030ffe11d476b91b915aa05144fb402d805a1ffc02381fd005a1ffc02384af035e2b2461a8af903b6371457941db90621d3c69a8517151106be3ff8fbf15f2041619b8d9705f21f941078805097213844fb8af3080e0ff42fd80c723e900b6023802d0ffe04140a28ad4820b0d3407b8004805b011c3ff84af020a0b4401684bb237207140d791c3028a2b120e2cadf028a27f2016c7ff095e2b840a282d9005a27fa082c7ff022e2b52023c3c5008d023614b834d2272424c14582e4808f041493d8047011a32740e28475212a32548478c50838b011c93d8c9d095e326c16391c30cf2424c62840c5818a070e1a087290cda1bd424b86f30dc23ac44a4404786b2136c0798047189e1a646454105878a04120cecd0116e60be49428c7e82c33f1c7e5912d10fe07c40ce809d1e3504160468ccf097a1b4c0f38a66811b070c0468337095e12f48dc84dd104e1dfc05f90410132041484a84bd09ba20947e58827045605840a2817f0dc6272c073417f897a13744128fcb02fe316a0b0ca71110e039a046c4af097a1374413877f2082041405f8099104a3f2c8dc81c3045602340b081451962260c073416194fa2264073408d895e12f426e8825038607140a2816103b6023414b834d18c2324a0edc4bd095e13744128fcb237234ec0ed4161828a08ac2288219097a12bc26e88270efe0cdc8ea820500ba08840b08988843312bc25e84dd104e1dfc8208105017e02644128fc72372457c8ea8205131202ea0e2c005097a46e411581c51a6a29220e2c4af097a1374413877f2082041405f8099104a3f1c8dc915f23aa081445080ba822f1c6c08b41c3878a080c25e81c52372070a101c3550e2a19b483c82b1107a125438890750391070e0e181e7828a32220e1ca55038600120e2c4bd237212bc25e81c509b9076e4128fcb097a04d409b84af104e1dfc8208105017e026411589770175071625788270efe410408280bf013220947e581c5028a12f4115896d0bee04d20e2c355038a1c543369079056220f4162849514a614fc0aa41c5800a294c0e1c71b04dd06fe3278b9c837712f426e8827104a08148ea89cb0fa601743a0417f9a7611d465241618dc6272a023c339008d045e0a2826f000903de0cc921681cf360c05d90a4815f02bc0f340d3812e2a5a046cc5118b612b4101860480f304543ae848b0409017e1a3829722a244e47ee82ab1236199402f836d11aa0c2a02fd0c100aa0582023c72521f9001608b80050ffe135c0a5834700be11b475b81bf0eca19d425a847d10ca076c3598ed720261a3c2db82c51e36113c2d38325053614fc24e84a312f602b42858079205a0fec20384e1104a3f2c7e3808d0cde12bc0238a471a7627d2023c4e110561d2c3b3817f0c16039c0e38046811b169c33787f680bf135c3ff814b000a023406985750b4e49bc1eb83d108e639cc76c805f06da2c8c15a918680bf001408b805f0ffe3b5c1a3834106de3c9c128868f1e36194c25783f309ba20a43a486cb0d860bec3418c6c81a7001408b84d70ffe052c046805f068e0d0407b848701a60db446a81bb047e08f480482410536493c8d540d389ae03dc2438005022e1ffc0a5808d00be0d1c1a0836f2182070c80488d9038a216425784dd104a034c20c81ae838b001426b87ff0296023407b811700be07142578219097a0b420e2c005068e0d041b7840f09e60bdc0e24219895e05fa07bc005022e135c3ff814b011a017c1a3834104560eb423986b304320db446a81bb047e08f4804824124a60ffc37a9187080e0af42db80f709c20a8441589330e963eb4151860b0bd5086635984d702960dbc143868f080e0f3410c82b908ae37920bfd1b905a5017e1a383411bea1c6c02f92710375023608b87ff011a02241a98927104a209c7e3877f02fe0b8c8dc8b2922be2c6a0bfc32f164d01e61a0880102fe413403c408d89ae1ffc046814a80bf090411d82bb00be35ca08bc0050ffe135c14b83411fba045c46c833e86a7283c8dc8b20867f0a5c8a883412146199448d8fdd069a052c849907b055615bc44b849b09420154235870d06da1dcc6a28d231b22368c46a8473141500163ff84d720761de400290fc83b7113490140d581aa076a197d1bb14290c2e11e81ba85ef1ab47ae42ef8c6218a437942e3942e457c50342d9a3e627fa16bc40909bd0b4e5e28b9323862f0a168cb17159e470c58a42bb8482238215ccf431bba071c7ad42199d7e08646de83d7038e3b0215bc4f7104d0ac638a83ca854337cc7458f750542390a151cfad1f3a115c77342a18ede3e0214fc337095e04aa147cee508ae3e6a145c1a50ee50a1e86081c3201223641ec423f86de08fc0dd426f86720b6212bc25f03d20cfc2c142199d72) (ReplayFast.packedGroup 6 0x2872071c4b9237204fc071813d005e001451d847f01e5038e25780e31f7e3fea071c13d14e1033609f80e3000a2ecc06980cd173221445d840cd895e03345c440e3827e12e407140f394a6214453740e3a36e12bc09e8a530cc229c206bc40f0559034e23f802e818b0bd43448776805f04f406b80c5005e03cc069813f099e2e6c056822706223262069c13d018a00bc079869303da034a017c7ff018a035c09e80e3020a04340178ba8821b133c0568451001a04c42578a1f111e29d451582ff010e07941248ec50fba026404981030f6a08dc11985cf1aaa1bfc33c8a4b0fd2063408c41058ffe04f434984b9001a03de07b883681c711d43ff800d065a031406b813d0d2612e40718a1f095e112c8b18bb481c700bc53340d3827e2e6a062c0d7027a034c09f84cf015a031407180f908ea0c4411640f9a3f21dfc413848f088503de1968e6281e30bfc7b340d3827a03c434984b90f2e209c3bf91f901a503c607884ad01ae04f4002835b017212e43cb88270efe47e4198800d1a6e112c0db40f1827a00145348797104e1dfc078813f03b903c609e8a690f2e20c43a788270efe00148fc80871431035e06b84af027e1ffc006833501ee03c425d896523722e6a078c0f1193903de09f80d7027a29dc2848a5481e704fc52a40f19f7e2eda06bc13d018a3fec25d858901ae3fea071c7ff0019035e25d80d3827e00140718a36818b1ffc078800c811b47e4521882f171501b611480f9090d017e132859f0a1e01b202ac40b13ed00b636989fe800b12bc152802d00aa017c002810f0972003426e808b90621d3c0438ad4805b0514002802d01160ce41a591d10e420d2c41e907906b20ac424a828320ba0552045c05f054a00b4002810f0972003402884dd104e1dfc16c80c504990156152800500be003402a8145152a0df40874055854a001400684d70296017c1528005001a27ac01684d701162a8c39089eb0cda01544ce8a9901a6029c24287d10f21022e02f82a5005a001400680510992031454f405f895e0a94002810f005a017c04584b9040a137408a88310e9e021c84a8c4e81170a94002810f040a04540169095171d017e0a2802d095e19b41a082a5000a01440879139040a04545088a48805b0a94002810f001a017c3cb88310e9e00b4046808701162b52046c2a5000a043c25c800d028a40c454a408b828a00b202fc08b0596017c19b82a5000a01440f2802d095e043c8ea8797040a02d4413883102221dfc3a780bf010e02640a2808d01e6324c37182c70d1606ea046c341054a022c02f84af000a043c3cb90a30cca0a5c48d8451005a01440a288310e9e021c4128fc723aa02b40468c9306a24a5c17481f709a2086c20083dd0836213c202408d81de452c656408b80be0a94002802d095e043c3cb8205106204543a78087028a313a02fc2a5005a00140878145097240c45cc402d895e0a94002810f09720034016805f01e6022c3cb88270efe0b642b28aa1237227f2045c02d00be03cc25782a5000a043c028808b10a622bc52c856514b5022e152800500a2043c257802d00be03cc14b83450116159406b405f805a12bc1528005021e1144006805f0f2e20944138fc70efe16b416c89f7237603dc9248a9480bf0a94002805110a60a9400284af021e081408a8a48805b0a94002800d09ae052c02f802c811712bc3cb8a11104a318453e405f854a0014087845121ee1e7c02f856f0ee6428a02fcdf503a20a0a016c4af054a001408784b9001a014401682550f2e209c3bf82d900be46e44fb405f86820a94002810f08a200344f580f7153e2a54207834b0e3643cc15f85cf138e1bca016c4af005a017c25c91b91491017e2578eea805b2844102811514350016016847f00be1ffc57c87ff00be0234016889308da03dc257808b000902f610f8aca800b1ffc02f808d005a224c23680f71d6e001406c835b09ae02f439b8a8308fa04145638acf081204e207bca9b152612e4107408d80be00b43ff8005028a12bc06c81c509ae224c2368ac515b21a246e281af105202f456e847d0e922a0c3bb8ad280bf00b423f88af005a224c257805f028a00b404680f7097a1374413877f104a3f2c25e843b054a0cdc096812b0132024c09b813500ba03f4086876b0e72250c08a897681ef2e8c5c68079173902f613281450cea3adc3b2886505920b1478d8737063a0a6c14c8171039225ec05e84fa811b11b4016405f805a1ffc26b800500ab27240a54005805a19d400282c910ca0b1478d831d05360a640b8850b04123a9a023ceeb18b500b6023802d0ffe2a5a023c4bd005a011c02a8475212a0d640e184af0cf213744128fcb1f8e152c5dd8d3b172d0156023802d24f612f425784dd104a3f2c02a84db01e640c40df4055897a12bc26e88310e9e209c3bf88251f960a9493d834100aa045c19891d509c63ed48f1885b00be017407e803f010603dc0468b970aca2e5208bcba3174a15945ce4055897a12bc26e88310e9e209c3bf88251f960a9493d845100aa045c19891d509c63ed48f1885b00be017407e803f010603da08bc39d1745011e25e84af09ba20c43a78ce9008e425410184bd095e1374412802d022e2e3c7e58d3b17762e7440f81450e5a029c53487f11c85045e23a8047897a12bc957804681ef04743ba873d02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x12ec26e8825104e20c47e58fc70efe1d3c45b875f19ce00fc0818113214a360c4e5808301771b5c05d4113819a452c05a401f884209d42f680c7003e0d34089859b0b45034e1a6811322ae05a406941558b92062a097c27506861724394862703f61bca067c351019e42fa092c343096a08d430b83430e25033e28f86ef0581000612f8355017e033c0ba84ff0b6e172c0e680011fc100468748010823309c4097411786461a92089c26b0949039e1308124817f027c12b401b88a2006a037c31b00dd02660cb8bcc81270a940874051854a0142044c34321dd019619188bc805b16bc3854015805a005408b84af139212d4458815517660194049846901122ec2049ca1d08162e9a044c565175501960168015022e12d445889c908da2eac5d987cf176101567a980e6805f1d6c1c1402d822e11f401684bd02aa00bc8dc8a5c805f00bc04481bb005e00b425e884d095e055400a8117000a0cf439884b522c21bd4053865300aa28ec26e8a0d022620a202aca41142a3edc399402f8376045c00a84b51162001400a8117005a05540178055097a213419b84af00ca046426e8107104a209c7e58fc70efe02fc0498099112a29ec8af86d7149a464c5174099805a12f40aa884d031e29c2032c4bd109a12bc53c8a7d00ca058202ac4bd109a0622017c117096a005419e802d097a21340aa80050b4e45840c4802f1162169c01684bd109a055400a805504560a0c7fa8e75140e284c37e8a1680ab12f442684af02c2015426e8099142d058625e884d095e29e40b08a7c805f12f4426871b06da00bc02a8a13031e285a017ca79005e28520c4c413035d022600a8279022e0cf439884b50dea461c33181430b16077c2b8843280ab057c2bf924a805f15f4433402d822e11f4016801524920554017805513ea21d4577405581120054016827902aa045c017833d0e6212d41b780a71dba015437a91871c9211343108188811300140178155032605540168015005e001419e8731251e029c76e80551c4e057c4f48089236d06ee23f811683272b0c55b81db13dd044e3a481ba805b045c23e802d002a104c08b402d805e005408b81550226077420489c903a21384413877f03ce20947e3802d22be07140c9880903c9079e24484bb05b1079601781550226077401684af049a1b4c4f641dd93f62c5c0edc40b12d1044e08989f48327055400a8117005e00144e4833d096a169c8b0819303a246244f480892371074658c84bb0da627f20e5c46d09ba138425c840915cd071636989f0836f102425c885f0189045e08b81b7175102be7e590a5015e1f4a071c4bd095e13744128fcb01c506de08b81b7038a072619a81be838b00145c141b7822e06da0ddc3011ec106de0178a96822f00bc08b8af10a8e05545338117836e05540dd8116836f05540db811701f200bc2428af8822f00bc0028117097a46e451d41bb866606fa0dbc155005e00140db81bb237212f457141bb895a27d451c8337037506de2568155036e00bc0028a3b066606fc4fb41c38e62144c1c641bf895a06ee0858118836f102c2a041af9486063c51f411395de044c575419393de21d4561417182e21e5a0c4c1df24220e020b8cd1d104d05560a28014823312f415b84dc820b44b47fb4047808e3292045c4b91215005600a80ad061a12bc082802f152a04640458dc5016904e66158c2500f2304a09bcc9d01f232c208ec19723f22f82082c331002a02b47e8802f152e00bc0028ab9010e1f7c3bf91f9026e2bc2013cabf1586009c0cb4015805e135c0a5810503120052082c139020a12bc649811d02a332442b28170823b11fc08240b78aca02d62368ad8802b04e4647815502a204e40828b99097a2f7c4b68005184212bc8ea820509ba02dc05a8825104e20ac4148fcb0efe1d2c3a4829f017e00fc08187a5002a424423f8c91031a047423e896d0ab632042bc85770c12182c2e985bb0cae140433e86c2831f12f425784dd01de02620b0c09905ad055609c8c8f02aa054409c8105000a12bc25e84dd10521d244128fcb18420584648818d189e0c243268679169a15ec18086c8831b34ec0b8c46d191505868cd8d4d191634ec6274155895e054425e84dd104e1dfc4128fcb045604e406c80051926360c852809911d614445c04099904a3f2c6c188270efe12bc19b829f017e026407e80e79f961b8c0a980e682a300bc56a8139820a22bc09bc02f152e00bc04387e5100a1e5c2368af281e711b458440d381e6034a09acc1f184a081c6164119805e001408c410d9d8a042c58081f9155504160178005095e041408c84bd09ba209c3bf810c82332ad456b80cd01f21dfc56f882708ea1e5c56c410d821a2e6c8fc8b80821b0a7c644810b184104164578105005e045c0c4802f15e247e407c877f104e1e5c4f38b0d08ea2c62082c8af005e045c082879709c204348fc877f0fbe021c54b4117800a2ae2086cb0115fa10242398ae4820b209c418877f0e9e47e40438a9881e7455c2cc819281c703bc07340d384f603ea066d1f915ad00be09f80cd062200bc09e829101a604f405384d7005e03343ff8285001a1354090847d08da109c3498f451c6612e47508fb705660bfc17a8f5f1b9a111c1ee8642819b04fc01780cd027a11b405c40cd805e033407180f3081611f45d340f3827a) (ReplayFast.packedGroup 6 0x1ee4578145005204f456f807b06fa024a03dc029004e04f456f80b51d8a042c23e8b0280db12ec07b4029828a01ec25e8029004e12bc036809300f2475405690310836100400a821d189d01b603d806d097a058203dc145004e01b409e8ad5027a0df40498473157501b60a2802701f2017c64480f9066a12bc0458473199500fe013813d01f200fc03d805f88fa009a01fc13d066a12bc0458ad48053051402f84af005201b40cb803f012622bc0878c2c807f12bc2b2803f1b8901b6014808500da02dc09b846d194902de014806d01f212bc0a88c88810b009c25780bd0aca11f409b402980be00a40cb80c1016e0212060c13d157e2ad41178ac2816f00a409e84af06fa02da05ec335095e022a014c0f900be0cd405e813d0052030425d80cf0b2e2b52067c0f316010306586846d160902f619a84af0aca022c09e8ae080bf051402f84bd004e108c00a8275075a033c12980bd01d2308c6168927018204d441240e9915e017a067c05f004e108c00a8275095e03e405d80bd026e15942398c94817b172425a81d7049e19c43018393221d02ee17f887880bf051400a802700be04f41298ab8816f2b8455a85650125017e01384af01f204f402f8ae1016e2b5a02fc015027a03e419a82a5095e0bfc124808b011e01ec236805f017a2c3203dc47315f9017e2e48275044605e41a1842303ae0464892878d24f205da014c16b1555009e00a8027228e051402f8029115e3202036c335097a12bc485405f828a00a4036805f005201ec09e8ab715a60df4042407b80be03e41528029004e005403d8963017604f456940bb81f20cd425783610fca201409e8aeb03962b9203dc13d024a2b9202fc02900be01b609e8aec80bf00a4013801509ae1bb400984b515ca03e40368ab68053009c00a9147028a009c257801500be00a403d80bb054a02141028115115e033c62c40bb80f612f4014805f004e12bc00a80bb195a30ac204807709be326c4128fcb024a316469d846d194502ee457807b8052017c03d82a5010a04f425c817480f7017c03d813d15bd01ee014805f095e0cc409e8b15158210247328ec50972042c03d40b5827a2b0203dcb0b08da2c0a02fc02900be0a94042801b09ae02d403c88af00f6313a05ac79710621d3c4148749002a04f46748add0af202d456286890eee1b0c0c88a82816b135c03dc893090d017e03d88af1842017c03d88af095e12f426e88251f9603e4627818d191101ee02f8029027a12bc03d882710621dfc3a78ce9156a2b742628ac5036e02d203dc4e108122bda02fc02700be22bc610801501f20494644405f802a009c014813d00be2ad407c812515ad017e198805f157e1024954405f804e005407c81251602102453f4029804e0e9400a4027828a0054013813d04be00a403d84d70e6e017c6438cc915de02ec303887905f2318a05dccc71992169c8bd8b5e80bf00a465d807b00520054013813d1972017c05d84af18ba1b34342855b177102ee00a813d00be097c1a686071d323f243ee81a50346048c8768c8119ce30ba02fc491020100a60a28029027a01ec257805f1962340458c833108123bba02fc07b00520054013813d04be017c20484e1104e20c43bf874f017603a48fd8c9281d312bc62d91e30a2e339c0478b490f7e307205dc0270922005202fc4af195e2c5c8ea84bd015a083c181819c805305140144055897612bc45d4031897612bc082402989760054013822b00f612bc06c80290062102426f8825104e20c47e5877f0e9e01545dc8e9900be207c42d8fc7002a097c7e5887f1d3246fc20c846d2012326c2f891f91855017e6c184af18b2257c1ba4055895e04f484b8ade8063005409e84bb095e32b458a833109ba20943f38e9918f900a6013807b017610242bc84af09761364418874f104a3f1c7e5802900f6135c39b801501b212440188d8300be3e8407a8e0f1d56392c01c812701fa015202fc5a70d36017a018c13d095e2b1467382c70062241c559865d0be22a0a05dc4af0976005409e84dd10621d3c4128fc7238608ac06c80bb1d32452c4ae8c5718ea03a42368c7081772b741688ce700e62afa013c14500f6009c12d84e1007f20c43a78ce91925009e03d84af01b2009c09e8243007e065c7a98cad115e2c5201fc4bb095e137c413877f104a0cd405d88b70ebe00fc08180551dde32b205dcb1515be165c5584027897601ec25780d9027a137441288271f8e1dfc013820523aa452c04980bb032e22bc087c0ef185102ee7e38fcb0dc612bc19a88b70ebe054c041803f020602ea013c4bb09ba20c43a788251f8e044c6738907021e009a089cadd01de2a9a080cad312c22b1a03dc01504ea108408981e90bda059c063919d07fe3c6418e884f074e03ec080807a8227051400a813d0b92044c0b4818919ca22bc0c7418989ae0624615418f897605d68188ade82d3044c00a85c9084204f425784d702d22bec25e91d509ba02b4413877f02ea30b40c4c01b0eca121a0bac2750e12478a0b4c4af097615940498161a0623082089c015084209d409e811319ca005413a813d0842044c2578af90f121b8c19a80150b920d0c13a84af0efe22dc3af808f044a078c3dd82a91922005413a8878822712bc06c811315f612f426e91d5104e02b43bf8709116d044e19a84af0dc6)) (q (ReplayFast.packedGroup 6 0x4257801501b600bc03287290b92189c8b7865f0726180c2c38633080e0562032c001002a036c0b88a5480c30144000801501b612bc2b284bb001200345298a6f065a165c0b880c880a300240068001002a036c030805080c7007c0b88a7680bf04fc0044051801204fc013c01f19250026000801500be036c028800908fe018a004c00900a2005406d80650f2e369c00a806f0e6a009a037cab9104e20c43bf874f048e0332032c051002a017c06d8063895e159457c405f80ca0146028800900be00d4034806322860052034c29d0029018e00f819700c601a425783490aca2f9a034c01f06922fa202fc01500a2002406d9143053a0e8c02f806901663b2c3418349192101a606d9143053a0e8c02f84af0aca29044418a5880bf017c00f8a5b148602f453e4063946628c44288a2480a312bc00484d7002a036c031885300a201a42b2806f032e07245ff4069832e007c0e48c0080c7002400a80db095e135c03180691b4e01be3948027029501a62b2908f097a293c01782c7148219e43cf903114b1018e00a85c90686036c00f8a770f2e0724418820514861d3c08a8da714a229f43ab8a170a2e296c13987311fe900260048af7003e018c0048afb12fa2aa2032c01f15f5018e01a8009003e21644fd89ed00c627fa004c00900a2024c02f8a6d00120144463809300a212f40058063931e4502005c01f14e10026004806306f6065c00584bd00ca2fc43e78bf700d2272403b8bee80d30d245ef4065803e2fe2031c00b13c63f2c412806324261e5c66a4063803e231c67140099452018c537800914a601a44e4806501de28fc0e48a7280cb272400f8a43039229da004c4bd003e29c451d800914d9018e257800b14d2007c2b28a70803f007c3ff806e803f000400f800d00c9007e00a865b003d00a6005819e803f0004014801f19220cb400580c3017100be25b82da803f0004014800b017202f403184b5003e004c00a401f8052018c0378073191e00a400a801f05ea00ba00fc029001602e444d801f0ffe2f7a00fc029002a0d0c25a801f005f0494627401f89c220ac3a5857710521d243b388250f921a24062801f0d8e194c0178bc10df100be14685d305ba053c11886570ed200bc07240738052294a031c001006a1e5c078802900c501be000806580524112031c0f91911002e005801480c30cb40614029800200a400a800b04ba0cec94083090bf622b40b18065013500a60008061005200340cb801501b6002c0318ab90f2e20947e589e31475018e38d834b09a21c3c8b685f500de0cf403186af041637d2014c02900c3196c00a4029827e0004014803581b60052014c4b9095e018445884b5006a00a40de88270efe47e45784029895e05340144061897212bc92488b1096a1374413877f23f2333a02fc4b9079101560ab8d32804f45bc32f86270b9209cc013831f01120e4c023c27923dd01067dc88b6807f103c57b403597ee1e8c5f7402994de1e8c5334027867609cc1b7401f85e61af200ec3170a5d006e2db821480130cb42cb4001828a0004242801500361244000825f0052451c00f8009095e00d400e817f0002005400d800904be07a40cd8054803b002425e84af003e0054000801b04be00a401a8491003a322403b8c131dd611d4612401b80021214013801d003e002425e8001095e00541a1865b025e327412d8077185a006c3369139008d009e00f8001002a04bc01a8475004d00d62ad8c8e804f0054000812f003a007c00484bd095e036426f8825104e3f2c7e3877f1b0604740138035034e328201ac009097a12bc26f88270efe176c33c801f000200d42108c9923f230a4336860e806b12f426f83850aa6209405685cf0c362562013c4bd095e137c413877f104a3f1c8bf819712122f8c3af88b70222041c071401f915e002600a80010cb604f400a801f04ea002456e825f154e2b848d3849280130054000865b066204f400a801f04be09d41b187e5100a007408680090f2e024a00fc13d15aa009c00a801f228e04f40f7801f002a0004014813d07fa05ca014c0c703d210848ce85ed01a5009e2428000803f04f456a801d003e005409e80010cb640c425c8093021a002200fc015025e000200ec47f0001002606081968003051400a8029228e007400f80150052097c1a1803f0002009c26b87370836031c07d808f013e010402f922b006a00248c085f90be602743c786f280bf31ac61e84af116e1dfc3ef8d63010901061a184b50dee1bd42e585c30cc61adc020403f828a00540149147002a00a40f4825f0686009c26b803f00be007c39b801d00c202fc9158833006a106c06380fb230200242fc85f30a163b640e9809d07b2125c03f865080c3000400a802904be009c0308473027101860f58878803b000400a8029095e107c00e403f802a00a412f800101f202ec6448027002a00a41a184d7096a022c39b86f70dea172c2e186630a62106c06386b68003051409e8af9002a00a409e803f00f62ad426b800100e6469c5708ac522be21c44028061124e2b5a03dc0150052451c198803f002a00a409e8027095e124405a807b006a2a0a05acac3043e2aca045c1e904be108c05081d702aa05b42cd815b0b4501ee12f841b018e0f0c07d401f802a00a400f802680530514014807b1921021619a81bf1935) (q (ReplayFast.packedGroup 6 0x69e138815a8347009c09f8177062211fc054419f8efe426a0cec13f0199066e00381128313062405a408d811a03b20cbc7150149065619680970501064e283851a8323021418080ce831f12cc003418d82ee02e20c4c097022505fe04b8a5c82b71ca40ad417788e205dc0138179827a044a0bbc13f08ea04f4238846d019a038c1988175860e05b20b9c4b1196505c661e82f118d505b60b584b101f103c604c80f111e201b20b5c3310256030c08580f882d3033403790470209059e09b87070201058619690a923961af20adc5c90c4e45bc32f860307261e020a9c153109623dc27341539096054c1de83af1c01054e6fc83b71f0901a60b0816919aa059c03481531876323c670816b19c605b4634815b199e220457b83570c5905b6034815318760d44316416b86623f0c8a54153854a05ac0a9806882d730ec034814702d6059c670416b82d23354034814115ee29b419682ff10a2002c671888b17e905a6238806882cf120c0344161829201a20adcc6919c2056c0348161191e01a43d7816388ce02e20b0c14115ed056e0a3806882b312cc4ca4155810621520a9c149191d00965878024813f027c0af80ba824f01bc1b68269024d05461b680a481df03b434280ee829f23c423680f681c703340a680e302290536013811281c70bfc06140018002038a09cc3e1095104be1de812e800300040da413780021db2054c001015104d60009100825f000420b4127800236ca052c0010149046e000811a824700045bd411d80022aba08cc00113a904560008cdc82270004535411180021052087c00117b104360008c18820b00046334103800231ea080c001197d03e60008ccc81ef000457f40f5800231ba079c001192d03c60008bfc81df000467540ed800233b2074c001198103960008cf481c7000457440db80022bd206bc0011599034e0008abc819f000458840cd80023232064c0011905031e0008ca8818b00045c240c3800230e2060c001188102fe0008c42817b000461340bb8002311a05bc001189102d60008bac813f00045df409b80022cea049c0011661022e0008b24810b0004545407d80022dc203dc00116c501e60008b5a80ef00045b7407380021042037c00117e501b60008c0a80d3000466d406580022c4a031c00119bd01860008cb680bf0004619405382ae0baa028c3f108bd00fe0008c43157a423c60c40078002001a01ac001028e001a018c001173e10c4613402f800220d2014c001048a32a4613830116a1009e0008052803f0eb403e40058002001200ac00119fd002e69890c280131304685400583622e42000c0090ffe002c000800500120b0c822400b8002009c004801506ee002400a8027073e007c257802f0016159461e401f8016002400f80351485009e01f80270052002400a825d03d200bc1a389c9027e12bc00580090062159456040278052014401784b9095e00fc00587d709be20947e380271082017a028c00b1475009e01780150012009c3ff8050804f0d0c004834d1f8e07a4005854b22960d2412c8679004e30aa01fc4af005212ec26e8009002a07a401f834704ba00c400a800904ba00bc005813f104a3f1c4208ab318f2452c560403f805212bc25d84dd00121ffc0058051007e28f41a48c2280bf304c51a80d7183501460058ab8807f002c004822b007e0d2443e80ec807f002c6104035985a0d243ff8ac28053007c61f800b8002002c014803500120d1c00a802f03d209743cb803100a2209201ac00b0052002400a802f006a12bc3cb8825104e3f1c3bf8841116e023c1d08c6900ca313a01ac02f097612bc26e882510623f1c3a78841048e2912014c009001600d400a802f068607a42578797104e1dfc45b808f007e002400a84af005e1e5c413877f116e023c1d08825003e135c02f802908fe1cda014c015001207a41a1834d096a1bd437b866311d2069412c87ff00522b5202fc47f002a0024257802f0f2e209c3bf88b7011e0e8441281e906860d3425a801f09ae1cdc37a86f70cc623a40d2825900be21443ff89fc80bf00243ff89f2804f069433581951cb9002e01a800b003e00bc3cb88310e9e009c4e48ce518da01e48004027803e009c6b18c6c801700242578035002a00bc1a181e90f2e209c3bf88b7011e002c01fc25d1ffe0c9c29385c3042600ac0d285f91159002e0048015095e00bc3cb88270efe22dc04783a1003e009c0058ce3081e29fc23f8ce4806b12bc01a84bb09ba20c43a78247005e12bc01a84bb09ba20947e38841007e313c004801503d212bc25d84dd104a0d1c12e912d00a33f1c420813f159100fe01f84af006a12ec26e88250012005412e813f210a05c4578403f8ef2002201ac035003e00bc031802706922bec3ff8008806b007c800801f03923342014c03f02b100362e4824f03d209846798e3e801300bc02f800900c200d4014800d00d201445ef885117ed01860178029001200340b88bee806b017c0288035095e0182032c4bb10b9018625d8029001200345ef885d17e900d602880290012003400084af144a0dec0ac402f800200d2014c05f005e014425d8009001a03dc06c801501b601444be8c8f005212bc2b2829d192100a6004800d01b200a4413877f23f23222017c0610002005406d8051001200342578565005e01b414e8a58805f) (ReplayFast.packedGroup 6 0x1846b7888b17d500263ef877f01b212cc8f18071068600c465e8719111222d4571865b001100c63ef877f01b2478c038912300d2024404a91a9066204ac4c887dd1f8e0d6c0158cbb229602e4018817715c500c63718fc71f960cc48528d830a9645f490986cd00ba03f433d85d10caa1d1414a80ae80570cc4752872b005604cc8508c2f23f232ca015c4790662051c03883631fd60232007c5ff001e120c000400f890600ac00785c50b7e055c3948c790c461b8432986291392425423a84850fa20bac427815300be040444880e88057001c0a59095001e172400385bf0b8a0d3c029891f028606840d2916b04fe00c2007c0430e52010400786270112442424c8d3f0056161c319912303fe45bc03282710d3e03ac23a848500a6213c1c080c902ce01e2020c0430e52001c21289370dba18ca007c0650e521a7c84a830f0086029c0338633080e026437b84ab0966044c0c4800f024e011c2428475027e010470e400f8e52026437b84b300ea022404786690056010c033863300ca015404e800f034a0fac3a1409d82ae196413f40558056497402a409980ea1ca4044808f0cd200ac0328317062a0cf402ac15700aa0b9c0d0827e811f010c39480670c66101c03282ef126e1bc424a8499095612140898189065611d46868405015a3eea03ac0430e52019c319806500ea0bbc37883191a9d01d6021808f093216d4191831f0da20ba2020c09900ea042c02080b301ed01d605b809b017e034c03a84bf0d2d026602f810b0201023e0218729121e1bda046c1730259019e394808900ca010c2c785870b3200ac033872910ed022632f8321092e1bc2033c27f069a07c42da84990de21bdc367878280cb1ca484a804318f218d42cc815b21ea0194003803080cb010c394841d0c7100c605380310225010e2ff8483000e000484a80430b32186463c815b022643d405380318312030c71180311c5a0bf403d40438e52019c0218089169d010e394806500ce18f4021827104ce120c2ff8001212a0c3c2e78089000e11d405c869f0de21bcc3708495062e0c5433c814b0aa204ec0c280ad011a023c11c8122811f41fc037408d8f6e1ee43bf886f24ca0232021c5ff09060004033872900ca18f4003808f04fe010c12086f3062e47c2047c5ff09060004394800722de4424368849502960d3c17588470275019e2ff84830002184c2e285bf02ae172400380650e521b8432f8113014e06242b483131c6238ec71a8e291c6638b403383b50b09019603280898cbe19a41c9407182fe2e9a032c6110e5217fc5a78937000e00041f6873f0295010e33488a4801f161c34e85e7034a15ca004ccbb17d60184259833106b603641b18d0b00121f7c24484c301721f0c7df8cbd174e1c64021834300e2003c37b86f518ba32cc2e1809d039e30ba025c63700d100fe017814d005100be0a2802f0112004c04c803e805f00fc38d8063007e012c0328145005e04fc80980db022607a41a2912d0efa3f240d281b306760c14109832911d23ffc08b808f0df212ac45b80c280cb00fc09f8145202600bc02580c101a61cc4396811d00ca01a42eb81b30322033c7a5857b1b963d1a060c03f0e620514089806900c6484c037402f811201ec031802f007e0514089813f0e6201a4037921301b502863988068805f09b40f4802f0bb210bc0cc8917041100be01f8145027e00bc04cc72d0229022638d803e809705140a6403f807e012c052406d88fe03b2025c5ff067609cc7fa8000807f051408940138d72044c01f8013026900fe09f802f8d72044c013802f01a6019406b82f50d0a00042ff803f014a1acc8098f4e807f044c01780d7004e053c069402f820a00bc0899241004e02dc92088f101da0b7c23680e4805f1ae40898027016600042ff80a5005e026402582df08da1a3a017c11301661ae400085ff026a049c013802f016e130c342803f0e0221ac437877f0e9601b4062882f08da0302036c0ad1cbe173c2399235026d00be08986b90bfe04d41a382df11e21e84072846d01d9004e2ff8001833601a40008027005e0d0c009873104e62d54044404b81e2043a00ac335066202f2009c00100d2066c013811b005e01ec0258261020a0334061806f02c21c1c07c84b5053a004c236801480970004034819b004e036401785c90096088c1d0817d02d1012e08d8d1b009602840d48c448097046c2e483430f1a012c1069099030235ac0c585070a061ca438b86b11d3e3d3c7a08f4d087a01b2017c02701b200bc03d80c3014e062405a83b121ea05ec94a402f80f60364077827f0b52009c061802f0236062405a8105019a018c1ae82010e0e1f743ef85b701f23f1c3bf88cf116e045424490fe81df009c398833d04d2049c94788d506ce03bc0d481ab0042008c287850d03e503be0c480d9014e03bc7108187020903be00281871c5607046d54005800a0432036c0ef01e900be0178335017900060b5819b01b201a481a827906f201b42cc81a708fe029c0c48475090a070c948877b0cde000470f406d833601a40b5903504f201b439891e9031303640c4406d833601a40b59035067a1cc413c836f063e0de406c85c9044a346c8378f51004e01b474080b301ae034c17a80ce80db043c03682f5013105ae0cd8069033a009c0d180f9096205ac082819f0185)))) (q (q (ReplayFast.packedGroup 6 0x78404f8063004a013c033403b804201a409e806502ee134c3ff813f02261cfc01c8135069e247c09085030a1a1a740298b0f034215ac2b8843921c2121436d809f0076018c591403b89521be41f287d100cd00860108178805700ac01f402181b204fc0a6801502960084007803b008a01040c64045829a005400780e302e900ee07180bb031900869248038800f027c03440038b22000c003803509de0192001c055000e14cc7d185370a6a14e402a80030366011429b80070a6a14e402a80030a4206cc7b1803503aa00ec0108165218e3b4c72381f5014d008629c80550a6e00ec003859503661e543ce8fd905da382c0258f3701023b947d491e11ff2008400b806b01460842003c4f1000e16442ca8062800f015429c85370a6a164c0d9800300e6001c07180459ef23dc476380451d4501ce38d80550b2216542c984f100e61cdc003836d00e101ce276806280e3044c01780a7031238ca033c0671ea9012e0258f8c808b10f402240679bbe02447ac405580aa164403440558b2a027c29a805500ce2d040894067828a01562ca809f0336165404f8593028e294c299853514de12cc35180551da21c6450e8a3b14e2021c3ef877f23f22144533846700cd016e7c68e0b00123e8202cc05b00b2027404d8dec80b73dc46f580091eed01666f4808d1ee5014676f809d1d9d0126024808f012a37f2024ce05013a3e1a01dc003007601246fb4039800e03340288113029a038c02c83650fbe01bc01c81950185016606a814a80af022c3644051800e01c4089404d818a0542025ce0b01223e6a01cc0cd0016045201bc059003e00e401b8e1a8083031c3d180f2807f1cc43e2403d8e4e0212014c5610c8a39b414486b4801b003477d8029007a0f341e98dc71dee3bd402d804112ae153c3a9403d807e00f2020cdc7001a349c77d403d8052003423984851b8e000c77d8ef303c2071c03b86bf0d823c147818f0108061b9c7f1804a8053371c756800d1df60264004808d00ae3bdc77a800301d63a5c780803901fa148c014838f21d21f44238847508c6388c77e8f0307d20fac2a686bb0c823bfc73481190b560552014cd53089211141f38138801b371c0068ef70052000c1eb80911dea3a5c779803d0b7a03ac2248445215e3c0415980c2807b02b4014cf0509e2003477b8095005216742c6804d07aa3bd401e805b1e0a066c06f8e69008202843fc900b015e14a42968efd0dce3c02020cf051aa615642aa855d1e063bfc7748705049640dc39b85fd05c216cc02040298052388c070803f033500a6014803f89e23c12014cf050dbe3bcc02e8029028a00fa026c00d1dee02541ea8ef50bfe166c0268e6900a2340c3fd87d500e500fe053803f1de501462aa855d1dfe211c774404d8bfe025402d80df011202fc77e88070c1a3b5477f8555014100361e8804d1b8e003405a8003013a014477a853721aa11bc23c843f002e436a05ac4ef009900361e88051001a169a028c04d07a20142056c4ef000501460ec8471109d01360288e69016a0f440264051816a000c1e88d5300d601446e3809d1dea11242de404d815a000c6e3809d01be3bd408990cf009a03ea05ac0b50c563c1205ac3d100c7001c213400d8dbe3c12005c00b0d720d6c01a805d01c6044c006813506ca1f7c3bf816d024a01a4031805d020a00d4089835b0d72038c1b287df0efe05b43f087490fc61d2c1a1817701721a2425a811f0df216dc23e80c080c700d4882400d8bfe00041ad80b500c60174061803502261ae41a180a919ce1f743ef8fcb1f8e1dfc0b684b502ee036c8b9917d00de173c00640b580ba030c01a871701fe1ea405c87a301f1002e06b8bb300160be417f8b8f170601f61a8807c8017032450e80b501ae2ecc0698a9701ba131c0058b7681bb032405a80d717660d6c38c888b050a3d42069c1410169002e05a83310016034a06bcce9016a1f747e3914b01a711c45d540cf80621f72064c1470169031613e802b00f70524089402b818a09cc13c8149004e02d403d80c302be0ccc9248063031204fc01580da818b052409340c1813e022c30540bd88e2044a05dc0bd01763a1c05b40bf875a0442059c3ad071102be1d6838681430eb482c4073875a01ca004c3bf0011027e2068008813b0ef4004409b8776002204cc3b9001102561db800881270ed4004409187660022047c3af001102361e08008811715e4004400d81ce0032012c34f004901861ea8060811300f4097408582b2017203ec62d00b9015602a8f2e80f33a9402e4075865a0a02019c033017101c6007819680cf1a3c8c380b880cb0294089406188f616f2028c56300a20eaa023c823008e36dc70c405f87520ffc2af804280bb001c0a64055831e12cc0a6404781be03746d7404387b2054c004404186d20dac1944005804e010c01780c500820012021c005054a0c04017872d013d001609f8027000a00bc0454005813607d4021800505ea1cb403b404381360a9c15780a100861c6c03e4043810a026c19984c30fb2049c0498097010a21ec094404182be030a004c00919020524030402b893e33f2004c06100820cc41b187dd00560022020ca5d028e0182018cfc72296058a015c06101b23f1c7e5835b091212c46598031197a00ac3808cbb0d06058a018c48900c200c40a08ae28063) (ReplayFast.packedGroup 5 0x240468ecc8077010c01d8041012a383a021cfa11f360264705400d854600341478041812600ea01fc027004a0e3a006c00d1c0602347cc403b9f3a023470240399b8236fc04d8dc2806f05c417f81ea8003403400040339da20002018c061000100be89780008057448c000402788f60002012c471000100862408000803f0524000401d8282000200cc41d0001005627480008027120c000401189ca0002007c00f0022382404d8e0c8023002404e8f9e801f3e3c6fd808d1f15003604980991c11002e2778000800f001c007400589e20002001c5a70006167a000c19b000a17fc0008005005600142ff903500220002002c00b009a004c008800b000a06cc01780d9014e062400a82a5014a00947168dad003a00c437380db1c6e386c0858107055e0034295919f1c5e14a405987f50eb600dc00f8e290162066400c8e16800b002c01780d9014e062400a82a5014a00847168005001a43ec018801d8566386a009c00b014a1c6c06c801d0026045200ec00b0e5a0292005c00b0199005601380c280174a1c02e80a5002a1c541ad80d901c60d943ef80c3022a002c04b80750ffe01ba00ac0a501b24a1c0bb868f00ba0d6c00a83630fbe1dfc39b801d016e47e4036401d86c61f747e38841002204c4034810324161ffc00e40318226029c0c48e38804b044c034809f084e01c2010c035024e031477c401b8092012a007c00f00f6294a007c02113ee00942618331001e28ec089834100f229bc3668a4900620c0c5068d351452165c536872f22463f748068a1d02ba006a018c025004227dc0078a3b00f229bc3668a4909860cc41ad888702260d7c1b08f310cf21f747e58fc70062299c25889bd0492042404190930dae28a2012ca71004a003c03e8a3a804b00844fb8a49007629bc17c89130071003e03d8a530066003c28e8a66801f00cc03d8a53022600fc536802514e2003c07f8a48807f044c019802113ee01ec52982ff19ce1f743f080310e9229c438c846d14d20b7c524883f0cf211dc02b4033807629ba007c03f13ee044c0078a6f017a11ec019888114cd00fe1ab8723022500ee2418112807302f45344025819e339a010c1410225007608e810f0023004409f8038802304fc09e8011029a05dc054401188fe04fc010813d00ca044c01c813500221b5400e4011827e008409e8113007204d403280110daa0baa008c021027a04fc089803900761cfc0688135059a00ec3ff813f004204f4089873f01a206b40328039026a0d3c0128285042e121436a806305d2010c1918010804b008409e813f022600e439f80d1019604d4034813d00ca044c24286d50dbe)) (q (ReplayFast.packedGroup 4 0x4007c00500360054002802711190026018801a8003005c0138013004a00fc01e802300d60014008801500020074004908d0bd2017c325802c8013016400486b30076003a00ec03d00d600ac0128027002e008c01a801d000a004400a801f017200a4683884f05d60b3c2b6864b037100a64278397002629d44fe84290962130422d8a4f05d6359433c80390c96116413b84a9102e29f41ed86e30f7900060128015000a004c000802909f9000601580250ac600f401a801f01720054002801d00d6213c1cb8017004e004c0208db5008e188c00086f7059e00dc648404194ea27f4214845b149e0bac1678e6d005d00f60128849075615b401f800f004a21241d5856d007e213c00b801300120bac02c803b85aa31aa015c0350056029a01cc193243235a200bc025002a00140058021004e1ae401c884f007a00ec4248563002e00ac48880010de2060c2d2862303b100ee01e8021004a009c0058005007200d400f80150d7213f401d807f1a1a1bd201ec021004a009c0058005007200fc00f80350d7200f4020908d243213aa020c0250d7205bc01dc021007e009442780b905d600ec007403d8072213c05c86b9005239b4175803b1f523e5404e8e1480771a0c0554029a11a17a40144039803616f401d4001807a0002004c03900a2) (q (ReplayFast.packedGroup 2 0x8400280150006001c2b68009001600bc1a18d0d0525002e29d86450ee609dc35a40098ada1bdc0198d0d2065001e010800b001d000e0128021004e00241c780010042001401a800b0006001c02d40098006007c01280350172002c00280210019000e00580050042000400980090ac6000a000c0210032) (ReplayFast.packedGroup 0 0x8013004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32314 : (runProg 6 (evenMask 217) (s32314,get4 s32314 0) p32314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 53] [60] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h64 h76 h80 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),Z4784,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2027 103),Z5571,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2841,(R Z6850 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z167 u12 12),Z4002,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1249,Z5194,Z1249,Z1249⟩,⟨(R u108 (R u76 Z2286 76) 108),(R (R Z5708 u38 38) u102 102),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3004,(R (R Z7117 u24 24) u64 64),Z3004,Z3004⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4370,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1428,Z5294,Z1428,Z1428⟩,⟨(R u49 Z2505 49),Z5870,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7509 u24 24),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z933,Z4539,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5432,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R Z6499 u92 92),Z2651,Z2651⟩,⟨Z3454,(R (R Z7729 u64 64) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z4810,Z1143,Z1143⟩,⟨(R u103 Z2066 103),(R (R Z5599 u38 38) u102 102),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2878,Z6946,Z2878,Z2878⟩⟩,⟨⟨(R Z294 u78 78),Z4045,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),Z5219,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),Z5739,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,(R (R Z7230 u24 24) u74 74),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4412,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5320,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2522,(R Z6019 u68 68),Z2522,Z2522⟩,⟨Z3297,(R Z7560 u64 64),Z3297,Z3297⟩⟩,⟨⟨Z971,(R (R Z4597 u38 38) u102 102),Z971,Z971⟩,⟨(R u103 Z1796 103),Z5460,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2676,Z6658,Z2676,Z2676⟩,⟨Z3500,(R Z7807 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,Z4835,Z1181,Z1181⟩,⟨(R Z2158 u44 44),Z5633,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6986 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z332,Z4236,Z332,Z332⟩,⟨(R Z1355 u92 92),Z5244,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2395 45),Z5774,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3067,(R (R Z7337 u24 24) u75 75),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4468,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5354 u38 38) u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2556 113),Z6146,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3323,(R (R Z7633 u24 24) u92 92),Z3323,Z3323⟩⟩,⟨⟨Z1003,Z4663,Z1003,Z1003⟩,⟨Z1837,Z5502,Z1837,Z1837⟩,⟨Z2764,(R (R Z6771 u68 68) u75 75),Z2764,Z2764⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1231,Z4863,Z1231,Z1231⟩,⟨(R u108 Z2220 108),Z5669,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2976,(R Z7063 u75 75),Z2976,Z2976⟩⟩,⟨⟨Z366,Z4310,Z366,Z366⟩,⟨Z1401,Z5267,Z1401,Z1401⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5811 u38 38) u102 102),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3100 u92 92),(R Z7373 u75 75),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z898,Z4502,Z898,Z898⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z5384 u38 38) u102 102),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3385,(R Z7665 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4719,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R u103 Z2004 103),Z5535,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2817,(R (R Z6823 u24 24) u68 68),Z2817,Z2817⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1124,Z4788,Z1124,Z1124⟩,⟨Z2047,Z5577,Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6861 u68 68),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4014 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1253,(R (R Z5199 u38 38) u102 102),Z1253,Z1253⟩,⟨(R u45 Z2297 45),(R (R Z5718 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3009,(R Z7125 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u14 Z477 14),Z4377,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1438 u12 12),Z5299,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u113 Z2509 113),(R Z5958 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3255,(R Z7516 u92 92),Z3255,Z3255⟩⟩,⟨⟨Z942,Z4549,Z942,Z942⟩,⟨Z1736,Z5440,Z1736,Z1736⟩,⟨Z2660,(R Z6523 u92 92),Z2660,Z2660⟩,⟨Z3460,Z7742,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1147,(R (R Z4817 u38 38) u102 102),Z1147,Z1147⟩,⟨(R u45 Z2084 45),Z5604,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2882,(R Z6959 u24 24),Z2882,Z2882⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4194,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1310,(R (R Z5226 u38 38) u102 102),Z1310,Z1310⟩,⟨(R (R u109 Z2328 109) u125 125),Z5744,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3043,(R (R Z7271 u64 64) u74 74),Z3043,Z3043⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4422,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5326,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u49 Z2528 49),Z6046,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u126 Z3301 126),(R Z7572 u24 24),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z983,(R (R Z4602 u38 38) u102 102),Z983,Z983⟩,⟨(R u103 Z1810 103),(R (R Z5474 u38 38) u102 102),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2680,(R Z6711 u64 64),Z2680,Z2680⟩,⟨Z3506,(R Z7817 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1191,(R (R Z4840 u38 38) u102 102),Z1191,Z1191⟩,⟨(R u108 Z2173 108),Z5646,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2928 113),(R Z7015 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,Z4254,Z340,Z340⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z5249 u38 38) u102 102),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2412 109),Z5787,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R (R Z7352 u64 64) u75 75) u92 92),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4472,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1582 93),Z5362,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R (R Z6187 u24 24) u74 74),Z2575,Z2575⟩,⟨Z3333,(R (R Z7638 u24 24) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R Z1010 u24 24),Z4676,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u108 Z1846 108),Z5509,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 Z2775 126),(R (R Z6795 u68 68) u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R (R Z4870 u38 38) u102 102),Z1236,Z1236⟩,⟨(R u108 Z2270 108),(R (R Z5676 u38 38) u102 102),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z2983 126),(R Z7083 u24 24),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u80 Z381 80),Z4322,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5272,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5843,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u126 Z3196 126),(R Z7489 u24 24),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z920,Z4512,Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z5389 u38 38) u102 102),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2613 113),(R Z6454 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3399,(R Z7683 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R u93 Z1070 93),Z4768,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2009 103),Z5541,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2821 103),(R (R Z6829 u68 68) u92 92),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3713,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,Z4793,Z1132,Z1132⟩,⟨(R (R Z2051 u38 38) u39 39),Z5585,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2869,(R (R Z6877 u64 64) u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z249 14),Z4022,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u29 Z1266 29),Z5207,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2304 45),(R (R Z5722 u38 38) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,(R Z7166 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z525,Z4394,Z525,Z525⟩,⟨(R u29 Z1477 29),Z5304,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2513 113),(R (R Z5986 u68 68) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u125 125),Z7531,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z957,(R (R Z4553 u38 38) u102 102),Z957,Z957⟩,⟨(R Z1761 u102 102),Z5449,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,(R Z6566 u64 64),Z2667,Z2667⟩,⟨Z3465,(R Z7758 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1167,Z4823,Z1167,Z1167⟩,⟨(R u109 Z2116 109),Z5611,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,(R Z6973 u24 24),Z2886,Z2886⟩⟩,⟨⟨Z305,Z4206,Z305,Z305⟩,⟨Z1322,Z5232,Z1322,Z1322⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5751,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3047,(R Z7312 u75 75),Z3047,Z3047⟩⟩,⟨⟨Z724,Z4443,Z724,Z724⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5335,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2532 49),Z6070,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u126 Z3305 126),(R Z7582 u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z988,(R (R Z4607 u38 38) u102 102),Z988,Z988⟩,⟨Z1821,(R (R Z5478 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3835,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1196,Z4848,Z1196,Z1196⟩,⟨Z2189,Z5656,Z2189,Z2189⟩,⟨(R Z2942 u125 125),(R Z7054 u75 75),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4278 u38 38) u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z5255,Z1368,Z1368⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5801 u38 38) u102 102),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u108 Z3081 108),(R Z7362 u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4479 u38 38) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5368,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3341,(R (R (R Z7642 u24 24) u64 64) u92 92),Z3341,Z3341⟩⟩,⟨⟨Z1016,Z4691,Z1016,Z1016⟩,⟨(R u108 Z1852 108),Z5521,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2789,(R (R Z6806 u24 24) u68 68),Z2789,Z2789⟩,Z3586⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,⟨Z1240,(R (R Z4875 u38 38) u102 102),Z1240,Z1240⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5689,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u126 Z2989 126),(R Z7094 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z389,Z4342,Z389,Z389⟩,⟨Z1414,(R (R Z5278 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5853,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7500 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z924,(R (R Z4519 u38 38) u102 102),Z924,Z924⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨(R u113 Z2617 113),(R Z6470 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3420,(R Z7689 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u93 Z1083 93),Z4772,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2016 103),(R (R Z5553 u38 38) u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,(R (R Z6836 u68 68) u92 92),Z2828,Z2828⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1137,Z4800,Z1137,Z1137⟩,⟨(R u103 Z2062 103),Z5593,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2873,(R Z6890 u92 92),Z2873,Z2873⟩⟩,⟨⟨(R u14 Z264 14),Z4037,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1286 93),Z5215,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),Z5734,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3031,(R (R Z7204 u74 74) u92 92),Z3031,Z3031⟩⟩,⟨⟨(R Z534 u12 12),Z4402,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1486 93),Z5311,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2517 113),(R Z5998 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u126 Z3293 126),Z7543,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z967,Z4580,Z967,Z967⟩,⟨(R Z1787 u39 39),(R (R Z5455 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2672,(R Z6599 u64 64),Z2672,Z2672⟩,⟨Z3491,Z7774,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4828,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨Z2133,(R (R Z5620 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2890,(R Z6979 u24 24),Z2890,Z2890⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4219 u38 38) u102 102),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1329,(R (R Z5238 u38 38) u102 102),Z1329,Z1329⟩,⟨(R u45 Z2383 45),(R (R Z5757 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z758 80),Z4452,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1527 93),(R (R Z5343 u38 38) u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R Z6106 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R Z7622 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z993,(R (R Z4618 u38 38) u102 102),Z993,Z993⟩,⟨Z1828,Z5496,Z1828,Z1828⟩,⟨Z2738,(R Z6742 u68 68),Z2738,Z2738⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3857,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z4856,Z1200,Z1200⟩,⟨(R Z2210 u44 44),Z5660,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2961,(R Z7058 u75 75),Z2961,Z2961⟩⟩,⟨⟨Z353,Z4298,Z353,Z353⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5806 u38 38) u102 102),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3089,(R Z7367 u75 75),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1604,(R (R Z5373 u38 38) u102 102),Z1604,Z1604⟩,⟨(R u49 Z2589 49),Z6382,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3357,(R Z7652 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4706,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R Z1867 u68 68),Z5527,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2810 u39 39),(R (R (R Z6818 u24 24) u68 68) u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3596⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3990,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1245,Z4898,Z1245,Z1245⟩,⟨(R u108 Z2280 108),Z5699,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2999,(R Z7110 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z399 80),Z4365,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1420,(R (R Z5282 u38 38) u102 102),Z1420,Z1420⟩,⟨(R u49 Z2493 49),Z5859,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7504 u24 24),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z929,Z4531,Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5425,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,(R Z6486 u24 24),Z2645,Z2645⟩,⟨Z3428,(R Z7709 u92 92),Z3428,Z3428⟩⟩,⟨⟨Z1112,Z4777,Z1112,Z1112⟩,⟨(R u103 Z2023 103),(R (R Z5558 u38 38) u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2832 103),(R Z6842 u68 68),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3654,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1119 u24 24),Z4785,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2028 103),Z5572,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2843,(R Z6854 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z195 1),Z4006,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1250,Z5196,Z1250,Z1250⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5712,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3005,(R Z7118 u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u14 Z465 14),Z4372,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1431,Z5295,Z1431,Z1431⟩,⟨(R u113 Z2506 113),(R Z5907 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7510 u24 24),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z934,Z4541,Z934,Z934⟩,⟨Z1712,(R (R Z5434 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2652,(R Z6510 u92 92),Z2652,Z2652⟩,⟨Z3455,Z7733,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,Z4814,Z1144,Z1144⟩,⟨Z2075,Z5601,Z2075,Z2075⟩,⟨Z2879,(R Z6947 u24 24),Z2879,Z2879⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4047,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1304,Z5221,Z1304,Z1304⟩,⟨(R u109 Z2322 109),Z5740,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R (R Z7240 u74 74) u92 92),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5321,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2524 49),(R (R Z6026 u64 64) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3298,(R Z7563 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z979,(R (R Z4598 u38 38) u102 102),Z979,Z979⟩,⟨(R u103 Z1797 103),Z5461,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2677,(R Z6670 u64 64),Z2677,Z2677⟩,⟨Z3501,(R Z7811 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1184,Z4837,Z1184,Z1184⟩,⟨(R Z2159 u44 44),Z5638,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2916,(R (R Z6991 u64 64) u92 92),Z2916,Z2916⟩⟩,⟨⟨(R u103 Z333 103),Z4240,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5246,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2398 45),Z5779,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7341 u24 24) u75 75),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z812 80),Z4469,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5356,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2557 113),Z6150,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3324,(R (R Z7634 u24 24) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z1004,Z4670,Z1004,Z1004⟩,⟨(R Z1839 u44 44),Z5503,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 Z2769 126),(R (R Z6773 u68 68) u75 75),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1232,Z4864,Z1232,Z1232⟩,⟨(R u108 Z2223 108),Z5671,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z2978 126),(R Z7064 u75 75),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4312,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1404,(R (R Z5268 u38 38) u102 102),Z1404,Z1404⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5813 u38 38) u102 102),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7375 u75 75),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z904,Z4504,Z904,Z904⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z5385 u38 38) u102 102),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2604 113),Z6430,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3392,(R (R Z7666 u24 24) u64 64),Z3392,Z3392⟩⟩,⟨⟨Z1042,Z4720,Z1042,Z1042⟩,⟨(R u103 Z2006 103),Z5536,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2818,(R (R Z6826 u24 24) u68 68),Z2818,Z2818⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1125,Z4789,Z1125,Z1125⟩,⟨Z2048,Z5578,Z2048,Z2048⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6862 u64 64) u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4015 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨(R u45 Z2298 45),(R (R Z5719 u38 38) u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3011,(R (R Z7127 u64 64) u92 92),Z3011,Z3011⟩⟩,⟨⟨(R u14 Z478 14),Z4378,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1469 29),Z5300,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R Z5974 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u125 125),(R (R Z7521 u64 64) u92 92),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z943,Z4550,Z943,Z943⟩,⟨(R Z1737 u38 38),Z5442,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2661,(R (R Z6530 u64 64) u92 92),Z2661,Z2661⟩,⟨Z3462,Z7746,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z4819,Z1148,Z1148⟩,⟨(R u45 Z2089 45),Z5605,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2883,(R Z6960 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4198,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1315,Z5228,Z1315,Z1315⟩,⟨Z2329,Z5746,Z2329,Z2329⟩,⟨Z3044,(R (R Z7282 u64 64) u74 74),Z3044,Z3044⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4426,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1500,Z5328,Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R Z6054 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u126 Z3302 126),(R Z7575 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z984,(R (R Z4603 u38 38) u102 102),Z984,Z984⟩,⟨Z1815,(R (R Z5475 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2682 49),(R Z6718 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3512,(R Z7839 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨(R u108 Z2174 108),Z5651,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2933 113),(R Z7026 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4260,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,Z5252,Z1360,Z1360⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5796 u38 38) u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7353 u75 75),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4475,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1583 93),Z5363,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R Z6214 u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3335,(R (R Z7639 u24 24) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R Z1011 u24 24),Z4680,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1847,(R (R Z5512 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u126 Z2778 126),(R Z6798 u68 68),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1237,(R (R Z4871 u38 38) u102 102),Z1237,Z1237⟩,⟨(R u108 Z2271 108),(R (R Z5677 u38 38) u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z2984 126),(R Z7084 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z382,Z4325,Z382,Z382⟩,⟨(R (R Z1410 u75 75) u92 92),Z5273,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u80 Z2476 80),Z5844,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u126 Z3197 126),(R Z7490 u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z921,Z4515,Z921,Z921⟩,⟨(R u80 Z1648 80),Z5398,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2614 113),(R Z6458 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3412,(R (R Z7684 u24 24) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u93 Z1076 93),Z4769,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2010 103),(R (R Z5542 u38 38) u102 102),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2822,(R (R Z6831 u68 68) u92 92),Z2822,Z2822⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3715,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1133,Z4795,Z1133,Z1133⟩,⟨(R (R Z2053 u38 38) u39 39),Z5587,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2870,(R (R Z6880 u64 64) u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u14 Z255 14),Z4028,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1267 29),Z5210,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5724 u38 38) u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3026,(R Z7172 u64 64),Z3026,Z3026⟩⟩,⟨⟨Z528,Z4396,Z528,Z528⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5306,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2514 113),(R (R Z5987 u68 68) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3263 u125 125),Z7540,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z959,(R (R Z4555 u38 38) u102 102),Z959,Z959⟩,⟨Z1762,Z5450,Z1762,Z1762⟩,⟨Z2669,(R Z6567 u64 64),Z2669,Z2669⟩,⟨Z3467,(R Z7762 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4825,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u109 Z2121 109),Z5612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2887,(R Z6974 u24 24),Z2887,Z2887⟩⟩,⟨⟨Z308,Z4208,Z308,Z308⟩,⟨Z1323,Z5235,Z1323,Z1323⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5754 u38 38) u102 102),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3048,(R (R Z7320 u24 24) u75 75),Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4444,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u29 Z1505 29),Z5336,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),Z6078,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u126 Z3306 126),(R (R Z7587 u64 64) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z989,(R (R Z4608 u38 38) u102 102),Z989,Z989⟩,⟨Z1822,(R (R Z5480 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2720 113),(R Z6734 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨Z1197,(R (R Z4850 u38 38) u102 102),Z1197,Z1197⟩,⟨Z2205,Z5657,Z2205,Z2205⟩,⟨Z2946,(R Z7055 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z345 103),Z4286,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5802 u38 38) u102 102),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3083,(R Z7364 u75 75),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4487,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5369,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R Z6354 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3351,(R Z7643 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u108 Z1855 108),(R (R Z5523 u38 38) u102 102),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2791,(R (R Z6807 u68 68) u92 92),Z2791,Z2791⟩,Z3589⟩⟩,⟨⟨⟨Z148,Z3886,Z148,Z148⟩,⟨Z1242,Z4885,Z1242,Z1242⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5693,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u126 Z2990 126),(R Z7095 u24 24),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u80 Z393 80),Z4350,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1415,(R (R Z5279 u38 38) u102 102),Z1415,Z1415⟩,⟨(R u80 Z2481 80),Z5854,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7501 u24 24) u92 92),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z926,(R (R Z4520 u38 38) u102 102),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5414,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,(R Z6474 u24 24),Z2626,Z2626⟩,⟨Z3422,(R Z7691 u92 92),Z3422,Z3422⟩⟩,⟨⟨Z1091,Z4773,Z1091,Z1091⟩,⟨(R u103 Z2019 103),(R (R Z5554 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z6838 u64 64) u68 68) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1139,Z4801,Z1139,Z1139⟩,⟨(R u103 Z2063 103),Z5594,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2874,(R (R Z6905 u24 24) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R Z270 u38 38),Z4038,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1287 93),Z5216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2317 109),Z5735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3032,(R Z7207 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R Z535 u12 12),Z4404,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1487 93),Z5315,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2518 113),(R Z6006 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u126 Z3294 126),Z7544,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z968,Z4587,Z968,Z968⟩,⟨(R Z1788 u39 39),Z5457,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2673,Z6610,Z2673,Z2673⟩,⟨Z3493,(R Z7775 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1175,(R (R Z4829 u38 38) u102 102),Z1175,Z1175⟩,⟨Z2136,(R (R Z5621 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2891,(R Z6980 u24 24),Z2891,Z2891⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4220 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1330,Z5241,Z1330,Z1330⟩,⟨(R u45 Z2385 45),(R (R Z5758 u38 38) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R (R Z7333 u24 24) u75 75),Z3054,Z3054⟩⟩,⟨⟨(R Z776 u75 75),Z4458,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1528 93),Z5347,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6118,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3319,(R Z7626 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z997,(R (R Z4619 u38 38) u102 102),Z997,Z997⟩,⟨Z1830,Z5498,Z1830,Z1830⟩,⟨Z2747,(R (R Z6747 u64 64) u68 68),Z2747,Z2747⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z4858,Z1228,Z1228⟩,⟨(R Z2211 u44 44),Z5662,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2962,(R Z7059 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z354,Z4300,Z354,Z354⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5807 u38 38) u102 102),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3090 108),(R Z7368 u75 75),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4496,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5377,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R Z6399 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3359,(R Z7654 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R Z1038 u68 68),Z4708,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R Z2813 u39 39),(R (R Z6819 u24 24) u68 68),(R Z2813 u39 39),(R Z2813 u39 39)⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,⟨Z1246,Z4900,Z1246,Z1246⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5701,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3000,(R Z7112 u24 24),Z3000,Z3000⟩⟩,⟨⟨(R Z402 u68 68),Z4366,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1422,(R (R Z5284 u38 38) u102 102),Z1422,Z1422⟩,⟨(R u49 Z2497 49),Z5863,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3211,(R Z7506 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z930,Z4532,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5426,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2646,(R (R Z6490 u24 24) u64 64),Z2646,Z2646⟩,⟨Z3430,(R (R Z7711 u64 64) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z1114,Z4780,Z1114,Z1114⟩,⟨(R u103 Z2024 103),Z5566,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2833 103),(R Z6846 u68 68),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1121 u24 24),Z4786,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2029 103),Z5574,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2846,(R (R Z6855 u64 64) u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z221 65),Z4012,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1251,Z5197,Z1251,Z1251⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5714,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3006,(R Z7120 u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u14 Z466 14),Z4373,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1434 u12 12),Z5297,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u113 Z2507 113),Z5935,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3242,(R (R Z7511 u24 24) u64 64),Z3242,Z3242⟩⟩,⟨⟨Z936,Z4542,Z936,Z936⟩,⟨(R Z1734 u38 38),Z5438,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2653,(R Z6514 u92 92),Z2653,Z2653⟩,⟨Z3456,Z7735,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,Z4815,Z1145,Z1145⟩,⟨Z2076,Z5602,Z2076,Z2076⟩,⟨Z2880,Z6951,Z2880,Z2880⟩⟩,⟨⟨(R Z296 u102 102),Z4190,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1307,Z5222,Z1307,Z1307⟩,⟨(R u109 Z2324 109),Z5742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3041,(R (R Z7242 u74 74) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4419,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5322,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2525 49),(R (R Z6027 u64 64) u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3299,(R (R Z7567 u24 24) u92 92),Z3299,Z3299⟩⟩,⟨⟨Z980,(R (R Z4599 u38 38) u102 102),Z980,Z980⟩,⟨(R u103 Z1808 103),Z5463,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,Z6674,Z2678,Z2678⟩,⟨Z3503,Z7815,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,Z4838,Z1186,Z1186⟩,⟨(R u108 Z2164 108),Z5643,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2921 113),(R Z7000 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4244,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5247,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5780,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3074 u64 64),(R (R Z7344 u75 75) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4470,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1580 93),Z5358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R Z6166 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z7635 u24 24) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4671,Z1005,Z1005⟩,⟨(R Z1842 u44 44),Z5505,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u126 Z2771 126),(R Z6793 u68 68),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1233,Z4867,Z1233,Z1233⟩,⟨(R Z2241 u75 75),(R (R Z5674 u38 38) u102 102),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z2979 126),(R Z7065 u75 75),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4314,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5270,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5815 u38 38) u102 102),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7376 u64 64) u75 75),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z906,Z4510,Z906,Z906⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z5386 u38 38) u102 102),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3393,(R Z7676 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R u29 Z1044 29),Z4727,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2007 103),Z5537,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2819 103),(R (R Z6827 u24 24) u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1127,(R (R Z4790 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2049,Z5580,Z2049,Z2049⟩,⟨Z2867,(R Z6872 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z244,(R (R Z4016 u38 38) u102 102),Z244,Z244⟩,⟨(R u29 Z1255 29),Z5204,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2300 45),(R (R Z5720 u38 38) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3018,(R Z7151 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4386 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1470 29),Z5302,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z5978 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3259 u125 125),Z7523,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z953,Z4551,Z953,Z953⟩,⟨(R Z1759 u102 102),Z5443,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2664,(R (R Z6531 u64 64) u92 92),Z2664,Z2664⟩,⟨Z3463,(R Z7747 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,Z4820,Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z5607,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,(R (R Z6971 u24 24) u92 92),Z2884,Z2884⟩⟩,⟨⟨Z300,Z4200,Z300,Z300⟩,⟨Z1316,Z5229,Z1316,Z1316⟩,⟨(R u45 Z2330 45),Z5747,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3045,(R (R Z7308 u24 24) u75 75),Z3045,Z3045⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4427,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z5330,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R Z6055 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u126 Z3303 126),(R Z7576 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z985,(R (R Z4604 u38 38) u102 102),Z985,Z985⟩,⟨Z1818,(R (R Z5476 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3524,(R Z7842 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1194,Z4845,Z1194,Z1194⟩,⟨(R u108 Z2176 108),Z5653,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2934 113),(R Z7030 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4266,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1362,Z5253,Z1362,Z1362⟩,⟨(R u109 Z2420 109),(R (R Z5797 u38 38) u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3079,(R Z7354 u75 75),Z3079,Z3079⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4476,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5364 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R (R Z6246 u24 24) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3337,(R (R Z7640 u24 24) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z1014 u24 24),Z4683,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u108 Z1849 108),Z5516,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2783 u102 102),(R Z6800 u68 68),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R (R Z4872 u38 38) u102 102),Z1238,Z1238⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5679 u38 38) u102 102),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z2985 126),Z7087,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4334 u38 38) u102 102),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5274,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 Z2478 108),Z5846,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u126 Z3198 126),Z7493,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z922,(R (R Z4517 u38 38) u102 102),Z922,Z922⟩,⟨(R u80 Z1652 80),Z5408,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2615 113),(R Z6459 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3413,(R (R Z7686 u24 24) u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z1077 93),Z4770,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2013 103),Z5546,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2823 103),(R (R Z6833 u68 68) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,Z4796,Z1134,Z1134⟩,⟨(R Z2055 u39 39),Z5588,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2871,(R (R Z6883 u64 64) u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u14 Z258 14),Z4033,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1278,Z5211,Z1278,Z1278⟩,⟨(R u109 Z2313 109),Z5732,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z7180 u74 74) u75 75),Z3029,Z3029⟩⟩,⟨⟨Z531,Z4397,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5307,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2515 113),(R Z5990 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u126 Z3291 126),Z7541,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z960,(R (R Z4556 u38 38) u102 102),Z960,Z960⟩,⟨(R Z1763 u102 102),Z5451,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2670,Z6578,Z2670,Z2670⟩,⟨Z3488,(R Z7768 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R (R Z1170 u24 24) u31 31),Z4826,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u109 Z2122 109),Z5614,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2888,(R Z6976 u24 24),Z2888,Z2888⟩⟩,⟨⟨Z314,Z4216,Z314,Z314⟩,⟨Z1327,Z5236,Z1327,Z1327⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5755 u38 38) u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3049,(R Z7323 u75 75),Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4447,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5337,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2550 113),Z6082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3308,Z7591,Z3308,Z3308⟩⟩,⟨⟨Z991,(R (R Z4610 u38 38) u102 102),Z991,Z991⟩,⟨Z1824,Z5490,Z1824,Z1824⟩,⟨(R Z2731 u125 125),(R (R Z6736 u24 24) u68 68),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z4852,Z1198,Z1198⟩,⟨Z2208,Z5658,Z2208,Z2208⟩,⟨Z2949,(R (R Z7056 u24 24) u75 75),Z2949,Z2949⟩⟩,⟨⟨(R u103 Z346 103),Z4294,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,(R (R Z5259 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u109 Z2424 109),(R (R Z5803 u38 38) u102 102),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u108 Z3084 108),(R Z7365 u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5370,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R Z6358 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3352,(R Z7644 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1022,Z4697,Z1022,Z1022⟩,⟨(R u108 Z1858 108),Z5525,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2794,(R Z6812 u68 68),Z2794,Z2794⟩,Z3591⟩⟩,⟨⟨⟨Z160,Z3986,Z160,Z160⟩,⟨Z1243,Z4886,Z1243,Z1243⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5694,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z2991 126),(R Z7096 u92 92),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u80 Z394 80),Z4357,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1417,(R (R Z5280 u38 38) u102 102),Z1417,Z1417⟩,⟨(R u49 Z2490 49),Z5856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7502 u24 24),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z927,Z4527,Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5419,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6478 u24 24),Z2628,Z2628⟩,⟨Z3424,(R (R Z7704 u64 64) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z1095,Z4774,Z1095,Z1095⟩,⟨(R u103 Z2021 103),(R (R Z5555 u38 38) u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z6839 u68 68),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1140,(R (R Z4804 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u103 Z2064 103),Z5597,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2875,(R (R Z6916 u64 64) u74 74),Z2875,Z2875⟩⟩,⟨⟨Z276,Z4039,Z276,Z276⟩,⟨(R u93 Z1292 93),Z5217,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2318 109),Z5737,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3034,(R (R Z7216 u74 74) u92 92),Z3034,Z3034⟩⟩,⟨⟨(R Z536 u12 12),Z4408,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),Z5316,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2519 113),(R Z6010 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3295,(R Z7545 u64 64),Z3295,Z3295⟩⟩,⟨⟨Z969,Z4588,Z969,Z969⟩,⟨Z1789,Z5458,Z1789,Z1789⟩,⟨Z2674,(R Z6626 u64 64),Z2674,Z2674⟩,⟨Z3495,(R Z7786 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1179,Z4831,Z1179,Z1179⟩,⟨Z2156,(R (R Z5622 u38 38) u102 102),Z2156,Z2156⟩,⟨Z2892,(R (R Z6981 u24 24) u64 64),Z2892,Z2892⟩⟩,⟨⟨Z329,Z4232,Z329,Z329⟩,⟨Z1342,Z5242,Z1342,Z1342⟩,⟨(R u45 Z2386 45),(R (R Z5760 u38 38) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3056,(R (R Z7334 u24 24) u75 75),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4466,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5349,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2554 113),(R Z6122 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3320,(R Z7629 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z998,(R (R Z4620 u38 38) u102 102),Z998,Z998⟩,⟨Z1831,Z5499,Z1831,Z1831⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R (R Z6767 u24 24) u68 68) u75 75),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1229,(R (R Z4859 u38 38) u102 102),Z1229,Z1229⟩,⟨(R Z2212 u44 44),(R (R Z5663 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2968 u62 62),(R Z7060 u75 75),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z357,Z4302,Z357,Z357⟩,⟨(R Z1382 u31 31),Z5264,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5808 u38 38) u102 102),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3092 108),(R (R Z7369 u64 64) u75 75),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z883,Z4497,Z883,Z883⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z5379,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u49 Z2591 49),(R Z6402 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3375,(R Z7661 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4711,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5531,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2815,(R (R Z6820 u24 24) u68 68),Z2815,Z2815⟩,Z3614⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3997,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1247,Z4902,Z1247,Z1247⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5702,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3002,(R Z7115 u24 24),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z408 1),Z4367,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1424,Z5292,Z1424,Z1424⟩,⟨(R u49 Z2498 49),Z5865,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3232 u64 64),(R Z7507 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z931,Z4534,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5428,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R (R Z6491 u24 24) u64 64),Z2647,Z2647⟩,⟨Z3451,(R Z7719 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z1116 u24 24),Z4781,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2025 103),Z5567,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2835,(R (R Z6847 u64 64) u68 68),Z2835,Z2835⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1122,Z4787,Z1122,Z1122⟩,⟨Z2030,Z5576,Z2030,Z2030⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6857 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4013 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1252,Z5198,Z1252,Z1252⟩,⟨(R u108 Z2289 108),Z5716,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3008,(R Z7122 u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u14 Z476 14),Z4374,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1437 u12 12),Z5298,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2508 113),(R Z5954 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3243,(R Z7514 u92 92),Z3243,Z3243⟩⟩,⟨⟨Z941,Z4543,Z941,Z941⟩,⟨(R Z1735 u38 38),Z5439,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2659,(R Z6515 u92 92),Z2659,Z2659⟩,⟨Z3458,(R Z7740 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z4816,Z1146,Z1146⟩,⟨(R Z2082 u102 102),Z5603,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2881,(R Z6958 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4192,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1309,Z5224,Z1309,Z1309⟩,⟨(R u109 Z2326 109),Z5743,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3042,(R (R (R Z7247 u64 64) u74 74) u92 92),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z688 14),Z4420,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1496 93),Z5324,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z6030,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3300,(R Z7570 u24 24),Z3300,Z3300⟩⟩,⟨⟨Z982,(R (R Z4601 u38 38) u102 102),Z982,Z982⟩,⟨(R u103 Z1809 103),(R (R Z5464 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2679,(R Z6686 u64 64),Z2679,Z2679⟩,⟨Z3505,(R Z7816 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1190,Z4839,Z1190,Z1190⟩,⟨(R u108 Z2165 108),Z5644,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2927 113),Z7013,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z336 103),Z4252,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1358 u74 74),Z5248,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u109 Z2411 109),Z5785,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7345 u75 75) u92 92),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4471,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1581 93),Z5360,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2574,(R (R Z6186 u24 24) u74 74),Z2574,Z2574⟩,⟨Z3327,(R (R Z7637 u24 24) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z1009,Z4672,Z1009,Z1009⟩,⟨Z1845,Z5507,Z1845,Z1845⟩,⟨Z2773,(R (R Z6794 u24 24) u68 68),Z2773,Z2773⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1234,(R (R Z4869 u38 38) u102 102),Z1234,Z1234⟩,⟨(R u108 Z2269 108),(R (R Z5675 u38 38) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2982,(R Z7066 u75 75),Z2982,Z2982⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4318,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z5271,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2473 108),Z5838,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u126 Z3195 126),(R (R Z7387 u64 64) u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z907,Z4511,Z907,Z907⟩,⟨(R u80 Z1640 80),(R (R Z5387 u38 38) u102 102),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2612 113),(R (R Z6451 u24 24) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,(R (R Z7677 u24 24) u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1065,Z4728,Z1065,Z1065⟩,⟨(R u103 Z2008 103),Z5539,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2820,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2820,Z2820⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3710,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,Z4792,Z1128,Z1128⟩,⟨Z2050,Z5583,Z2050,Z2050⟩,⟨Z2868,(R (R Z6873 u64 64) u68 68),Z2868,Z2868⟩⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,⟨(R u29 Z1261 29),Z5205,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2302 45),(R (R Z5721 u38 38) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3021,(R Z7162 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z524,(R (R Z4388 u38 38) u102 102),Z524,Z524⟩,⟨(R u29 Z1472 29),Z5303,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2512 113),(R (R Z5982 u24 24) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u125 125),(R Z7530 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z954,Z4552,Z954,Z954⟩,⟨(R Z1760 u102 102),(R (R Z5445 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2665,Z6550,Z2665,Z2665⟩,⟨Z3464,Z7757,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1161,Z4822,Z1161,Z1161⟩,⟨(R u109 Z2115 109),(R (R Z5608 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R Z6972 u24 24),Z2885,Z2885⟩⟩,⟨⟨Z302,Z4202,Z302,Z302⟩,⟨Z1321,Z5230,Z1321,Z1321⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5749,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3046,(R Z7311 u75 75),Z3046,Z3046⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4431,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1502 29),(R (R Z5331 u38 38) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R Z6058 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u126 Z3304 126),(R (R Z7577 u24 24) u64 64),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z986,(R (R Z4606 u38 38) u102 102),Z986,Z986⟩,⟨Z1819,(R (R Z5477 u38 38) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3527,(R Z7851 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,Z4846,Z1195,Z1195⟩,⟨(R Z2187 u74 74),(R (R Z5654 u38 38) u102 102),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2939 113),(R Z7035 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z343,Z4276,Z343,Z343⟩,⟨Z1363,Z5254,Z1363,Z1363⟩,⟨(R u109 Z2421 109),(R (R Z5798 u38 38) u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,(R Z7356 u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4478 u38 38) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5367,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6274 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3339,(R (R Z7641 u24 24) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z1015 u24 24),Z4684,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1850,Z5518,Z1850,Z1850⟩,⟨Z2787,(R (R Z6805 u64 64) u68 68),Z2787,Z2787⟩,Z3585⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3884,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1239,(R (R Z4873 u38 38) u102 102),Z1239,Z1239⟩,⟨(R u108 Z2274 108),Z5688,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2987,Z7089,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4336 u38 38) u102 102),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1412 u75 75),Z5276,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5851,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u126 Z3201 126),Z7495,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z923,(R (R Z4518 u38 38) u102 102),Z923,Z923⟩,⟨(R Z1654 u92 92),Z5409,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2616 113),(R Z6462 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3417,(R (R Z7687 u24 24) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u93 Z1082 93),Z4771,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2015 103),(R (R Z5552 u38 38) u102 102),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),(R (R Z6834 u68 68) u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,Z4798,Z1135,Z1135⟩,⟨(R Z2056 u38 38),(R (R Z5589 u38 38) u102 102),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2872,(R Z6889 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u14 Z261 14),Z4036,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1281 93),(R (R Z5213 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z5733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,(R (R Z7203 u24 24) u74 74),Z3030,Z3030⟩⟩,⟨⟨(R Z533 u12 12),Z4400,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1485 93),Z5309,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2516 113),(R Z5994 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u126 Z3292 126),Z7542,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z962,Z4576,Z962,Z962⟩,⟨Z1765,Z5453,Z1765,Z1765⟩,⟨Z2671,Z6582,Z2671,Z2671⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4827,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R u109 Z2128 109),(R (R Z5619 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2889,(R Z6977 u24 24),Z2889,Z2889⟩⟩,⟨⟨Z317,(R (R Z4218 u38 38) u102 102),Z317,Z317⟩,⟨Z1328,Z5237,Z1328,Z1328⟩,⟨Z2382,(R (R Z5756 u38 38) u102 102),Z2382,Z2382⟩,⟨Z3050,(R Z7324 u75 75),Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4450,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5339,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2551 113),(R Z6098 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3315,(R Z7611 u64 64),Z3315,Z3315⟩⟩,⟨⟨Z992,(R (R Z4611 u38 38) u102 102),Z992,Z992⟩,⟨Z1825,Z5493,Z1825,Z1825⟩,⟨Z2734,(R (R Z6737 u68 68) u92 92),Z2734,Z2734⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,Z4855,Z1199,Z1199⟩,⟨Z2209,Z5659,Z2209,Z2209⟩,⟨Z2950,(R (R Z7057 u75 75) u92 92),Z2950,Z2950⟩⟩,⟨⟨Z347,Z4296,Z347,Z347⟩,⟨Z1374,Z5261,Z1374,Z1374⟩,⟨Z2435,(R (R Z5804 u38 38) u102 102),Z2435,Z2435⟩,⟨(R u108 Z3086 108),(R Z7366 u75 75),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5372,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3355,(R Z7646 u24 24),Z3355,Z3355⟩⟩,⟨⟨Z1028,Z4698,Z1028,Z1028⟩,⟨(R u108 Z1861 108),Z5526,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2796,(R (R Z6817 u64 64) u68 68),Z2796,Z2796⟩,Z3594⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3988,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1244,Z4888,Z1244,Z1244⟩,⟨(R u108 Z2279 108),Z5698,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2996,(R (R Z7107 u24 24) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z395,Z4358,Z395,Z395⟩,⟨Z1418,(R (R Z5281 u38 38) u102 102),Z1418,Z1418⟩,⟨(R u49 Z2492 49),Z5857,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7503 u24 24),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z928,Z4529,Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5422 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2633,(R Z6482 u24 24),Z2633,Z2633⟩,⟨Z3427,(R Z7706 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z1101,(R (R Z4775 u38 38) u102 102),Z1101,Z1101⟩,⟨(R u103 Z2022 103),(R (R Z5556 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,(R Z6840 u68 68),Z2831,Z2831⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z4806,Z1142,Z1142⟩,⟨(R u103 Z2065 103),Z5598,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2877,(R (R Z6920 u24 24) u75 75),Z2877,Z2877⟩⟩,⟨⟨Z285,Z4040,Z285,Z285⟩,⟨(R u93 Z1293 93),Z5218,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2319 109),Z5738,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3035,(R (R (R Z7227 u24 24) u74 74) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R Z537 u12 12),Z4410,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z5318 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2521 113),(R Z6011 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3296,(R Z7556 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z970,(R (R Z4595 u38 38) u102 102),Z970,Z970⟩,⟨(R Z1791 u39 39),Z5459,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2675,Z6654,Z2675,Z2675⟩,⟨Z3498,Z7806,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1180,Z4834,Z1180,Z1180⟩,⟨(R Z2157 u44 44),(R (R Z5624 u38 38) u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2893,(R Z6984 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u103 Z330 103),Z4234,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5243,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2394 45),Z5769,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3061,(R (R Z7335 u24 24) u75 75),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4467,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1531 93),Z5353,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),Z6138,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3321,(R Z7632 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z999,Z4651,Z999,Z999⟩,⟨Z1834,Z5500,Z1834,Z1834⟩,⟨(R u126 Z2762 126),(R (R Z6769 u68 68) u75 75),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1230,Z4861,Z1230,Z1230⟩,⟨(R u108 Z2217 108),Z5667,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u126 Z2973 126),(R Z7062 u75 75),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z360,Z4304,Z360,Z360⟩,⟨(R Z1383 u31 31),Z5265,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5810 u38 38) u102 102),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u108 Z3095 108),(R Z7371 u75 75),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z894,Z4501,Z894,Z894⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5381,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6406 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3382,(R Z7664 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4712,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5533 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2816 103),(R (R Z6821 u24 24) u68 68),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3615⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3998,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1248,Z5193,Z1248,Z1248⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5704,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3003,(R Z7116 u24 24),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z420 1),Z4368,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1426,Z5293,Z1426,Z1426⟩,⟨(R u49 Z2502 49),Z5867,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7508 u24 24),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z932,Z4538,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5430,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2648,(R Z6495 u92 92),Z2648,Z2648⟩,⟨Z3452,(R (R Z7722 u64 64) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R Z1117 u24 24),Z4783,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2026 103),Z5569,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2840,(R Z6848 u68 68),Z2840,Z2840⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32314 ok32314)
