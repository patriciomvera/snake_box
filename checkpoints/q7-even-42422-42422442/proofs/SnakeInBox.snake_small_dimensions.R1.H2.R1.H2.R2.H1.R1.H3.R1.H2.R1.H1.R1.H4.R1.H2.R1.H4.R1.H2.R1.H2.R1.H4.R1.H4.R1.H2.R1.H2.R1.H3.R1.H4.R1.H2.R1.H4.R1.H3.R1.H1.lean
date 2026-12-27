import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s30519 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134996726496591896) (lf 90117) (lf 90117)) (node (lf 11068532865973856059404) (lf 9298239960631389061144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 9371909859828724056118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 114359142055956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1122437) (lf 12080144436) (lf 1122437) (lf 1122437)) (node (lf 9002839869819446395028) (lf 131951999451166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 1080987063388209230) (lf 14564384921) (lf 14564384921)) (node (lf 1024123) (lf 107763280150566) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 117660831105102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564843) (lf 9371954890327439704108) (lf 1564843) (lf 1564843)) (node (lf 876611) (lf 1130533259983028262) (lf 876611) (lf 876611)) (lf 3359007)) (node (node (lf 1581209) (lf 9371720692151699734552) (lf 1581209) (lf 1581209)) (node (lf 1459208065340948484) (lf 7527136372163099492404) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1908965) (lf 7969930263337716285448) (lf 1908965) (lf 1908965)) (lf 3408215))) (node (node (node (lf 1335443) (lf 107212987547678) (lf 1335443) (lf 1335443)) (node (lf 11142112669538808283150) (lf 95668115193886) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1513271052884099148) (lf 1008911876090347584) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16577896691) (lf 8707836061681529323540) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 13087719478) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957911) (lf 7895990184446622285868) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728715) (lf 8855446079352376918102) (lf 1728715) (lf 1728715)) (node (lf 8523800687) (lf 127555697705016) (lf 8523800687) (lf 8523800687))) (node (node (lf 1253401) (lf 16912449603) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 100067235512366) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 99517413499013) (lf 98966247473176) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382981) (lf 963869282075787316) (lf 14027382981) (lf 14027382981)) (node (lf 132507057873069) (lf 9076536751577721241612) (lf 132507057873069) (lf 132507057873069)) (lf 3195235))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 10000375941) (lf 10000375941)) (node (lf 3557187603) (lf 7084369466302363254814) (lf 3557187603) (lf 3557187603)) (node (lf 16309182611) (lf 9298239982621621616704) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 135249997512726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653868811560468630) (lf 8264961094718503436332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295948) (lf 828747552983023628) (lf 138553499295948) (lf 138553499295948)) (node (lf 7584096321) (lf 130855172161606) (lf 7584096321) (lf 7584096321))) (node (node (lf 10268893321) (lf 1144037461594194016) (lf 10268893321) (lf 10268893321)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901)) (lf 3506491)) (node (node (lf 1035927981531652258) (lf 864774696573861912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638077577) (lf 9371954894725486215220) (lf 15638077577) (lf 15638077577)) (node (lf 8855504637150434525356) (lf 7674512145478718750734) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3219847))) (node (node (node (lf 4765048839) (lf 878301994572759086) (lf 4765048839) (lf 4765048839)) (node (lf 64324987297813) (lf 9371810767442782191646) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 9371909871923351961676) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 108862657576996) (lf 16577896681) (lf 16577896681))) (node (node (lf 14161207443) (lf 13691543628) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 963864884029276204) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 1130504671472320532) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 8560226100085774745656) (lf 3326217) (lf 3326217))) (node (node (lf 156136825651212) (lf 7895918115857467949080) (lf 156136825651212) (lf 156136825651212)) (node (lf 9371810785588483047582) (lf 9298122879135705120814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15638257863) (lf 6789077433839769534472) (lf 15638257863) (lf 15638257863)) (lf 3227975)) (node (node (lf 3154485291) (lf 1008889885857792024) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 9298077847537477845046) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735727) (lf 7969930266636251168782) (lf 140203907735727) (lf 140203907735727)) (lf 783715955561054232)))) (node (node (node (node (lf 1106053) (lf 774708756708950046) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 6715389548831227346974) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806735) (lf 9298239977124063477814) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107217) (lf 130851816718356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7453250302387237781643) (lf 1008905283517022260) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 8855401012569777553438) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007709) (lf 1144046255204073550) (lf 1007709) (lf 1007709)) (node (lf 2056435) (lf 127554489745446) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488019) (lf 138551552344142) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 6715425586424339398702) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 13154607172) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 123158188507288) (lf 7527055291976643887128) (lf 123158188507288) (lf 123158188507288)) (node (lf 13758931077) (lf 8265006135112823734324) (lf 13758931077) (lf 13758931077)) (node (lf 16040960235) (lf 7305550241306580729868) (lf 16040960235) (lf 16040960235)) (lf 3211609))) (node (node (node (lf 872488965) (lf 963859941058854942) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 9297942726354516951070) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174948557) (lf 117660629778496) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 7305649325995941199894) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 1080963977066709046) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669479) (lf 6715425585324827770924) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 9372026971011221946454) (lf 1663131) (lf 1663131)) (node (lf 1148555360443547838) (lf 135252279214136) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 31337759301641) (lf 17047249022) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024061) (lf 9297978763947629002798) (lf 1024061) (lf 1024061)) (node (lf 7047258181) (lf 16510050422) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 1026919682631049378) (lf 9297969744653746339864) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564335815) (lf 1144013269854961716) (lf 14564335815) (lf 14564335815)) (node (lf 139104396091621) (lf 108861046964236) (lf 139104396091621) (lf 139104396091621)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 7896026205547059920926) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1008918473160114252) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880279) (lf 7305793441184017317910) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171593) (lf 963877535526600768) (lf 1171593) (lf 1171593)) (node (lf 31339772813337) (lf 7527136367765052981292) (lf 31339772813337) (lf 31339772813337)) (node (lf 8523620447) (lf 828747553117241358) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 129756331606096) (lf 3219847) (lf 3219847))) (node (node (lf 14563877013) (lf 1144046257687216240) (lf 14563877013) (lf 14563877013)) (node (lf 8523341871) (lf 963865983540903982) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 3825524773) (lf 8855301930079440338968) (lf 3825524773) (lf 3825524773)) (node (lf 1044949476048404616) (lf 7527136373262611120182) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 918829992434565166) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593222676) (lf 8265060166213724373022) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076770979996205891734) (lf 9298239989218691383372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798329) (lf 129753378816036) (lf 16577798329) (lf 16577798329))) (node (node (lf 3556974613) (lf 1008918479804039244) (lf 3556974613) (lf 3556974613)) (node (lf 499763) (lf 1144008871808450604) (lf 499763) (lf 499763)) (node (lf 6510338129) (lf 1130531059885998102) (lf 6510338129) (lf 6510338129)) (node (lf 3244303) (lf 8781695115361749106744) (lf 3244303) (lf 3244303))) (node (node (lf 1288081172555022350) (lf 9371657641756916432920) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953559225) (lf 9371954891426951331886) (lf 12953559225) (lf 12953559225)) (node (lf 16040911015) (lf 7969732104954111623176) (lf 16040911015) (lf 16040911015)) (lf 3375437)) (node (node (lf 11611234443) (lf 117657945423896) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1008906378532208694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017710) (lf 82473304375316) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 864774695835664408)))) (node (node (node (node (lf 1597573) (lf 810737553727979550) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 94568603549726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124990184) (lf 7674674278363839266836) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3020005381) (lf 1135014320561684532) (lf 3020005381) (lf 3020005381)) (node (lf 65424633159703) (lf 9298167906335885885470) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 138552827412566) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 7969930279830390702118) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782210711) (lf 14362001475) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 7896017207143898185774) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 13959913552) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 1351843) (lf 8264925054926368129048) (lf 1351843) (lf 1351843)) (node (lf 12027664488512300269574) (lf 918833285265195060) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1941613) (lf 6051207673089068548108) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1080953531370700830) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 7527082316872943042590) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948557) (lf 139650862661696) (lf 16174948557) (lf 16174948557)) (node (lf 16443662517) (lf 101165136543766) (lf 16443662517) (lf 16443662517))) (node (node (lf 9961593097067773902854) (lf 1144014371850010678) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 135801968418967) (lf 7896017206044386557996) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 9372081019704308629600) (lf 8389402717) (lf 8389402717)) (node (lf 8523849825) (lf 127556503011396) (lf 8523849825) (lf 8523849825))) (node (node (lf 48929945329673) (lf 1135024764781297750) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 105564793733166) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1130538758749208632) (lf 7852564517) (lf 7852564517)) (lf 3473717)) (node (node (lf 1368103) (lf 819738700300075032) (lf 1368103) (lf 1368103)) (node (lf 15637995657) (lf 138550545711156) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091565) (lf 129751768203276) (lf 139104396091565) (lf 139104396091565)) (lf 3195253))) (node (node (node (lf 1543577607) (lf 1080958479508570156) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 117661435084876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 8560226081394077073430) (lf 17114783927) (lf 17114783927))) (node (node (lf 1712265) (lf 1080969471201927232) (lf 1712265) (lf 1712265)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 6376054815) (lf 1130517865209397262) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 129756868477016) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007049) (lf 6346391613663047041048) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 1144009971320078382) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 7046897703) (lf 112160387203096) (lf 7046897703) (lf 7046897703)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 69826438324271) (lf 114358739402766) (lf 69826438324271) (lf 69826438324271)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1080959575597277230) (lf 11208417415) (lf 11208417415)) (node (lf 103916265447573) (lf 10603839518) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 15033172046) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443449529) (lf 7305739405685070168100) (lf 16443449529) (lf 16443449529))) (node (node (lf 98966248267908) (lf 1135019267223158860) (lf 98966248267908) (lf 98966248267908)) (node (lf 417835) (lf 138550008840236) (lf 417835) (lf 417835)) (node (lf 15101321425) (lf 1130533259848810532) (lf 15101321425) (lf 15101321425)) (node (lf 3408153) (lf 9076734941847163109446) (lf 3408153) (lf 3408153))) (node (node (lf 12819095703) (lf 7084324427007554584600) (lf 12819095703) (lf 12819095703)) (node (lf 581699) (lf 7084369478396991160372) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 8633859947400709554314) (lf 139648178307096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323589) (lf 117659958689846) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144045712696983726) (lf 90169885884436) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 878301993499017246) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 9297933719155262193694) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 9298077853035035983936) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506990739664) (lf 9076626827968315326484) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13758472331) (lf 100066497511478) (lf 13758472331) (lf 13758472331)) (node (lf 93696104703966975552176150) (lf 9372080983420424912926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 139653010145376) (lf 1827027) (lf 1827027)) (node (lf 1139548161054572732) (lf 107764488110136) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7896026205551489900690) (lf 16107462768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 9371756733043346669614) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 15570526312) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 1351717) (lf 6715425574329711493144) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 8855355988668131672116) (lf 15503909063) (lf 15503909063)) (node (lf 59930162339885) (lf 6789140486433576091660) (lf 59930162339885) (lf 59930162339885)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 1134993975838007326) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 8264952079822667284510) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 9371909865326282195008) (lf 16175079633) (lf 16175079633)) (node (lf 16443547829) (lf 118757322850326) (lf 16443547829) (lf 16443547829))) (node (node (lf 11745222795) (lf 105564055650368) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 9371756731943835041836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1024093) (lf 1130538755527983112) (lf 1024093) (lf 1024093)) (node (lf 8523620417) (lf 114362497499206) (lf 8523620417) (lf 8523620417))) (node (node (lf 10330573028832560988180) (lf 1080987066810892384) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592311) (lf 9298023799943902789678) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 936857584546742342) (lf 15638241477) (lf 15638241477)) (lf 3359035)) (node (node (lf 88859811120685952352403462) (lf 8855256894083166552088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564237449) (lf 9298122882434240004148) (lf 14564237449) (lf 14564237449)) (node (lf 130307497500845) (lf 8781541968785162420236) (lf 130307497500845) (lf 130307497500845)) (lf 3277175))) (node (node (node (lf 2617368583) (lf 1144021519279570988) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 7896071241543333707806) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038389123694614) (lf 139651667968076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310421687) (lf 7231871364596804927524) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5570224147) (lf 1144019869408149568) (lf 5570224147) (lf 5570224147)) (node (lf 106115288719541) (lf 112161729380396) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 10403086356) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 130857722298476) (lf 3547567) (lf 3547567))) (node (node (lf 1269899) (lf 7084261376612771282968) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 138550143057966) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 7674512142180183867400) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 7046733833) (lf 9298077831044803428376) (lf 7046733833) (lf 7046733833)) (node (lf 1053954476615417994) (lf 112162400469046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203907735787) (lf 7674674275065304383502) (lf 140203907735787) (lf 140203907735787)) (lf 3178881))) (node (node (node (lf 1122313) (lf 878301994975412276) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1134993975838097438) (lf 134702322458773) (lf 134702322458773)) (node (lf 189122443157528) (lf 1008923970718318670) (lf 189122443157528) (lf 189122443157528)) (node (lf 135256306548920) (lf 9076680879959936892964) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 30238650343447) (lf 639043) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 9298122878036193493036) (lf 1548459) (lf 1548459)) (node (lf 1013431976714764496) (lf 16845684774) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 9003056057440805912656) (lf 3440925) (lf 3440925))) (node (node (lf 1302681) (lf 7895981166252251250712) (lf 1302681) (lf 1302681)) (node (lf 1630403) (lf 8264961099116549947444) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 134149546344456) (lf 16175145191) (lf 16175145191)) (lf 3178833)) (node (node (lf 59926403915789) (lf 9371909843336049639448) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 139650191573046) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211049) (lf 6789149498030877360148) (lf 7584211049) (lf 7584211049)) (lf 963853888912908312))))) (node (node (node (node (node (lf 90119) (lf 1135014318682636312) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 9372026936926361485336) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 8855446061760190873654) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194641) (lf 118757188632596) (lf 7584194641) (lf 7584194641))) (node (node (lf 1253513) (lf 13087703092) (lf 1253513) (lf 1253513)) (node (lf 9002857884217955877012) (lf 138549069316126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 1135030259721961550) (lf 14564384921) (lf 14564384921)) (node (lf 1040507) (lf 108862791794726) (lf 1040507) (lf 1040507))) (node (node (lf 100615582834835) (lf 131948912164899) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564827) (lf 9298239971626505338924) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 12349300792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1843353) (lf 6641611576436974796824) (lf 1843353) (lf 1843353)) (node (lf 11953940561512599404548) (lf 864790089736650804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1974505) (lf 8560262102494514708488) (lf 1974505) (lf 1974505)) (lf 3424599))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 11142328850567594852390) (lf 7895990176750040891422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1513271053890756686) (lf 1080969471202017344) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16443662547) (lf 8781623037976501747732) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 963870386754863158) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 8264925065921484406828) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056403) (lf 9298167937122211463254) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 129754720993336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 125906229502117) (lf 7896017195049270280216) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 1008905279020580916) (lf 14564253893) (lf 14564253893)) (node (lf 139104127639757) (lf 91268860657676) (lf 139104127639757) (lf 139104127639757)) (lf 3309923))) (node (node (node (lf 11074117765) (lf 864785697394393132) (lf 11074117765) (lf 11074117765)) (node (lf 7717953587) (lf 7527091324072197799966) (lf 7717953587) (lf 7717953587)) (node (lf 1089988771729391762) (lf 9372026958916594040896) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13798732086116386390102) (lf 7674674279463350894614) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 783713206178758790) (lf 13087801408) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515577) (lf 8855256905078282829868) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911)) (node (lf 1729451534465237056) (lf 135253218738246) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 12416393367) (lf 1135039058432458864) (lf 12416393367) (lf 12416393367)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 1071971070926241872) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 1035923583015338118) (lf 105563317338136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143113) (lf 9298239976024551850036) (lf 15638143113) (lf 15638143113)) (node (lf 9298240007368015970476) (lf 82472901722126) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3375485))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 9597689991) (lf 9597689991)) (node (lf 93089501971846011145191444) (lf 918821190637289502) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061571270) (lf 8855446073854818779212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896665) (lf 114360215797796) (lf 16577896665) (lf 16577896665))) (node (node (lf 7748434236364146507923) (lf 13690830915) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1008900880974069804) (lf 12416622745) (lf 12416622745)) (node (lf 17114587295) (lf 1130531059751780372) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 8707800052675719594040) (lf 3195149) (lf 3195149))) (node (node (lf 1279072875734794252) (lf 8264852997332330070040) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1581121) (lf 9371909855430677545006) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 7674521149379438624776) (lf 15638257831) (lf 15638257831)) (lf 3260743)) (node (node (lf 3154468875) (lf 1080947480969461784) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 9371864823832450269238) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 9076734911060837531662) (lf 140203773485231) (lf 140203773485231)) (lf 810737553325326360)))) (node (node (node (node (lf 1138821) (lf 783715955963707422) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 9372026953419035902006) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192074449) (lf 134150351650836) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1155085) (lf 1080962877555081268) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 9298122870339612098590) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 1144052852273938510) (lf 1007711) (lf 1007711)) (node (lf 2056427) (lf 129753513033766) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532435) (lf 139646433083459) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056371) (lf 7084360467899201519662) (lf 2056371) (lf 2056371)) (node (lf 1876163) (lf 16845930564) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 303139) (lf 783709903281045528) (lf 303139) (lf 303139)) (node (lf 1026932878448541828) (lf 8855301945472603127860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 8781289767206029213708) (lf 15906726059) (lf 15906726059)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 963857187447791646) (lf 1409359877) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 9371729702649489375262) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712333) (lf 123158187999296) (lf 1712333) (lf 1712333)) (node (lf 1675407238955417700) (lf 91269531746326) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 25840603750407) (lf 1080963973643788342) (lf 25840603750407) (lf 25840603750407)) (node (lf 135802102669463) (lf 7084360466799689891884) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 9372081014206750490710) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555359906676926) (lf 108864805060676) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48929945346057) (lf 1008923975214694486) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 9371765740242601426990) (lf 12953559221) (lf 12953559221)) (node (lf 7047258149) (lf 16846340214) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 1026915284114751620) (lf 9371756720948718764056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077639) (lf 117659824472116) (lf 15638077639) (lf 15638077639)) (node (lf 132507057823949) (lf 114358605185036) (lf 132507057823949) (lf 132507057823949)) (lf 3162479))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1080976068271784012) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880247) (lf 7674728322658879438870) (lf 16577880247) (lf 16577880247))) (node (node (lf 1712271) (lf 1008911876090232867) (lf 1712271) (lf 1712271)) (node (lf 4362543159) (lf 864785691690139692) (lf 4362543159) (lf 4362543159)) (node (lf 6510338079) (lf 891797947900542990) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 130855843250256) (lf 3260675) (lf 3260675))) (node (node (lf 101715094446217) (lf 1144046259834699888) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 1008901980485697582) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 1130537662458789992) (lf 7449944167) (lf 7449944167)) (lf 3440961)) (node (node (lf 2617548809) (lf 9298023787849274884120) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874094915720) (lf 864791189248278582) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 69826572574799) (lf 101164599672846) (lf 69826572574799) (lf 69826572574799)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 11677491246) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 8855355976573503766558) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 9372026965513663807564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577667257) (lf 130852890460196) (lf 16577667257) (lf 16577667257))) (node (node (lf 810731505810817156) (lf 1080976071694614604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499755) (lf 117659287601196) (lf 499755) (lf 499755)) (node (lf 6510288977) (lf 11007123492) (lf 6510288977) (lf 6510288977)) (node (lf 3162391) (lf 7969930297422576746566) (lf 3162391) (lf 3162391))) (node (node (lf 1288081174635470870) (lf 6420241640352802766872) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115624304824) (lf 9298239972726016966702) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781959) (lf 91268592222216) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 15772000427) (lf 123155503644696) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 1080963973643878454) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080995317913796782) (lf 6789077440436839301140) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878307490654584856)))) (node (node (node (node (lf 1138823) (lf 878300893987373086) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 7895981169550786134046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 7896125303430559924288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587536) (lf 7969822183543728963604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5167751181) (lf 1144013272338382900) (lf 5167751181) (lf 5167751181)) (node (lf 93694038668630720082395158) (lf 9371954882630858309662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 139652339056726) (lf 1810635) (lf 1810635)) (node (lf 139104664527069) (lf 9002947947960004640806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 118209782145159) (lf 14362894422) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 8264952088618760306734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892547) (lf 16846028880) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 1368227) (lf 8855220865286147522584) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 112162266251316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930637) (lf 82472767504396) (lf 68727060930637) (lf 68727060930637)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 1080950779504255006) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 810734799580200990) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16175079633) (lf 8265105220901695832128) (lf 16175079633) (lf 16175079633)) (node (lf 139104664576181) (lf 107762206408726) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961593105863866925062) (lf 1144021519950659638) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 8264952087519248678956) (lf 135802505322663) (lf 135802505322663)) (node (lf 794717) (lf 9372081028500401651824) (lf 794717) (lf 794717)) (node (lf 8523849793) (lf 129755526299716) (lf 8523849793) (lf 8523849793))) (node (node (lf 48932092846101) (lf 1135024766928781398) (lf 48932092846101) (lf 48932092846101)) (node (lf 16980091061) (lf 7896071250339426730030) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 891820486613844036) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 3691372583) (lf 100065759117336) (lf 3691372583) (lf 3691372583)) (node (lf 15638077637) (lf 139650057355316) (lf 15638077637) (lf 15638077637)) (node (lf 132507057627309) (lf 130851279847436) (lf 132507057627309) (lf 132507057627309)) (lf 3309941))) (node (node (node (lf 2617319431) (lf 1135001675037114412) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 123158993305676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781975) (lf 8707800033984021921814) (lf 16577781975) (lf 16577781975))) (node (node (lf 114358739894408) (lf 1080971125838446656) (lf 114358739894408) (lf 114358739894408)) (node (lf 35737953542169) (lf 8855301941074556616748) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523604047) (lf 1071941932995690510) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251))) (node (node (lf 7969822186296669536392) (lf 6420178589958019465240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 117659421818926) (lf 17114341567) (lf 17114341567)) (node (lf 7986864231) (lf 5534689829625983565832) (lf 7986864231) (lf 7986864231)) (lf 3178821)) (node (node (lf 7046750217) (lf 7896125281440327368728) (lf 7046750217) (lf 7046750217)) (node (lf 15772262603) (lf 8855301946572114755638) (lf 15772262603) (lf 15772262603)) (node (lf 69826438291503) (lf 127552879132686) (lf 69826438291503) (lf 69826438291503)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 1135002771931029550) (lf 13355901063) (lf 13355901063)) (node (lf 101716973625493) (lf 963857187447881758) (lf 101716973625493) (lf 101716973625493)) (node (lf 189122443157590) (lf 16107044942) (lf 189122443157590) (lf 189122443157590)) (node (lf 15638143161) (lf 8781478931584518651940) (lf 15638143161) (lf 15638143161))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 11585104751533025017898) (lf 139649520484396) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305049) (lf 1130534359360454692) (lf 15101305049) (lf 15101305049)) (node (lf 3424537) (lf 8560262142076933308496) (lf 3424537) (lf 3424537))) (node (node (lf 14966579351) (lf 7527046284777389129752) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 7527091336166825705524) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 118756383326216) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 1417261) (lf 8265105198911463276568) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 123157516910646) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 6789140490831622602772) (lf 1974385) (lf 1974385)) (lf 10201096216)))) (node (node (node (node (lf 1204363) (lf 864780749256523806) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 9371720695450234617886) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 9371864829330008408128) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 7969930269934786052116) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835723) (lf 107214598160438) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407757334) (lf 7084333445201925619756) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 138554572243056) (lf 1827019) (lf 1827019)) (node (lf 1139548160517701820) (lf 108863999754296) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7896026202252887867526) (lf 16107044931) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532541) (lf 7084369475098456277038) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 16846225512) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 3557138469) (lf 7084360455804573614104) (lf 3557138469) (lf 3557138469)) (node (lf 14430036103) (lf 9298077846437966217268) (lf 14430036103) (lf 14430036103)) (node (lf 68726792233005) (lf 7231862344203410636812) (lf 68726792233005) (lf 68726792233005)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 1135014319085289502) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176664227982) (lf 8855247890182446678046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 8855446067257749012544) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 127553416003606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 105558351306816) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1130481581190922252) (lf 15101305037) (lf 15101305037)) (node (lf 8389533793) (lf 118760544075846) (lf 8389533793) (lf 8389533793))) (node (node (lf 10330573028832560971784) (lf 1080987068958376032) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362592303) (lf 9371810776238875213870) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 1130517868967493702) (lf 15638241445) (lf 15638241445)) (lf 3391803)) (node (node (lf 100617059360903) (lf 9297978751853001097240) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637979273) (lf 9371909858729212428340) (lf 15637979273) (lf 15637979273)) (node (lf 139104127393965) (lf 81373390077966) (lf 139104127393965) (lf 139104127393965)) (lf 3342711))) (node (node (node (lf 4764852231) (lf 810743601377476654) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 8265006123018195828766) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 8265105227498765598796) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310323383) (lf 7969741127546529169444) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10134659219) (lf 1144021520621748288) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 8265060173910305767468) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 16845537300) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 134156257230956) (lf 3178761) (lf 3178761))) (node (node (lf 156134677839884) (lf 7526983234382605828120) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819226783) (lf 139649654702126) (lf 12819226783) (lf 12819226783)) (node (lf 6912794663) (lf 7969660047360073564168) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 7046897673) (lf 9371864807339775852568) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 7896125297933001785398) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 7305793436785970806798) (lf 132507192090799) (lf 132507192090799)) (lf 711652308504789016))) (node (node (node (lf 1677795335) (lf 864790095440904244) (lf 1677795335) (lf 1677795335)) (node (lf 6936804533563976614036) (lf 1144001175227056158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101272279) (lf 1080981565829988430) (lf 15101272279) (lf 15101272279)) (node (lf 1108019664322756792) (lf 8560262117887677497380) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 47830836387863) (lf 1597518) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 9371909854331165917228) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 9076843033735778336848) (lf 3473693) (lf 3473693))) (node (node (lf 12953313433) (lf 8264916047727113371672) (lf 12953313433) (lf 12953313433)) (node (lf 1663171) (lf 8855256909476329340980) (lf 1663171) (lf 1663171)) (node (lf 1908967) (lf 7674674271766769500168) (lf 1908967) (lf 1908967)) (lf 3211601)) (node (node (lf 11068316684945203691532) (lf 8855446045267516456984) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8117504253868195217548) (lf 8265105215404137693238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489)) (lf 1008895936929988632))))) (node (node (node (node (node (lf 155659) (lf 1144003925751349272) (lf 155659) (lf 155659)) (node (lf 11068532865973856010252) (lf 9372080980121890029592) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61028331806791) (lf 9298167919530025418806) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584161873) (lf 127553281785876) (lf 7584161873) (lf 7584161873))) (node (node (lf 1006739467) (lf 963869282075697204) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 139648580960286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843417) (lf 1144037459110920270) (lf 1843417) (lf 1843417)) (node (lf 2072827) (lf 114360350015526) (lf 2072827) (lf 2072827))) (node (node (lf 100615582834823) (lf 131948912164931) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056383) (lf 9372026947921477763116) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 12349038648) (lf 1892581) (lf 1892581)) (lf 3440927)) (node (node (lf 15101075609) (lf 6715398552731947221016) (lf 15101075609) (lf 15101075609)) (node (lf 1459221259480481796) (lf 105565196386356) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 8781623031379431981064) (lf 1925227) (lf 1925227)) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842320922066958) (lf 8264925058224903012382) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1513271053890756684) (lf 1135012667535769664) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 16577880243) (lf 90170020102166) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 963877534855512118) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 8855220876281263800364) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728667) (lf 9371954913417183887446) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678942) (lf 130854232637496) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 31337759301653) (lf 17046986878) (lf 31337759301653) (lf 31337759301653)) (node (lf 499757) (lf 8264961095818015064110) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 16375832692) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 125905692565637) (lf 8264952076524132401176) (lf 125905692565637) (lf 125905692565637)) (node (lf 15637995717) (lf 1080962874132250676) (lf 15637995717) (lf 15637995717)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725)) (lf 3178857))) (node (node (node (lf 13221601413) (lf 918828892922937388) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 819741998834958366) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9372081002112122585152) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 7969822184643240591382) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 9597722761) (lf 963875884313002048) (lf 9597722761) (lf 9597722761)) (node (lf 35737953558581) (lf 9297978762848117375020) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 1130533258238197772) (lf 6510338135) (lf 6510338135)) (node (lf 3162371) (lf 118761215164496) (lf 3162371) (lf 3162371))) (node (node (lf 101715094462601) (lf 1135039055815114819) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341879) (lf 9298077843139431333934) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 1130534362313244752) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 7896071238244798824472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044953874766020804) (lf 9372026952319524274228) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 9298226494919463764140) (lf 7674521152677973508110) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3391869))) (node (node (node (lf 10134560903) (lf 864786790463569966) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 112160789856286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191327264458147414166) (lf 9298167931624653324364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896633) (lf 118758262374436) (lf 16577896633) (lf 16577896633))) (node (node (lf 1220629) (lf 13691805772) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1080958476085739564) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621446814) (lf 10403102742) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162383) (lf 9002947957855609290808) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8855446057362144362542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 7969669054559328321544) (lf 16577847527) (lf 16577847527)) (lf 3293511)) (node (node (lf 7181033515) (lf 1134990677303214104) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 12214452278) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 6051207677487115059220) (lf 140203773452463) (lf 140203773452463)) (lf 819744752580083736)))) (node (node (node (node (lf 1204357) (lf 783713201077731358) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 7527046288075924013086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 9372080996614564446262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 135249863294996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3020005387) (lf 1080971125033140276) (lf 3020005387) (lf 3020005387)) (node (lf 65424767508519) (lf 9371909846634584522782) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844770111562) (lf 123159664394326) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2072701) (lf 134151559610406) (lf 2072701) (lf 2072701))) (node (node (lf 100615985488007) (lf 139651063988302) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 810743595673223214) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 13288824902) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9298023803242437673012) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 963877533244899358) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 6715425577628246376478) (lf 131403384971431) (lf 131403384971431)) (node (lf 132506252353741) (lf 131954281152576) (lf 132506252353741) (lf 132506252353741)) (node (lf 1675403390463279156) (lf 6789149499130388987926) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 43433863667727) (lf 1135007172595253302) (lf 43433863667727) (lf 43433863667727)) (node (lf 100617327796375) (lf 810742496161595436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 9298240000213807661152) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 114362363281476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48932092846103) (lf 1080981569252753494) (lf 48932092846103) (lf 48932092846103)) (node (lf 12953559213) (lf 7527136368864564609070) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 891813891691561016) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 1026919682161262724) (lf 7084369463003828371480) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638143175) (lf 123157382692916) (lf 15638143175) (lf 15638143175)) (node (lf 132507057823917) (lf 118756651761676) (lf 132507057823917) (lf 132507057823917)) (lf 3285391))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 8855256897381701435422) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 1135019264605536332) (lf 65426781003847) (lf 65426781003847)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155209) (lf 1008911880586788928) (lf 1155209) (lf 1155209)) (node (lf 35737953558553) (lf 105564659515436) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 135253889826896) (lf 3293443) (lf 3293443))) (node (node (lf 12416393353) (lf 1144052854756982908) (lf 12416393353) (lf 12416393353)) (node (lf 12953575607) (lf 1080959575597367342) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 1130538761970434152) (lf 7986815079) (lf 7986815079)) (lf 3506497)) (node (node (lf 7046750245) (lf 9371810764144247308312) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874766020744) (lf 105565330604086) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 69826572574767) (lf 107761669537806) (lf 69826572574767) (lf 69826572574767)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 963865988708352046) (lf 11208351879) (lf 11208351879)) (node (lf 101716973740181) (lf 9298077834343338311710) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 9372081008709192351820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580633) (lf 134151425392676) (lf 16443580633) (lf 16443580633))) (node (node (lf 83572884127876) (lf 1080976068271767619) (lf 83572884127876) (lf 83572884127876)) (node (lf 516147) (lf 123156845821996) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 16845668388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 8560226107782356140102) (lf 3277079) (lf 3277079))) (node (node (lf 1288081174635470862) (lf 6641602569237720039448) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1597507) (lf 9372026949020989390894) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 11745452171) (lf 131951596797976) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871749) (lf 1135007169977630774) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374702) (lf 7674521155976508391444) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 83568118751256)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 8265060184905422045248) (lf 1712209) (lf 1712209)) (node (lf 132507124990160) (lf 8560117993903508357140) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9887797121270128132100) (lf 864791194952532022) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855654) (lf 9298239963929923944478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 131956428636256) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 9076734924254977064998) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 8855247898978539700270) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 14496784472) (lf 1892515) (lf 1892515)) (lf 3457321)) (node (node (lf 1400995) (lf 9297942723055982067736) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 7896125296833490157620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 6125057699778824273932) (lf 68727060930605) (lf 68727060930605)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1080971123556745246) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 98966650126366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843409) (lf 8855401031261475225664) (lf 1843409) (lf 1843409)) (node (lf 16980549861) (lf 108861718052886) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593105864873598986) (lf 918839888039215168) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369933) (lf 10402988040) (lf 8389369933) (lf 8389369933)) (node (lf 8523751521) (lf 130855037943876) (lf 8523751521) (lf 8523751521))) (node (node (lf 48932092846089) (lf 1144031964036055126) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091053) (lf 8265006131814288850990) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 1130533261996294212) (lf 15906709733) (lf 15906709733)) (lf 3408183)) (node (node (lf 3154436103) (lf 7896026202248525037592) (lf 3154436103) (lf 3154436103)) (node (lf 14027366537) (lf 8265105214304626065460) (lf 14027366537) (lf 14027366537)) (node (lf 139104127590605) (lf 135249326424076) (lf 139104127590605) (lf 139104127590605)) (lf 3211639))) (node (node (node (lf 4764803079) (lf 1135014320024813612) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 864777995108745246) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 131955086458956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 9076734915458884042774) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 9298023798844391161900) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 129757942218856) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 6641539518842936737816) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 123156980039726) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 3825508361) (lf 8265060162915189489688) (lf 3825508361) (lf 3825508361)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 69826438094895) (lf 129751902421006) (lf 69826438094895) (lf 69826438094895)) (lf 3506559))) (node (node (node (lf 13356032135) (lf 1144009973803499566) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 1008893184392675358) (lf 134702591025317) (lf 134702591025317)) (node (lf 189121973370904) (lf 16912449614) (lf 189121973370904) (lf 189121973370904)) (node (lf 135256306680024) (lf 9076626836764408348708) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 17044108140563) (lf 1144026466477916236) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 15101305041) (lf 11141341222) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 8707836094666878156880) (lf 3375389) (lf 3375389))) (node (node (lf 12819095695) (lf 774702704026288152) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 819754093462863924) (lf 680003) (lf 680003)) (node (lf 1621357445551800420) (lf 127552476479496) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3457359)) (node (node (lf 24741897609229) (lf 8855401009271242670104) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 131953610063926) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211053) (lf 7969732111551181389844) (lf 7584211053) (lf 7584211053)) (lf 13087473688)))) (node (node (node (node (lf 1335435) (lf 864777994370547742) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 6715398556030482104350) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192781) (lf 12885540928) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986913395) (lf 8707800032884510294036) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 12215148598) (lf 11610988677) (lf 11610988677)) (node (lf 93696104730988573316399126) (lf 783720898397323308) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 139654083887216) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 114361557975096) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7896026205551489900678) (lf 16107724912) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 15838961772) (lf 1990851) (lf 1990851)) (lf 3506477)) (node (node (lf 29140078338053) (lf 7527082313574408159256) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503777927) (lf 9371864822732938641460) (lf 15503777927) (lf 15503777927)) (node (lf 139104396091627) (lf 7969732107153134878732) (lf 139104396091627) (lf 139104396091627)) (lf 3514795))) (node (node (node (lf 11074084997) (lf 1144003926154002462) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9298167925027583557696) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 129752439291926) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745353871) (lf 107215269249088) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 100067101294636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 10403020812) (lf 16980386013) (lf 16980386013)) (node (lf 8389533761) (lf 127556637229126) (lf 8389533761) (lf 8389533761))) (node (node (lf 10268893333) (lf 1135030262339436640) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 918829986730311726) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 1044943973456347206) (lf 16443613413) (lf 16443613413)) (lf 3440955)) (node (node (lf 127005875364007) (lf 9371765728147973521432) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143185) (lf 8855446060660679245876) (lf 15638143185) (lf 15638143185)) (node (lf 9298240007368016167116) (lf 6789068429939049660430) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3449251))) (node (node (node (lf 2617434119) (lf 819750800632234030) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 8855301933377975222302) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441649815) (lf 8855401037858544992332) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310192311) (lf 101166076067876) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161191059) (lf 112161125417036) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 9371864818334892130348) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 828747553519894548) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 8707746009480191049784) (lf 3211529) (lf 3211529))) (node (node (lf 156136825323532) (lf 711652309242986520) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325167) (lf 8265105211006091182126) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 8781316786604770230280) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 1333122668064718884) (lf 10201186328) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 9076680867865308987406) (lf 140203907735783) (lf 140203907735783)) (lf 774708756306296856))) (node (node (node (lf 1188963496369373188) (lf 107214463942708) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9002857885867424759972) (lf 117658348077086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 1135024762163740750) (lf 15101272279) (lf 15101272279)) (node (lf 135255501242552) (lf 9076770951952484466724) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 47832447000599) (lf 117658683621454) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 8855446056262632734764) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 891803993939427366) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 9076870055333542608976) (lf 3490077) (lf 3490077))) (node (node (lf 1581215) (lf 8855211858086892765208) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 9297978767246163886132) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 7969822176946659196936) (lf 16175145189) (lf 16175145189)) (lf 3244369)) (node (node (lf 11068532865973856059428) (lf 9298167903037351002136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707800064226900869260) (lf 8855401025763917086774) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211025) (lf 107762072190996) (lf 7584211025) (lf 7584211025)) (lf 1080947480969371672))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144021517937393688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 6641602572536254922782) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 129752305074196) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 963877534721294388) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 8265105202209998159902) (lf 1499191) (lf 1499191)) (node (lf 1777817) (lf 1135039055815114830) (lf 1777817) (lf 1777817)) (node (lf 2089211) (lf 118758396592166) (lf 2089211) (lf 2089211))) (node (node (lf 118209782161559) (lf 138546787237955) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 9372080991117006307372) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 16845832248) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 1843393) (lf 7084333434206809341976) (lf 1843393) (lf 1843393)) (node (lf 15369609413) (lf 7896071253637961613364) (lf 15369609413) (lf 15369609413)) (node (lf 7449976939) (lf 78074720927756) (lf 7449976939) (lf 7449976939)) (lf 3178841))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 8855220868584682405918) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101206733) (lf 1144019866924728384) (lf 15101206733) (lf 15101206733)) (node (lf 9224480056519836713138) (lf 7231862349700968775702) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 1008906383028650038) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 9298239994716249522262) (lf 2056395) (lf 2056395)) (node (lf 1148555360443678910) (lf 134152767569976) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 48929945346069) (lf 17046683715) (lf 48929945346069) (lf 48929945346069)) (node (lf 8389107757) (lf 8855256906177794457646) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 810742502000967812) (lf 8855247886883911794712) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13356277897) (lf 1135006070466002996) (lf 13356277897) (lf 13356277897)) (node (lf 130307900154029) (lf 107761535320076) (lf 130307900154029) (lf 130307900154029)) (lf 3211625))) (node (node (node (lf 11074183301) (lf 918841537910636588) (lf 11074183301) (lf 11074183301)) (node (lf 12148170899) (lf 100066161770526) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 963882476215320652) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114783987) (lf 8707691947592964833302) (lf 17114783987) (lf 17114783987))) (node (node (lf 1171597) (lf 963875879145463872) (lf 1171597) (lf 1171597)) (node (lf 3825655861) (lf 9371765739143089799212) (lf 3825655861) (lf 3825655861)) (node (lf 6510338127) (lf 10403037198) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 127557308317776) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1135039060579942512) (lf 12416393365) (lf 12416393365)) (node (lf 4228243487) (lf 11677581358) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 1130531064315183192) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 8486322024707295297670) (lf 8265006119719660945432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882010476680) (lf 9372080995515052818484) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 9298240007367613317292) (lf 90169483231246) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 878307492130979886) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571222) (lf 9371954907919625748556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798361) (lf 127554355527716) (lf 16577798361) (lf 16577798361))) (node (node (lf 3556941843) (lf 1008918477656555596) (lf 3556941843) (lf 3556941843)) (node (lf 864792845495992472) (lf 1135001672419491884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843297) (lf 828747553654112278) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 8781623057767711047736) (lf 3211535) (lf 3211535))) (node (node (lf 1288063580368977934) (lf 9297870665461944008728) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575609) (lf 9298167915131978907694) (lf 12953575609) (lf 12953575609)) (node (lf 16040911047) (lf 90169080578056) (lf 16040911047) (lf 16040911047)) (lf 3342663)) (node (node (lf 11745468587) (lf 1143997876692172824) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 963870381587415094) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788374758) (lf 6124994653782087483412) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 864780748853870616)))) (node (node (node (node (lf 1335429) (lf 878297595452440606) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 774706002561171486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 918839882334961728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1085498367919587536) (lf 7305739396888977145876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5167489035) (lf 1135006073083625524) (lf 5167489035) (lf 5167489035)) (node (lf 65424767508503) (lf 8855446048566051340318) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 131955757547606) (lf 1827037) (lf 1827037)) (node (lf 8389566573) (lf 135251071254566) (lf 8389566573) (lf 8389566573))) (node (node (lf 118208171532423) (lf 14362632278) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 98967723868206) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 16845946950) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 417827) (lf 7895990173451506008088) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 9371810779537410097204) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 81373255860236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 1008895937332641822) (lf 1409392645) (lf 1409392645)) (node (lf 131404458746023) (lf 7084360459103108497438) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 138551351017536) (lf 15101206733) (lf 15101206733)) (node (lf 16980549875) (lf 7674593214670058078230) (lf 16980549875) (lf 16980549875))) (node (node (lf 9961448981879698046982) (lf 1135014320695902262) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968418983) (lf 98967589650476) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321741) (lf 9372026976508780085344) (lf 6510321741) (lf 6510321741)) (node (lf 8523849841) (lf 118760409858116) (lf 8523849841) (lf 8523849841))) (node (node (lf 31337759285257) (lf 1080981571400237142) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 864786791201767470) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 972878684984377400) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 7527091320773662916632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564253833) (lf 131953475846196) (lf 14564253833) (lf 14564253833)) (node (lf 139104396091597) (lf 127552744914956) (lf 139104396091597) (lf 139104396091597)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 1008900885470511148) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 9297978755151535980574) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 1144026463994495052) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 7969930271034297679894) (lf 17114783959) (lf 17114783959))) (node (node (lf 1712269) (lf 1080969474624847936) (lf 1712269) (lf 1712269)) (node (lf 3825655833) (lf 7896071249239915102252) (lf 3825655833) (lf 3825655833)) (node (lf 8523604055) (lf 936833944174329870) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 127557845188696) (lf 3318163) (lf 3318163))) (node (node (lf 14564139161) (lf 1144052856904466556) (lf 14564139161) (lf 14564139161)) (node (lf 12953575599) (lf 1135002771931119662) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 1130534364192292972) (lf 7047274567) (lf 7047274567)) (lf 3522881)) (node (node (lf 3825524745) (lf 918817892102406168) (lf 3825524745) (lf 3825524745)) (node (lf 1044953874766004360) (lf 7896071254737473241142) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 62129856700463) (lf 108861181181966) (lf 62129856700463) (lf 62129856700463)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 963877534318641198) (lf 13355835527) (lf 13355835527)) (node (lf 103916265447589) (lf 9371864810638310735902) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 14362001486) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 135250937036836) (lf 16443580601) (lf 16443580601))) (node (node (lf 98966248267922) (lf 1080976073842098252) (lf 98966248267922) (lf 98966248267922)) (node (lf 516139) (lf 131952938975276) (lf 516139) (lf 516139)) (node (lf 15101321433) (lf 891802894427799588) (lf 15101321433) (lf 15101321433)) (node (lf 3326231) (lf 8707800060372300988486) (lf 3326231) (lf 3326231))) (node (node (lf 10551960982613777367054) (lf 6715389545532692463640) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 9372080992216517935150) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 101164197019656) (lf 15503777959) (lf 15503777959)) (lf 3539277)) (node (node (lf 15772016811) (lf 138548666662936) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1144014369366589494) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144046262788341934) (lf 7969669061156398088212) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 107212584894488)))) (node (node (node (node (lf 1335431) (lf 819741998096760862) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 8855211861385427648542) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 8855355995265201438784) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124957392) (lf 8781478922788425629716) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11610988683) (lf 878307492667850806) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 9372026940224896368670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 138553498501216) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703804) (lf 8560262118987189125158) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 9297969756748374245422) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 16846094424) (lf 1990891) (lf 1990891)) (lf 3375405)) (node (node (lf 1466531) (lf 9371729699350954491928) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 8265060178308352278580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722466349) (lf 90169349013516) (lf 62129722466349) (lf 62129722466349)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1134996726899245086) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 7896017198347805163550) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1974481) (lf 9298122889031309770816) (lf 1974481) (lf 1974481)) (node (lf 16980549813) (lf 114359276273686) (lf 16980549813) (lf 16980549813))) (node (node (lf 9961593105864873598982) (lf 918841539252813888) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761933) (lf 16845438984) (lf 761933) (lf 761933)) (node (lf 8523751489) (lf 135253084520516) (lf 8523751489) (lf 8523751489))) (node (node (lf 10330428896601853558792) (lf 1144031966183538774) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 8855301942174068244526) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 6912598055) (lf 8264961083723387158552) (lf 6912598055) (lf 6912598055)) (node (lf 15638143173) (lf 8855401024664405458996) (lf 15638143173) (lf 15638143173)) (node (lf 139104127590573) (lf 8707691942095406694412) (lf 139104127590573) (lf 139104127590573)) (lf 3252619))) (node (node (node (lf 1543626759) (lf 1144008874291871788) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579221) (lf 105563719991326) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 138552156323916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577650871) (lf 91270471270436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1135014321366990912) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 9371810775139363586092) (lf 4362543129) (lf 4362543129)) (node (lf 8523603999) (lf 747682760227078164) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 6715326495137909162008) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 131953073193006) (lf 12819292319) (lf 12819292319)) (node (lf 7986798663) (lf 6789068426640514777096) (lf 7986798663) (lf 7986798663)) (lf 3227973)) (node (node (lf 7046897701) (lf 8855355973274968883224) (lf 7046897701) (lf 7046897701)) (node (lf 15772246155) (lf 9371810780636921724982) (lf 15772246155) (lf 15772246155)) (node (lf 110621361578709332567834670) (lf 130851414065166) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 819754099167117364) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025301) (lf 1080950779504345118) (lf 134702591025301) (lf 134702591025301)) (node (lf 1549291054346977304) (lf 17046683726) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 135256306679992) (lf 7969876235535350530084) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 30238247673875) (lf 1144026468625399884) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548467) (lf 8855401020266358947884) (lf 1548467) (lf 1548467)) (node (lf 15101272273) (lf 11141079078) (lf 15101272273) (lf 15101272273)) (node (lf 3391773) (lf 9076770976141740277840) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 129751499767816) (lf 16175145191) (lf 16175145191)) (lf 3539279)) (node (node (lf 59926403964941) (lf 9298122867041077215256) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 138550679928886) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 91269397528596) (lf 62129856946257) (lf 62129856946257)) (lf 963859940656201752)))) (node (node (node (node (lf 1597579) (lf 878307491057238046) (lf 1597579) (lf 1597579)) (node (lf 61026049777679) (lf 7084333437505344225310) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513262256791076940) (lf 963875879145553984) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7852679251) (lf 8560262109091584475156) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758472325) (lf 12214362166) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 95669054717996) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 139654889193596) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 118759604551736) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 16912769148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 16846258284) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 88255274414894044026257412) (lf 810731501045317656) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 12080234548) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057873101) (lf 9002749775282748817420) (lf 132507057873101) (lf 132507057873101)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 1144021518340046878) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 9371756724247253647390) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 9371954901322555981888) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 96217938911371) (lf 12886237248) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651826838) (lf 7896026213243641315372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 16845471756) (lf 16980353229) (lf 16980353229)) (node (lf 8389402689) (lf 129755660517446) (lf 8389402689) (lf 8389402689))) (node (node (lf 84122774184073) (lf 1135030259721961539) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 7896125293534955274286) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 1071965573368102982) (lf 15906676933) (lf 15906676933)) (lf 3473723)) (node (node (lf 819750800901554310) (lf 7527136356769936703512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564335753) (lf 9298167918430513791028) (lf 14564335753) (lf 14564335753)) (node (lf 9298240007368016167084) (lf 7231790287708884205582) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3187075))) (node (node (node (lf 4764917767) (lf 819750794189783086) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864341) (lf 9298023791147809767454) (lf 64325255864341) (lf 64325255864341)) (node (lf 122609976533143) (lf 9298122895628379537484) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 107763145932836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013723795) (lf 112163272900684) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 11543363628) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 828743703551475732) (lf 17114587351) (lf 17114587351)) (node (lf 3260681) (lf 7969930289725995352120) (lf 3260681) (lf 3260681))) (node (node (lf 156136825651220) (lf 86871619387416) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325151) (lf 8855401021365870575662) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 82472499068936) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 1400875) (lf 963853888912998424) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8855355989767643299894) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192058031) (lf 7674737325460087685134) (lf 132507192058031) (lf 132507192058031)) (lf 774702703288090648))) (node (node (node (lf 1122439) (lf 12080930868) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759956) (lf 123155906297886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777879) (lf 1144031961552699470) (lf 1777879) (lf 1777879)) (node (lf 134155989614776) (lf 101166210285606) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 47832447049751) (lf 117653516173379) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 9298167914032467279916) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 972868789379727398) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 1843359) (lf 9297933715856727310360) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 9371765743541136310324) (lf 1613893) (lf 1613893)) (node (lf 16175145189) (lf 8781478916191355863048) (lf 16175145189) (lf 16175145189)) (lf 3359063)) (node (node (lf 11068532857727317475340) (lf 9371954879332323426328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 9298122883533751631926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194665) (lf 108861583835156) (lf 7584194665) (lf 7584194665)) (lf 1134990677302861848))))))
set_option maxRecDepth 524288 in
private def p30519 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe3e3873e8d971f1c365476b8f8e1daa3a0c7cf0e811cce3e787328f231eb43dc477d8f6e1df2371c7c10dc51b163df86c48a071e8c281448d8f2a12323c7c79309191d063c7848c8e7f1e4424642f38e820bca39ec73d05e51cee39f82f28d971cec17940078d96001a362c6c5000d1b3636680068da31b44003500b8ab6018420383929fd3016c7f44fa983223ea234dc6850d353e0626a8f808f670ddc3d940e382ae038a313c6890c4d07c60ca81f08d4b1a1c35246a98d0e1aa20e1c193038507060c981c087b30dec1ec41af832206ba0d6c191035906a60c881a8835706440d541bf832606fa1c5c3770715163e345858e8d331a1434c46978d0a1a5a34ac6850d2909460cb8250834f06440d3417782aa05da34ec6850d393d2e0388f4a9f8701c47e14f8586b23e12355c6870d553ce603a8f38a0130c1c18082b8a00f064c08c80bd037d1b962f985e6842f1b943a9421184220be410b50058cae19ea801c08501650e1601a8384a00316242de4f0d9f7e0e4a0b8c17102291e761aa8f0c8dfb1bf4179879d0e813dce0338fce853f0a7c18946ef85221bba3d0c4df1ee51bbe08086450f421bba7a5c193056a3d2a7ffc13100f91d763ae87bf0db6048c03e4ffd83260aa42b681c09ff31d743df86db00f93f3e0c98fce870b0dbc29483849e273c4c1b24f8986e23fe2221cf89095603842214ffb86de0e120e3c07103260ad40e347b583261ed27fcc44907291ed615387b49fef01bc79e4fcf8ada3f3a7b2c3790ade3d927fac0751e753fce297862c8dcb1efc37247398f9e1ce41794ff186620a0a7f7c40b1fbe3fa27f6c5351fd7162430385c09fd3155420583929fcf064c3da4fe58cae0af27f1c32d04193f861c98fdf81663f7637487609fb70c1c1194fd985f208ca375c7bf0dd53f5e155811884db09c413683129fab144c28a80249fa7179c3ddc6470a410ace02a8fc0855f0abc15983128f431d143dd47598f821e8428141c583260712315c02d08d618ac367c6cf0eb11d563aa807c9fa316242e04fcf855207127e6c36f005a0e127e5c5890bd53f26303855d0bd53f1e37b87029f2f07bc18947559f2e1d527e2c02d08d53f0e2b18f709f830dc42ab844707293efe797875e9f6f1d947db85749f7b126c1fc4fbb8aca197c7dcc5170be13ede3cb87a888d70dbc297838488d311a424c846a857f155c2278394857b0af417f82be9f6b1aa42f84711815e1c44374c7b70dd13cb6006800902291bb60048116850b1eb43764281850a0bdc14047b580ea3cb2321c5030c861e843e087b4823b125424783590d51046608e801502313ece3288f6c9f63064402181a69f5f036c07545c79b5e36ac2fd8db28b87171c28385c29f5b109c25d84028e371ebc38d4fab83c2089a7d4c547035d3e9e4ac8955058a255a7d2c0db022d3e8e2c485c4838f15b40e34fa1869e3d0a3ebc37709760e2a3a1c7d705e61d443a147d38fa61cde3de87368f631d7c3e087b09f3f06540f480249f3b005c290439386e20e4a7cdc04901d93e660c985690a413e5e3e086dc9f2b3e443bc4f9383ce08ca0cfc18b006214ac0cf470d800e1c343df86c487070dbc1c1438f86e20e3a7c8c7bf0eb93e3e24b84a907f53e263448f889f1b0dbc29483829f1717ac0f383129f13188c2554f8781b603b21f3c3d1095e0f9a355c4e306be1aaa7c2c68709be19743544f83868603e40b54f81868e02b40b64f7f8b0610a430c4f7d8d0e0d4c3554f7b8da61c127bccf79187e30ec3578c3c9ef33de465786b319593de635b86bd19613dde4fd89fd0d7a271a34dc4bf0d3503c634286990d36188429e852081df03bc00680f08d93064401e854504ea06b2363c0070d921b1a1cfc073073d3dd634386470d52126431346f38f7a1bca1cfc37908c215ac1cf4f7386ba1ab27b8c193054e07127b7c2df0cf93db61ac86a69ed7120c33e45d78d42175a7b4c24d06253d9e12282b89ecb11741cf4f638036045a356c6870d593d861bb8191009600923d9c53f07ea0e2a3d5c7bf0f551b3e36787b299a7335466984aa8f171adc4c0408982b202223c1c7ad0f151c063c187009ebf159c2b782349ebb132c26a8ae29eb70d3c1b54f459e8a1c027acc40f1eaf1b543834f558a8217027a9c6870d553d462c485e69e9f1aec52f4f4d8d0e071c2b4856d0d593d2e2b681c49e93064c0e34f4781be04527a2c7cf0f313d0e0f382389e83280c35d8a049e7f15ac79ec379073d3cee1bc856f073d3ce60c9856f038d3cde25d842707f51dc63e787709e6b12ec1fd4f3386663cc6342869a9e5f1f043aa4f2d8ade0712795c7990eff1f3c3bf47758dee1e6a36ac6d50ee91c663e387188f071f3c3e146d38da61e0a794c32d1e293c9e3aa87c10f113c9639787bd0df11a9e34386a69e471d543e087a69e4316242df4f1f83ce08d278ec5110a2e179a78dc5050a0e179a78cc6d70f913c5e0ca819706253c560f382128bdf0ce42f74f138e921bde3e386f69e231d24396c7c70e593c3e1bd837d09553c361228f0b83ce0cc4189474f8972057a2f7c23f052d17b62f6850f0bdd1b6636c874e8e531b6439447258f5e1c9238fc7cf0e3d1f163e387c49e131d1c783c7cf0e013c163ea87098f3a1c223e6c7cf0f993c0e17b82b89e030cc410746d78dae1bf277fc3d307f1) (ReplayFast.packedGroup 6 0xbac0ff50b386324222858c545035d42be1ae823b8c9e137c354423784760c0411b50ad8b5e0fe2855c5e1214542a631f86a8a14f402411a50a589b6428e1ae8f52a14315b40e0509f865e3cc284ec49108cd3c1626b834b0c823c1284dc06d037d412e3978264882315040d54227844e412c20850998fa61a8a782c0ff0d463c140b750978e721c5c0fe50958c6e09f2849d08d044d42462a081a8a11f1944354508d8e121c9a845c1b3044142260f08200a10f166c25a8690a10b17847d9508387a20fa2840c6370d3141fe2d685a10a4141be19a906ea0fb027404b8024a0f7195c2335079848a09fa83bc49b07fd41d60f380c2a0e70cd425e869887cb0f441f250718e6e1c12837c4bd20b541b62b481c0a0d717841ae823520d301b411c506783963a22832c1bb20c702ec1195061841a15040d6505f83660a5282ec3d10821416e2d88f30a0b316cc0508212a0af3d5c208473b847e06cc39d872504451d0e3418641047e1d0a82ac0e902bd1d0e3a186a2a0a70d3c11c505184b2080a827c0bd047141362b181c0a0971ca43bb46f18de204da824c76d0df5411e2a281a8a08b1db41f4504386fe0f92378c6f70de141067928268a07f011c0d3503d8a7606a27d2c1a9034e141400481c2827f04fc7d2503b807a06aa142c06d050940e61af84e30d5140de26d86a8842f01b410b502b8e721c5c100500d80563fea7eec0471fb9400e20383909ee301c47b84279808e151413c81ac9ff31e04228445f88be3cf27f4c54700960e2a7f0c14701dd3f7e02180d28f1f0fa43b6878e820304042228f3c9fbb14ec7c4c27303593d3629983829e930f4c2c74e79848a0aea73bc56f038538a60148e289cb3155402a8029080a3fe41c94e29809e3fe47f44e278a8a06b26d0c24506aa0aea6cfc48f08cd36761988f149b3700f40338d8c9b2303341ff4d8d8ac614ec0e281c3035a1e740d54b4d8a8e06b23d7c30104251d862a381aa880700f40d343fd87fa124c20146e98b66184a142c2310ad23d2210bc2310f2902d632f84410c4a038a058c05f1f11001631785208003371c3d78b4d00ce03342b181c304320eec1d883c31cc639dc203805b0162085c0008d9d010a0f7c019900c8003019c2b181c304320334203821700b607141438d8d1cb236441c8875f0ec21d8c79786e9050a02cc000800508d6040405a8d9e9b1b016c2038085006602cc71486e908921d841c8421780b6389c8018fdd072102d6096866f1b3102c673b805b1cc6101c3d78b4d00ce020c0668563038608641dd83c31f863d2c0588d9d1cfa02142ab8fe08163016c2038d9b042e3e940b280b501621ba401987611f82368210bc05b080e085c6cc8d8d026613ac7a6421780b6101c10b4d9b80b6366c73c80851fbe3f0210bc033042d39de5a683b11cc1389e73b84491c4d085e04283df042d402e1ed85bca00f0d341b5477980660f7c3bc4f0d8e361cea3bcc4210ef61de47978f91200d2d36731902b169a0ee402d84071e192d36733902b00b6398c20387af00ce153c1c987610dd239948058569019a070c10c8b4d0165402e731840700b6153c1c987610efa402c2fd8e6aa05740ac73050039c4e366c02b9002a06b07bc29040b78a7a19fa05ac0b7000602d2819c7a70ae940c67ca8392a05f143c2de502b8f5e019c79d501f870a3c8c2ba47af9b8e1ebc72b500b89d6108a781c0cd1b2d1ebe8158e6301061ebc7128f030786399422483bb1cbe402c3b18783203e0334805875f1e5e365c019846b205b19bc736501f9c4a3974096901e9e0740ac731805b080e3c0c73283b91e1b03347864f03a056398c04187af1c4a112480587630f0613ac23947afa0161d7c0c6805b080e0dc403280cd1e06365c0b280851f4a045c6f880d50f5d40ae72b8e631cc20ec41d380cd00d2399c72f8d970aa2399c3dc8f2f0f4e14a42ba85fb203639aa814c165204f139c0c44f8d87ba3e3223ac12708e90e0679383809e9b00d423c87890f0e3cbc7c88f4d1ff540963c18762a03b3f04223901ca04712f434a502189d6398a80fc4eb08ed40763b1878308ed406e2b38f3ca03312ec1fc42178166085c1c04e299c52389c6c8840700b602141ef900da01a02ca786ce671cbe3c346cb47b980661ee280bc6691cdd4056732844b1cdd404e17a82c0a023126427c47978f2e39727dfc0330a9e1ee47df83949e1b00cc3dc854f1e19403e3be87569cb336442248d9c9b2b138c0bb47cf89b613e227dc3d5011102c6203805b1e0602c47a585630386086405b86e70dd23cbc3b0839309f6155c73c8da107be0e0a058c05b080e365472c87cf010a02c4806c6e70dd23cbc3b0900787063d3627d83929e07016c80587610dd202c45a6c0851b2d1f3e6ca83df1cb11f1e783816a8f83153c1c947bf9f2a108a3decf0306d51ee61ef8f8c8f6f19fc310867c8f5f00bc36347ad8cce19b431385208f4717ec10f840916991e5e73381d11cad1e562b481c288873c3c221479380e2401a3a8c1931e991d1609e8f86857f0dc415f43e7882e0f9a348c6810d210e061b783808bdf0b142f741b9831a06e21cac37107291a8e34186a287230dc41c8439786e20e5a385c7510e151bfe3a886fe8da31d1436846e18e8a1b82366c7970d991d963cb87648edb1ebc3b647158f5e1c52397c7bd0e5d)) (q (ReplayFast.packedGroup 6 0xcc21087790ef6000c37180948203014406b812300fa1b6c37581008eab18bc313461b82420622295c535061212942c485210cde19a431345178c5e1a6223ac42b0b850afe0748baa8567145c2e2415182ae011c07640b18b123e6201dc2b31a3200ec68188690566346401d8d0302a206440584151856634640a8803b1a060afc237815702b200941bb8379076b03441e242bf807a02c60eb8cea80770acc01d8151016211bc0ab8159029a186c012837706f20f2a058c03b02a20acc68c80b119ea3f3c69482bf19ca112c1da814d19690ed6295815702b207646758f61008e342466c900d1e4e11d215fc46f02ae127c2528155054e047c3da8462807705441598d1902ae055401d8117022a0a9c1558cf501621294237849f08c60de40ab8159004a064415f403b82a2339401d815702b20ed466c81270fea1fc401243b582ae03b215fc1cd19d500ee0a882b31a3200ec67a80b1839a074c675803d196900ee01d8d0d0ade11bc24f84a51f9e119c79e405f83b233aa01dc02719ca34642a780b100be1d7c3b38f2f0dc200ec65a812b00f900ee01f803b1a120e1466c41518566346465e81551a2a0ed43aa8d0d0a9e0afc65a803f007a342467581d7039a03446818cf51a2205447b987b9108e34a43a98ce51f22017c2278394857f07640ed81d319d6340c67a80471f9e3364694814f00aa009c0aa884719ca1d7415f4755876a009c68a82b31a3232f44898cb503b21d54675804719b1244e1d78d148eab055c0ac81d903b6074c6758d0319ea3d843da88dd1a12339409183a91a221d543dc452b8a5214ac684804b19d523a60d0820c91bb015402980511a1a33d43da8ce4876b055c0ac88dd004a142c1da43e383b607646818f8919d50ed61da82b31a32034465a83e303b607640e98d0319d633d486a81ac91bb0acc30dc61b1a3121a60ed8cb4876b0acc68c815702b20ed4012861b8322064c67581cd19e90ed668882b31a3232f41bb83791a1234341e486050f721d5c3be83df019210842038cc6856732f41da84a902ae125c0ac82b30c3600941bb83791a12343446e8d1107f60f7c4748d15078632d402a88690c0e3d9469048699a2a146429a82fb092e21a42de48e988de344424f849709f213ac47448dd997a05640ab82b30c3600941de83791a1a0f0465a805506ee342468a80331f1e1eb4681813500f91eb668a83791a1a127c25286691a52118c22389128c370ed429a830d05f6125c0c8851b041a186c68a87ad0c1a16fc434c66d0d311eb630d8d1505f60c340c8820d0a36064c1da8535197a12a424f8303092e34441db8d0907f60f7c2e086071a4208d47a9886911ea175446e461b8c3632d43d683b11a191eb630d8cb5197a06446758031032633d43d687530392340c1dd8d0908d619bc69247ad832633d4030855b032233ac0ab81551f2202c47e0839519ca34a4222811f05560724681461b832233ac0c981cb19e90f8e0ab81591fa90ace1da8535197a0c3417d8011001e009c1f18081196a1eb468a8b3d0c1a10ac30d850f0ac615842af85c119ea3434694820d00a60acc023876719b21b847ff461b996a3424215860d0a6a0eac30d8d0d0b12032c79d4f8f8dba1b6c7978f911f8a0acc69286611a513cee02a8cc7010a331c18683031a4208e47f781c3043e33d259ec3e31a12020465a87ad001e00441da8535197a34447c783df167a3cec30385890c3714842de861b0d1a18bc692862b8a5e18aa79dcd210b06344468a849f092e13e427585fd18c52cf60408f3b01a51eb60408cb507c634240078011197a0ed41868303077a34447c783df075a343402a87ad0aba158c79d8d2119ea08d46638405043e2cf23d6c535061212947b28d210b121eb27b2c4050bfa1de279dc30d060605640aa855d0ac608d4061475b8a1e17121f1c3b5197a0c3417d804b041a0edc0248cd9007e32d468a8131007e32d429a838907660e946888d0d1cb23fac69043b5861a0bec10983b51a3a32f41f18d09009600fc6758cb50eb607640ea8d190ce6340a3adc03f196a34540258ceb03f2127c25281d903aa072c68c8d0319ea3f3c7e18d2908ce33942258aea87c732f468e83b5004e12a424b837f0a5a0f8c20090d703f233ac01e8047196a33647b28d15026240344e8875b0dc201f402a805300a2343467a8ce51e760e6408381c49ecb011c66c803d196a009c86c83830eb61b845c980e91ec9436601e8cb5004e0e0c3ad86e121b23d9603e805500a601446868cf51eca339286cc04719b200f465a815702aa0484091812f19ca340c796811705b211ec0c450d7892e12a41bf8401197a34741f182fb061a084c56c50d585b60712869c2e304f5211e1538f2c908b158c0e143b585f60c3410984a902ae125c0ac8d1d197a211c675884507fe0ed4200484599d607e40ab8159108a0f841f18d111a120ed61bb8025032633d41da90d1839632d2423c2fb061a084c0ab8159035606442858024908b055c0ac8845108e0092867c0fb02d1433613a81a8a197024c0b050c98b3e16ac29050c7882e12bc0498161209242e23a5c7370e954316345858d0955430e0ca8193046543062599054a17f042c0878024a17b07b411c50bb86ee0dec1fc50b9895e420a85bc5a90b3a148285ac4c5099230e2102c3cf078e158479e41ff840a) (ReplayFast.packedGroup 6 0xb2c4db428589c60d7c1425117a22e3012898c307050544be1999118a25b16c4663512b848a1e741aa868b1fdd44a62cf8f48a24f159432f51258c7e172435151238b060f32873c5e50bc6439a890c651023a1a6288fc5c91f6544762d982108f5b1aac2ec87aca2373c3c0784751833209f2142c751050a41a288cc5af0d35445e0d98b66a22b065c8755113891e41da888c2ff04f5443e19881a30c7209f2886c609041d1c063808690a21703fc26883651e173c240b5421d85e2087414a40c182ae091c78540bf818202fa884c1b31b97372c84d8e7ea16742cc883c71b0df51ba621486e8842b0cc42d681a30429441603881c2894b0d64122858321de3ecc32890e90cfa3e142ec85dd20720ae415d8487094a3e640118116a20713547c151018ec209ea87fc589041d1d460e3875100da0fd2142c2850ea201c40bb50fd83660b2c73f50fb870e433281ac30705f20c3481a50f993e603fc4b150f7860e0be413e40bf817e009287ac9b717f603ec52550f38492189a367c6cf006943b613e827f008e06aa49dc93912761482872d0e521da1482878c59515b543be12486311ee943b635e89388f43193c3d050eb848e0092874c6390ced439e1988f0b1e2e092429050e58d7a24ea849cf81068e424a32dc5e10c2d196632d8658a1c74334004803f1e7a0f32870c23521ba08e281acf17206a0c4a86fc33d0672292a86dc33b21b5437603681c4a1b70ce459250d984920c4a86bc37706f20f1286ac0ff02cd43461898f1703d6148285cc33121713be60d182109d273c241b24e779d2639dc77c50cf808a0e2a00dc01b023543361e783c500d23cf2865c067037d431e178822299f740e467d86aaa173083c843c26b062541a6271835f0d5941562f285208cb31964290500d8bc21842805c35706253ffe07f84d102d53fbe2908fd3037a0ae27e9c64b0caa14827e7c33103463ea60f3820e9f3b176c2ef85209f1f0c948634d09882a34227b2c05507253d3620b90b89c5313448674d958642415269cc3251a39331e1998cc699830ca46604037806e3d32235c545219900d601a846a88bf159c22f413f80ca04fa697c327210d34b629d81ac9a53150c0244d2586f23e3a3b0c04b0ec134860258fa89a3b12dc8654d19896e3c4c8654d118c9619548644d0d89b60d643544cf5897610b427c4ce59d8a04ac71b4cd98bc21aaa66bc4d101f605aa663c6370d2d330625c8160997b0c0417a85b3042532d63278678922716ec34d48dd86ba1784353484789aa1aa435283370b92415c0b647bb8c9a1eea3d6c35f09c61aac35485dd0f750fd61af8d9485130bc419c828906c90fb619c81e106ca0bcc144c28904410a6e1f683f509550a6614d82ed05311b8e26a8f5902d10126024838a812b055c0ac80948dbb16242b385e68c8711fc33e458580d6030a298c045079d14ae2058d38894b00647ce43e3818e00ea184c11508cd02560c88043004901de29f83c880bf3474026c07707c6244c02f820b007601d4014c07707c6244c02f820b007601b42a08009035607cc18481ad04ea09cc038804d05f6125c6868cc70052336465e8ce5010a102c203802b02463484688807d0b12182436e86e30d32402c04a405f80be34621f1cfff196900a603b830919ca343468c88dd03b2153c67583930a82082c3b3803b197a1b84004802900fa0f8c0918cd8861334640ed8d0280ef14d42958191041600ec00c80770abe0c242c486071fa50c266908fff0a56082c65a84a5007614c403a8d0d00da331c20585551ffe14ac1058cb5197a00a401d804d07261d9c370807d0a56082c01d8fff196a1294298806d00ea01dc1848667198204a467244a58cd201de18480771a510c267ff852b041632d401d807100e601ac29888471a4200ec0268cf5197a331c10f80851fde34320a8c2db05c6046203bcce50af614ac105803b001214d40d68fff093e0c0c252815108ce0c247ee88470d520b6c17185851a421a8403b806f19ae0a44686844f180101de01d80770756034a2c2c30d060601b411c81c0861314d4295820b007600240d680191ffe32d40c8830d06060c2425282bb0a6201b40e082390b12148431886268a6333d40e78d0282a314ac105803b001214d40d6867305f60c24336827f090e0542105c043041514ae7ff8cb51ffe332467581d51a0614ac298830d06063ff48348fce8a630c0c24f852b1ea634847e18ce50316158c0c98535061212946948f650cde154c3508d0d08da34943138371089e187429885848a57158c0c9852b0ce61eb22c2c643126e16142904cc999ea43446754cc199ce33246968d2f198204ac7144ff38cba0b02367c6cf1fe5082e2a0820b03553ffe03f8cfe9fd703b41414cff819a00ea67dc5650bd5335e252849f01e6119467f8cfb19ae3f56224812713d13f26067803a9f1f055c0ac819300ea00927b2cfc30ac6127c25280751f9e3cf41d684669ec3135c0b64f3ba01e0e0a791c5751e461ee273bc1cd1cc534fe2c186169a2b0c0c7a94d09895210242038d3e99a701d473b4ccf890a13e2665c74906c92cf67e78466895312a424f8497094a333c66984051995244e67a81d31a3121a63388698908f005c00c855d0a550fc61f882128ef3193c231400387be000a3aec5891f911bae203805b0ef11b6e06180d28007))) (q (q (ReplayFast.packedGroup 6 0x2c6a940cf071f0543ae78b90eb06250a5619c8294a4ff3a1c1458e38a0bf0d0482f527da4f235cc0978e02a4f738e46b981231c0533966728d70a4f33a7c6b781311bf5114626284508037004c00d52659f8e3ffa8cec34724c939d61af919c83ff024c2cb81ff1a7139ce73986a11ce949de19f833d152542260498597211149d60d98e2aa4cf0d1c66b42b182aa0ac40bb50c7a2721c1c39285cd0366431c933527383c2088a938c19b1be149be3b0909124db3ec41fe526b85aa27ea908c4972422017a934d03f1bf5479611f80e923ca499c0e5924aa3cb08fc19080e9227247941315267869603e48da9138a4cb3c1c399873902ce086c1495263847e48f2930c19b1c49497e71e90911c4943e629a853d0ced43d687c90f4a2770d0c89d51bf8a6a3c82158c2b1062543e68df90f8a447488c5df525186be3f3c11d811a85630ac492845ef867217ba92ec2e724b705348335259835a005428482509c2b37e470a81cd1be5495e0cb8021002e045c16052558b6e494e31a86969c17097412d8e0aa33b05543438f172339494606f862504a13c4611f8f0d86863c4212ac2551e1a058a901c0f924053d1e0388f46a3630d148d8524f83362bf2926d04721221a5a925c34509ae03e48c3d18702d5492632b8116a48f0cbc90fc34d243d4916314846f0c7e19d291fc649247d490e3148674a4831924329907ea47f194c864513b8e0a1cdc89d523d83c20c7c365513b847e0b2489d523b86461a427dcc5111f7147263968266a1e30b2413342598e321b2c12c81fc98cb43c46328aff0b2e32b2878d1c90b2643c28e4d1c915f948e66018fff1941145e19a8516a46f0b147495235866a0c4a2f7c2c50bdd48ce1068589246315042de511b86be1a1c0aa8f1722363cc2917cfc71b290a5e1648296a237169488d522d81160832915cf251b29479e19080e923ce3652914c24d057111062208626a1330d1484c829ca363133c8d8421d843a1a8a913c591244b18a43484265847e0b141325223858a3012910c0090715244e19a8912a37b46f449e521f85ba0daa90ec5cb1695486e2d78694a4330ce419f8c06a42f03ec09c52158d6e319a825d04b0e79482e25f920aa427134465252118b22427a907c1df036208ca906c32f0d31482e2da92098c6a1a52002c4bf0d361a642d185b50009481e2b08520a40b0bdc15d51778d6e2f02883c35722ed3c3612d82571e1a07ea12ac31f04a9422684491071a391ef61a686510f79480e1a187331e0e0a4c0b381b1014e08ca8cbd1970df148061628c0684ab1bd437d87390e360bc412a81faa3ff0cf41b251fd8c5219da8fdc54123e147e60dd8232a3ef092c18951f583ce3c548f9c20f008634b28f8c03d035908a62c88618844b08a41778224a3df195c0838fe519a645722f7c5ef0e971d2c1b251eda1223a8a7ffc3431ffd47ae35b8c06a3d3012c5a651e78df21cbc1314f1181fe134414b907102d509961b28f1104c947963978704a3c7478c5bc82d117a1478e16382cb171147863e486d71b29456625c832922b233028efc213041e47760218e26a3b7010c020827aa3b33f1c69c50558bc641528ebc63722f5475600480eca32b3e1c8ca51d384fe011c13e51d1a3121a5a8e7c4d7069605aa7b0c34b1ec1473601f83fca397121c1e75133a2662f4416789c6a393166c63151c787320f328e2c33906c9470e29d85370501470629e85c4a37f03f407c8a86a2d315dc8b451bd919a1acc4a051bb832a064c11a51b989be1ab28dbcea31cba07e46d251b5a0e20a4a8cac27b232a06aa8d9cf1b0355448e2439122a363190435151af848a18e43188fee9f2f1a2c7cb51ad9ade048c71851ab8a1e16fa8d4c10d021200928d3d1a300e208ca8d2c32b1eb5436634490d8a34708e411991a18ad207128cfc3332101467625f869b0b46446a8cdc43f0955466638291978de604e289ec35722791d463148750a11f0d64847519584f6151413f519386ae0ae28c8c0730235402e122900aa31f2bfc3598b00a31b07848ba518b896a164c34842f38e120bca0fbc1f70d95462613e854121d9461e38286f3026d46162e491838faa1a8a892d1250ced46068838200a2ff13840bb517d8ca20aea8bdc48722f3160c33f517789c204440bb51758b9e424a8b9d10703f545c60eb8e88a2b31bfc8ac516f86a60daa8b6c34706922a4a8b5c5dd0d4d44a62ec912883ff1bec38d81fea2d315b433b5067a2d2399c8338d74a2d345a40e981d91cad018e03180670465446e34290390d56138c2b2911aa1731a1419890b9041e125c13a869ca2af0cc41359156a2d3359c0e68d6aa2cf0e2c7f480450419459628985190bcd458e008802301d94586198863b0b6e1a5a3a7c3290e9d457e21e86490c6243ca8aec48308d1456e12282b69b9f10146e751598f961a428abc2070625455665b8d0703b6346a8a9cd0719f2073c65b5151860e08323e9c7d32269453e2b6806d038545362e78c848de30ca4378874ea2971ccc37a5149890644da8a3c2450ca20ae28a2c0650235450e83690a10d4d450611c82330ad244fe03381c4a1cf0d748734fcf8ca240e2386c5ad1f9d067e0cf80310e1944f632b8111057544ee07c8296a273135c7c15137a1423ce40df807108d144ae122910f0f3a1a24895513581fa190414c513385ae) (ReplayFast.packedGroup 6 0xc3c17e8cc48617101c2028cd48203164408080031e7615e40e94101820201e420a80031e760c2c9748383079a1274251855d0abe118c6918d171a1e34ac202844718f50e0e2fb8d1b0aba348a185c573020201e420a800323d2151c0c883cd253e0e0a080c00302020c2c3b08591061e0bf410980c711bd0e0e03c8305861e0c44182929522a90c2e00183b70b22074e20a86188203000c1db84150b22184c3b0830f05fa084c1d180791e7615248f48311060a343c6918d1b06e2015420285870bee14941c9890322aa4a543af91dd0ada4b8c3ac400387520efc7f3828700ea15bc903800300f20e0c20a83050616074c79e83cf08ba116c2408ce905760404671827301dd074e0c883a9077e4a7c2918fe703a6481c0018079070618046858f8d1e5e1e9c8aa82a91a5615342ba43bf80060ea490392931a35074e1d492070006064468d8d1f03a61504973400380060efc9038d0e877f0efc1d443dd881233321dfc3bf1a3632dc1fc84ff0c1a0fe421083af09fe1a2c6a785670a520e0c34387b91e5e1e9c37280690aea15441ee8d0089ff0de434586890322150429085671a4510861bc868b0d12064469a8d370a82159c29043f99a16152c1c185fb0a5215d43d38f2f0f72108430643bf9a360efc68543dd83224a7c2a28fe70ade3cf4802849d09461ed459e43bf87060f743008591082a0fe430c8c5487070e0c1d4c0031a1d0e0e9748d130706000c6878d13077e0ea494943bf80f20efa1d4c49d094615bc7f380750f6a0aa479e83a908cd0efe2b991548707034465b40358a5200d43678f2f09fe40ca001c003077e344a001c68b0d0e000c1c1855d1a8d10861058cbe8707346c1df83f908420e0c001838d061e0bf434388df1a92022c10983c9007a46ca46fc68b061e0c1434385e70bda15a411944218006342c2f984211a62082c66188df1976352610b8cbf19f2074c0628cb691bf14a42a78fb70f81108668585f31a36153c2948f228007348c1df83f91a16237c20280031a960e0c6a485fb18e50e0e34586852461000e1df83f91a16237c2f98d4d1a16082c00183df197d000e685840504160efc1fc868b0d0a15042e281f3000614a479583831e5e1082001c00319853cae1058033197d1086202877b084135361df83f91a16183c46fc4050d161a240c8853b1a9a148446f83dd0b061a2c34285bd1a3d353629d84050d161a142bb85bd1a3e352e1ee85f71895351e2c185e68f270a9c3c947c180b6101c3e04d31877e1862662c0cd042518360668cc4894f160c86b43bf877e11bc253838d01a20f2a1dfc4a725d618341df86290cfd0efe1df92eb094e455265ccf2b09d9183630684a71972351c6a586631a9932e668b8d2725d6183465c86631a6132e60ed83bf0cc632e2975c60d1a5619ac68b460d886e129c68d860d1a461a2c34385e70ad233e40e98cb7077e345a306c60d0bf21a1c3508c9c9f13011c7c446c98d9219f2306cd1b094f14ec21b842b086a129c2bd81910d121a2c29d85210d0e179c34292ed25d618342e588faa5db1a146a788e5123a164c49152eb928e252c358893a8c1b1a1c49444a78d161a1430685bc87f3129c24a83fb04160fe2974d2071a354b9e94f8cf8a40f064429d92069f1b00b47c6529f8d161a241bc929ea5cb17ec6914fcd8a523f32971cd2b0c3a349a903c68b0d120de49034f3b8d161a240c883770a8e1482296c3dd0a5a3cec21252e185c23d6a96fc33d062e08fc1b2919d0e8d460e26b83491f0217543849182a5bb10c42d98614a31b02b48c650e78d0e439a840c333097a420296dc3530d514b6607c8f83059246628eec27523b94b5e1e983fea5ab180c74e52d38d722f12927d24f17794b460cd82d51cb94b3e577859b18a94b363588c9ca4d749ac5de52cb83aa39a2964c0cd07f9019e03381c2a3ab00548ea52c786564a641b552c589763ef427c45d7865e1a5a2a9c5530bad4b0e3a78fc702d54b066ca8fc719ad4afe1979118a57b0d7435352bb8336398a95cc5a31e914ade0569056a2eb02b48ba52b58642057a948c34b02dd49560d381a9001214140e2514785b6451a252c2db0949435618d9290a1830cd492a472786864352220c3212181093e127844088bf01cc22f430d861a017c2c882fb04250406015810087db1c9c1f6473b86821cea3a1c3450e854ace1a28b1aa563195c23152afa5021e62956c32502c14aae37b928ea5530bd415d5291864a4a42953cd7103963a12952c4c90996131454652a38a860e2a950c33d19ad4a7e2b785209b070fdc6c1529d9e96118a94dcecf1ae6076c74f529985fe0bd413e40dd81ba03b2946c19125194a5e24383cca52b419c1378d1b196e4a4e0e98cf8a5230ca456a500b82aa402a947c31b02c14a360ca820ea51714dc29d827ca513270c2388c28a50f27bc2388c90a2b70d1c5954d19864a3462868ce651d0e072c6b942b38a120aca867c5a90b5e0e2a843c09f00493a5e286851b0b8939ee2a0903a8eb714143ad4e5b8662434268ec3271a39360e29f90ce9adb091c1414d699e8a05aa137c26f210d07666c18d69039a07646b64d699ad2074c72d4d839cf6360c0e58e969aeb0c1c17c828283a3074473f8e8903b635aa0e8d15b1aea07446b7515b83a6073c750406d80d601b48ad52858a7e1712941cb331ffe)) (q (ReplayFast.packedGroup 6 0x1c0c37b8d39124616c4426452582ca03ec29292471265008e67188870d92221c047885511ee1644011854d0b6221640478f8f121900d674992a08047221c047885511ee3404443808f10aa181c2c888f7095e338c2f9802300320ddc685809310b20cb40be85b1107e253c26583290302487c403811511663e0c07c83430e064b0c7258e510f8a03a401a86909a17221c42a808f0022007c68580a5065a05f42d8883f129e132c6608181243e1bd440392811165342e6718daa9a03105c48647b186561ec2674c63f2485338e21b888690ab221c2188ce3110e023c22d854d0b0618642d98ce90022142c0d58e6310aa066c08082e11121200e40186b1100d15362a6894f0d7e236a2a6c6b90a99338e443808f19c633a6358892899c7105422d8922910f459428e8485110d336e0c3891691af029c04580d2914b000c10748a1864a422244dc32f06d522362cb8f8e910f0df448b83b522c914761da89168a2704bc6f743b58a3a0d7c11d851d1f9e023c28e835f09c60ed428c85130046006408d81770d5602f42f5487d88e2219e20d882189661dd240cc7030fdf1bdc22045258a4a229407d88188a3b0ed48138353198a0d4c04783b50046006411d81171106004407587f51142149441084b30a3a2234409888710fa3e0c238841b0fdd14760748de888430b7443343b5811e24740c086c11185023e2788379004600641bb8583086e0f2404784e306be49440648176811f13c4273808f06db0d8c0c441f188e21fbc950419f86ba235a047c437011d035e2e4840c81870d7c11d408f9186023c197916f076a19c4335889b0d31023e46183530476060421086870a32144c285837900460064008837b0a3a0ddc00f8cdb05ba0b8408d82510c7a07140d68e63076a19ac33992db207223741e4848f093e030c73b8369019a0c4c1fd81f103e6062c8b1837906da374471b8eb91c0236ac763805b01ae2394130808f033d336e46184210a1600448b7832d065606bc480ce630b06040244dc48f25b5225e33086189043131c26588208eeb13b43ba84408fdf3d1427644218046006421087ef03023e140be811711070d6416e865110cf481490f47ef8842220c25983591f6608ec27885e11f9e23243f58867103e12061a392c08843220c12985130a16008c00c80110842225c66d812101d20b2407581c5035a0b9c2c18e148843120444d83530476060421089010fde11c407492d902fa2082240c41503021fd422080e90dea1be478386f302fa0d4c1bc83770b0634fc1e483c50bc201e4237848102763e04164881899b713c43f548839186220c66ac32b199b0d4c45b4cc5865622da661c2cf033608fc8f348b785c20daa09cc0e90271127624e88b69977022c9564b3d9f020f44056841720ad252e888836a928f0cd42d88696925f0cd482d49038336397222dc4bf08b523ce0f088ef815a424a46fc4192105235e2f0823891a716c47d4486f828e03aa430c77905fe0daa41ac353047520b607c8dea901f40e40c447b185b2401a3d3c4bf233d1de631b8759866609fa374c24506b245f2372c34d056d1b262c186188c5b166c7c7453186b2451a24ec41711790ed61bc83770b0610dc1e2437d876a160c1be445b86f60ddc856437d80320dec1bb837d08b61a1425e8531210217dc1f984ab09b212740c38183040a033479b89290d9218b449786b711911b2641a86b7103d18b61a588e511061fd4306c4b72581127600c845b097a12742fbc49f1f9213e2298c4bd0d0a0dec1be8530893b1a1424e445b8c5a1a1c00c860d02fe060c0c3862d09b613e425d891d06f2008c1bb83c7211e116c8a285f7121223cc41d88af1266106407f8e368bef458c28c850b0b7a24742fb86c90d7a22f2364c3790b2610647778ef51c3a3f54729462d8c5a1b244a786bd030e236a364c6af0d6e061c46b462d928e252c359818711a518367e4849c876b0de41bb83b5079517de45b86bd11dd170626c84628b0f12f43e7453182aa14c21d4c3a91d75154626c84648a9b1ac446b4545869e3e4a298c4dd0955149607c80fd105913fe1968f5a89eb247448b86b51251116e26f845a893b0dec1be849c89e30de41bb8583090e020c1e544a3897642ea24ec4f509e212aa240c861101e3ffc11d886e88bb0cac970445b86f20df43bc4421898e131448043f989e60fce34384db1e1d0fc678c874e877f136c67a4039807214c21d4ced3089e38e21c9c54d0a52407a14fc2a3053d0e0e282850f0b810c160a2914482033b1c0eb8e9c8007040468980030ec20c3c17e8fe907e60fc2080c49d0006151c08083a70772128c79d83830ada118c3b083050ae63fa434583770d123e6437492e5191e343c69584471a2d0e0e0018fe902020e9c18285730ec20e0c97286e91a1e348c2028c728707000c08083b91a2e000c08083a707723cec2b283050ae647a412986c91a4e149c6878cf91a56018430e8fc10f6218b2182c10100060eec68d410182020c149748d0e860b040468781910006151c94f857306090406345800306ee1a242a381011f323cec2b68563082a185c3438d1b1a4634ac9728392820304040018f3b070632dc68f8d1b0416157465f8d231cb2454c7ee8cdb02620edc68b43838ae6000c182c30523d104060808383196d0e4e20286a119110e0e00187610b22) (ReplayFast.packedGroup 6 0x13e2670c43309f1337e25e8cf5085a16bc83b4cdd858e0b4444a4ccb924a1adc48c482d820e3f9210ec2c310ee05d41978d0282eb35040ba887e843703e40d98e2c82eb065466e81970042003c6a080eb19ce1fc40748ce10626064c6fc8321047e005c10e882d02ea04546f580f901fa0a4441e8d31105105d619b81931bf2337c1ad835f02ea21d46de821b0d96332a416c82d06a20d7c46c482d802e008408a8deb01f220f41a9881a843b1fc40748021001e35040758ce7032a33740cb8ce106260cdc0c88df319be0c8411f8d43043a20b43a786f51e0e1ce489c88230326351c6fc421d99ce1fc4010800f1a8203ac0748cdf032237cc0c98df9032a33740cb8ce10626350c19b8321047e35143148699095a12f46ca86f51e0e1f343998739227208746a3c35106b605d4431821b1b79087619b81931bf2005c0108115103620bc6f5834f09920a4410e880a9a8b0c84074823f04ce1cac45f8f0706a244e4411482d802e008446a8351022a20b441b4d43866e0c8435b8d430e8e0d926a1c6b3066e0c8411f87391e260c840748d9502b612b425b81f5123e3cc447088490b662462698c64f1c31340e68182c9058a1f9a681c7e3059a21ea673c2c71a820b3c3f14cdd9a8234c4010801702aa045400780eb19ce1f9443b82d501d23372673c1551a061f8c40882cf01f2339a681c2c71a0534c618181550326005c01081971a6135060078021032e0644076827a9a77065c0c8909510ed1f7642080e90fb934de26d90aa9a6b132c26b84d5190934c615b8d27a4920ae214bc23f052d348e1628f109a3f167468f8f53091e126c79882f90b1d347e17a83011e62124c2c74d178cb23db268ac41920b9344e11c80b10465344629089090aba0f12687c239237602fa686d1970e9d334666886f49a1707bc95c4d098c9a179495e4d018d66302a078c0f10d510dde0f3837699c7079c7a1837784663c541bb820c99b746640b54cd19e0e3e0265fc4db097a1aa40788f52996f4adc7c04b4d9f861ed41e24209854e432a103c20704120c4a4a7c9ef13861acc4f8428f89b617b2145c28f05163a3a146ce41051a38aa4a5c699091e125c3548f170f7524de32b810722b924ce19989298c6e4742491c50f05b609142888505109924763b08e7b07f9245e19a851721823cc42d2852081e31594798858901e124363288d0c921316242b3852091f712142c1867491ef19447b74103820604141be48e5899635a427648db808a360c1c585430d3900460088e5a9193004488a48c3802243aa45ec011235122ce008923e915f0044920400580220012452c011235d22460089054817f004405f48878022439a43cc01120691eb600887ac90c300448954659802219623ddc0110f7521660088d10816300440584855802241fa426c0111fdd20fe0088f9c907700447e94827802242fa40fc011216d204e00890c8900f004483e480380223e7a3fac0111f3103c600880f08a4300442904025802200923e0c32b12951efe26f864f0d491bb63df87c08a3b0b6c7b3451981b604f4075450b955e024c5c944f7800633b465f81f91a3d13ce2b1913e89df015480e445ba47a1d220acc00319f233b40e58cb680db00441aa81e7048a1e740608159061a476c012806d23f10fce1a991b887c7012c3b08d9d16990ed62e1853f07f50df60088099210d0dee9448c2a86ef00442a080b0812b004404a803a86170034376408f8c4248a200fc0bd0311006605e835b1e85004600889170a3a023c3fa86b91251004628e80110a32142c1bd837706fa13cc27b84ef07e600647878685076a0c2c0638615003e0fec2e2430b80220c2a1dac3b5117a200c486401986fa13dc00c83e308b623ea401c6b312110fce00883f28a3b0044401851d06fa13cc27783f39a2a0fca28ec51d10071fd449486b712391fd61da88c28fd70d6c827479789b61a922a6c34d0a991dd61a9889a89eb0d3c78f43dd886e34fa1dac3dd086e061c48b83b5030e13d22a6c2d91cf114ae75192cb1aed14961a58cd6893b1e5c24e81c922e113c62c1867c89530d4c35343dd830e245c1ee83b509e9128e0fc8ec887bb160c008861686f30c3c452430b86f20c2c6a2840b19a10de600883791a820f7469d445b80220de468484a90a56350a1fcc0a107f5008e9538e628023008c48b818307f2221c0088023122e10b4251845b0976164402f83f309e2248c1bb837b09760fec045837d19821bd4783852511b6201c41f92a108fa24da292c37d0d66207c3f5834b19ae11f4464401180220fe60118cda8023230c1fc801112521acc491401f86fa13cc063801e89e3008c0bf8916803f006401d8f0f05fa0c3c001820c8023008c48b837d09de13cc44380190022007c342906f1e1e029401d43f9910e008c48b84db08720df41fc830300be1aa42c884a78cce186224ece7f039a3a82011c0230d72230c0be888719c6008c264849d09e21ae446184b30d62023c29288031076129c27687750f32224478387b11f0622ba292c88719c6008c264849d09e21ae446184b3065e487c8b184a70a4a0b8443044a788de129a292c4ed0f321e6c78386f70fea11044098f8310f113c62788886893b2154472802310aa1ae424e852502fa209a292c0230696060435884c919c6221c253847f0b0618643fa852502d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c1894cf38d0a48d266fccdf0a8933c61ae831299bf031c1064cdd9a8e3512372c8a90dca2252667c19703224252026c04d02b1332619e92371ffd249631f8d22923316c494648d3866a234a47ac2c51a3123c678981608fc31f8446c86b5119d23ae1778d1890ef337443d82cb10ed22de0c981911b2e368c0e48da490eb0cfc19d88749163496c24e489d8c1208da447d0810611216e16f91ee90a70c6c25b815e904703a46864811832e0644198827a900b495c16f82b889ef13dc44442b7856e11f44118183056e13641848d4105ea0cc4402885b1022214c11d894d0d6e250c67a88f1111e22b444bc2cd1a31223e0c981970cae0ae242dc3091046060c6a0833105ea0adc11d885b0d66215a42dc8050612208c0c18d4106620bd415b84d9001e007435986bd0476252467a88f5014a3a5c2cd809305ae36da402c3091046060c6a082f5056e2004359823b1009208e4118183056e247c18482db0d66249441bc4d9002e0084061811508ce1244670886c90230cf419f8339106e253440888ac90a3427427c48238586060c15b830905b6193c3328823115a253419c8cdf03060adc26c800f004233d442d80ed077d208e16184d9001e00843598823116233d419c88f501da34641df88568ddb101c37643bf832e06447f842b790a20adc35e8918856f0adc26d8309001e00840c88183113a0bd419886a9077e03b444743bf8a2a10e40c184db0a1a003c0108191077e13e474b87d701da225c14086692199227621c81830612136c28a850d001e00840cb81911a82227427c87d701da0a0c33790cc913b35040078021032e06443388fea91330a0c338827a911f19ac331828090ff48b40b0485d85963a4a428c85103062002428c121056e24c418d890d115a0ce4166817f10b90ade0c183090a2a064c00b80210a3e065c428865f05b6350417a82b702fe045a428c3090042005c428811b10fe22b4498894d1002190407e8e4090ff1acc492485d900200d441b485b90a63464478485183260b6c6a482bc9093136c667484189963e0a148c1550521205637a8d3890230d5c0c9819702223fca405c4bf2435087e10f8e849013064c0ca835b1a9d1fc635888d48fc31b0435c89488dcb1af445644f78d7e223a172c6bf0d722532148c68706be3c5a0c2c6bb119d05660c082e505c206140ac82f5069a05d2146c1b301f238aa145c4f705160a34718428b85220a2c73f44f79d520a2c720418582b20b941a683531162094c17a82e11a7622b435888a7030a3502258c6071cd50f0645886b1114d0da6357893a85cb05641a882e5069e202c4048811069a0da440a42e582b20d3c1a6835305ca224c42b88b110ea0da60c981910366066c72b42e582b20b940c0834d069e217442d8351002e008408a87e101f20d341a7885d05920d9c71842e585ca05641a6889d0d06056419b884924c621fa172c159069a1c0c7c088990e06060489c87f0843717540568f0482b30f0410d86850d0e0c240ac885310ae1ac442741598436064c172859109ee03340ac42e584360f0418486e506d219a469586850d0e0644172894d127a223c35a86a1033621044a142e584360f0418486e505ba0da43348d2b05ca1a1c4288893116220144a084b11985214628d85150a1a147c0c886b10d5e1a84444893b03362106678860719e51b9610d82fd06d50f0610d82fd116d0da60c981911a3633b40e68cf88437003c0ca8017032e007410d832f0626017c01d85910d36029210dc3c10436065400b819706d21b921e0c21b10820f042df885110a60cac18486bb109d16fe2c18193032212721e0c21b0b7e064c0c8849d0b2203341dd83c10b060ff447589430b2e23c2475c59b0b2a23aa420c195002e065c372ccff0625086e2df8cc906d20cac10d8d3f1081086e1958193032a005c0108d4d1aa2031c0be81811a7e08cc37287e310ee204442d8115059e086a6a6c193032207e46a64d51832606446d18d510396365a664c193032a065c0c88cc9062516fe02f85bf1e2d35a67368e8d039635e26a7c0bd04651f760c88df08b7f0cac1b485bf030205f43ee82d5058e1b943f247dd8042003c0758d4f03361f746fd4d4f832239726a6cd671cba073c72b4d3f86d20cac0078021030205f40758d3e9a9739746b781cb1cfd34fe00b80210dca04543f882d5235a34fa2dfc18102fa06440c9849d10221f8c28d850d002e0084372858310ee04542df82cf01f2391a026c195032e0cb4946804d062516ee2dd8335251935260c980170042065c08b91930235351e4118cdf129921b628d85150d5221b43524d4591aa233c35788d89a4f064c0c88e5d1cfe072c0418d6e8dcb064c00b8021032e0d3469386e49a8719047864d3f85aa37ea698c4331a7d1b960c981970dc9340e3208296907b0cf419f883c99bf1adc4a1486d86ba17aa411c6b30d7a2522184c1830fe2061c436887f117e05fc411891f067a05fc0c186b309724b0421a890f002e008426c847d09f21244492890d0c9e0c22470c64f11f521b6242887f0306340c19087f101d2061c45f88e10116056c37a8f072542033c436493585aa4792470c7f1086a0cf425e84f90b0e136448792c1199612dc66f88e090db12f427c85870986136449a8f83114623f47b08f81014e21b41aa90c29a0705fc4114ce7884e) (ReplayFast.packedGroup 6 0x146c0c4880919f5008600780170042013402e80c9111e233a02ec05d001e00840268017032606444479067114e19a4407405d804201343f38017111e052c08f404d802e1a140ac88cd065a01341a68367019a392c667821d02ea0b543f240218302003c00b805d0306053c041851f100a008202ec017001e04840c981910306147c40280830042051c0a188e70296210c938819b20ce039c712866f0cd201746b4414b802e003c0c9819503220cd42dd820d1cb6033c01140219c96333c43b401d8baa23ca007c00f002e24640ac814b1086007404181850fce21ec0cd80e90fb9003e00e800f0042020c0c280ea8297064c0c881cb003a05341618017123200740ac8437030a160c1738619100a16bc48c8159107a160c21b81970296064435c84eb1126215c064819b000211fc7324197911e24644274185802e003c0108197032218dc1998fea8297064c0c881419d8e398c0e68e84823f056400b81971266392c16a887a803b06440c9858320cd005e00e8187023e00744668017030203347258159065a0dac1a88021069a04540c98191093a4a342c8805f19f2050414582cf058e198496387e282830f04456411f803a23340c981910a1a00740ac832d251a164402f8cf90b0633cc1b4401d84c2047c00e819303220504402864f04e206142c19067029611fc17382770ce909c63278805061211f41718836828309c413082e3028109c600e800f004203b2130c193032212741308583114d098608f84df0c9e16fc43641cb8b06127208fc11f05860984138830905c60b6c0e587f7105224c447e88a3118a0c7426a834306ca3c247c141cb823e0984138830902a2007416d82e3058603944548193032222e440d88950fce13541a180ff1c4a38ac0e5918684e3047c00e819303220a34833814b09ee0b9208fc515002e3cf41308193032212741388291051a064c00b80210322160c66e8485121a047c372927f059623142248e25039238aa148c261003a392c09f8e310a2a005c79e82710522121474f8449121d0a460c98191051a1272130c1930322098424e817f051b160c0c24271832606447308e8303923a6a130c01d04c205fc1724261801e0084148827110dd050618482e4803b064c00b802103220a3400e82e5100a050417a823b023e046c81c8261028a19a483342618326064424e8661050221dc72e82611bf50506402801700420a4408a82b710ee050c0a08e4a856f065c0c890d2803b0a340c98195002e00840c883090ab20b8c16d811502361374928847d114e33d415b801d077e0cc4337820d0a1b0334833401d8a361434007801d0b8a029472c8843116a36c22acc309051a064c00b8021032e064424e827b0502204417a866d0cc20ae415b9037114e156467a84dd09b2047a2acc00f003a029472c88b6851b06440c988d5093a0a34332855905ca201481c925d0326064424e82e30311156615b88be851b23540c8819320ce12740ca81970ab20c24129828305b61fec17a82b7112a03240bf823310360a3443145598322064c46a9067093a0b94402925d05ca064c0c8849d05c613de064888880bb06440c98e5700ba405473785590c3a1bba130c19105022004130830909ed20060c98e8d03923a9a3fdc8e7123e200435f82b70ff5247e17188a909ed239e3f382e310f5236609381311abd235648f88bf0d7e22a435e8583127113de27b887a919f222428f487589b23cf241ec8cf107a202443a48cf91b20d2c1a4881b1012218a402c359100923360ca81911fc6056245ac8d50b3622d2454c88f056d229e28f888f19b9222e17189329113005c0108943031120167c286511f9e2012417c6c1105e229c49587e1111120c6467892d111622a441887e1862e332228fc51b0a2a143428f87e111ce233249dc2d11a31239e4a086b712750da64a4851b0a2a143428f894106d224f20c2c51b0a2a143428f8185119a439449e484f909e34644734e77812642cc69c4e5b919e233420e88b49cb3210c04988b4929b136423e8cf4928749441fa418592861afc0c2494391aa1b044a142e585ca46f24a4c949129a1ad44a149498d761ac44a44e53890a33d2679c2e106111fc61ad8cf285cb0b943f888d89c97064c0c88d4a9c8f3f9c94e4e27865e001270ed06d21421a9270ac6170b121862670c4d919c1384e0d088c89bf301d46a44def8a8e3e226cdc64b049a0aea6c6c4b507a2123229bc5370a6a1a526bec2751c4d00360068009023535e60ab8807061935de35c86b1139535be8f483fc9aa303940b141018202398a671c35503ce08cc0dd8685066a338c403815723ed338e19a868506aa079c1868f6919c5353670981231af9128e2518daa84cb0c5c13248a585b62292103c003040d17de24b85f69a93000c6c64ccf8666333a6a3c607237d20b616f882c8a33010428c46e985b61ba26a2c4d7252121e618088789a83000c6cd4ced8a7647c21bcc2fd06f11d360018cec84b30c7c12c4255864a09521f6c74d07d934fe1a090c685130ba4144484d86aa2132132c33904c922961aa88a48e87133c3a145ef862e17ba69dc00322ad218616d886084df000c1374d2b866a446a3dec2dd0f7921e6187887881e3137c197835301e1346e126862681e303c47be4805832e064c4024919866a246267fc0a1223933e60ca81970d0e)) (q (ReplayFast.packedGroup 6 0x1e147ff845909d61c1c40786d50aa620a2142c7bb09660dd41b9848d0e160a1441a823b103a22ec1ae8830850b1eec259837306ea123438582851ffe20740c087bb09661f6c41d80fd08a50a1641588c71f0606043fc417b818640e466c821d0c9a0a142c0878106de05ec0be88c682f71eec25985bf0ee61aac2e490390c7e201427588290fda05ec45d436f86de0dc46998d3d0a8e33f40e68cee8f033cf41cf806f07e911663dd84c506ea0dc422c43b590121eec259837506e6205c340868d0652227c328908f1f9e3e147d9811d0936130c2e48741091a16fc37a870b0ee61e040b0808b0f5a1fa44688833120a3e04414841710e2105447684ff22260ed479047e9a11e130c24d84990ca204747d9835911ba17742ec88428f5b1eec16f82dd0fd2231c40e84710f59210e3dd84b306520dcc1ba86810e821bd40b087c30f3220e4314869110be210c02e485f8b22022c3dd84b30afa150c33e840108de13b41f088e29087366c8829228907319dc2be8d1b00b9205e44f837106e619448478fcf1f66130c2e488171072251448388dd10e63e04056884288271b542094839923620be328908f0932207c08e8fb30bba17640a5920900b9207e1268754902f2074923883890131eec35c86c1103e0ce419e8927101222ac7e7883290130ce419d833d1012205c66c885e90133f3c32888dd1011207e3dd86c10d721afc40f882e90d7120c8af8cc70c6e0b8c0a588638ca619e2417c7bb0d7e24843dd86c112361eec35c8927105e218c275884b0b0616c4860900d043a21ac41287e311f1218e48887bb098a212c49790c1091e087484788250f0a227a417c863105d21be342919f198e0ccc31b8491091e16a42ce894b032e0bfc31386a50bba052a417c86f122220bc44086f5233e34e425f88e290df1eec41e888110db0b8c8eb486392220c6c3dd886308de20f42c188f7113e0b1478985831a72238c21580832232202c90585af252e0be4317860f0ace44a402e48638f761314259882f0dea1e640b08d3909da022c47184152232482c2d782f505f2444c89481970d5120be3dd837506e23c1c3bf84510c7e40e446e882510d63e0447c481f8f76249c11d80c305ea0d74417891b104a21ac88c88f9103e238a417c82f12892186329864900b9216616c91a48f771eec48a485787063f2a42ac2c31a31213e19c88f4909b176468f48439eae104a41fc4e102b205da22cc0ff1ffe3dec22c42918b0619f41488f7e907b1fcc23889108fdb23fc23887ec90771f6c238882a906f0d7c11d88fe90633e04432482f8c9e137c3dd893f06e20dcc85587bf2072241c43988090b9220e426380ad08263d5c0b6482986e20dcc263840c904f17743df481f882e203a40dc37106e6106c206481592421ac44934813883622ea372c2db0dc90a660d98298902303cc902480586ea0dc4402480f868e1f8a229c37506e2114a406c6150c5e0612404c33b067a2032403c33b100120162df8ff890030c6c1698f131b291f8e05687e28ffb0d741b347bb82fe1eea3fdc5af1efd1eee3dd88248fbf12f427c44538b7e1e0422947bb8f7612143ef87f7886a161a3f1c37106e613547ac816c8fbf249c21a87df11c6061c3dd88c10d6e246c2c185af0c311f7e3dd84bd090a10d427c84d90fbe135c341837106e61f8c2e58419081a1dcc25b85be8fbf12143dd8435097a13e426c84d70d061f7c8cf87f68fbf060c3ef47f789ae0d2c341837506e612dc3a087f70dea03ec6ca88848fbf0dd41b987fd096e41bc3a088150fbd1f8e3f181830fd91f8e47f84d706961a0c07d84b70fed1eee21a87e30f761fec49089110d02134407d892709721fdc1a1890d113d1fee3dd87e30ff603ec48847fb89ae0d2c490868109721fda3ddc48509b213e4256849109b2248434087e3090a0dd41b987fb0f7612343858f83113e195c23380f3239e249a3fdc4d912421a04242823b0c9e0cdc23380f30fee135447c47f786ea0dcc24687e78e1605aa3f2c4d70d451f8e0c187f28cbb197423447dd8976339a3ddc4d509ae242a3c2c37506e203fc22987850e163ffa3d6c37506e203ec2294759866618dc89040bf817e05da125c1e705ee092c1078f1500860092377c47d19c11b9612287588cb3079c8ef461d83ce067c46e80c70c9a191c0c98212852f36548a582968b7f0dcc1ba873e8b7716cc79445598b621852290c6690d51147e0f68088808f011c696451b8142444a28ac0bd046d003e0078e268a1b003c67144f7801e35e2078c00f01e10f060078d168207003c08143bf801e24221bec00f1a210da6007891686cf003c65f4309801e248a036c00f00d90b96007837c856f003c45e4291801e22ca146c00f115d0016007800484e3003c4524261801e224205fc00f017d087600787ac840f003c43041cb801e19620cbc00f0f75065600788588327003c42a4191801e21320c2c00f107d05d6007883a82b3003c413414b801e207a08fc00f1025039e007880680bb003c2904025801e0092026c207035500860258d7c802f073471d400f801e013400b82e3199d003e007805d0042332c4028017111e01341b18877023e05e469380e7105d047e010800f199620141b1887700ba01340bc8d271062039e33484df10d901760268193032222c2026c021001e332c00b888f06c6) (ReplayFast.packedGroup 6 0x1b443b34ea9882e3072753cea7182e105c6114ea7883610746074e9f8b920f7274dc2d3062e0d9274bd22f1f053a4e5eb86b117a93a3e61386b118493a1e69c8ad69abf357c8134e7f9b2a28ba73dc4c70996295272ccd391b2a2aaa6afcd5f1cb2030c72dc6b90d7e327a72ccd5f01861ae45ad8d5f0d72030c62c8d5f018612bc35c8e4b1cb20cec4f38ae91cee20042c88cc7175139664f884af06762bcc7c785911002331c5d94e4b8d821ae46998c9c9c4f36545d94dc99a7225aa6cfcb390d622cea6afcd5f1b3d36c635d8c169b3f030c6bccc310d6230ba6afcd5f182135ce59d86b5166d357e6af8d33183a2b346b4cf8f045310dc2c182289abf030c69ecc2d0d6a30c2455c6c7115534ce2d886c9886e1b22693c47f0ce9347e60b86b51835346e5828593160d345e2e68c229a234a64687d15f0c72017267ed0d502c1092e0f3824a99f749648d14cf988fe0dd2679c85b229133c626f8f851c3933be6698ffd054e11a232ec03f071515c61cc857b0ae117ae32e85ea8ae3194c2b84ce7898e41721cbc55b072d338e2b3894299c3371c6e981cd1b91337674281cd1d8d19760f590fe849b0d0414b424b8376092c04a8312849709340de824a820f334c89b81070cb9333e0948e4e9997123c7de48ed83a2334c1e644659f9623b42f541c7838e11922dec213125a16f2664ce651d0e07347674cbfa3e6084a65ccb630cfd31a664386b119112d8e1e283cd14c700fc951486590ca4b3464d4a2383ce0cb48308f28929349f493c8135026635524a2c505205d231e6b9812d1abd018e1a781e7065a468c7d0800900c60e6c1e688c72219250e30b8e150be1250651586b1145124fe5ac86b116b524f64dd86b1137924e64cb86b11329219635d86b5193d1fd61a7832d1f4215144328f1d1e363e5c3fa4865869e079c8d18fa1002a2192091ce1b1b02048c72749338d6a2592498c8610cf924b61098541041924ae41e88cc924f259435d896692473e0c58f4921847e03a4878491f98321ac460d491b971e1ac45c64919904e213402e484787a202b44234917922e1b0435c86bf1965245e48b86b10d6a310248bcc430d763112487c637121e1de248ac3c5122300fc1e6490fa3a63e1a485cf2d1f0d24260f5805c920f16dc6634905867e0ce45284215a262085247fc33906762c7a3f8c1e70fe123f631e8674917b055c8cd409b917a026c01248f9879a0f1c29c838a91db07ac10948e78d0e079c6784507828619f2128c5050a12141c1288f8a91c71afc63448d58996298a468c5110389233e2488d9e919b16e42d3805c917b22f401248c79a5a47a41e548c58506199413d42778cea09dc33e48c1867e0d2495948bf8af6160402e40bf86b602fa45ec80309f522ee21e8626917316c478a48b7895e316245ac1b3052522ce53086b114bd1e862f087a0916325a43588966915b22b4457ca970d762a62456c6b10d6a2a52455c75f072922a67a086b10d6a280214fc29f107a061411a48a783962372452c1970bba12a2451cc8f0d6a324a44fc1850c29225625b8800912711441194891902e2962447c8a1159d196619a85b10cb2251a444c5e11a3e42ac24788dd0c9a191c440814b2411221686081969103065c95e487ba1820da428b82610c9a4af243bc6b718c121ce32382608b6f16dc2d2805c90e321c436086b9195121c661a86b51871219678e825090bf0c840b0484b9f02307a404c33f1011203e19d880e9093132c42445038d9a140a424c4c714e5210e19f8339180120f63448f6882f71adc649400782f6001a368c17b0da11b160bd86c48a0705ec28146cd82f61b32363c17b0d8d10ce219884890771af43598ca8906f0cf419d8a2290673c1c7c089de8aa718642c881950aa520c607c92c29057185c2bb90e0905312148bc4825865a487a1bcc4330d91028e1ad81550b660cc40f3870d1b3a43641bc80a3030a0304687481d8976109c424481b878a15ac86648178f02307a40ac4b91b29204e35f89c4901f0ce4591480986762d8a402c6bb0d7e30d23fcc6b113f11fce2208bb68fdb1ac435f8c388fd330dc35c8caa8fc71ad465547db95121ad454647bb8f7632aa3ecc4d518f11eee35d8ca88f6f1ad43588ca68497064c12547ad814e15123d5c5911ced1e1632687968f0313542a64367866a0d9a361c59b1ced16fe08f86188aa747f4348454d8b9e02b47c08f571a29140616a819b1ce51236264841707a23e0405685d520ad116689d8f8288a7029c68a445181be046e038811a876b15947e58cc686eb13c42c186190f6e185c2b2819286e70e2410243718ad61e021b7c6570a990a162bf861882f705ec14288150f750a160bd82850dfe249c3dd84b306ea0dcc34184c909190a16142817b0f7612cc49386b512364afc4718d39109644b44408d9503021fca142c809118105ee404817b050a20d411d836f066e0d741da88650fc622ea142c911101205ec3dd88c1050a060441e42858f760a1420d88f8850b230414287bb09660dc4276863f0f3212a43b885c9103623e21dac8130f750dc63dd84b306ea0dc465c8450850b0a143dd436f906a030c40e417b90121eec0bd8285898a132c2638837103a20d4415417b82f6202441a88c082f7202434f83b512360a1c0bd82850d021b0c3ec87ab11f2244441287bb0a02))) (q (q (ReplayFast.packedGroup 6 0x473c4088c0880c7018c1b7834f198a0fa409b9247146a0dbc32c84af148e330c5084137869e331441a8a99147a132409b8a4f068a29e420b882108de3a7c6744137869e331451e84410df21cbc37986fb0eda03a419084af104a195c16e921f14320bdc04982bb01e629e41f382d5033604dc8f38269048618aa031c36f07d2018c265834f198a20d42578ff30cb2491c7a386f51e0e3e0c5fc4ff389960d3c6628835178e110437a8f071f063e74606406386de0d3c6628063065e1964923924d1fe62ddc89c87030dee34e45574ff38996110437a8f071f063fc420b8be49fe3132c22086f51e0e3e0c55e819b086e398a6fac47f1be93fae3cc879b1e0e1bdc7c18d951a722aa2031c4cb06de0d3c66283e9095e3fac0318fe50dea3c1c7c18ac51ad22fb2031c4af07d20dbc1a78cc509963fac7f78fd3082e13b423780630e061bdc6ca8bb080c73d84053858300c53fbe3cc879b1e0e1bdc7c18d9516f93fae412865705ba487c17b82bb01e6473c38186f71fcb365469c8ab69fab1bdc7bd4fd397da24d45d348038f321e6c78386f71f06200a7d0c4cb104213b49578b7a9ef30cbc7ad834f03ce251c2d88f7923bd3dee6ca8d39140d3de62d890b89edb1ec45e34e978a1a031c45c43e9906a0fa435886bb19390fa61b786b1106a3a5c1f48a1b1e9b166c7c78a7a87d3117441a86b11d2e28fc22086f90e5e1bec3b684af065a079c41284ff1e9a294416182ed14f624848f383d1082e1a3c0cc922d07d13a5e22e8835095e132c74b8f470dea1bdc783879b1eda3e0c563859b1f1e2fba7b6c4cb106a12bc63b8417115e13b27a3cd951a722ae274bc4cb08ba20d425788251d2d3c8e5f78ba91abf03e41a18ece96571e643cd8f070dee3e0c6ca8b7e9273107453b4911868206cc93948bd917a00921b7cd5f106a0dbc4888b5b0d6a2d5a488c91106de24e44a0c94116de1aec5b649418d621ad45b5493986de24e46af8f471ef22dbc0be882512822cac265834301f24b0c074843708fe3c8c58c4f479abe0dbc49c8f790d6205f44128941165244e438186f7088210dc23f8b171e470b841ba436f89660dba627c59b196522be2378f7a86df357c41a836f1e463162329c41b189d0dbe6af88351e46357c1b78fa088db467c247849105c2457c31b832f120e331432982ff0cee243c2b0846c86df357c4578fd31e463f947ea8f4706de3faa7a3d15f08de32747a388a10ca6241c579436f868e132c47284ed01e603e43cc8f071f020dbc7b64fe59fa622bc7918d5f1fca3fae501878113cd3f969238fe389963a5e5fc8e9717653f5620b841d19113f4e6af8835122222ba7decf071e5533e67c08ba8981731ac35d8c6c915f22bc7918d5f106a3162457cf231abe20d467c8c0b02fa22ba605cd5f106a33e44548f231f7a302a7e4cd3901264602605cc0b196622845834c0b868e132c35d8b0503c234e47e086f5178a3c1c3d88f8318153f06193859b0d0234e404986f50df6456439c871b20a13ef61a3883511523ef4659878119153ef6196921f09961aec6058f8301f21c0c37b87c51f7a0b8466282ff06023eda7decd95178933e667c8d5f1e4620d47d0c17d15093d36412817d065a20d451f832314a208fc16486810882479c37a86fb0df2066439c876d0e5e077c490820d0d1e022c7a68a7a99f3357c7918cf91abe3c8c41a8fa913cd33e641a8cf903e63de27cec47f1ef533e641a8cf907ba172459e8c8a99f30d1c26588351f423de47ce82e1086e33e27dbc32925863304072808b04fe489c1094fa99d3e2cf27cec8351f52132c7c187030f8a1dac37b834701f21c2c19492c308822ea420b84371f393ea65bf8d950dea3c1c7c08bee9f4320d41a688250cae0b7490f87b105ee2ae415d80e901e64b0a7cfc41710412cf62658b3c9f3b0f446c68cb70b9218542c8869107ca1b3e30f86ce9f2728c46618a429e473c8c35a8c550d3e24443588f2318ad108607980f917c20d3432b84209e47357c791817d0d6a3e4a7ccc41718e53e4e540848d18e53c8e791869f122311fc4884f79886e3de2791cf230d622a0c2468c7499d3132422086f50df21f3439786a31242160c6744299859e0a627c6c3490d06498a7c5c5911f1d3dee32b8f7a90230b7490f865710213df60be8a6e9ef70b742784f798b061b243ad89429edf110458a49239246262a7b6cbef0d6a2faa7b4ca330882257277cc5ad1df1087e765821f1ba13d9e2b491049eb3164c2cb897e9eaf0cbc31b8cc7225a331417082ff23113d1e31b82e10cf1200e69c8ac2834b039c2db8213042207ac40181a500b9071e0e384628af315e430b4f459a72286a50bcd39142d3d0669c89749223160c21b86c907ba16a47dc837d077e24441c54f3b8692254a795c9e7132e3e044b44f2382fa357a78cc9ed114225da471c6c111c536363408d8c809b15040264cef99de44da673c41719cd24861908920914b143c4524d03868a340a78bc9171ef10ab61568f46920b0cf448248b9866a22e232cd12d0cb1207e325881e9bf334946fc430986aa0c22789c2c525bd0fb618c83ec86fb16241be4d3f859e34fa681c0fd1a0501b6198806c83e313440f84b1d86760ce458e4f1186760cfc19e8a2a9e1f0cec19e8a269deb0ce45fa4eef9a1e0b9a769c6b918b13b3e07492c29d77) (ReplayFast.packedGroup 6 0x5748134ae9866618dc66382db048a46220aec063254a057457492471eae324c5428471095e4182574c063248e3d5c5748b51095e3dec37a8733146a340c5234b518a4a1c0c37b8d39069612bc9608aae95d3491c08c84af01de2ba45098a49198628da574c2bf248e40cc5758ae909d62fc421b80f91bd92ba625784ed082e491c69c86f51e0e21045f3415d80c62d4495284af1f6e3d1c22e82e1198a1ec417f833715d2286c54c8a2b0b36024c0f091590c520572574c471095e03ec82e88e50e06105c37b8d3915d13d1e7a38a1b1e9a2a627a3c471095e3d1c830cb2b082e41dc8308702a0ef3ffc5f74f4788e212bc90f831520ee105c57480fb1e8e1bd437d8f070e36335c1778ba919160976049859b22b2080c074825d1a1941de23884af09da1e6c830c6f71e8d3ede6558afb0b36401a5a8c6b1254a41847db87b116a10576192832b258e09fc0cc80e502ba1bec38d82029f6f11c425786b120ee13b420a8fb720fa160c3648e1523813ede7db86f51fc941f623884af0d6241dc276841705ba29e41a585250e121f542c1912507b941de3cc879b1e0e1bdc292906b9a722862830caf9151634e41a586f51e0e1f348e7884101e62ffc16e921f069a0bdc15d863f1d3e1a8a103cd33040e3f4e0be8d7894f703f441142079a66081c03184e714f6062403192a5104a3db45a8c471095e2d4422e8fb70f3213b420b8fd314f13ede78387330a4a293c6818a3c9edb11c42578a99191603ec20b8f6c96a311c42578b510f3213b420b8a7917da0f7429285c91e471c243ea91b096a33c1c3e685251452293c53c85d5236129ee95284af186e32ac545882517fe3e0c38186f71b2a2ee422e8b61091a31f2103c0630d624a941038c9290470b24411420788e21ac42578b5114f622cc74780fb082e23944108343171e081c5eb4a7b88e2209422e8f2314f63e7c51f4f2388e212bc59584171e452cae59584ec96a311c435884af16a222cc59d8e8f01f60d1c20b88e496a311c4257832d104a4184276841714f62d4479180fb20ba0d1c66282e10e060bfc18086f70f8a3eda830c8250f323c1c542905d9f06456c66b4f6d91ca20841a583431eda303282dc35f11260fd208dc35f02aa1a1c0f380c1017a1e741fa811b0465415e31786a50bba017277cc21d0b5a15f430c80cf1df141561b19026a06b105c81a4ad595aa1aec5695051a59e326a827c7bd0ca23ecc441856911ba4412819c4af0841252e3cc879b1e0e1bdc81948b5868222d20cfc3310d0e18dc66390c10b4a252a073c68706ba03040f38331033e41ac05c84f701ce23a44615035883a31ea30ec32d0c3940ce80e8f811be940be6ca8a3aa03f03a4586501d9b2a2e82806cd951771402e18c83171571401e7c78c7e9eab402c16d858b1eaa43da372c6370dc922d616788b489eb06f427a4ff188e2485a595c79b0dee36545958a3e9fd72ffc35d8bfc9fab20845884f9398fa1aec63d4df59b2a28da6d8c417183d23562468c1e88431e6c7f58fd487d343640c243118d9215e470a85a9029621843178674840f081c18883e886df131c46a406380c60dbc8578ed300c6108460848af9b6230623d0c19b0b2a39a2210c063106a3164031842109931ad462a442180c627440be836f0f42018c21084b308ba2e746ca86f51e0e29bc2658f831f3a2f8a210c17d099212cc1b7845d115e018c7f884eb0d6210848038f9306de1174197924d01de12cc0318ad91ffa1bd47838f8316e603a40cd8df49fe30dbc22e8063248e1ac421048af80c627441b780631fe21e8422e8b9d1efa110437a8f0709963e0c41088af17c53fc60be836f00c611743588421248e0cbc25984c9200e49347f88f939f2628327f8cffd1fe21bd49408b72884329b42108b9b1032473a803c45d1ef220945368be1126a2e6a802cd9514613ff66ca8b929ff33fe436086b513993fe650186b9139135a60618f1680c7018c1b7835b017a45fc087810b1ff235a427390af1e2e3ff47f99005193a1b042cb8f8f184d401635c86b518593ff67a180e7066a3c741bb4ff982fa018a7c5cf8b15ae1afc5834f8b8d721ac456a4d6986de018c0be8f8b1ff21e846b48c769ff31ae46b48c1c9f170d6c05e917f021e441c3d08ff91f162bca7fcc35b017a45fc087817d220e1ae45668f8b83ce468a2ebc597188106962b4917f0216043c19a8f1d0349018e2eb806312bd175e1b790af00c627c403186b513da1ae4031836f1ff2175c4b886c91f1627022ebc5d7082e27722ebc36f08ba12bc2658ffd09da11bc4bb9005065e49348ec85d6913b1bdc69c45d7865e3d6c92391cf1ec203cc05385d70b5216744308469119e3f9c34c889d0cde05022ebd09f0bae199446750058d6225dc6b489e49ffb1e6c37b8d3912ed3fe67fc86591aed3fe63588f7913dd1d5669c897c887b10f43aa4ff39fe62b5c3608b049fe71ae435a8ad28af3177c2bc4fe38bbe0f7249cc4171271368605c80bb0049092e001824a80c7018c8134ce999d21ae43608a9699d3297435a8a60916722cc35c86bf1531204616d8da087d30b6c03641379a722bca031c36f07d220d403181370c572a141f3c6b5150104de1a78cc5106a12bc09b92471fc61ad45d784cb08821bd47838f8317e904de1a78835193e132c66286b51786110437a8f071f06)) (q (ReplayFast.packedGroup 6 0x18fc09c8fcf043a085423884c5095e081c276841715ce23fc44b8bec840f1e643cd87330dee34e45628207154d08562be85ad03a611c426284af09da20843cc879b0e661bdc429928f01ca022c16c863903460cc410a42d996fa2c5c103c0fd053104e666c8b611f9e0cec5ff82cd1612346457c411b85a604e200dc2d900c6046c00d841d095e1eec262847109da3d343cd411b82360b640ae80630036107435a8c3106be4a2410384c51042067c5c24207833e115200dc2d9003630b208dc2d9003612bc031825d098a11c408d8ad51a721bdc3cd82068237057416c801b09ce3c5c81c863f00c6097423884c51f9e12bc402841d0d7613b45ea8799104203f43998b8d02360a6459c480582ba0b6400d84e71e2e018c12e84711f9e31045e980fd10462e2c08d8b3709ce3c5c7e78bd304ba11c407e90390c7e131425782070f321ccc14c48039f1e31ea16cc17d02b9081e75384ec82bb057400d84e7040e0b640c447bb959e223460f42d980c60b643dd8a81083a12bc40184c508e213b43cd86f71a722842401ca13111a29ca3ddc06305b212bc265880508e203ec3dd841d09da23943cd83430dee206469c8abc8f772014265806305b2200c20b881915961eec381493985861dd2401c471099612bc27688191005201603182d906a62064662880490330cbc84791211f66123c31a8fd1213d0b661a982d914fa2a0420e819f16910b661a984af0996206423880fb05b210744728343104a067c4108b7685b320643ba8353095e0b640cf8825163d0b6607d8471099613b447287990f360d1c1a18f070dee38a40538bf505b214347b7481986a6067c412880597e22eac40c88408fb73d3c52e420780360574103902684bb201461b42078fb6018c1038471098a12bc12e8a170dee1e6c49c84ec942f285c35d906a84bb081c1a98a7b198a0972298cfb30a623d9c374425d883a105c07d8471095e2c346438ae5174a0c9437d92c10e360bbc12e4a7b88e213141a984af09da1e6c37b8a7b0d7633147f24a7b86a6331423884c5095e13b43cd86f7104234e455a47db80c6081c23884c5095e209466a87db16561bdc3cd84ed083a2a5451d8a7b14992cae81786bb088228f23edc471098a12bc07d87db163f131420b841d15961c0c37b8b0d883a105c2578d9517492b2e7c18bea8fb72394276834706861f6c35d8fef08ba2ca23edcb2708ba3e82103c35307ce081c56590350fb52b2e2578acb0d762be404992ac9597329c68e8af68fb7132c25786f50dee1bfc783879b0f960934276865105ba11bc7c986790c521f6c35d888d15f11f6e6538d2f15ed081e1f384af104a33141268fc7040d0f9e54486bb151509362658f831fd5081e3f986bb20190576031801b02ba0934952820711460f9c20e8c9d083a2a042928703083a1eee37b84c79a722bba1f3c4af07ce13b43cd86f71d0e3d1419780fb098d0f9e25783e70f6f03ec1a588e4840f018c00d824d040e10747cc462b81d2465a126c4711145081e95284af049a18ac25780fb09da23943cc834b06863c1c3db8bd7040e117482e47b7904a30c2126d2a510e2209427687991e0e093442087da849b2ff435a8c0082bb018c0ae92a5115a03ec23884e71e2e12bc3db87bb082e13b4472879b06961bdc69c824d16091eee63486b50d76322a3dbc8ad01f611c42738f17095e0cb41268c69082e131e4728337243e3314103424d8d6a1aec7b6420791ca0d2c595415d8f6e1eea00dc20702ba006c0be90390c7e1aac2ec8cd9095e018c7e7886f110a4a2422a84c5049a105c276879b0dee3962126cb2f170609345e54455983e131c6d8401b82ba081c35585d900c63f3c81c837102fa01dc00d83d901e6336431f84e302aa1a1c25784e716122c34262847108aa13b420b8b2f184a2b2c3bfc3250b3607847e444558f321dfc22a843b098212aa03bd0390d5617640cb857d07ea032c06480770c312c3660f8acf0c5a30da584d0390c8e1aac2ee81930d91252e196916e840f0574273820719aa0622103c94b040e0572538c0fd01f62902491c4cb1abd081e03184af040e222449184c508e229c420b84ed0f323c1c5844a7194e212bc586424d81fa0932586cb0d068637d2586cb7509022c7a491cb5318de3ea453e420780c6081c5888471098a12bc4918417161a29e45198a7b14892c3673d8b0d163e407c96c4e7b868e37d69608b9e924711c426284af09da1e64783892316132c245a4c471098a208451a4b0988e213147c18f8110422c22491c79b0dee1e6478384c51ed2499c4914207840e2c462f083dc840f12bc5a48417095e2d241e88849040e11bc6fa8fa916222c8c6af8b609beb37d437d84370b060f74364876d0bba164482190cc969331f480e8be714e62e845a4868106521bd407c82c9047e46724a5c15d00c6139c4a587b10311229e42685e12156229c24785a90a6e18426d8cb871f3e307a4a5c4af209e39ec3288fb311ba17244a584711b6213b420b8a55170612045974db18f321e6c78386f71cfe335c1a38d951615252e52c8c1f167a2cca103c8491faa252c276415d840e018c0ae817d216a36c423884af1d523d3637b8d3915993d1e81e86189d531e6c75484ec9b63018c103815d02fa2b3c69c86f70f3642d46d884af09ce0dec2764b5183360b546f9415d840e) (q (ReplayFast.packedGroup 6 0x145e4e885170f763c644b547bb8a2e22842cb898b0f76372228bc517137e25c42cb84b71a72024c37d876d11be270228bc517210226740bf895b0d6e276c48690af06ba40dc4d7892513a5145e35b817f2102145c4a8896d13022434857896f0fc225e228bc17f2102165c18c887f0a2e24347e48fa711d521fe840887f113a243485290af06ba178c81b81970c6a03bc8ec8319067a0d9447f8e0b03fd22762cb86b7096e34e404986fb0eda237c4f3487f913a1d223fec4b7251d1eee37d84b701260f4420c904486fb0df44f6475582fe25a21bec37d13a1171e7c089ce860713dc00481e7060613dc69290628a2f256435b896886fb035c3aa84bd066a3cc434c853d02fe248c1be8a6311b60e2c21a800b00121b6a1bec923097a145c1b483351e62169434c853d086a121445f87fd06fa2d8c06480cd0ade21fc2e387bb07be087a491c4bd0a2e0da419a8f310b4a1a6429e81e722ce10d429e8485117e1ff41be8b63019215bc11b487f930e1adc4cb47fd879e15841e347bb9d5a17f43028eb50aba3ac23aac0d7066a12f469587fd131a27743c0895e81af1eec4fe89d5096a27ec2c987550d5e27fc06b897b012634e437d876d11be278206bc83513e60d4c4fd832d02fa2094662836b12c626dc4d282c309a23ffc11f89e10e0e1c2c78683d10832363436a863f089a035c25447bb830e1d563dd8f77125e270c35e875502fe25923aac9d710fe25f42cd897d121a1d548578e7713251d564dc89f51ffe1c0c37b875490ff24344dc89d7096a0c7443f89931246283619c885c92730b2c1b2487f921a26e426d835d03ce42bc85285e30d5227d40cb863f1ffe348c38189a70dee0cc40d1887e925f3ddc45b87bb1eee28044ec892f0b863d6448689e502ca26ec3c08995215e27dc08c80ff1c7924be4e587bb1eee2764500892f02ca24344dd84db06ba42bc85286a913ca27dc08c8647083203fc3f08e371352032c067833106ed24be4ca878113c9248e7c089e291ff26647ff89a291c7193c3cb48b782fe259a457c17f12b120660bf895a8f771d2c4e68a030f3f1af4502474b8e961abc35b89ca8e9727243598a008e471d1c103436f8afa017203bc01b06de01dc60886c118a91b6660986c118b9046e47188ae80ef0dbc09b801b00c61e7c03b86d910de40e431f84b3043a15f42d4841d01e61c8c238811b17251c8e6098bdb0bde2e5236cc79f1f9e04da03bc0630f3e04dc81c83710c7e336400d8fcf00ee1b6435f831b163a2f845a28299859a1d2c14c46d980360dbc03181370f3e3f3c81c837100ee18fc66c8bc9165a1b6439187370531046e6ca86f90de6214c08d8bc880ef03cc03b479f86de409a285c0fb0c550dbe28581370036018c0be84b306de1dd462884c508e2335432987bb098e214c51883431272336a3bac82510310dbe259832f10de491c444880506de49343cf84710ca61eec3ba82c3098e22dc1a18cda916f1dd45068a3101d2066c7f08df08f3f299c59f8c47172a48bc7c0450b82fa04dc1a98cc500c6006c09b850b08e21314259879f01fa214c5cd8a310686131c9614853859218aa3cfc063003604dc285847109661e7c32987bb8fe62dca3cfc063003604dc28584b3209e1eec238879f0fe70b5431547bb97361aec5cc462b8c5636523cfc0f31105142e1a98c5f14ce1aec2658c5d198a142c5ca8fb3110603a42f080f325860d1c59f46d98d56336458485c9165a2444564465381fa03ec521450b98be2f6c533892317290f0628283c0898f03a45c943c18bba0f0209bc01b026e131c635850b0d82306a285c4c7003604dc0318c610a162f8c7be88b701fa11c463583430ca62392285c01b098e04dc9238c0a899318dc7aa8cc6898f04dc00d84c8826f04dc00d8ed2826f04dc00d817d182112be0f68024826f12cc00d84af026e294c5378f570d6229b209bc4af003604dc7ab8c10826f12bc09b801b123e11743d88c5901f614943588705168a2f8439b8641053112be09b801b095e294c537900514621ac437a8a6d0e66491c6818a42895f006c09b84af08e2018c95284c718362e7492380e925b22f8a263c5250e061bdc7fe44af81f611c42578c6d173a03a416a8d0c895f0d2c35892c1173504de0318c510037006c09b84210d82142c1af87bb0fe61b640cf84c708e2131425786f70f363e6427646d99f9e11c426286c10d7e12bc60486d909da105c64346d986360b3419c879f0db20d923f9cf990fe5208e5938e7715851fce23884c510422eba3ddc063003604dc210850b207218fc35585c906be1b0435f8ca71f9e2ff477a82cd0f76067c68c8af68f7712bc3f98bb70dea0a5c3b880f307ea029c6738c7a8a17415400d44218d82074e35c8c9c827317741ee4137826e04e400d8063105e21bc44487bb098a11c44028421043a15f42d484af03a613b4410879b0dee142c947442188e21314257842109da105c4118d390dea1be478386f32542291451980fd0235208e5568a0f09022a72402c84d125e251c8608885091e415a3ddc86f111220bc257880f10022eaa20ec3f50196186209bc137082e006c35c8c76826f006c35c806308aa11c425784c509da1e6c37b841d026d115635c8c92883b04e4725801a85b30b3410342159e12081e18c833b06c904e600d86bf00c6396c82a903919b2) (ReplayFast.packedGroup 6 0x484342836d017a0f9419982450c6e0b6c7aa869d121e123c0bb43e58b2e0c6435b8bc1096e3f24177880086db1adc4508b6883ff0b041b68333048a18dc16d827d033207fa1b6d27706c60f6c0f186b7112a2f02160c36307b6078c160859706320ed47e482ef1a320b345f442c19f9e1d6445b833d096e0ed44008ba284ab04841b642279fb60b02100c1e301ae080412a83e5044e1ca438582e30c6e331c44585a905fe0c1c124814b030a45a411a47299112059469c86f51e0e1ca47b080a70ee6478c663888b0b520bfc40cc3070492344a3b9c88924323462394cbc1103221ac65243e595da08040f182551112486449d425583c6080406b8ae9175a2bb4453817924ee24ea100cb5501ae078c3948201044f21b4559420181ae078c1f28729063612dc12a87730d060cec0f08093044e0b8c6638591040240ac38e823d0dae35443bc477396021ab45e047298e522bb239ec23f0d061cec39e86a10e6e417a394c25307ca089e19d82268c3f17543a143e581ae0f9430f8ae91565187e30f8ae90e1705e451c461f8a2e2ba45d143e595da0cec49d425595da20bc86d886f044f478c68c4215842a3e020f1cc5303c630aa112c3b51841079659a87811841078e43181b58d6e32520b7c33f0d061adc57e8b6503c239dc12a859110f503662e7841907a2164c25a868109aa0d1c68a82270ee61ddc17581e303ca1dac3e2873f0e161ca446f83e5231605bc11280330a5e187c06c81b5036e140a234c469119e0efc798487b998e2ef2431cc2b10c6325435e8c9690c730ac64c8c9501ae05e44318a7e82930cd4663819f0c6e0b8c2d282ff04fe22140a4867890c7218c45785e386ba21ec24790a30d52178c44248af98e21e045aa486381ae05e44318afd151e320469c86f51e0e3e045b290af103e48e2431c0d702f222dc43190af115d22de50a83b514e922be18d833d10c6207c44e83b515ea23ac560489d95c631e43cb8be890c7218c45083b51695218e57187811545207e84786511f660b7c24c848f0bca178c40f805d0c6a43e434a485da4022f02349c48322be18dc1718863120d189e56088a1164916de24885a50b6e1a4c442862690332a4c6038b010f2f499469c478586963cea2e3c5e111ba193487043ed909a221481c40d781ae061c4f541a183c20d1c7e040d793d6035c1f685c703411d5616582d11331171e69b906f129d118e7918ffe834327ac06b83ed034226fc4e7881920de27642e384628c7715f42d686188b8f24344d7906f13b20c744c4843b941a3e02209c33b127106864f580d707da171c45781a1139a41bc4e58329096a261c26b89c107a217548c18f81196e18fc38186f70f8a330447d83e124490686457906f13960ca421c8987082627040d085910b5a16840c9819708760bfc81b45c793d6035c1f6906f0eaa171c83787850f2e41bc31d86b30f770b2c4dd4785a0de1e143cbc6b313291e16837863b0586236c35982d1135118ee19f906f0d6618ea3aac4390f0a1d543dd81a08f0b10e445b8785137a0b2c42e831d067a059444e478583421e144c641a18826185430c85d90afa065c02e903705fe0bd4180820f197e068431890f301ba124413f86730f9d1e1642e85ad0b42065c3c28796916f217419e8165121a22dc16182d11356236e1988245221e236c2d086c891b705d4122877f0aee017431890f320f2474c06e48b7921a0c7444ec3651f7a1d1a42ec33d20de2654502890d063627944dd885d1f011eee2d6821d12bd1e1618e906f129e16842d685910d0e136c20981971f6a064c17f89dd087712d434083d109aa3e0438187c50e7e1a4421d86290c4d1dfe242867c8ddf459c1e7463b86360d9444e87468b8f1acc45b43ed93d6035c1f689d1138625dc2e38d37129d171e2e39081067e24ec4d04633847e350a2e3cd37129e34dc69c86f51e0e05fc4b4833d087212f44f384d502da029c2e3893b1355171e19986991e6218ec31981850296185c2b18236882717743c243ed93d6035c3dd83ed082626fc231c6b313b5104e06b89eb0f760fb423183ed0efe104a231c9870d66265a209c9710d6626021f6c17f0d02104c4df89731312256c2e3890d135e1c241f680ad139d104e486841312d637244a989850b361bd40498f0722b23ffc31488e1131d104e46d890d09b61b0c4a8896f11fe25e4471847d0c9e1bbc2e4897509220f4426a8f81015a118c383838d082523fe18e833b11d721747ff48db92e2236c4ac47bb93d605fc4f580d70f76272c4bf899513b2259c19e88eb140a00744f248eb921a26ec1658d188f7724bc3dd89731312256c49289da8f7742043dd895912a225a44a989551e22078447f47bba10223ac4c3896b0f76260a475d08111d626ac4b6801d133d23ae4758317068e0b441b287470e923c1c37b8f811e8124be25e8432924b00744e74923920a346247fc68304a923ae4b888db9a721bd47838f81138122767838f8113c9221e18f81e1033621fe04991731a711eee19e893a88b70cec162823f08b6081a12ac4b70126095468c46ad8f56331a28bccd11a710ed625b8597012634e482488de81af035c4f5437d8d5640e40aa9161110e0ed20e5c1cb0d59035e0c380d706fa145c4eb89c912fa1eec840890d134e213c4dc47bb8a2e25f44e489d7140642044d3833f1275)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c07685a5002a05d433b88450579007e0f180f1003e010c7bc817d0bc6491c1a28b9716f22ef451c8ba303ca2f021a2c043003e03c40be92470bc6078c64c8bf3126a29fa0f2cd35227248442e587070fea1b54229404381e2007c0f1817d1a6604840778043248e079407483450bda0d245aa8451151e1734704445189ae11643508e08869332bc5b48c6715261e04642434581d2491c090883506a6046487a91431bce07940d98b41144a2d7425b834325810796592854d1495069600480ea80872e5c58983451779007e07881e503c6048400f81891172234c0218e9703ce055405e835b19f61fc200fc1e301e207942f1801f03ce048430d81550fd602f41ad87f1046615a40d2845102ee123c1b4401f81e2078c090801f0a19079661581e517590d161a28a3883cb03c469981e521b6078c07883490c3e0ac40da848885630cd4342835f09c640e444285a503d60ac406382128c3f2254534454d98062f743c08be883cb03c469981e486930594100c61b03c5079610081e50a9a30ec59a8b89182a296c25b81e301d217341a48683256a1bd43e687711842134c1e884191a2a10343518741014e11348838c328a9b08040f1833f0d6e318c44a8bbc83cb079410081e306961adc5de8b6519023e0478387471d350806100854d187e3f3c52d454d89123f3c53f448983c6319c5e08b6906762252100cc2b03c60cf42448f8504024a8478387471d362eb2244cb69195e32143c08c6683cb079461d43458f022e8a100cc7909922d74650854d18b5078e0788d3301e2244c06b818103c503c6078820106664464576820101e23d5c629861f09121a741a2889718551a761008ae917e5187e078820110da035a2cec2e322f51226078820110de3262160cd351f05080657680f10582122410082d90b322c4c5e08ba3003a1c2a100c2c103022e240908201172d140e18f81e10c3d122618f80f1058206042ce86830a0612fc2d782d90d2a18a424488c123c61a745e88b35047e07840cd904a8d3b1a0c5aa845b17e5122628180f10b5e0b040c08c2b05be10c4244862785a2240a2cec0f10a0632642ccc4bf0b5e1a54317911905ea482c426819722d60172281c2c1030230ac16081810242080462944899a4249b20cec0b9217902ae3818257247902a60f0831f1f9221fc7b08599033a02ac054850286db0c947e442299f8e473a0a5c59d0b52052c430843c840708a410142c185822bb216cc4bf0b5e10c4905880d0d290b065d680f113d603bc074819b1be2424436440f181e2325212cc3430d3907e60fc914d16d105be5b481b3180d03c6078817d02dd03c6078818102df05bc615422588560ff20ffcea1207a3972078c16f01e207fc5688a15065e08941708f5b12f605bc568825515822c0469f8aa284ab0b841228258844b2c044bd816f15a22acc9238935158107fe53f818905b2117416c80f1044a07fc8cf84bf06da0b0489c87030dee09521b6cb691142319a16cc189065e27ac92680ef175a03a493842c9869e226a160c62717b90966197892884ab34e46294225a48e06220fcc5cd243903c657681f906a6331407841ff8f4e035a0fcc16f03f22cd40ff848b182907fe0b7822483f305bc52d918d184103c60b781f901e22b4450a897b15662b8c0748321097e483431482d503fe122c55141ff9f0245d438182f1239103c60fc816f03fe09540788a7e84ab095452d41ff89160b02078c4bf241a18a484f859101e207fc24580e9063e0db416a819b04d21cac3988f070e36335c17781fc83ff122c0ff4255984246342458b3483f305bc06b81f915a22b6c50a8ab31eba12dc6ca86f51e0e3e0c3ba8ac083f3035c0b7825904aa07e41a982d909121ca41648bdc8e530c942448c4917ba13541a18f830e5a1c0a244c4b7076a22745f484df068603e4854829685b322dc5344259972e0ed45d1425582de1dd40fcc225182907960f28c1483eb0ce418c872882df3254576831b02de09640fc8255242a1e9c25f921903ea0b6212ac25502de122c629425583f2096418d816f04aa485425f919f21b612240fac74922ee0b4c07481f5047e47aa12ac7d904aa1dcc3ec84bf04aa138c0aa825902421a1406190390d56482c0778565032e3f2c1e986950cca110c33183f5019225223ecc16f18a507e60fc8fcf04a91dce1998e748e5b03a411f81f48e5303a474d823f0e51095612a82588e5307d43a442c1858228e2200cd2121221002244d21906ca1adc42e425993d609640bc8a7e87cb135c909425987ca07e635b8c9883eb1cb437b815f02b6098c133848903f207d412c469d815a173c393908d1f550f961b181e309160f92264c4d10fb1122e1ae920b0916001417b84c904c2342c02e44c98c5e3dd2245c50f0bca22021f2cb55231a31c21b6cb5d231a31e216cce9b0d6e467c5e042c1962646345d141ff932246344f0416f86c60f6c0f181ff15fa05bc1608caf067e0b6444b8c0285b307fc57e836307b6078c0b782c1195e0cfc342893b177a0ccc26442c186c60f6c0f18fcf18063bd444b416f95fa34e437b87490dea3c1c547833d19ae32841608caf02de44e48e78c0301e6195c408893b17790b067c290af18060b645b241ff95da0d8c1ed81e3058207fc35b9219112e301a1abc74709164a020ffc1ff06ae0b041b183db03c6) (ReplayFast.packedGroup 6 0x27da2d2c5a5066618dc89686970f56284a385c01b12c11bf610085b702360e7c1f685710dfa1afc62f46fd90de1ae4630469380ee274a2b8ca5918263ea460f43ed873e046c2db806305c6120c435877307da1afc35c885b181a10ee67990fc87db018c241877310d635e21cfc11b0b6e10ec2b887a7073e1afc648439f8f4e30dc3f68347183e02b47c087070e4a0fb20a9c583090e020c94b867d073e054a1f6c3ed094a2b3c3078bce8ae310ec08d85b70d260d8438585708d2744bc3498d788c1f078484545718d721afc8af912f068e0d847c58c8b03c202b47c088f30e0e172439282210362160c2148571023e183a349d15f104e1efc08f85d90f3a0172342d08d122110ee08d8201225e10ec52c85a58d7e2a2a21dd12f11660d8623f877284fb0c0417a905884bb17c42ae8618823716dc100825d023621c461a86bf194e1e9c66386d90b2239dc57b85a505c601dc4fa411b8876018c406827d122e046c3df85c906c21afc59e8c8686c32cf4611427d8876018c406834709060b8c8af8685066618dc8cf8cc70d2609f4426867f092e12b42c8838306c23fcc29a805d03c2162c189823d0dfa1ae473b8c6a8dfb305c62180930d060c9437e8160901b0b8c674880d0eb110ee39887a71f0a1d6461686bf18120c6c21d8c868eb31f6c35f8a9484bb1b043ac825d14b21e9c40b86d88eb31aec360875900c62044411811b0f023092411c06305c61ad436086370d26213456b88a11a3d204617187db19d2203631b884c8eb31aec36087a7185d036605680d88d3b297420d8a548b6f2c3c2db8181101916de2db86bf166116de406875916b20b8c89685a50d3a35ca2d2c637233e067c66390c1091e0bfc2d285b7032e19dc2ae86a48eb3203410088110eb22d62244c58309111d66171863722f6331c2c883330c6e1a6425f82e3105a1b0434e8aa516861d644268d39104649945af482d866618dc34c84bf05c62a6c59b8b2d0d6a34e459d86f50eb22134783928284fb120c31b833305c6091449b8657105a474c13e8df90cf521362418cb49023287c51486b9145621bc3608a26901b2c3c4c687bb0b0a335449f47bb8402409a3b9c64f104e1efc2c185d91a1e19d21f6c5b30d9108060bc83ed04021dcc3dd817d16151eee406817d0f7520360be8b370f4e1aec59c47bb930e006c596477382fa1dcc10083ed0f76261a3b9c17d04020fb45858987167604dc3d386b116711c864d3801b173108060be820107da2e1236acbc50d622f0a201c49d080607422d5c9ab0d6226a2260c47f12610a4623f8290840305e4100446586e2406c83442018daa0fb41004457880a115a100c17d08ca130410089cb1df21dca260c17d08ca25c426089cb0d76272410e8fcf0d5615f44d685c9068206cc93987210dee34e44df84310b55119603b880d1df211922bfc57f21f520360be84c10f761fd661687f18d7630ba3ecc0d123991eee2e880768f3b10a4142477593961dce35d89c88eab308c35d8c248dab05e436a45d58baa345a398c917097e1cc2395c5cf184d1b561f68fd302fa467c25f8137138508ae0d8822a8d430d4466245cd88e227c21f6c5cd07da1b540bc83ed0b9a260c03b85d107da173435043ed82f20fb2372c6c125a5187e21b872a87db173430f86e50d821afc3b98077133a269c7e7833b07da25b43aa8d188ee72e6c00d89a88dcb187c2e686e50d8216645d746e58c3e173436086bf0ba22f0a30fc31b09660cec2e686b91356389c37b86e48b9b173430f817900ee1ae44cb87730d82264a3b9c86f0d7e2652395c0832245187e2e6872b0eea1dcc360861e8eeb17443954731a33e245a395c7a70d721afc5b7446581420cc481c86ab0aca11922e6c5cd0e56080439584c190de0ccc31b86970d5639d442b44438982110a14cc0fd05311cae39587308e831b0435f8a008e631b04396c6bf19351cae77c81790d7e174419d8fcf00ee25fc3dd8d1913b11746218821d0afa16ae2d586188b9b396c0bc83630d7217442e68ff88ba30ccc88c80770ba11ca603b8a048e170cc42d9843120b24b7430c81eb0aee17c2372c74905ae0d9236ac6c116291a76360869c8d431ae458c469d8d722db230fc6bf16d5184635c86bf178d174e35f8bc28ba321bc89687a7198e265c4c087ab13b517363d381368b0b467c25f80768a9b10c405085b31ade33fa12dce0704b6097c73490b11db5152e87c8f20806b0cf401a44d79f9e3c5a054c4d70d060d1c0f0831f1a721bd478387cd0e72473c11e8243048203cc15d863f0d46174c2e880a889c710dc8e54489886e4a5a236c43124dd1166848903d0c2107fe0ff8e5d0ae6100c7d281d088033ec4200422385da479a0eec23f03663ffc07f91b4836f06dc111854b03b9114e17b901288a308fc84b406b80d63d8c2c2437d833628521a4d0e325450d160398116857b28540cd8a3881e3020403f8024803f03c4489801e836b06d415e8133026a357215ece23025e36120dacee71c2e04c46bf404381b63e6a00fc04302fa03c4021801f225a080461581b519310806896837c83c749ec46c8de902563552021c0f10402010c00f81e3024211b4170811921ea38c41678bf283cb159402e4043803e03c402186850a1a1e7405d84f68087007c12281e3024203c419a863705b61b948e9910f198e)) (q (ReplayFast.packedGroup 6 0x45ec04184e31a52054a45cc8c116760d045eb48b78f861f2478386d702da235c42f48af82f23c42453cf0719f1097621885b304ba4b72452c5b319fe11b40508d9c8d27018c349487f86aa429a3dbc32510fd1d6623887b68c930fb47bb460f8682183a236c54d08d9143e04e875887cb132c1f244c9899613221e0c50f078110f6324843c91431414452489f8b6e2c4a0dfc253037d046e129811a826f048409b401b87b6006a03bc12100ed0a7e1aa829e913b066c5d9489b865e003c905869b0b4615ec26044e38b06138a42bc083086e215a2ebc59b0bad225e2ca8c6c912b066c51e48938b9223ca42bc583090e4a6c16f8856911b2ad420d8aac910310c42f088dd0c8e0e7a425c239037a21e2398c84b1665196e2f0865b0e6214d4440488b87ee034a424cacd1a72304241fc6af185920b671b8ec508923ae240cce551dee1124778457f8a0a15fa409c19b1cc920463da8fc307951f6619c8a4e8f77346c56e479d8836309a398c5e10c29054e21b8152833f0d740cf40bb8d0e0d740608331014202ec18688e681770cc40f380a1050a1d64109892d01760092386c81313ed1b4e4b386bf12b113ee4fc86b91389135e4ec8d3912fd119620b89b088af26bc69c896e8323061412282db0612064408f88791e910dde72d8d7886671b4c22b40a384a606fc051845d204d0c1e03b86c1137e25c444689c085d3256c69c8950850b07b405c83d50132022205dc0bb103105de2628848817f3bfc2f340a384a606fc05f845d02ee33640518659026e22120bbc0bf04a606fc1bb8253050a06fa05fc253037e0d6c05e817d017e018c1428cd900ee2214199863715d21a64663848f0b5205dc40c8810850b05f405e806306b601dc1f68ff90666331c7e783f50d5640e487782610f7615040068f87118902fe12981bf08ca10c405e835b050a0b6c1749141017d0ba605e846508620ba414282db09ae0d6c3868177013e02f41ad846505d210c426b828505b61c340bb84990f3a35d407691d5060e1454468839e860f135c2ef822d09f615f4334830689f718640a0811f09d643cc3358cc8813f126c247809f09f51c360068f870f3a35d2142c4d706b61c3411c85db0e6216940ca828502e91cc68d1800923aa1e7414044d78c7218c40c2839e85d310c405e915f05d20e7c04f85df01a6047c3ec44658f4e05f41ad84e709ae1cc46b486ab21de20b41308581017a0fd40068f8708ca0d6c8d3883f1ae922166bb89cd0d7e281243dce8f0d7e1ae4645479d835615043ce486d861218e4318827110f2047c0c28f4890d7164c46f4863a38643a2416c63904c21aaa40bcff503a10c1e1278184817f10c405e80d3013e0ba4051835b0b06217440b82db017e0f3c1e6876107ee3f9c309823320360c1c17c882c817f0b6c2c1866b0af23dfc12790f307ee126405f83c8902f02f442e85830862034c04f82e901460d6c38682331fea0f241fb86c88e1b0c1c17c90f7102e46243b0870c90bb18c42bc40bfa32202fa42bc3cd079e3f9c3b090d0907f10ac3b083c91067033448e482da3aa0a0a174c0bd06b645fc087810b107e0b941744823a51643b240bd1d323292046006874503560a0a386cccb02ed0fa61ad815503ce1c3419883e9003115e62148579023e1e7444f480d807a3f7a257c4af234507be0f782388ff3393c2278eea8fc70c94259815e8f770c1c122905a8ef30c1c4494377817a0d6c0aa81e70662006405090d906ed1dd67fa901b0a291c4638881b88eb3079c19888e889f7034c01f83fa88cb01cc23242e983da13ea0dfc11b0b6e08043dd82e90eb206fc7ab825593de1ac44f841bf9152095445482e10eea331417f87790fb603fc8ea8445023206fc93a47db93721ad44de4775916225a47ab89328eb333543dd45858a12141432f4255904a0952174c7bb0f62046c3dd82010b6e1dd466283370fb6335c38287370e061f1417f858500ee1d6466a82e1065612cc1ee8f7f0b9216448c4862905d21f8c3588bf68fc7327c56383250d210ba607d8463193e1a4417488b48fb71dd42c28cd5088a1eac07e858505c21eac08c82cf036638b483683dc8f5729443588a4e8eeb33542c288648a27144c6b247598656331418090588e830c6c20945a58b0619da1f6c7410ee905763ac86c10fb5046e08d818102360fb40ae85a51eae3354662827d00ee1c2e3fc89f68dfb2a2c3588a8c8b4b046c0c0815d07da046c2db82010b4a335464886b11925169695f869300ee1c2c4bc8d3910661bd20aec5b70402046c1f686fd030205721b1c9f50d7627da0aec15d101a057466a87aa82bb16941b187e307b605744fa878113bd1f8e48986928dfb16dc100811b07da1bf40c083db06c605744fa88a112f11bf608d81810df91eae35d87e28dfb08042db811b07da169437e880d0d761eac57c480d8656329c3588ccd19511eae8c686bb18f91bf63d3858513a516962d28a6703021c2a2d2c7a707cd0fb61f6818102350fb608d83ed0b491a5e4f386b113c9169603188350f4e21922b8ca01231a27921f6c06305c20a421cfc6150c2e15dc08f411b8b6e080408d839f07da15c437e85a50f560b8c34b86bf0d7232ac2988c7d17fe02b416591088d2f0ccc31b912d10de1a5c2c88e770d722bea3d5c01b101a0ccc31b912d0d2e1eac4bc480d8d7e) (ReplayFast.packedGroup 6 0x365423880ab032b03ec3f940ab8dfe1f2c54c85830aa502a605482d5059e1842054c4b308e213140548bb30d622df451e8ba7108203f432084630eb20ccc38240a9896611c4082862b01f61eaa01ec08f007a005c0c0844501520b740d086970b5602ac0cd846d032906864c086b112fd06562c186c907ba100c1188ff50002222c1e440ab8b56126420b80ab0d6225fc0cd8f8f1cc616447a340ab8e5218b44c040a9811e060400b817d1162111408c81ad127a16ac07f846d058e18cc9308980807b023c00b846505ba02a4259803d069a487c17b8471015603ec3f985b717661ac455b801d174d02ae03b84b308de1fcc07982bb032a1b22054c08f0302005c232834d05ba00f445885ab0152487c17b84c5088a11b405584eb120102ae45885ab0152068434186b10f0a26544bf819b03fe399426b80f306163ebc0b580ab1be106865028981132e066c0ff8e65034203cc26bc2bb094f065425341a1868e1a040b580ab258502a624c81a10d6226543ff80a912fd068639489810342265a232c03d002e023c0c0846509ae03ec238855909661fcc308cb7f0d622df22acc0fb08e213144208343059e1c1466d873701d216dc0d991351765135e23884b30f560414237ca3f0d6228f2232c93d116216ac174c2c70c6607744cb41ad80ee126449e88b11ffe1c0c37b84d71a721ac44c0403d82fa023a00bc4b3002e10dc047817d0c3a18ec17481ad0016002404e803d0db50ba62a68077011e2284827861d0382252c0be818105d213ac30842e985861314174859d1e0e1e6427688d108ca07744cf841713390ba64ad895d12ae254c20b8141036619cc7484017962210dc222808f209e22841a9818102fa0464174846d08de156407d847111420a4c32384a90b9212cc00b87f30b6e2aa44798b74802f11c44209071002d156623881c109661e6c5048a2d03360b548f381ff1cca08f42ac479b88e212cc08280fd24ea16da31bc4710966131441084ed0b6e1e64783871f24ce281c4888a2c88df111408c88a1038218dc275841d0b3a1c1439b89b3002f22840e08353002e0dbe2c184028527047c1b7401785860d0c07f8e390ab219cc11e8e25002e0a4a20ec95712a611bc20e4637838218462c181408b3b3ffc4d88f81130911be460819b12a10ba62228119038201dc174859d08de234423285bf81fe49d2232c465135d07761a381dc88df12cc262844509da11bc2c186c9219a3854942459d92a2256c4ae862d12cd0ba63cc879b1e0e1bdc46c82e88ab319c43398f750b7d12664ed86b113b110760d98e5686df185430c85d906dd023e20e808f0c6e1674051408f89321ae420e808f0ab21fec308484f93e22ecc4038b5a8c2301dc4f84559886e10743fd808f083a156424c86b90b06020c8e58fe910ae13ac579889d1cc51266308841d011e12cc21b8559093212fc88c85af062a1a54314883902be1be43978b8513860b54134819b159920e64e1872381d22e12308c41d0e46244c90581a90c211c8e20e808f086e160c041855923963fa4308c437170a2b342f7c19b2042215a2acc6590ab1150e308891a883b023c1bb43c1886211b495d41c3823e1852047c08f2052023c0e183c110de22244028599105e01dc460841d12ae3e9c4a8895b0672346220ec82f2072087431f85a90afa107407985ef13650f0604783c1037e040c0e186bf0966150c2a6872305a6365437b87490ba228a41038a188e471afc4f7454380ee27ba0e1c08f0386166424cc0771385070e04781c30783336444080770da5070e047844509ce0dec25981bf1386040c0828bcd1f9e295a082c0fd10a5040e10088fe811f023c4378889100a16644178103020a070c27583c117ca1f845cf43c1878216dc557851717250f061b88abd153e2b6407f8d23015a0f4422386e286e31f845ec85171641070e19e81c306e22e44556885502a50dc65f281d99ffe0b147838b470e462b7a0e1c33d038610542c18083090e472c94b8fe91e7207620e1c4b3098a13b4472879901fe3c1c7c08b20820b304460e8acd0a2e2cc2081c08f0b3220bc402886f020605e45328a471422213c51a4103888a020c2448a5706e240e2047c90f0862220447b86bf124a0b7c1ac8fb3211e19441e085d90932123c24d88390a86041408183ff023e070c04745439cf2366c31e811f0a86332a492c929067a0c6c44084c5124a3c1c3a38b5908262fda494c179150523de48785b1110210c449485830106121c24488f71e72215c2758b31179a03fc0d981d1028638ba497c7991e0e3e0459845b1910210c42d8492982f2295a487cb11121d24967ff816d165202b45f6490f888a243c48bc4370b06020c243848907ba0f3c31d92212035243e48789170d7e2d645788c570a2e31d248bc90f0b06121c47b88490dea3c1c7ff8bcc921f05e452b86bf150524261718152920f0b7c0a948ff945e1afc51e48eb92ca006c53548e991d2311459c8f8d17a923a634086b11676498c5eb48e1932a2794479897e91bb19348b548db9382006c60748d99ffe115a469c6c113c523464c48417131523060df820112a91cae5b5841b169d16c604180a10b66160c24480d30c2601bc80d8445023615322acc335225a16c42ac8947218218647dc91df0aee2422271c5d50e550476243865111ee04742bd836882a7))) (q (q (ReplayFast.packedGroup 6 0x23d45f3415d906e292453388f51425052e52c87311f8e21220a4c82704760bfc17a843d0296494c48c410582f2041435f81490f7e17240ae85b115062d6463a88f315e1057635f8a8318ea2d6459e8c568293041435f8179002e2a2c5b0814918be16c457c8c7d1f0223cc78385c90e8e3ecc10382c517fd052635f80171f5231f2082c179002e30a43df85c9020a16c408eca57166230744798acc820b005c0bc8c290f7e172452b8c1d182202ae59e8b30811f0c8c08e40178156023c0ae834f198a052435a8bb30292023c0ae817d03020d3c05580170d6a17342598865065e491c1b582c3020a1f6c2858a50820b04140ff89688293023c0ae834f198a005c5d7801702ba06040558149248e21920cac3b5184d0576055815d0d82005c69e415d802e02ac0e98d3c81570654047835d198a06040ae80ab0456122c2f18077133a25b41da899e84571aec5d8419582ba1b0404782590d821fc20aec08f01560d7400b815d198a2eba0aec0ab011e005c11580a302ba122c390415d8ba62e2a055c08f002e02ac0ae819504b6122c2f1807713ba27441da897684b7005c055815d032a05f4129844504ba0b747d98651104a220c2a580f306163ebc12986bb09661314222928713de2084315860304b509760ae80170156065435d84c5088a4a1c12e89bb10ce2fb212ec10513dd06560be8195110603cc259825d13d9065625982e9060e26e42388194860f04144f642e992ca0414526415d8156023c00b815d05d2122c2f1830685d31b0426283ed10fa1d520aec0ab011e005c0ae848b08390576055801707da110407481050df21bcc1748fcf02ba0b547f842e997a61afc60440ab8302023c11586c10156096624585e3183a30441da8acc815708ac36080aa8457023c0bc80170456122c40f85e317ea2a04577879718a908ae00b81bf8e5a1fd2047c22b04b206fc00b808f01532ebc35a8bb2811f023c174924701510ba61158259037e005c17483338daa1aec35a8bc685d3005c11584b304b222a44a0808f090205f4456422b8682023c12c80171f9e209416e8fb3211e1944247849b0456491c2db81bf098a0ba4199854b096611c403b80fb068e05ac4728703082a223437b8cbb07fd08ae1a0808f248e0d0404782591f9e209400b84c5096608ac35d837b08e2208420d872b090229e21bdc92712fe15c44ca422b802e023c12c834109663f3c412822b08e20654540422b9f6617247e78927132625f44f181e1068e3e0405687070f7a1c94115434184b206fc00b80a90b6e08041a08b7b133228b4238834701f612cc472841b16e90d0605482010b6e023c12c81bf002e0d041bd80771226003c32684a90b9218dc44684570d0a210222bca3b083628ca1bdc1bf13410d06054844504b2080408c81bf011e005c17480fd0b6e0d4c8a19274866728f435d8a3a85d3269c35d89a88153096417480a90666261450e847101f612cc3f94333820a2632054c2e904b2005c26280a9096626cc23884811042293420d8a4481530414054895e820b12cc08242e982fa023a12ec4710fe509660c0808e83b30b1c39e411d833607843408341047e0b1c84b868f2095023e262811d037e076436086b5011e27345c784710f3a2082047c08f023a076436081bf002e097412c8fb30b920ccc174891300ee26fc46d878112b10cce26289870b6e21f459742e985d225c44e088f312b109660df844509ce115c12c891300ee0dec199895888af12cc4c385b7020a2c6a12cc25905d30ba45178b83231a2aaa174c4710966131441084810d3909664d68971138209644ac425d811e04740ec81bf002e111415881f1a072193435586c1037e139c1838fcb097e0dec07788390d2a198c3308e210bfe387a0ecc11d037e023c00b825d0d7212cc0ec8b6d1ff2201c37241d9896606fc0ec8fcf1f66172417489a70e4216dc51d8ba503e2244c479888c85d33c3c25982e913264b0451342e989660ba44898421090225f447989e288433c3c400896485d301dc47588d3167a275a0ecc2e9083a244c0ec8b56883b01dc4f642e98402052625989ed17ea04162388104823b047400b842105d1047617486c1011e005c0a481791f661724540811d06e30dc45ab441791e62ad21b8cc7311e62bba0a4c2e90d82023c00b817916ae07640a4837083b307643d3837195022ebc3f08bf483b32a040ec8371174a2b943568c4a86e32bbc28b8c5483b30dc40ec8bea86e30dc457742e984ba023c0bc8a57183a0ba4598878112263042199c4b3098a307420d892f09d90ba65668c1d231a2cc2164c2f72551097600b8c2c811f005c04780ab0d82326a055cc2f002e1aec35f8c2c81530b1c0ee408f802e1afc3fa403d865a10c482c80a10b6632f40f591130c320dac290825c802f023c0c080a3002e34cc0478017257e01dc923817d030200f405482c9058602ac4d089b303ff18cc4f840ab80ee257a054c08f0302005c0be9247007a4afc03b89a112be0ba44b789af110e261201ec44502324afc03b832f114222240e0924d083a167438186f708ae03fc93a898c802f023c0c08017007a153403b8254807b10dc01e8077011e05f400b818108da02a490f82dd062a02ac0d6cbb30d622ec2055c077015212cc6ca80e90dea3c1c05586b10a4a286444a82d5034303bc6f940ab8966) (ReplayFast.packedGroup 6 0x20d400e801b00f6001c197817d09161e9c00789130d3619342c884a90b9201dc5db8ab10b6e28dc8c68ba080ef2d4c9238aeb03c20c840cd81fd0e2e1c7438f86d7122211044da400780f6006c002801d106a005c1b180a300ee110407486f51e0e0234003817d02ee0f9c7c18feb05ba423c441848f09360c2c7d7840116a1023600b8005106a01ec00d8363014601dc22086f51e0e05f4412824d07cd01ee00d8005003a0d4c41a80170b322284218817d110212cc66281770526413c2a6864724de12a48a185c900f62ac42db8a3711e62e8203dc07b131e2c8c6618aa080f701ec4bc8af9157e357c509407b83c2066c72b81b3149223bc5f34077976e1aec5dc401d8036001441a801700ee27a200dc1810009001e57b86bb15f1001603d86c10d72001c64e807b0d82007400d8007002e42bc3df80c30236172400285b714762e9459e8b991226105a002c01b003a1efc2e480c3215e01ec3608007011a244c00284b306e21082002c01b003a02343df823b05ea00142ae85670c9e120c283915c811b007403d86c1000e42bc06187bf0b922a0462a8b57167a31ca03dc0071a7a01ec00e8017215e046c5c2407b800e34f4129801d003642bc7c280c304760bd403d8063097e1a6431484b310724ad437a86f91e0e1cbc0468b311f023072046c9591242290203dc01d04760bd4327801b0f7e120c03d808d000a1574283408d803a42bc0038ea71662304432784df0186295c4238c1c80f708ec17f843d05ea193c3df8469119e18d434c401d8036001c00b8871003a01ec3608bb70236331c3d3819f0b221b644018af6803b005c0038253003a1b04647401d802e001c438801b186a007424589131666307c56785cf011a07c44798a58811b122c5998c35183e173c479817914b100760038017186a21c400d86d9003a2ccc2f18c1f076a2b3a00ec88f0562224200dc00700361b040df401b8fea001e003801d05b2023404880ab000e007416c865900361ae400b8bbb18c22bec6638591200d0246003801d05b20244046c08d00c502460558007003a0b6432c801b0d72005c6308afb1276066c17787b68037001c00b801d05b2006c003801d00f6023624184370b060c4203dc0171851007605583768037018c00d40078156005c08d8105000e1ae4259884e800f040c08280630156139c00e800700f6367a003c103003a041403184e7000e01ee88c880b03120bdc32b8111227a114c3388cee800f007400b811b0156150c19081050156221400b811b0a86110437c872f0de61bec38d87150dea1c7c08180630a9a3e2c0f080e90cae0a1c23683c105aa066c275826303f604ec176818f0482090c048808d00f606dc003879108fe191473e401d9662005c08d8103020a018c2a6815d003a266c5178b711556210441c8fc70fc50076082815d015622e400b811b0206018c2a6811d2232202c18a862918621a0c0a48a41157600745e5415d815622e400b811b02060414031854d0402047488c880b01de0c54314904705ce30c43418149135a2aec0a5c0e916a10526259823f10724ad437a86f90e721cbc0f0892112e104764428e931f160c8411f81e108821bd439c86830d023112082c0ab023a1ae45ad80170236040c0a48179023a216c0558d330a860c8435c86bf181a22cc20987471e0e04120a4c11d0d7202ac081885b002e046c8058179029216dc51f8b7f0826229c3a341498156047435c8b5b0156047435c8af30156047435c817905a2081c3a38f07150a3e0463b411d823a34cc0558017023605e40a485b7171e28bc555801d1705052600b811b02060524241846d159a10c40cd8e6309d6204a0a4c0ab002e046c0bc81490b6e2e3c5178b81091a2e0a0a4cb31159a02ac081885b1172078418f8887183607645e4411d815604740bc88b310f6005c08d854d0156247c7d48d9e823b02ac081885b1b3e005c08d854311723e2c0bc88b311d21c0c082cf8110f5040e00b811b0156040c08291190a9a202c18a8629023a13ec15f81490d7220245dd84b3100105265c38acf08820b540cd9040823b005c08d8105086202ac236854d08aa005c5c385ef159d041600b80ab023604dc27d81050d7222bc5dd8c611276245c57d41058156005c61c8b331826041446a8a58820b005c055813702f213ea081c7ed0fd102ae5888017023602ac08188050b3220bc0a4801b101e1a4c03b89b512f2346416289a28037271400d8c12820702ac00b811b020a16dc081814b0996018c7c287bf0a9a17245c286bf11c22df455b82cd03a5041605580170236041403180c31f0a1efc2a685c9023a1afc0ae84cb11c20b4c5788b5903a7081c479874725022fb20aec6bf002e046c031854d0da628645148a4f05a6081c3a3871f12210416055801702361c3400d81050d7e0b4c5b08c5f0a9a2be410387ef0e91041600d8c1308821bd478387310ba22962055c017023604142db8201015620142cc814915622e545d08517146d02ae00b811b020a16dc081814b068e1efc2e480ab0d7e2e9c0568f81167a1c1c5cd87250b623eac55b40ab8f7e17247c285b717062dc405680ab1f022e0438385b10e4a183c555414b970e1afc5dc4105802e05e408288050b3220bc2598149029620dc0ae81ff0dea3c1c5a98f8103a507fe42f8aeb012631420e9cc4715c2)) (q (ReplayFast.packedGroup 6 0xffa1bdc3871f590dc620390310cb10d6635e859c81b30dec24684bf09660dc406c84d6831f3c3c18d83650e8e3c1c5408b571f0231ca04bc42f031d023604b808d1885072e1ac81ca80933fa4141853f00911a7676e8ee307be36da2f7c65301f2299a2dec4d7003e1af41a044e386f61af41f643d7823a2a5219cc5ef06e20d1c26b40d981b212620f4c6450d7a16741658338812f02342718b3a811307a404b808907ae16f234dc18313d91a5e21086af08811a5600f841a86af0d2c960400f81f2003c1ab8f128d2714148d545138d26144c09a81331aa51a4e6b08e45026237aa05fcf51017d165e3dd86930b2e225a349cc4f18d51a2e07d80fd14991a2621686188d0713549404489810612242c188168ce7173c05685d4838710c40e1425586e209542d3433986360ce488583408cc707fc1734659880e107a323c5390a7e1862318c3310626230c709809d0c61191627a86bd09d918de1b881b30b4d18c617b9150873f192c1cf45dd8c6217741cf42498c8e0922318c4310525092631890ef049219dc17a88228a13142414941f9814216cc21883fc800b00140fc416f800a05ba1bec00506f9007e002801e81af001406b44ef800a13ba31ac0050dd918ce002926a8a5b0014296462d800a493a315c00521e918760028c648c230014899460f800a45b22f7c00521bd179600291168bc700145fd45d5800a258a2e9c00512f517460028a248b9f00144c845cd800a2d9a20fc005083d16ee0028cac88ef001423b4425800a1092211c005084511ce002847288f3001423c45b7800a32322d8c005164916ae0028b788b4f00145e8459d800a30122ccc005180d15c60028a7e8ab300144f54553800a2fca2a1c00516a914860028af48a2f001463c4507800a2a1a27dc005186513d60028ca089db001465144eb800a3292274c0051495139e0028a3889af001452d44cb800a2a3a262c005138d12fe00288ca8967001461e4499800a3052246c0051875122e0028ab2890300145cb4471800a2692237c005176911a60028b8888cb00145df4457800a2f0222ac00513e5114e00289b6888300144ff443d800a27ea210c00513f910760028ac08837001457f4417800a285220ac00515c510060028ada87f7001456843f9800a2bf21f6c00519050f9e0028c70878300145f4437b800a30821bbc00516950dc60028b3486d300144f04363800a2e8a1a0c00515210cce0028a9286430014657431f800a319a188c00519610c360028b68860f001458042f3a19a0e6c1e240918b2216b402f809085e3079c9198f14847321e411c42e98a6a400216cca5f0d5e297215ecc370d5e30d2158c6890d160172134cbd717a61abc5ea425d863600d212cc17f04b216041268583030e09745ac8b310d7a2d5a12ec005103a160c48682590306035c0c3825d04d20ac47c087811e0e1d1c15e8c2d058b0c7416b91fe857b30243a08c40856331d463986bd183909a613482899896303c35e8c4c84d30a241348c5685133e0478387470e0a1cdc3838725015a2f7c60b80f9051222d2134c6bd1821097612e8a8284c7294c35e8a6a84bb2a0412dc6bd14ad096624287f684ab06cc745424d8482090a125c4bd06d1090e1ae9036848321cc852422b85ea1eba103c0051931080e0ff8201800a30aa0ffc183037e1af40db41fb800a325a0dbc183036e07c60028c94836f060c0db81d9800a2eb20dbc17903b206da0e9c00503a50766002818303b2323453f87e117e60f6c48341d9800a060c646800514fe31c462988810a9a2d5457687e111e6447c5f941d3964a2fa410a8ac0836f060c0db81bf800a007c64b41b7830606b600286b31931063e25d83f882ef00148c7415d800a2b440cd8b888293001415e413b8c0e32fa09bc0052445047635e86b3152d046e1918681047e0bcc3934105800a0412088c5950b262b22082c19b1581040e0028c84815747b4968408d8baa0232054c0a10b75028e35b8a808123079c1aa883d030a079c1aa883d1e3e06f41258193041d023659b85cb165d01ee19e87d880ef028403b81e7065a084c2d3820d125a02ec1a981970d52288c8f4848f093600241fd80cb234501de1a980650bca13d2032c1e7065a3ca4186892a801f0b1400740639bc637842238dde8037019408b40178c9e3daa007c3172389001e0648000800b005c0078007000a01dc00d806300f6028c44d833280f7001403b8017000e0b84054407780ee0014197800f0036018c25f8699243e18a44898017000e01ec22080e90df21cbc490801d157901ee4f686b513e101de00b800710c9005e002800f0302018c95f8007014606b4002800f1f3a00140c080a3001e018c236854d257e001c00b84410dea3c1c03b817d00f6210450d86b1143101ee56286b1158d01de00b84410df21bcc37d871b0dea3c1c07482d5064212cc0028181001e018c95f8431000e066c66191e71cc60bc417684e909d604ec03c817d0f5605b405380d30116080a00bc00f000a060403192bf000e0952007c007002e003c451401d863e066c16a8268801f001c00280170302003c95f813713d1003e00b8007000a060438581370146153403d807708821bd4783800f254a1bf47c1801d05ba11b4968407b95f61ac457c407797761ac45dc401d98021ac45ff400f82fa0012003c005002e) (ReplayFast.packedGroup 6 0x143c34380c11b4202ec19880e70112041436d8f4305e2022c25b87fd0dea1bec783876d02c630240d0cf830306035a0b1c19f02920d740f3850f0d0e03046d080bb0662039c7a182f10116237c2c8820f034609320a5c149030e143c343835d018236840f38233033e02ec19880e70112041403883f500ea1b6c7a182f1011606c40a58c2f149e29b454a82cb096e090c31f82410346083c2c8802911be239c3b4823d0e660a520a5c149030e143c343835d018236840f38233033e02ec19880e70112041403883f504c6039c0a4818701760cc40cf835d0a1e1a1c0608da11e860bc404581e704660224082807107ea01d436d81b10296297452682cb07a20ca425c868103ce0cc412982430c7e090432781a31512083c26685910052239c11e82950e6a1bdc3b587c50e7e058c1f586cf0d21052e25c859311be1dbc37f8cc08293143c343835d018236840f38233033e02ec19880e70112041403883f50db63d0c178808b036217240f8845d09c6052c0a486bd09ad052e0f884b3215e07a20a4c1f10972052435e849882931a0426a81f10b2610641e8805f11be1e3c35e88e70ed242bc2d3823d0ee21ccc27d8343081a03fc226829c820b13dc3184101863a0c9c1fd40b9820a16aa055d0ef05250256915892081230d0c39c81df240501163e28719064e1a443a881fc804f17bc3298bda803b061c00e863f10b202e4048817d0c96195432b8181104a009c273845708e211bc24583e5069603ec29281d70e1246140e140278122007432b8655243e0be436d8f3d05ba20940c0817d017202540228859004e105c0a485d501d204040d040278972195c1f280ab060e1104275819b004d02ae32b863f0156035c2e9846d120502ae1a584b901d2205496086f50a42145c78387cd0202066c7b086a3081639c2048c82501720254022801f003a216432b82dd07f206040be86f301221abc2ca80ab08ad024619084cb175e024427a40b98ca2007204ac859030205f403282c3008a007431f864b0caa194432b83e5012a11c4237845701f614941a587090faa1a8c35785c909fe18cc24581c303ad02561f2834f0586060416a844106d60d2c25c832303021a0419685d3012a1f4437b87c519821d3c12f825703ee1a4204ac34b01ae1a8c35785c9038610f2048c4b906ad019627382d50ba9011600f885908ca00740c0842101d20b54022809500ca106c16e810080cb00741a7832d03ce151478f80c701721594794892d00ca02448004095800606ec15480950202106c19681e7055d04060f99268808b216400f84650302108416a80e9003a011415481010836066c0d04101803a0aa40dd832d03ce13dc68382ae808b007c022841b065a079c66f404590b2007c2328181084203a40f982dd0089032e25e801e803b0b7400e402784464b0200ec02710b2061c00f801d019611945d786af0952115a065c01d030e007c0c0817d004e216427f80cb087a12a434b40cb86aa032c2dd862d099618cc25c881523ce1bd411e82ed1e0e0aec66b80f309ea473c1f98320819703a41aa80450a961abc35392d1060d011620d82d524d24b4200ec187003e06040be802710fe06f40dd835510b213fc353836b08b20bdc18a82f90576414c07980cb0192031c30a85910202070c1278629003a1194273845709721c048e7401d803e007421085d5088212e469a834b116e48ea00ec04501d2140418888151e4a0072080c0d7008a075c16a819b1b3239cc049831e804f0d5442c818109fe0dac0be818705ee0cbc15c82bb046203cc08080d7034e17842a58045004e3ebc0a581d789ce120422b82291a71052e0a580d6804f21641aa84ff02fa061c1b5832f05ee0aec0c0822d057208c408081a70a96009c15990f91a25009e01380810a55009e07980d70bc2011401382d508ca166c240402781e6035c2f080450be6075c3058026808b106c20b848b060e3d741a58ece804f009c8db80451d3a14b474c41d7886e18620d3c18101ae061c0be81d7034e06a41858f851e35075e2e1861d0dca14ac1dd83b101a2033425182d525a21a74200410186aa0dac17b82b910b213fc0de82310a1611b421885e10be60f6c17e82fb030e05f42d286c90af20a442c186231fea1394080829b084a0f243bd80071e5e00dc74c81d71d610f9e20383e6849f22ec12781168a170dac17b82b9065e061c0be81810a16152e823903d0ced142e07787051f0a3fd4251850b0a961bf2285c2d50296106c20b8521097203a42858e19088e383a251c48b06c61bb42a5852b1cd2375475f80d1019a101c25147059ea21bf41fc814b08ca2ebc35784568dfb11c421085d30f4210f2379c69708791bb62328595175d0fe620d83f90d5e0c1a372cea31cd2075c76a46db86aa4192116c22d2011089e1aa822685d712cc16b85bb07da1b6c1a08f170dca17348ba8f8105d63c1c3a391fe8dcb42bc12e84ec8db71afc2dd46d987be1ee480784248dab16243ad85f08da736b46c781271b251b060748bae82ef05dc1fd46bf8d721aee0be82008d731af40df429986760a6235ac4d908fa1f7a1b3c36706360b5c01a84b71002420451a4367866e0d9c78846b18d6e2a62356c6af183506d604681b48d57390c6bd812b1dbd1aa664386b3191116e65d786b7135512fe24283cc86f716e41bd448d8b1a)))) (q (q (q (ReplayFast.packedGroup 6 0xfec24c80a104550426002801f06b2169a075c1190c5638ea073c1190c5638f2067cff51fee08ca05cc6bd00ef00141004017800a005c35e820080cb10ac80040178be6007c0028f170d7e30bc00b807700ca01ec2e6853103d210ec2ce406581721a5435f801f00ca0d0205cc5f3000a007c78b8077002e0d7487780b90b3a3ecc32886e904c204f443140b9800a17cc00f86bf1e2e30bc857828703d101de2f9801f000a0bac32440178be61afc00f8341000a3c5c6178465002e192403b90af1f0a1734007859c80ef00142f986bf002e007c2328c2f0c920b4c18b8341006a191200bc5f3003e11940028f17185e07fc8578f850f7e08ec42680170b9a167409b855d05ea18a4682845b04ca1a540cc85ea800b007c0fd800500530d4c35f8cd5106a0604014847101ae02e4067862b0232450c03b85d324aa4982067c01d021102e62f981810d7e00a42ea8471106a1ef431581190172174c2ca819b24bd02e60c087bd08a60b1c41a8455003e039c0ee85ce805307642f98181106a0d4c34386bf003e042c00e8d090c5604640868fe7038a44fc86e8015001203ac05c832d03ce01dc7a18a23019e00a48fa820f23d20f22014c02904a2400205cc6bf24aa043c264811f1abe02e208fc0e91bc9043e1be8e24821b17cc0c088350d7e042c00e81190c56007c073810d06fa03a4712903f1bd1043616a84c90219039e2a28077018e039a086c4b9102a357c76786f505da3c1c8f381690f5a02e2085c181106a0d4c35f81090c5604648a1810b0ba216c42648d5e821738ac0d983c109d213541a38ece82133ecc3de8f67110501961f6918d0b9900162f986bf003e060434b8109003a487c3d882dd065a0fe42f680051d4a0b54032889f11e60d8a084c10b05c2007c0c086970d7e042418885990666115c074834301f234d4961410b8be6007c0c0869702121664167810b09fe17b40028ea4821717cc00f81810d2e042408583f882131afc00f86af021216741a085cd126a0d3c66284648217060435f801f06221664199859501f20b3c25c8e311d46330c796841108ae242c3e041098d7e007c357859d1a7e0d02073c1e7069e0cb4794801d05e22514870407186aa060c00682db048a21b40738d9b0c96093c03882b881cf0c2408f81910afa1a2205ec3e30421003600680bd06b645fc085810f02fe441c35f81f1086e11fc2c180e7007212ba04ac853012a491414b40e7886e034c04084ae801b05fc35f81f1086e05fc00f81fb01ce02f40bf800d07ea06b2073c17f0d75027e142809f00490036006810d0eea05540bf86bf03e205e4084858302fa007c05e835b079203c4040828503da1d1406b823301ce067c15381631c1e36f41f38e1082ab05fc35f81f102aa02f41dc80d31b061b220aac155001b05e4006874502fa05fc00f861101ce058c1738dfa82ab05fc35f81f10b0605540de90e302fe1afc0f8858302aa0a9c15a867b037a0adc142814a82ab05fc35f81f106b614546a785df03da438c15b40e786b602f435f81f102f205cc07382f90fd6469c11985db05b609c4140880d056a04340aa8d490ced05ce122877881cf02f41ad81551f2e05cc8d3830f01cd05ce16d827120f1039e0aa835b062607b40b986bf03e20fa40bc80bd001a07dc07384430d92013414141f7886e07dc069891d10ba0a0a0fbc583086e3f8c36483f70416226486641ef9e6603ba0ebc5a10bb218520e1cd1905de0db20ddc5b30d11069e24890108347136442841458d1a06fc0a28d30834305fc00f4145828a007a0cfc2d705aa11a20b1c55902b303a40ec414b869243320a2c145090a160c0a585a90b5e056431783bf16c505660a2848502b203242c18587097a1a6433a867f05ea0be42b28f730466250a0acc14b0b06051424286b5079a0f3c80d8009219d052e2c18619028b10e400f4105a046007a00cc2a700e200640e240e787b216340f7401981ce00647e191c681cf00647e182a7028a3dcc7b880e71c8e13642708105022b0b840c44105803e141428888fc81cf0514153807101c2045400c8f710a0a08243da8fc3122a2d340ac8285071500667fa8fc3079a3f0c1538071028a0c1489f8209023246840ab80e1003205fc1e286bf003e07c43f58613061e1d6c0b9829a81771af40f8404589721bdc022874f19821644072808b22020ff2044c06f203501ee0a48187033e02ec073814b0512052c0a481870a1e1a1c1ae80c11b42079c119819f01760cc40738089020a01c41fa86db1e860bc404584b702c630bc03d8bed06360b2c4784163829605240c3850f0d0e0d740608da103ce08cc0cf80bb0662039c044810500e20fd436d8f4305e2022c0b18cc10dea1af47838a5517963ffc8578c1e82c72fac53b8cc10dea3c1c8578fff18f5052e0a4850f0d0e0d740608da103ce067c05d833101ce022408286db1e860bc4045814b09aa058c25c81a119821bec3b6886b19821bd47838bf51f061a6a0d0c0bb0292061c0f3868706ba067c19880e70a1e03046d08089020a1b6c7a182f10116052c0b181a31792135466081a10de9068e35e8c5482c7052c26a8149030e143c343835d018236840f38233033e02ec19880e70112041403883f50db630bc03d831b02c62f8416583650e8e068678381a082c7052c0cf8149030e30bc26a835d03ce) (ReplayFast.packedGroup 6 0xeb473083b702aa397a0e9c5550ab639ac10b8e5682ab17cc0aa81d31cd2155425841d38be6055473486071cd610142118f951ec90716152826c838319dc2c290ec835b2f4c07c8a5c834b1acc35b8c9a820f069415e86b7020d0696655883b1871065e3b0901904163cd206ec0dd198a0b8417f910f0d9216842c18437032319fc33e81910c2d03760c0832d198a0c0482c8187037e0b8417f833712961a84412845d0d920f7406e859101ae17240cb827f0cee039431f828d0c561d3c37a8f070f9a069435191cf099e141a0cbc4b9032718a419486910f863c1c05182c10aa5037633686670aee09fc8e9819301ba43ca08fcd31090a20a41bc8589032213c207ec4850fb9028e2b88197014615c44868a47035a295c0e28a1101fa28d42b88183023e257a07ec1370381028e54280fd0145071600581c1950603f454081ad04b503f60d68a57028a2a0c07e86b3150906b60c3857081fb15c407e8a11035a065e0c38a5681fb15c469b84db0872075c0e080fd121a003c0c1863b032e291c70e8119051507062b8818714ae34dc510833b20de2a0c25c8a35030620044af40fd8ae234dc51084db121a003c0c18151148e387453e895f036603f471541ad8ae234dc510814515061b0c40e8a64834b13ac199830d24ce11020cfc2010ae200d42db40ff81fe3c2c2094199840e1acc10041918c42079208dc3310425033e7af80ce81530d0c08d403d815200f20b9c4290afd057625a886a82ab00b4296400781a2001a0a4c60705d104f60bf86be826f420400f412986ba171a092c00906e5047e16681f480230ac4008410f8d5e2f5a083c83b194d005600a81a481072a240078bfd021e30d2007c00f0c9e0964321890d023e20d40c182e6801f42bc0df8107001e0434241811f0c9e15342c187bf047619d417a83010106477c2d686090ddd003e00780c30ae1003e2a18107024a047c0868f850a9a035c0078f811e0e1d1c162400f86c6003c1e04125906a0802083c1250906041c327810d0b0619f433a808308d6419a092cf85023e20d4173810d023e209c0e0836e823f0d8408f412386ca1d1c783871f0246105c27489110ba1048e0e981230b9e440c1bb41239f02244420a411f823e043200bc0170d55047e327847d023e096413b411f88fa137c3ee823b06020bd417f847d0ee642bc4719081121a137c08f828304f618e433790011c3a3c04833812320a2180c068814082473a2c76a81cd1cd1047e23e864f023e096433e411f84ea096433a410f821e0b340b2818e821f0c6c16690af006a323a086c00503e1042e1d48449088e390205cce350752112c761407780ee042a03ac56f00ea21d203bc0770a25002e0058435003d019603280b88217144c6a681270256355a084c8c7026a04a471c4017802e04d466740d98246036409381311ac503ae06583350d31039e0c3801e81b3386c6f6812b1ab1002e065801f066a430483989131e6205fc06c92a31b061974005916681b3007c19a80cb01b221a4839866f079e007c35a906f210241cc489818301de0cd406580d910d219bc0c38b631fea0b9c27c80c90a1a0a3c0738e011c0a37dc6dd87a31c11039e00f9081030603640c382e7019214340bf891301ae1ad439184c706ce0afa06cc01f1226092c2bd80d88017002c004907501a5036606c856b0efd03662428cb880cb019474e40b99dc217f47744077824a04b40948d5a80cb17ec75240179b0204b46b140058be6007c00286b9185e039c1fd859502021a0478b80651f66042405c8343002e01dc06c835d1a120b8c870846902ba077c22840d9802e17cc00f800500ca3c5c03b92bd0cd23ecc3df86bf023218ac06c40e780ee17cc00f80051e2e01947d9835d1a12079c87040778be6007c0028f1700ca1efc00b80770c920b8c10140778be6007c0028f1700ca3ecc3df86bf02420464315807701b338fc2fc8e3a8173001435f85bc80ef17cc00f80051e2e01947d987bf0d7e04843158119209a0bac71586bd0c6d019600b85f3003e001478b80650cde19a42ae8077215e3e1411d8cf105fe0bd418088bb0172036432482eb0d7a18dc746868f1d16233417440d985c61d7465f40b98be6007c0028f1700ee3e1408490af19e201942e480171a8e02e461782eb0bca173434a864919ee3a2c0f0831905c61cec37640b98be6007c0028f1700ee42bc0328d4719e208ec7c286bd0216095203bc0170be6007c00286bf021a01dc00b800504060b9a03bc0050be6005c00f8f170d7e0b6c17181510c9218ac17586bd00ee052483686371c5501de00285f3003e005c171864905d61af416d80650d7e351c1fd859501cd019600285f3002e007c35f80b900ca0b8c32482eb0d7a01dc06c85ff01d5036600b80650be61afc00f800501720b8c32482eb0d7a01dc0a8810909ae03e478b80e701d6181471b84750856052406c4077800a17cc00f8f17215e33c431b80050be61afc00f8e890c0a3a1421580d880cb02e400285f3002e007c78b82e700ee043c35e84fb215e193c67984830c6e0192087c0770172005c00282e70be6007c78b84ed215e193c67984830bca019633a8e890c0a17fc74280651d1501de05c8017000a11143318076817300142f98017003e0b7c32480b905d5043616f861b0c91019629e80648217001435e85950b26)) (q (ReplayFast.packedGroup 6 0x39e0748bb081b7123c248847d20f502ee100800f01760434842853103fd02ee7e7818880e309f403840a9821a036c22980a90ba60da422a80bb0b9e001410d85d506a2331428184708177036c229834f198a11c411f8455000a190405485d3017610841938369099a00342ea862b07ba172478287432132029c90740db81761084054836901b61ec40be85d50972174c1938f810e061bdc0b1815e81b700742e740bb81ae4afc08640ab8d3e00a2054c10d007a035a022c029008a03143a54045830e07c2014c007000a207406b4005808a001c01485d30156001423885cf003e10840f085d5001e11541b486730152114c4498fb2800b173c2ea800f08aa00140f884a506d20464229862b0ce6370c84d85be8157035c440810c8053001c06b8913084200a417a830106a6131482c80ba8053035c03881f112261084014864880e307e467f88dd086202ac8f44045800e05fc06b835f0d7e07c410e88dd08621422003c00712d205fc220400781ae001c4c08441097610bc0508045140616cc96e81bb07fe15741e988a50be1011606d89cd000e260406b89130f3d001e06b844100e2280c06d80c5129a27e44e6833d09a2001c4cb831901fe26f421681e1140a1a040f9816513ce3cac4778215015a1c0c38385c905860b443658725135608f4110804503620bd41cf82b880e3001c0738996800f036c4e680c5140a0c6419e844101ae1af4501800706ca0b4416589ab00e226f2003c0d70882036c4e680c5140a0cf435e8a03085e25344fc89e709aa12e40f987470e923c1c37b816d1ffe33f405389bd011601c406989ab24de066c00340e7a31a279a06dc1870881031e17a8fd8818b007c06b8137028a244c90581a9018e061c06282e7121a16e406b8913028a036c043897c81b7021c3c540c781ce035c9058137122606a40a280c501b6207406340db975e189c4be40c781ae482c09b89130352009435b8981033626aa062c971010e266a05ec5a32045021e0cd802480fb1acc2cc405589b211f49584053817a0ff2020c0411bc1014640c87f90896111c726404f84b212fa020cddf08923712016c00b128900ae29a92c8804b03446b3802b1cba00940ed8e66804b03446b380251c4a01440628e6502560104737901509de398423b83a50f1a397c370802d00f901062af80c51cca03446b380251c4a04ac2c186611cda07940868e5f04b20ecc1d28e63034e39842a88143089227d42fe86031cd63d44734402b804a38940208df101a2359c0158051018a3994095804f08f101060688d67018a39940298e67008239840128e25025611e43c48f2f1f9a397c1d0814701ae156425d80d1018a13e403a906680a7010473080d11ace009471280c51cca04ac1d28e5f03ca40b2027c1df0f1901060688d67004a389402880c51cca04ac22484ef08ee39bc3c38f91072a153c3348e66804b03446b380c51cca009409a80411cb900960688d67004a39840a180c5039e0f1c21580d6808301040128e6103a6399c0628e65088e405a020c0251cc2074c7338fc31cae156c0688d6700aa03140a78e64804b031473280d11ace073c72f81d31cce1d3467580730756398c0278121026204d46f88e5d004a365c1ef8052804b036c0208519004a021c13681c502e1014e06880c5039e074c73383ab00e608140688d67018a39940e78e5f005a031a027c0c51cca03446b381cf1cbe074c73383ab00e600b402781dd00f9013e0688d6703a6399c0298e57039e03147328e5f0756398c0278d9707be00b47fa80c7888a07a2027c1cf1cbe07b40688d67005a01f402780c71b8d07b60628e650dbe1e0c23c41dd8dbe1e0c23b84450409073e0e98e6701a2359c1d28e6103ba395c0e78e5d202e03446b38143018a39940f684ee83bb074c73383a51cc203446b380c51cca07d47a581dc83a703446b380c51cca15cc0e9906703b63d2c0fa8e5d1cde1ed42778e6083eb03446b380c51cca04840f6c131008637c20e9c0d11ace03142b9906703b6204472e414f83da0e52068c14f074e39841dd8e670a9e074c0628e6501a207b63b1878308e503460e980d11cc60e3c20380c91b8d053e0a78e5e83d30e04239414f83a6034473180c9019a371c6cb83df03d2075c73083b1029d075e02d840703ae0e420f4c0d11cc61bac36c8e610762399a0e9c445000d050e0628e6503da074c2248e251e96395c0e781431cb9074e0f48e5f00aa04840628e6503ea0ecc23b81d31cc507d60628e651cce153c23b90250729074e3c38f91072a0e440e984071b8d07b609080c503ba39920f4c121018a39940ee80c5071a01e41bf83cb024239943308e6d03cb3f14793847883bf1b8403e41dd89de39ba062c0c502ab10d421b810c829f181473340c5890a031473083af1ace0554733906703b6334c7f38e5d003a00340a78188818b07740aa838d0792001c0ee8155071a0f242228e5f1cc6399c0628dc700b63efc78140c5888a0554733854f018a365c3dc8fbf0ea601847c88e57071e085c2028e6a83bb055473383b91ace07740ed8e5c83bb121c1dc8d670746398402a81551cce153c731866b08fe19c473781dd1cda149c30285750f4a3e441ca844f1c4a1e4c83341dd9cc6371c31a80d30c02360c734415582aa0f0c6b3415582aa0ef473141d79f2a107a0aac485021a) (ReplayFast.packedGroup 6 0x5da04fc091036e01bc04581bb0936044c1d380dd0186046421b817300f2160c0a2808f019201fc1ee81230b920b0c04f81d10051027e06184c303e202e47dd8565013e02d407281f3185e29c437841f3863600d405141f198520c6c421836503e21d1c63f8a8d0d0630020f8c31b10860d943a386b31e0e2a2c7c18bfe80df022c2c18091086e0f3406983dd03e201bc0db901a83e302442c18437079a0f3c0a286c907ba191c15983be83db11cc7938ffa83d7160c21b8ce307b907a650d86b3141507961088d9d1a5907860f5811a832b02440ca41df9de63bb42248e5083bb1b0407386bd107104163458bfd01f22a22075c0eb1fda0412052c0a5020d07663598a6e83ab075430286031da907560ec81d4814b029407d801e83b7043408080ba83b305542ff8ec683ab055476441d183aa1acc4b381d113ed07564ac89c508c626b20e9c10d0361074623189ba81ef02c488980ba81eb3f0c33481a2815f02bc07a80f70e2102be0c686cd0d8e1c4c37381b901f202ba0e7c1d3039e07420e9c1cf1da907462fc8ed8839f17d42ff8ed683932b3435b8af2838f0cfc3598d19160507160e286bd0d6e322a0e2cc2f0d5e309a0e0c15918a906fe3d4857482b3056435e86ac825310948078036800b04a400241118222001206dc0db000905960b28004826b04d400240fd81fa00120cbc197000906ee7298004809f013c002411f823e001205ec0bd0009015602a800480eb01d400241b7929a00120d9cf35000906c63ee8004835306ec00241a7834e00120d1c1a30009068635a8004833f0dec002419b84b200120cac7df0009064e1258004812f025c0024189905200120c3c4330009060e40e800483031f3c002417fa06e00120bbc8fb000905d6486800482df0a3c00241638b0e001209dc5f7000904ae9628004823b33d400241158fae0012089cf370009043626c8004820311ec00240dd83060012062c4db0009030e26e8004817f109c00240bb89f20012058c4bb000902b60558044805b00b41c140ab800a061c2f980c5014902a606680050ad212ec058848d00b902963a5802881231214002408f830e001203ec0050976157405f40718b820012034c17f0009019e7018e0d088e37fa01ec0692035007e08e812a803b08d40448232802b03240e84013821238c2002c005021900260128d4b039207546b540058012001403882e309110016002801d001e216c03e40098312001621b800507ba060400e80ab0b92007c0548009037e18ac00982c305c2030c307803d002a141c23789350bc5005605584cf002a13a476785aa802b06cc00a403d81560ccc22b83e51d9d00563e991b08027060400f80090152004c06e832b198a0bfc2c184370c3207042c880ba80270074004906d086e004c196836b060204ec08086188027060400f80a90012007483685c90122100a004c181003e02a400e882505ba1ec41b7834d243e0b7401e86550f6220940c084370f2a019c8a782b50026002400a80d300ee129c052403d85ee0b247b382b8803f007400f834d243e0b7432b82f705920ae40898794803f172436485890c0e007c01e82e1016d007e3648589003e023c06e82e1198a17143ad85411a21023e0c080d70d9217240569091011d040624e91fb03a102b6364828d0c0e349c0df832909721b240c080d70b2218a434887c30f923c1c36b80ac812340f4047403d830211b401e808f08e2021c2e9408f803a023c08a8307083a24d4245408f810e227c2d58685011d0076364801d086e04040ca818102c602a422e809105aa07620b1c16f0586024600e8553003a10dc080819508ba06040b181bf0e9e1bd47838559011e0ca41a78681015608fc04880a282df007421b8101032a0d3c7ad82f91056162430380b788fe02dc260401da10a00740ca410382ea191c40d40bb837e12e40558192815b2054047c0ab08ae16ac89c84e680fb06fc100807d01561acc199407d821a10dc1008189037e007c03e86b302060c34056816f0596372c17180bb011e05dc31d861f07ba1b247dc83be8333195c3214189815606220cac199037d064671b86051c7505f63578acd02f3002c61741718a7e19720b6cfe9042214fc800415998321adc6364153a3c21a42094c42709760eec1e184f9019a126c79b41239c2a064208ac17d082d030e2d8889f061a05f449a85d0815702ac35f81f0815702ac061817d0331030e0d081fa8177115c3598468815710dc002c6c90176129405580bb000a030c12485dd02a5030e05d8cd50c22040406140ab817602ac1718114820304a42c5865a818702ac19c8005037e04041008e9f024502ee05580bb0312413c05d800f01de058c055862b023237a205dc00f00e317cc0db81810401001603880bb01861844055800f037e01c434f80050186080418e819e818701c434f8005015602ec00781190c560d4c66280ef02b237a2038c00f0302080c03889088177209405d40ab82fa08040be80bb001a40e40bc80c3015606fc194863f0b6e150c14c85528217334c0e340b9821602e203ec07d0b4d0596242867e80c301841cb416182c22bc40498c56828f1af43578ad7032a306a0a1c317006904d624283c682630b545c2411d823a1ac41eb412b85b22982090c6a91845044626c8fe71c8e154207fcc2f02222b4c2ca85d718a9))) (q (q (ReplayFast.packedGroup 6 0x82c02f811309420f5404883cf029a40ec07891fb00d2091c0718d3b054a0462063c0bf018d014e05f8053012e01742a080c7844a024406340538162014a04bc0bf016215841d2853b00ba014e1e98eff041606ca00ac0bf01d2014c00a88ed012e126c0d840eb8db23a62029c76110660f3a00ac0bf0142014c0cf88cd077e15bc00a823681d30ebc0808816812f02fc0cb83a7012d00ee0ab82e50075031e06683ce804f009c0638c10804f001c62a80dd02aa05d401340c781ba035c063800710ee3152073c0910301039604780d981ba05540038c55038205d400780278336035c09e802702320642067c67d0c9a052a063c2d3028502de0f18019129102d62888f3c813f3aac2248e32813b02742fe86051dad027676385f91d9500464a280110b8501b664f8c9d0d7a30c200fcc2715ae310c1da8c1a802f160c04780171fda037406b801f019604dc07581ef0cde01b403bc2d7026101b6751815525aa1b046fd401f81ba035c00b808f0b06066c0e0801f0b2e03fc35986b705ae027a00fc19b0b06023c0e08069003e005c03b806d067a027404f86b703862c1a04fc1c71965027635e86b31a322c12036c08f185e20fc03640778122160c0cd808f00d2007c06e80d7002e3fb416b8c2f1da204cc096874f0dea3c1c8e7806d828e310a00bc5830336005c2f64029998230ba00bc0910aba064c2c1809f00520e340a4808f033605542e4800d03ce037406b80170cd2069c03b80ef23ea0bd418a80cf021a076c23380f5095a03cc11980a7003e0774036815f0dea3c1c6a2816909aa309a036c33d02ce01b43818baf0dee4ad203bc091002e19a42ae81930b06027c014830303ce00341c68149011e066c2e48f01023609bc7ee808b066e03740aa801f00da315409084d500ee05ac38186f70ffa30b203bc0f303460292023c3d109aa011c206406d81ba035c0aa81c502b20f4420c84d501b2103407980478fce1dda00bc0dd01ae0034048855d0326160c04f802902921604158808f03360554023809d00de01b403b8745002e007c0848e3101f202d40e2841902b102d60d68d01181101de06e894901ad01be0778948808f079c2ae81930122160c0cd8581042201bc6ce80471e3a01dc31e84610cf1027e2ae81930292160c0cd8081019a157410881e519da07842f44095811e160c0cd8087812202e4083406f82aa034c108811b011247a409a40298122055409a88f9013a05b2003c437000e061c09c800f0b06024436490e30f664332003c06f0d92164402f83dd00d2001c04a84370122069c0a280dd05860b6c04f86290a7a199401481b700aa076c0d180d71f46125425681eb01e6079c14f8315010e02d4073815f0dea1be4783872f016e099c1768800816f28f48e78bc6816b1acc0638691175228fc3e184d5067a1f1a043cc2f10720fc43484029813e18a400382db0d92164404a81450052021c05a8c2f171e0ca406340b5810e00a404f86650d9218a400382db05861644034831b016e28fc5dd80b5254212e438040b786361b242c88069028a03940638a9909a20cf405b40e59956031e25c8152810f00a4364809f0c52001c16d859100d202540a280870d663244003806905860b6c364809f0052051404a85910c52021c35980b5067e199426780b70145030e03480a2816f03a41ee80070b06024421b80fb2582461c256807901760f3403a81eb0112117c11340b5828a2ec2043cc2f09720ca434887c30f923c1c36b8815170e14945174029800e0b6c04a814501ba035c014854d08da270c35989a9010e25fa04fc007086e160c70a809102ee195c081409585ba01be36481890a7a047a003c437000e076c256849301ba06dc06b806f0b060514048808f0d9201a41ee8e150b9202dc16180b50a0a14fc29e85410c760f3c17981770daa01e406480811ee6033431f80c705ce147c46488c501ca025461780c3013e492c05140c394c22f5c1a180c31061025648280950246030c8c380f9158e34645f140c3823a030a091ca1b1a3229ba08ec4d502c22fba061ca9909aa322a04ac6b3012a1a8c3f284d314f102d61ee86c9036e05140918fa2812b4aac3e8400780de051406e806907ba172404a84c3016a030c0038c9f120a330437a8f07023a30047c18a8c823b335c05140b587ba1724034808f028a30bc6188173013d02560348091023a025405a40c38d6606a45fb406f80de01a404ac14507ba17240618123012a327c0d4c0a308c6324204ac12301860f742e4808f012a1acc0b9c0a308c630a204ac08f097230c44828123018602540514123812210dc1ba85831c2a0f74364808f034e0374146817700e2159c7774095992603742c181a901ae03e404a831d0d921644048843707ba4a8438187c50d2218a40bb91271766189419880491035030e047814517ee2fe404fc6b3179901be04584370122069c2c1814501ba01bc03c809f01ae01a404786c90192020405a83dd1c2a044420881db1f461b5405b80c7092612b429e851f05860b9c0788d6d01ca030c09181bb02e630bc4918ac48377024c563417381261acc55d412397922f8c3598be08187030c091816103b2294a0b0c0f90de1048e536924b18d9030e0618c2f0636058404986f514321a0c57340c381261bc407c81e8816b051436483dd0eb60acc7d1865f0a7a) (ReplayFast.packedGroup 6 0xf6c0aa80c9000206c406280cd222600540068069011e03740048003000e02b478e801700ae373c015401781ba05540568f1d00ae1024015401582aa17cc302809d1d7a374c7a885490029001600080c9000a005c3028ebd080e374a00bc02d0016001c00b8c54805b055400083c5000e039406680171fd205c4108401781262bba002c15500020f140668007000a076c0658fe902e203940ea821101262b92002c15500020f1400380dd01ae0554034808f0012015c0ea809d0a7e1624016900102c6179a000c155019202040478005008200c402a83df01b2032c29b800b002e076c0d58001025200dc2fe87571d82375c3be865880ab010406e800501920334034808f0012017c02e80551b49017e02f8d89080a005c6c5405f880e102400b8db880bb037406b800900ae17f400b8db280af001c6118a7704ba31ea018c3bb019a3abc02b80311b4d015e06e80091d3100c602a8041000a0eec0aa80c9010201fc06e805d1fba3e1c00080ed01aa3734018805b00ae3922018c0850062062c36887671d56027c801405d80aa037406b806900ba37f40938e3280bb037406b811702323f0c15580d500ba376c6df8ddd088e019a02ec0851d5637f47408eb700b6101c017818d088e3aec0304041877605547568155019a36ac06e800501ae05540648069001200cc02f805d1bc237640208dc1024e371408c82ab00c6019e0a882be808303740048155019201746ec8de1010200cc02f8fdd1f0e0004020853303d90176019805f02aa017475c405f82aa069c06e8009088a01c402a8edf0cc23b9429781ec80bb055406e80091d3a0554034808f01ba017408c82e7000e04dc0cd866900a2041a02ec07f02aa0324002805f010a00cc09d805d00ce35044228f7305460004028818b002e016c0aa819d01e2035436386e70ebe02cc1ca840b0aae3bf2033c0850066037406b81551d0a016c0aa855b015e38da02fc1550432211400b821e80bb0a1c02d8155019201a403f80dd022e3f0c15282ab01aa05fc02f806700ba086410f80070bd9019e2ad85571d29017e79786c709fa3fea02ec70f0ebe06e41ca8e91088e3a5202ac155034e19a4038404b878e012c3b0851b11f1014e04e86d8808b3dcc0d18ff4807f159c79e800f0db900ee06e80ad01ae004430b4021816a000a00ac05b06e1004600683cf007a0f12004c007001200440568013011e0b5c617883f1861004e0aa80910586060c0cd80cf02c90046056808f026e01da004c155034205540868007001e0b0c0478091034e06c405682d7059e30bc00880090026195c02a867904f2066432b8091002e21fc1d881b480270b3c16b810f00e50026004849d07620154134401182aa0244034810d0176125c24981a7036202b4088810b0332195c06d8055037a160400b8679055a0ec4037835522be09c443c80110b1d000e01080030122005405f83c7079a22fc00380dd015a01a40c18389011e02c40ed803b007e04dc05280131f0e02da01fc0dd0006001c04880bf004202b407780b6807719bc3348fc3017a0252010c0030122005405f83c7079a14e42bd80210ec222fc00380dd015a01a40c18389011e02c4004866f0cd202f40ed8087020e3e1c0a881dd00cd00860508020803703140d8400380d2001c0aa8005003602740aa8003012202c40b780ba80370374006801502aa001404883c5070e000c022807f007600fc08c801b00d603840478053030617b2029c0b10056014c34380c509560f4c0e54053811a0b5c0c7403f802a000c0068091191e02e431f80a318e62d5c0c19183193900ae7658ed71d8218d46eb400d8122074a001c007050a00340478053002a0374015815501920ee41c380f1000608dc02e913f007e15b402f843f0221017e056811900be0414718807385ae0b3c5e9405f8172019416b82cf179d00fe06480dd0056014c0478003046e0e1c02e913f0772033401f81551ee60b9c03982f50602017c6be867480bf04dc106805e80e704dc11b913f07723d0c02fc69301ed017611b83551095000e03f803b050a03c40298387077200540588003021a10fc862886100e1000e029838702aa02a4029828501e20374006805f02320d5400180df027e01741dc80ad011e0054015815507b60ae4161807300ce028c28e825d0e45000e00191e901821d82039c0c900e5017e064808f00a60ee400a805d01720e1c130802b02aa0f6c02f822f00e61d84005810680bf014c1dc8015017205541c3802b07b6017c11981e70ec201ce068814119c2075c75e81cd1d05017e0aa80a880bb014c1c3826102aa02c42b2805d1ea20f4c6c8405382aa00540158091078900e602f8eb0805705541dd802b0072032411b84f30ac60d5411c4039830a098403e401580e600e40298015074601d41d3906680e700e4089849b01f9017e0e68e8080a70e9408983d3117d00e6048801500be033405f80b1079e00e41c383ef0132014c7fa906680bf0e942b080bf0162017c02e8eff0b3e01ca03ac075036101ce1d683a5076202fc05881db040a01cc06e80ad23aa078a02fc3ad074a02fc29a812a80a704348e3839b056222f200ac0530ec202840298761070e02fc0108399073a0052010c0b100ba233496b401580a6025c00a83a31e7e008433a4053812e005405f80530a0a0e647c480c70b22)) (q (ReplayFast.packedGroup 5 0x540038c2d186205f400a808f000a00346144005864a01a40518015011e30c41a5800519ae1c0c37b80b101ba055405d9113011600a40ad8cc7107100560038005016203740aa831b0012076c05d80c5018600d40bd8c8e80230c6406e80090069000e000800302aa35c2001c015000601e406e815501220f341e381a70a7201a400b801100320a9415582a100e20c2c08a80bb0046127c0aa804d0095005e0aa80790122000c71b815500d2037408c8f2d001a23e200ac005000601e406e8155002e0f1c00a80091c85005608080dd00d20c2c7c381550029005e00180dd02aa004402180159d3a05540978e008023055471b400381ba000c079807902aa0244672400581ba000e00380ac800302440018001074e0ec403f8155019a023c00280110c2e027462a800d004100461d383b1002200f40d080d8800b05547638daf07be3ac2001c15500fe03340648001002a00b41d380030c0a01a41d8803b002e001436c802500223abc6fe81271c66117c05d80cb01ca0f840158eb2804b055430b8032800b03746d386d31b1e00141c98db4802f055406680c9000200540168003074e0ec400b8025005e185c0198053006100ce11b8e811b9a1e8c75a402f82aa03340008015005a0e9c00b802500060ec4008803d03b6032c072802f006307346d1402f87be00e2016c7b5008900ae003803e802b000c3028001074e033406e800901d63692001c15501ba002474e800102aa000c0228014802f09cc7f040158006055400083b1074e00ec00a8fe104e6050200ac1551c6e3b140938e00800700041d3815501920334034808101ba3e1c00c8003002a063402c8ead1d8a36ac7008529070a00cc042875303da1b1422280d5068900560aa8e84800b11847eb400382aa3742000c1550192000c6e8800302aa00041e280c900d2020403f81a701ba00240028ee1002e398c2a391e9022a076c0a88014802f00040018155000a03740048ee1002e006466e40178002000c0aa800501ba00247708eed03be005c33a8f7319b9005e02d8ef30cca3bec2ab814e800b000c0aa8ec50006055475c815500020f14040805b0a9e001422281db072a04543d987650a4607540df400580b600140018155002e00ac016882d0a9e053a016c54f00b602140aa8069010201fc06e8f87022e046406a82ab1d9a3a147008447031a00bc455402b81ba00240aa8e9c802f00040aa801700323d2c33e401780b6000c0aa80dd00123a742a7800302aa3dcc028814e802b37bc8f4876104d63fa4071809a800b000c0aa80cd1b55000e06680c90006361c06680031b52033400080031b5e181431a4003800a) (q (ReplayFast.packedGroup 4 0x1bd437d87710eda103c46b815c802f03740478b3100f620e2009c00d0012023c0078c1e801b00240478c2d011e055400981db019600346174013800a023c6098c1f18720ed43578179159d003604786af18610026004800f02aa0684006808f0d6e01b2008c00501c9002606e80090026003404786b700da030c19e8005001604dc0088c611a322bea008c0c3067a037400280d700222b743068ab8802705d4006808f02aa02440cd80130032019400b866280330554000819b009e0f3c04480d31b06075200bc001001a031400281551ea61a9417f82f50122066c0098065079e073c3328048802b03140aa8194801b0054007800d193900560068c9d01ba002418d80c3000a035c047806902ea00d4041400d82aa00540d0800c802b001462a84b701860cf406e80d7191e4b045d78137001b1acc64d4005802a023c0028c2f000e20fc00a80b1011e05540738c30800b00340aa809101ba00142d780ad0b6a002c00a808f159a04dc39180ef170a000409281af24e1005600a800502aa005c2d781a1191e005c00a80050b5e03740568137175e0b4c18d80350185005e0c1808f000e06940364015802a005c005818301ba02ac03480a30022023c0e4401781621af40aa86b701ce327a00ac0b102aa1adc0ed80e719250016048801b011e) (ReplayFast.packedGroup 3 0x1c0478009185a000400280c300161114004808f0006009c5c0813702b1000e004800b0002003406e800501ae030c07d8445011e1e041e8841900060e347fa86e3014e003c00f8b3b03ce08dc00e85c9066e011a007c41900060e34061834b0b96011a006c0c301ba001406b808f181e309c25b834b0d5e4b04617813717050006004808f183a0024047800d002a00441da800115990036004808f1859002e004808f001a002c616400d801a0024002808f02aa304c080816301c9002e0068009011e004c1da8001001e2b3a000c41900060e341e880c30f0213540478155001630bc00080170e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30519 : (runProg 6 (evenMask 217) (s30519,get4 s30519 0) p30519).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h42 h64 h72 h80 h88 h100 h103 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30519 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1119 u24 24),Z5052,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,Z5697,Z1975,Z1975⟩,⟨Z2852,(R (R Z7230 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R (R Z4443 u42 42) u106 106),(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1357,(R (R Z5294 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u100 Z2277 100),(R Z5828 u103 103),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7568 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z536,(R Z4628 u103 103),Z536,Z536⟩,⟨(R u93 Z1490 93),Z5502,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2500 49),Z6432,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3460⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4965,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5599,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6856,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4224 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1169 u24 24),(R (R Z5228 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5727 u103 103),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u113 Z2921 113),Z7273,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4488 u42 42) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1389,Z5425,Z1389,Z1389⟩,⟨(R u109 Z2322 109),Z5853,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3216 64),(R (R Z7637 u24 24) u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z565,(R (R Z4667 u42 42) u106 106),Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5525 u42 42) u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2521 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3538⟩,⟨⟨Z926,(R (R Z4984 u42 42) u106 106),Z926,Z926⟩,⟨(R u100 Z1845 100),(R Z5626 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2764,Z6957,Z2764,Z2764⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1260 29),Z5247,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2128 109),Z5748,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R (R Z7341 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z343,(R (R Z4527 u42 42) u106 106),Z343,Z343⟩,⟨Z1412,Z5449,Z1412,Z1412⟩,⟨(R (R Z2381 u78 78) u106 106),Z6058,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u64 Z3284 64),(R (R Z7656 u24 24) u88 88),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4706,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3595⟩,⟨⟨(R Z984 u84 84),(R Z5004 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1863 100),Z5646,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2783,Z7045,Z2783,Z2783⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4376,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1327,Z5267,Z1327,Z1327⟩,⟨Z2235,Z5806,Z2235,Z2235⟩,⟨(R u124 Z3080 124),(R (R Z7503 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4594 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1452 124),(R Z5482 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2421 109),Z6192,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4931,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1604,Z5575,Z1604,Z1604⟩,⟨(R u113 Z2604 113),Z6768,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3645⟩,⟨⟨(R u29 Z1044 29),(R Z5031 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z5678,Z1940,Z1940⟩,⟨Z2822,Z7145,Z2822,Z2822⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4194,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,Z5210,Z1139,Z1139⟩,⟨Z1987,Z5703,Z1987,Z1987⟩,⟨Z2869,(R (R Z7234 u24 24) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z244,Z4450,Z244,Z244⟩,⟨Z1362,Z5299,Z1362,Z1362⟩,⟨(R u45 Z2300 45),(R Z5834 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z550,(R Z4644 u103 103),Z550,Z550⟩,⟨(R u93 Z1494 93),Z5509,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z6454 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4970,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u100 Z1751 100),Z5603,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2708 113),Z6892,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),Z5233,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u100 Z2068 100),(R (R Z5732 u42 42) u106 106),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2946,Z7311,Z2946,Z2946⟩⟩,⟨⟨Z314,Z4498,Z314,Z314⟩,⟨Z1395,Z5431,Z1395,Z1395⟩,⟨(R u109 Z2326 109),Z5859,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u128 128),(R (R Z7641 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z573,(R (R Z4672 u42 42) u106 106),Z573,Z573⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5530,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2525 49),(R (R Z6486 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3543⟩,⟨⟨(R Z931 u84 84),Z4989,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1849 100),(R Z5631 u103 103),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2771,(R (R Z6973 u24 24) u88 88),Z2771,Z2771⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4342 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),Z5252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z5791 u103 103),Z2198,Z2198⟩,⟨(R u124 Z3028 124),Z7353,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4532,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1416,Z5455,Z1416,Z1416⟩,⟨(R u45 Z2385 45),Z6126,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,(R (R Z7662 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u80 Z604 80),Z4718,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u29 Z1568 29),(R Z5560 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,Z6656,Z2575,Z2575⟩,Z3615⟩,⟨⟨(R u20 Z991 20),Z5008,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u100 Z1867 100),Z5654,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2787,(R (R Z7095 u24 24) u88 88),Z2787,Z2787⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4386,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1333,Z5280,Z1333,Z1333⟩,⟨Z2239,Z5812,Z2239,Z2239⟩,⟨(R u124 Z3087 124),(R (R Z7507 u24 24) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u14 Z471 14),Z4604,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1469 29),(R Z5487 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u64 Z2443 64),Z6272,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4936,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u80 Z1644 80),Z5580,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2614 113),Z6799,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩,⟨⟨(R u93 Z1076 93),(R (R Z5036 u42 42) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z5682 u103 103),Z1948,Z1948⟩,⟨Z2835,(R (R Z7176 u24 24) u88 88),Z2835,Z2835⟩,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4202,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),(R (R Z5215 u42 42) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,(R (R Z5718 u42 42) u106 106),Z2001,Z2001⟩,⟨(R (R Z2888 u88 88) u128 128),Z7240,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u14 Z264 14),Z4464,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1380,Z5305,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z5841 u42 42) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7605,Z3183,Z3183⟩⟩,⟨⟨Z557,(R (R Z4651 u42 42) u106 106),Z557,Z557⟩,⟨(R u93 Z1498 93),Z5515,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4974,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5617 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2734,Z6918,Z2734,Z2734⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4238,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z5238,Z1193,Z1193⟩,⟨(R u72 Z2072 72),(R (R Z5737 u42 42) u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u124 Z2976 124),(R (R Z7332 u24 24) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z322 u8 8),Z4510,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1402,Z5437,Z1402,Z1402⟩,⟨(R u45 Z2332 45),Z5868,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3267 64),(R (R Z7646 u24 24) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z580,Z4686,Z580,Z580⟩,⟨(R u93 Z1531 93),(R (R Z5535 u42 42) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6528,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3568⟩,⟨⟨Z936,(R Z4994 u103 103),Z936,Z936⟩,⟨(R u100 Z1854 100),(R (R Z5636 u42 42) u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2775,(R (R Z6977 u24 24) u88 88),Z2775,Z2775⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4354,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨Z2210,(R (R Z5796 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u124 Z3032 124),Z7371,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4539,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u20 Z1424 20),Z5459,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2395 45),Z6140,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R (R Z7668 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z611,Z4922,Z611,Z611⟩,⟨(R u93 Z1582 93),(R Z5565 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2579 49),(R (R Z6719 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨(R u20 Z998 20),(R (R Z5022 u42 42) u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u45 Z1873 45),Z5658,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2802,(R (R Z7110 u24 24) u88 88),Z2802,Z2802⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4407,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1345,(R (R (R Z5285 u42 42) u103 103) u106 106),Z1345,Z1345⟩,⟨Z2249,(R (R (R Z5818 u42 42) u103 103) u106 106),Z2249,Z2249⟩,⟨(R u124 Z3094 124),Z7513,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4614,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),(R (R Z5492 u42 42) u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2470 80),Z6384,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3433,Z7774,Z3433,Z3433⟩⟩,⟨⟨(R u80 Z756 80),Z4955,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2626,(R (R Z6821 u24 24) u88 88),Z2626,Z2626⟩,Z3680⟩,⟨⟨Z1091,(R (R Z5041 u42 42) u106 106),Z1091,Z1091⟩,⟨Z1962,(R (R Z5687 u42 42) u106 106),Z1962,Z1962⟩,⟨(R Z2839 u103 103),(R (R Z7203 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4094 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4208,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,Z5220,Z1148,Z1148⟩,⟨Z2033,Z5723,Z2033,Z2033⟩,⟨(R (R Z2892 u88 88) u128 128),Z7246,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4482 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1384,Z5312,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R (R Z5846 u42 42) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3207 u128 128),(R (R Z7633 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z561,(R (R Z4658 u42 42) u106 106),Z561,Z561⟩,⟨(R u29 Z1502 29),Z5520,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3528⟩,⟨⟨Z883,Z4979,Z883,Z883⟩,⟨(R u100 Z1799 100),Z5621,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,Z6948,Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1198 u88 88),Z5242,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u72 Z2076 72),Z5742,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u124 Z2987 124),(R (R Z7336 u24 24) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4522 u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1408,Z5442,Z1408,Z1408⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6024,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u64 Z3274 64),(R (R Z7652 u24 24) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4694,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1554 29),Z5540,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),Z6570,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3589⟩,⟨⟨Z962,Z4998,Z962,Z962⟩,⟨(R u100 Z1859 100),Z5641,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2779,Z7005,Z2779,Z2779⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4368,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,Z5262,Z1316,Z1316⟩,⟨Z2215,(R (R Z5801 u42 42) u106 106),Z2215,Z2215⟩,⟨Z3038,Z7491,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z421 1),Z4550,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1440,(R (R Z5474 u42 42) u106 106),Z1440,Z1440⟩,⟨(R u109 Z2409 109),(R (R Z6186 u24 24) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,(R (R Z7678 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4926,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5570 u42 42) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z6756,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨(R u20 Z1005 20),Z5027,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1920 u103 103),(R (R Z5673 u42 42) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2815,Z7120,Z2815,Z2815⟩,Z3887⟩⟩,⟨⟨⟨Z141,Z4424,Z141,Z141⟩,⟨Z1353,(R Z5290 u103 103),Z1353,Z1353⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R Z5823 u103 103),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7529,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z518,(R (R (R Z4623 u42 42) u103 103) u106 106),Z518,Z518⟩,⟨(R u93 Z1486 93),Z5497,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u128 128),(R (R Z6404 u24 24) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3454,Z7805,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4960,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5593,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2660 100),(R (R Z6826 u24 24) u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3689⟩,⟨⟨Z1114,Z5046,Z1114,Z1114⟩,⟨Z1971,(R (R Z5692 u42 42) u106 106),Z1971,Z1971⟩,⟨(R u64 Z2845 64),Z7216,(R u64 Z2845 64),(R u64 Z2845 64)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4116,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1120,Z5053,Z1120,Z1120⟩,⟨Z1976,Z5698,Z1976,Z1976⟩,⟨(R u64 Z2854 64),(R (R Z7231 u24 24) u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R (R Z4444 u42 42) u106 106),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨Z1358,(R (R Z5296 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u124 Z2278 124),(R Z5830 u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7569 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z541,(R Z4633 u103 103),Z541,Z541⟩,⟨(R u93 Z1491 93),Z5504,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R (R Z6450 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4966,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1735 u36 36),(R Z5600 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u124 (R u100 Z2671 100) 124),Z6863,(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4226 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1170 u24 24),Z5229,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5728 u103 103),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u113 Z2927 113),Z7274,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,Z4490,Z292,Z292⟩,⟨Z1391,Z5426,Z1391,Z1391⟩,⟨(R u109 Z2323 109),Z5855,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R (R Z7638 u24 24) u88 88),Z3237,Z3237⟩⟩,⟨⟨Z567,(R (R Z4668 u42 42) u106 106),Z567,Z567⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R (R Z6480 u24 24) u88 88),Z2522,Z2522⟩,Z3539⟩,⟨⟨Z927,Z4985,Z927,Z927⟩,⟨(R u100 Z1846 100),(R Z5627 u103 103),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2768,(R (R Z6959 u24 24) u88 88),Z2768,Z2768⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1261 29),Z5249,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2133 u106 106),Z5749,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3020 u60 60),Z7345,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4528 u42 42) u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1413,Z5450,Z1413,Z1413⟩,⟨Z2382,Z6080,Z2382,Z2382⟩,⟨(R u64 (R Z3286 u60 60) 64),(R (R Z7658 u24 24) u88 88),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u80 Z597 80),Z4714,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u29 Z1565 29),Z5555,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),Z6614,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3596⟩,⟨⟨(R Z985 u84 84),(R (R Z5005 u42 42) u106 106),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1864 100),Z5648,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2784,(R (R Z7056 u24 24) u88 88),Z2784,Z2784⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1328,(R Z5277 u103 103),Z1328,Z1328⟩,⟨Z2236,Z5807,Z2236,Z2236⟩,⟨(R u124 Z3081 124),(R (R Z7504 u24 24) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z455,(R (R Z4595 u42 42) u106 106),Z455,Z455⟩,⟨(R u124 Z1455 124),(R Z5483 u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2424 109),Z6212,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,Z7707,Z3373,Z3373⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4932,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1606,Z5576,Z1606,Z1606⟩,⟨(R u113 Z2605 113),Z6771,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3647⟩,⟨⟨(R u29 Z1056 29),(R Z5032 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,Z5679,Z1943,Z1943⟩,⟨Z2828,Z7150,Z2828,Z2828⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4198,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z1996,Z5704,Z1996,Z1996⟩,⟨Z2872,(R (R Z7235 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨Z247,Z4454,Z247,Z247⟩,⟨Z1368,Z5301,Z1368,Z1368⟩,⟨(R u45 Z2304 45),(R Z5837 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7573 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z551,(R Z4647 u103 103),Z551,Z551⟩,⟨(R u93 Z1495 93),Z5510,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2509 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4971 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u106 106),Z5604,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2714 113),Z6897,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4231,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1174,Z5234,Z1174,Z1174⟩,⟨(R u100 (R u72 Z2069 72) 100),(R (R Z5733 u42 42) u106 106),(R u100 (R u72 Z2069 72) 100),(R u100 (R u72 Z2069 72) 100)⟩,⟨(R (R Z2967 u42 42) u60 60),(R (R Z7320 u24 24) u88 88),(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z317,Z4499,Z317,Z317⟩,⟨Z1396,Z5432,Z1396,Z1396⟩,⟨(R u109 Z2328 109),Z5862,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3261 u128 128),(R (R Z7643 u24 24) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z574,Z4674,Z574,Z574⟩,⟨(R u93 Z1527 93),Z5531,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2526 49),(R (R Z6488 u24 24) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3563⟩,⟨⟨(R Z932 u84 84),Z4990,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1850 100),(R (R Z5632 u42 42) u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2772,(R (R Z6974 u24 24) u88 88),Z2772,Z2772⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4343 u42 42) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z5792 u103 103),Z2199,Z2199⟩,⟨(R u124 Z3029 124),Z7354,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4533,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u20 Z1418 20),(R Z5456 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2386 45),Z6134,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,(R (R Z7663 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z605,Z4720,Z605,Z605⟩,⟨(R u29 Z1569 29),(R Z5561 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z6664,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3616⟩,⟨⟨(R u20 Z992 20),Z5010,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u100 Z1868 100),(R Z5655 u103 103),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2795,(R (R Z7107 u24 24) u88 88),Z2795,Z2795⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4395 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,Z5281,Z1335,Z1335⟩,⟨Z2240,Z5813,Z2240,Z2240⟩,⟨(R u124 Z3088 124),(R (R Z7508 u24 24) u88 88),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4606,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1470 29),(R (R Z5488 u42 42) u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u64 Z2452 64),(R (R Z6354 u24 24) u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3422,Z7769,Z3422,Z3422⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4952,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5582,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2615 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨(R u93 Z1077 93),(R (R Z5037 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R Z5683 u103 103),Z1949,Z1949⟩,⟨(R Z2836 u103 103),Z7177,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4204,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z5216,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨(R Z2889 u88 88),Z7241,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u14 Z267 14),Z4466,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1381,Z5306,Z1381,Z1381⟩,⟨(R u109 Z2315 109),(R (R Z5842 u42 42) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3201,Z7609,Z3201,Z3201⟩⟩,⟨⟨Z558,(R (R Z4652 u42 42) u106 106),Z558,Z558⟩,⟨(R u93 Z1499 93),Z5516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2513 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4975,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u36 36),(R (R Z5618 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2748,(R (R Z6920 u24 24) u88 88),Z2748,Z2748⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4239,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),(R Z5239 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u100 Z2073 100),Z5738,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2979,(R (R Z7333 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z323 u8 8),Z4512,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1404,Z5438,Z1404,Z1404⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5871,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u64 Z3268 64),(R (R Z7647 u24 24) u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z581,Z4688,Z581,Z581⟩,⟨(R u93 Z1533 93),Z5536,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z6535,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩,⟨⟨(R u20 Z941 20),(R (R Z4995 u42 42) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u100 Z1856 100),(R (R Z5637 u42 42) u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2776,(R (R Z6978 u24 24) u88 88),Z2776,Z2776⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4362,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨Z2211,(R (R Z5797 u42 42) u106 106),Z2211,Z2211⟩,⟨(R u124 Z3033 124),Z7372,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4540,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1425,Z5460,Z1425,Z1425⟩,⟨(R u45 Z2396 45),Z6154,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3333,(R (R Z7671 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z615,Z4923,Z615,Z615⟩,⟨(R u93 Z1583 93),(R (R Z5566 u42 42) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2586 49),Z6748,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩,⟨⟨(R u20 Z999 20),Z5023,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1905 109),Z5659,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2805,(R (R Z7112 u24 24) u88 88),Z2805,Z2805⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4415,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1347,(R Z5286 u103 103),Z1347,Z1347⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z5819 u42 42) u103 103) u106 106),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R u124 Z3098 124),Z7518,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5493 u42 42) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2474 80),Z6388,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3434,Z7797,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z757 80),Z4957,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5589,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R Z6822 u24 24) u88 88),Z2628,Z2628⟩,Z3682⟩,⟨⟨Z1095,Z5042,Z1095,Z1095⟩,⟨Z1963,(R (R Z5688 u42 42) u106 106),Z1963,Z1963⟩,⟨Z2840,Z7204,Z2840,Z2840⟩,(R (R Z4095 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,Z5221,Z1160,Z1160⟩,⟨Z2038,Z5724,Z2038,Z2038⟩,⟨Z2893,Z7265,Z2893,Z2893⟩⟩,⟨⟨Z283,(R Z4484 u103 103),Z283,Z283⟩,⟨Z1385,Z5420,Z1385,Z1385⟩,⟨(R u109 Z2319 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u128 128),(R (R Z7634 u24 24) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z562,(R (R Z4659 u42 42) u106 106),Z562,Z562⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5521,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2517 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩,⟨⟨(R u20 Z894 20),Z4980,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u100 Z1800 100),Z5623,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2754,Z6949,Z2754,Z2754⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1199 u88 88),Z5243,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2990,(R (R Z7337 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z332 72),(R Z4523 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1409,Z5443,Z1409,Z1409⟩,⟨(R u109 Z2357 109),Z6032,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3278 64),(R (R Z7653 u24 24) u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4696,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1555 29),Z5541,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6572,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3591⟩,⟨⟨Z979,Z5000,Z979,Z979⟩,⟨(R u100 Z1860 100),Z5642,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2780,(R (R Z7041 u24 24) u88 88),Z2780,Z2780⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4370,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z5263,Z1321,Z1321⟩,⟨Z2223,Z5802,Z2223,Z2223⟩,⟨Z3043,Z7494,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z434 65),Z4552,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1443 124),Z5476,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R (R Z7679 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4928,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5571 u42 42) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2591 49),Z6757,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨(R u20 Z1009 20),Z5028,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,Z5674,Z1924,Z1924⟩,⟨Z2817,Z7128,Z2817,Z2817⟩,Z4055⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4426,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1354,(R Z5291 u103 103),Z1354,Z1354⟩,⟨(R u100 Z2273 100),(R Z5824 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u124 Z3102 124),Z7546,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z519,(R (R (R Z4624 u42 42) u103 103) u106 106),Z519,Z519⟩,⟨(R u93 Z1487 93),Z5498,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,Z7806,Z3455,Z3455⟩⟩,⟨⟨(R u80 Z809 80),Z4961,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5594,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6831,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩,Z3690⟩,⟨⟨(R Z1116 u24 24),Z5047,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨Z2846,(R (R Z7227 u24 24) u88 88),Z2846,Z2846⟩,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4118,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1121 u24 24),Z5056,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1983,Z5700,Z1983,Z1983⟩,⟨(R u64 Z2857 64),(R (R Z7232 u24 24) u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4447,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z5297 u42 42) u106 106),Z1359,Z1359⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z5831 u103 103),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7570 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z546,(R Z4635 u103 103),Z546,Z546⟩,⟨(R u93 Z1492 93),Z5505,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R (R Z6451 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩,⟨⟨(R u80 Z822 80),Z4967,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5601 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2681,Z6865,Z2681,Z2681⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4227 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1171 u24 24),Z5230,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5730 u103 103),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u113 Z2934 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4492,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1392,Z5427,Z1392,Z1392⟩,⟨(R u109 Z2324 109),Z5856,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3258 u128 128),(R (R Z7639 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z568,(R (R Z4670 u42 42) u106 106),Z568,Z568⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5527,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2523 49),(R (R Z6482 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨Z928,Z4986,Z928,Z928⟩,⟨(R u100 Z1847 100),(R Z5628 u103 103),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2769,(R (R Z6971 u24 24) u88 88),Z2769,Z2769⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R Z5250 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z7346,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4530,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u45 Z2383 45),Z6084,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3317,(R (R Z7660 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R u29 Z1566 29),Z5557,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),Z6616,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨(R Z986 u84 84),Z5006,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1865 100),Z5649,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2785,Z7060,Z2785,Z2785⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4379,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1329,(R (R Z5278 u42 42) u106 106),Z1329,Z1329⟩,⟨Z2237,Z5809,Z2237,Z2237⟩,⟨(R u124 Z3082 124),(R (R Z7505 u24 24) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z459,(R (R Z4596 u42 42) u106 106),Z459,Z459⟩,⟨(R u124 Z1458 124),(R Z5484 u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2433 u103 103),(R (R Z6246 u24 24) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3382,Z7709,Z3382,Z3382⟩⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R (R Z1627 u16 16) u24 24),Z5577,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2612 113),Z6772,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3649⟩,⟨⟨(R u29 Z1057 29),(R Z5034 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1945,(R (R (R Z5680 u42 42) u103 103) u106 106),Z1945,Z1945⟩,⟨Z2831,Z7174,Z2831,Z2831⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4199,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),Z5213,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1998,Z5707,Z1998,Z1998⟩,⟨Z2878,(R (R Z7236 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z255 14),Z4456,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1369,Z5302,Z1369,Z1369⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5838 u42 42) u106 106),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3158,(R (R Z7575 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z555,(R Z4648 u103 103),Z555,Z555⟩,⟨(R u93 Z1496 93),(R Z5513 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4972 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5606,Z1765,Z1765⟩,⟨(R u113 Z2719 113),Z6903,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,Z5235,Z1187,Z1187⟩,⟨Z2070,(R (R Z5734 u42 42) u106 106),Z2070,Z2070⟩,⟨(R (R Z2970 u42 42) u60 60),Z7321,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z320,Z4506,Z320,Z320⟩,⟨Z1400,(R Z5435 u103 103),Z1400,Z1400⟩,⟨Z2329,Z5864,Z2329,Z2329⟩,⟨Z3263,(R (R Z7644 u24 24) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z575,Z4678,Z575,Z575⟩,⟨(R u93 Z1528 93),Z5533,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6498,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3564⟩,⟨⟨(R Z933 u84 84),Z4991,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1852 100),(R (R Z5633 u42 42) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2773,(R (R Z6975 u24 24) u88 88),Z2773,Z2773⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4344 u42 42) u106 106),Z88,Z88⟩,⟨(R u93 Z1293 93),Z5254,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R Z5794 u103 103),Z2203,Z2203⟩,⟨(R u124 Z3030 124),Z7362,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4534,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1419,(R (R Z5457 u42 42) u106 106),Z1419,Z1419⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,(R (R Z7665 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z608 80),Z4730,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u93 Z1580 93),(R Z5562 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),Z6668,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3618⟩,⟨⟨(R u20 Z993 20),Z5011,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u100 Z1869 100),(R (R Z5656 u42 42) u106 106),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2796,(R (R Z7108 u24 24) u88 88),Z2796,Z2796⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4398,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2241,Z5816,Z2241,Z2241⟩,⟨(R u124 Z3092 124),(R (R Z7509 u24 24) u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4607,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1473 29),(R (R Z5489 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),(R (R Z6356 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3427,Z7770,Z3427,Z3427⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4953,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1659,Z5583,Z1659,Z1659⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨(R u93 Z1082 93),(R (R Z5038 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1956,(R Z5685 u103 103),Z1956,Z1956⟩,⟨(R Z2837 u103 103),Z7180,(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4091 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨(R (R Z2890 u88 88) u128 128),Z7242,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z270 u8 8),Z4470,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1382,Z5308,Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R (R Z5843 u42 42) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3205 u128 128),Z7610,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z559,(R (R Z4655 u42 42) u106 106),Z559,Z559⟩,⟨Z1500,Z5517,Z1500,Z1500⟩,⟨(R u113 Z2514 113),(R (R Z6466 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4977,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1789 u36 36),Z5619,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2749,Z6946,Z2749,Z2749⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4240,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R (R Z5240 u42 42) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u100 (R u72 Z2074 72) 100),Z5739,(R u100 (R u72 Z2074 72) 100),(R u100 (R u72 Z2074 72) 100)⟩,⟨(R u124 Z2983 124),(R (R Z7334 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z324 u8 8),Z4518,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨(R u45 Z2337 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3272 64),(R (R Z7648 u24 24) u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z585,Z4690,Z585,Z585⟩,⟨(R u93 Z1535 93),Z5537,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3574⟩,⟨⟨(R u20 Z942 20),Z4996,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u100 Z1857 100),Z5638,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2777,(R (R Z6980 u24 24) u88 88),Z2777,Z2777⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,(R Z5260 u103 103),Z1309,Z1309⟩,⟨Z2212,(R (R Z5798 u42 42) u106 106),Z2212,Z2212⟩,⟨(R u124 Z3034 124),Z7375,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨(R u20 Z1427 20),Z5462,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,(R (R Z7673 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4924,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5567 u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R (R Z6752 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨(R u20 Z1003 20),Z5024,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2807,(R (R Z7113 u24 24) u88 88),Z2807,Z2807⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4418,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z5287 u103 103),Z1348,Z1348⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z5821 u42 42) u103 103) u106 106),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7520,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z513,Z4618,Z513,Z513⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2476 80),(R (R Z6402 u24 24) u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3451,Z7798,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z758 80),(R Z4958 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z6823 u24 24) u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3684⟩,⟨⟨Z1101,Z5043,Z1101,Z1101⟩,⟨Z1967,(R (R Z5689 u42 42) u106 106),Z1967,Z1967⟩,⟨(R u64 Z2842 64),Z7208,(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (R Z4096 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4211,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,Z5223,Z1161,Z1161⟩,⟨Z2044,(R (R (R Z5725 u42 42) u103 103) u106 106),Z2044,Z2044⟩,⟨(R u49 Z2895 49),Z7267,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4486 u42 42) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1386,(R Z5423 u103 103),Z1386,Z1386⟩,⟨(R u109 Z2320 109),(R (R Z5849 u42 42) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R (R Z7635 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z563,(R (R Z4660 u42 42) u106 106),Z563,Z563⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2518 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3533⟩,⟨⟨Z900,Z4982,Z900,Z900⟩,⟨(R u100 Z1801 100),Z5624,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2762,Z6952,Z2762,Z2762⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4250,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5745,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u106 106),(R (R Z7338 u24 24) u88 88),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4524 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1410,(R (R Z5447 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u109 Z2358 109),(R (R Z6054 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3279 64),(R (R Z7654 u24 24) u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u80 Z592 80),Z4702,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u29 Z1556 29),(R Z5551 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6579,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3593⟩,⟨⟨Z980,Z5001,Z980,Z980⟩,⟨(R u100 Z1861 100),Z5643,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2781,Z7042,Z2781,Z2781⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4374,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z5264,Z1322,Z1322⟩,⟨Z2224,Z5803,Z2224,Z2224⟩,⟨Z3044,(R (R Z7501 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z441 65),(R Z4590 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1446 124),Z5480,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2412 109),Z6190,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7692,Z3352,Z3352⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4929 u103 103),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),Z5572,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),Z6760,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3642⟩,⟨⟨(R (R u20 Z1011 20) u24 24),(R (R (R Z5029 u42 42) u103 103) u106 106),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1936,Z5675,Z1936,Z1936⟩,⟨Z2818,Z7135,Z2818,Z2818⟩,Z4062⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4440 u103 103),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1355,(R (R Z5292 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u124 Z2274 124),(R Z5826 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7550,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z522,(R Z4626 u103 103),Z522,Z522⟩,⟨(R u93 Z1488 93),Z5499,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),Z6415,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3456,Z7813,Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4962,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5596,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2665 124),Z6832,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3691⟩,⟨⟨(R Z1117 u24 24),Z5049,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1973,Z5694,Z1973,Z1973⟩,⟨(R u64 Z2848 64),(R (R Z7228 u24 24) u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,Z5209,Z1128,Z1128⟩,⟨Z1984,Z5701,Z1984,Z1984⟩,⟨Z2867,(R (R Z7233 u24 24) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z226 65),Z4448,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨(R u124 (R u100 Z2288 100) 124),(R Z5833 u103 103),(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7571 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z548,(R Z4643 u103 103),Z548,Z548⟩,⟨(R u93 Z1493 93),Z5508,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z6452 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4968,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u100 Z1750 100),Z5602,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2682 49),(R (R Z6889 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3725⟩⟩,⟨⟨⟨Z35,(R (R Z4228 u42 42) u106 106),Z35,Z35⟩,⟨(R Z1172 u24 24),Z5231,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u100 Z2067 100),(R Z5731 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2942,Z7310,Z2942,Z2942⟩⟩,⟨⟨Z300,Z4494,Z300,Z300⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R u109 Z2325 109),Z5858,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3259 u128 128),(R (R Z7640 u24 24) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z569,(R (R Z4671 u42 42) u106 106),Z569,Z569⟩,⟨(R u29 Z1509 29),Z5528,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2524 49),(R (R Z6484 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨(R Z930 u84 84),Z4987,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5630 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2770,(R (R Z6972 u24 24) u88 88),Z2770,Z2770⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4336,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R (R Z5251 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z5790 u103 103),Z2197,Z2197⟩,⟨(R u124 Z3026 124),Z7348,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4531,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u20 Z1415 20),Z5453,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2384 45),(R (R Z6122 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,(R (R Z7661 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z603 80),Z4716,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5559 u42 42) u103 103) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),Z6632,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨Z988,Z5007,Z988,Z988⟩,⟨(R u100 Z1866 100),Z5652,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2786,(R (R Z7083 u24 24) u88 88),Z2786,Z2786⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4380,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2238,Z5810,Z2238,Z2238⟩,⟨(R u124 Z3086 124),(R (R Z7506 u24 24) u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u14 Z465 14),Z4602,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1460 u84 84),(R Z5486 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2435,Z6250,Z2435,Z2435⟩,⟨Z3384,Z7714,Z3384,Z3384⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4935,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u80 Z1638 80),Z5579,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2613 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3651⟩,⟨⟨(R u93 Z1070 93),(R Z5035 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z5681 u103 103),Z1946,Z1946⟩,⟨(R Z2834 u103 103),Z7175,(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4200,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u88 88),(R Z5214 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1999,(R Z5717 u103 103),Z1999,Z1999⟩,⟨(R Z2887 u128 128),Z7239,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 Z256 14),Z4462,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1370,Z5303,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R (R Z5839 u42 42) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3169 64),(R (R Z7576 u24 24) u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z556,(R (R Z4650 u42 42) u106 106),Z556,Z556⟩,⟨(R u93 Z1497 93),(R (R Z5514 u42 42) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4973,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u36 36),Z5607,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2731,(R (R Z6905 u24 24) u88 88),Z2731,Z2731⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1192,Z5236,Z1192,Z1192⟩,⟨(R u72 Z2071 72),(R (R Z5736 u42 42) u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2973 124),Z7324,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z321 u8 8),Z4508,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1401,(R (R Z5436 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2331 45),Z5865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3266 64),(R (R Z7645 u24 24) u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z579,Z4680,Z579,Z579⟩,⟨(R u93 Z1530 93),(R Z5534 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z6506,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩,⟨⟨Z934,Z4993,Z934,Z934⟩,⟨(R u100 Z1853 100),(R (R Z5634 u42 42) u106 106),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2774,(R (R Z6976 u24 24) u88 88),Z2774,Z2774⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4350,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z5256,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R Z5795 u103 103),Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z7370,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4538,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u20 Z1421 20),Z5458,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2394 45),Z6138,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,(R (R Z7667 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z610 80),Z4732,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u93 Z1581 93),(R Z5564 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),Z6676,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3619⟩,⟨⟨(R u20 Z997 20),(R Z5021 u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1870 100),Z5657,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2797,(R (R Z7109 u24 24) u88 88),Z2797,Z2797⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4400,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1344,Z5284,Z1344,Z1344⟩,⟨Z2242,(R (R (R Z5817 u42 42) u103 103) u106 106),Z2242,Z2242⟩,⟨(R u124 Z3093 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4608,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1474 29),(R (R Z5490 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u80 Z2468 80),Z6367,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3430,Z7771,Z3430,Z3430⟩⟩,⟨⟨(R Z750 u13 13),Z4954,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3679⟩,⟨⟨(R u93 Z1083 93),(R (R Z5040 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R Z5686 u103 103),Z1957,Z1957⟩,⟨(R Z2838 u103 103),Z7181,(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4207,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),Z5218,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,Z5721,Z2032,Z2032⟩,⟨(R (R Z2891 u88 88) u128 128),Z7244,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u72 Z276 72),Z4472,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1383,Z5309,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R (R Z5845 u42 42) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3206 u128 128),Z7612,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z560,(R (R Z4656 u42 42) u106 106),Z560,Z560⟩,⟨(R u29 Z1501 29),Z5519,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R (R Z6468 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4978,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,Z5620,Z1791,Z1791⟩,⟨Z2750,(R (R Z6947 u24 24) u88 88),Z2750,Z2750⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),Z5241,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u100 (R u72 Z2075 72) 100),Z5741,(R u100 (R u72 Z2075 72) 100),(R u100 (R u72 Z2075 72) 100)⟩,⟨(R u124 Z2985 124),(R (R Z7335 u24 24) u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z325 u8 8),Z4520,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5984 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u64 Z3273 64),(R (R Z7650 u24 24) u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4692,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩,⟨⟨(R u20 Z943 20),Z4997,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u100 Z1858 100),Z5639,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2778,Z6987,Z2778,Z2778⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4366,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1310,(R (R Z5261 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2214,(R (R Z5800 u42 42) u106 106),Z2214,Z2214⟩,⟨(R u124 Z3035 124),(R (R Z7489 u24 24) u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4548,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1430 20),Z5463,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2398 45),Z6182,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,(R (R Z7674 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4925,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),(R (R Z5568 u42 42) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2589 49),Z6753,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3635⟩,⟨⟨(R u20 Z1004 20),Z5025,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1917 109),Z5662,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2809,(R (R Z7114 u24 24) u88 88),Z2809,Z2809⟩,Z3886⟩⟩,⟨⟨⟨Z139,Z4422,Z139,Z139⟩,⟨Z1349,(R Z5288 u103 103),Z1349,Z1349⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R (R Z5822 u42 42) u103 103) u106 106),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7524,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z515,Z4620,Z515,Z515⟩,⟨(R u93 Z1485 93),Z5495,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2479 80),(R (R Z6403 u24 24) u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3452,Z7801,Z3452,Z3452⟩⟩,⟨⟨Z776,(R (R Z4959 u42 42) u106 106),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5591 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2659 124),(R (R Z6824 u24 24) u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3688⟩,⟨⟨Z1105,Z5045,Z1105,Z1105⟩,⟨Z1969,(R (R Z5691 u42 42) u106 106),Z1969,Z1969⟩,⟨Z2843,(R (R Z7215 u24 24) u88 88),Z2843,Z2843⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1167,Z5224,Z1167,Z1167⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z5726 u103 103),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u49 Z2901 49),Z7272,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4487 u42 42) u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1388,(R (R Z5424 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,(R (R Z7636 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z564,(R (R Z4666 u42 42) u106 106),Z564,Z564⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3536⟩,⟨⟨Z908,(R Z4983 u103 103),Z908,Z908⟩,⟨(R Z1817 u103 103),(R (R (R Z5625 u42 42) u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2763,Z6956,Z2763,Z2763⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4252,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z5246,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5746,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7339 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z340,(R (R Z4526 u42 42) u106 106),Z340,Z340⟩,⟨Z1411,Z5448,Z1411,Z1411⟩,⟨(R u109 Z2363 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3280 64),(R (R Z7655 u24 24) u88 88),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z593,Z4703,Z593,Z593⟩,⟨(R u29 Z1557 29),Z5553,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),Z6586,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3594⟩,⟨⟨(R Z983 u84 84),Z5003,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1862 100),Z5645,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2782,Z7043,Z2782,Z2782⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4375,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1323,Z5266,Z1323,Z1323⟩,⟨Z2233,Z5805,Z2233,Z2233⟩,⟨Z3051,(R (R Z7502 u24 24) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z446 65),(R Z4592 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1449 124),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2420 109),Z6191,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4930 u42 42) u106 106),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),Z5573,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),(R (R Z6767 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3644⟩,⟨⟨Z1042,(R Z5030 u103 103),Z1042,Z1042⟩,⟨Z1937,Z5676,Z1937,Z1937⟩,⟨Z2820,Z7137,Z2820,Z2820⟩,Z4063⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),(R (R Z4442 u42 42) u106 106),(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1356,(R (R Z5293 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z5827 u103 103),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7567 u24 24) u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z531,(R Z4627 u103 103),Z531,Z531⟩,⟨(R u93 Z1489 93),Z5501,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),Z6422,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3458⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4964,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1712,Z5597,Z1712,Z1712⟩,⟨(R u100 Z2666 100),Z6835,(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3716⟩,⟨⟨(R Z1118 u24 24),Z5050,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1974,Z5696,Z1974,Z1974⟩,⟨(R u64 Z2851 64),(R (R Z7229 u24 24) u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩,Z4113⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30519 ok30519)
