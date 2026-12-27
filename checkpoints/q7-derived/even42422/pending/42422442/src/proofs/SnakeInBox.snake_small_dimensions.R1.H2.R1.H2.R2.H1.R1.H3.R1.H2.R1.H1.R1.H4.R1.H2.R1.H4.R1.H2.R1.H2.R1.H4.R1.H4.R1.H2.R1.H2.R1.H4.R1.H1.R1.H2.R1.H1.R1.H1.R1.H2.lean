import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140204310323415) (lf 1044926383417786406) (lf 57349)) (node (lf 57727112241161) (lf 3473789) (lf 7231862349700968775702) (lf 57727112241161)) (node (lf 12027664485213765386246) (lf 11677319196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12986944728738600517712) (lf 1080987063388209192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11208351879) (lf 14093884496544902529118) (lf 14496784472) (lf 11208351879)) (node (lf 16107700396) (lf 17046683683) (lf 9002839861568947552294) (lf 16107700396)) (node (lf 1679563) (lf 138550143057966) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 9371846808334429126708) (lf 7986864231) (lf 7986864231))) (node (node (lf 149538950201356) (lf 3326247) (lf 8560181037701221892104) (lf 149538950201356)) (node (lf 9076626847213796245654) (lf 109955995164712) (lf 9076843033735778336848) (lf 9076626847213796245654)) (node (lf 132506252353741) (lf 139654083887216) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10551960965571011592206) (lf 3424597) (lf 6051207674188580175886) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 1135012670153392192) (lf 16980123837) (lf 16980123837)) (node (lf 136904298930391) (lf 7895990176750040891422) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085498367919587536) (lf 10403037198) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1204359) (lf 66528306077785) (lf 1130533261190987832) (lf 1204359)) (node (lf 1417261) (lf 10940039198) (lf 8560226081394077073430) (lf 1417261)) (node (lf 48933703852103) (lf 98966650126366) (lf 48933703852103) (lf 48933703852103)) (node (lf 942183) (lf 864785692092792876) (lf 942183) (lf 942183))) (node (node (lf 13422895238) (lf 3293443) (lf 16846274670) (lf 13422895238)) (node (lf 64324987412501) (lf 112155286855708) (lf 8560172056890246201400) (lf 64324987412501)) (node (lf 100344827885064449117683724) (lf 12214501430) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 1080963973643927606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465157) (lf 3359031) (lf 130851011411976) (lf 29139004465157)) (node (lf 11511308769138242404392) (lf 918841537910636588) (lf 135256305746036) (lf 11511308769138242404392)) (node (lf 64327135043605) (lf 819749693805658140) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007368016167116) (lf 891797947497889800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 319523) (lf 3318163) (lf 7969741115451901263886) (lf 319523)) (node (lf 12953575599) (lf 963882481382768716) (lf 12953575599) (lf 12953575599)) (node (lf 1827037) (lf 9372026940224896368670) (lf 1827037) (lf 1827037)) (node (lf 68727329415221) (lf 1071941933398343700) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 4630618117) (lf 136904835801273) (lf 1130533261996294212) (lf 4630618117)) (node (lf 130303739076749) (lf 12885426211) (lf 7305739405685070168100) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 13422362664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 9298167914032467279916) (lf 1925283) (lf 1925283))) (node (node (lf 3020136461) (lf 3162383) (lf 7231799291609604079624) (lf 3020136461)) (node (lf 103915996881045) (lf 89620801191966) (lf 135252279214136) (lf 103915996881045)) (node (lf 14027415751) (lf 112163608428616) (lf 14027415751) (lf 14027415751)) (node (lf 136905372803273) (lf 1080973869248577608) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47830836371463) (lf 3506497) (lf 6051207673089068548108) (lf 47830836371463)) (node (lf 516139) (lf 1008913530592428078) (lf 516139) (lf 516139)) (node (lf 119311441748167) (lf 963880277192015900) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735787) (lf 698139315498287116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 125905692565637) (lf 3228009) (lf 9076734911060837531662) (lf 125905692565637)) (node (lf 1581247) (lf 136350381572180) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 1144009971319816232) (lf 6510321749) (lf 6510321749)) (node (lf 136905641205941) (lf 1071941933532561430) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1006706695) (lf 2072701) (lf 13288562758) (lf 1006706695)) (node (lf 12819226767) (lf 14362001475) (lf 108862657576996) (lf 12819226767)) (node (lf 119310502109321) (lf 117659287601196) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 9371909855430677545006) (lf 15906709733) (lf 15906709733))) (node (node (lf 3154239495) (lf 3359007) (lf 7231952413996934955016) (lf 3154239495)) (node (lf 65424633159703) (lf 1080950779504255006) (lf 130855037943876) (lf 65424633159703)) (node (lf 62127843418185) (lf 15033172052) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1135019264605585484) (lf 1941613) (lf 1941613))) (node (node (lf 963870385950048390) (lf 3424585) (lf 7674674273965792755724) (lf 963870385950048390)) (node (lf 2056363) (lf 918834390481076278) (lf 2056363) (lf 2056363)) (node (lf 9076798001593970114710) (lf 1144046255204073500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946257) (lf 1071941932861472780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 88859811120682653817520134) (lf 3391859) (lf 7674674278363839266836) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 1117024657037197347) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523620447) (lf 1080973869248479272) (lf 8523620447) (lf 8523620447)) (node (lf 69826975260727) (lf 1044925283906158628) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 155655) (lf 9372063017957968363702) (lf 1130537658029604902) (lf 155655)) (node (lf 57728185999369) (lf 3383707) (lf 8707601875600417259542) (lf 57728185999369)) (node (lf 14430052551) (lf 13422362652) (lf 14430052551) (lf 14430052551)) (node (lf 1585320401457315920) (lf 1144046255204073512) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13356032135) (lf 115457101795695841518534718) (lf 1130534363923857512) (lf 13356032135)) (node (lf 7717953587) (lf 89620801110044) (lf 108862791794726) (lf 7717953587)) (node (lf 1663115) (lf 109963242962996) (lf 1663115) (lf 1663115)) (node (lf 7986798631) (lf 1080962874132299828) (lf 7986798631) (lf 7986798631))) (node (node (lf 3422724115) (lf 3195179) (lf 7969930263337716285448) (lf 3422724115)) (node (lf 35737953558581) (lf 13086916648) (lf 9076843038133824847960) (lf 35737953558581)) (node (lf 5839167571) (lf 86864103194652) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 1130480481410842632) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14966579351) (lf 3408215) (lf 82472901722126) (lf 14966579351)) (node (lf 1564735) (lf 963880277192015907) (lf 1564735) (lf 1564735)) (node (lf 136354476007638) (lf 900806792530427934) (lf 136354476007638) (lf 136354476007638)) (node (lf 111830139851395719213236274) (lf 738675560972320788) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1335435) (lf 13872496543863466033208) (lf 1107986673805738040) (lf 1335435)) (node (lf 11068532865973856059428) (lf 548904) (lf 129752439291926) (lf 11068532865973856059428)) (node (lf 48933166964745) (lf 10603888670) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 900814489111822380) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9597722763) (lf 3416479) (lf 16846340214) (lf 9597722763)) (node (lf 64324987297813) (lf 123158389325852) (lf 9076689898154307928120) (lf 64324987297813)) (node (lf 130306155323589) (lf 136351656640566) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 9371954895824997842998) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645083369476) (lf 3211577) (lf 6051171644292049518604) (lf 10182981059645083369476)) (node (lf 136902151184567) (lf 1008913530458210348) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974726246480931749908) (lf 1116987273641295900) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298226494919463764140) (lf 1130522262853320712) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1368227) (lf 3473761) (lf 9002758783581515202574) (lf 1368227)) (node (lf 12819292319) (lf 1080976071694614604) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 918828887084204072) (lf 1810587) (lf 1810587)) (node (lf 68727329300565) (lf 10403086356) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 9463472261) (lf 9187586568371679461560) (lf 1130538759554515012) (lf 9463472261)) (node (lf 61026049777679) (lf 13423108168) (lf 8781478931584518651940) (lf 61026049777679)) (node (lf 128106595147973) (lf 15033172008) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 7379508373079091216430) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552835723) (lf 3522833) (lf 6125057697579801018376) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 819744752982736926) (lf 9076689904751377694788) (lf 9002857885867424759972)) (node (lf 16040845521) (lf 131954818023496) (lf 16040845521) (lf 16040845521)) (node (lf 1117020816129425608) (lf 8855401035659521736776) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10256777044238822162438) (lf 3195205) (lf 7231862344203410636812) (lf 10256777044238822162438)) (node (lf 1548467) (lf 864790095440904244) (lf 1548467) (lf 1548467)) (node (lf 122610110881943) (lf 963882476215304220) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192058031) (lf 828747552983023628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1026915284114751620) (lf 3359083) (lf 130851414065166) (lf 1026915284114751620)) (node (lf 581699) (lf 139651063988308) (lf 581699) (lf 581699)) (node (lf 6241820749) (lf 900819985864507432) (lf 6241820749) (lf 6241820749)) (node (lf 1135043461982863540) (lf 10403102742) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 1543626759) (lf 14020088513050675216444) (lf 1130537660848177232) (lf 1543626759)) (node (lf 131403384971407) (lf 15033983072) (lf 118758262374436) (lf 131403384971407)) (node (lf 128107132035209) (lf 138550008840236) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 7379517383576880857140) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3490079) (lf 9002839845076273135624) (lf 10671480971)) (node (lf 101717107957911) (lf 1135014319085289502) (lf 9076734941847163109446) (lf 101717107957911)) (node (lf 7583965261) (lf 17046683732) (lf 7583965261) (lf 7583965261)) (node (lf 68726792478765) (lf 9150548943038434689100) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1302683) (lf 3342667) (lf 7969876222341210996748) (lf 1302683)) (node (lf 4362575925) (lf 1008913531129298998) (lf 4362575925) (lf 4362575925)) (node (lf 66526426882133) (lf 783713199668396062) (lf 66526426882133) (lf 66526426882133)) (node (lf 1657386792662171728) (lf 1130494775464869902) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 127005338427527) (lf 3211639) (lf 7305793440084505690132) (lf 127005338427527)) (node (lf 97926681115943859833552900) (lf 1144046255204073539) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523603999) (lf 112155823800360) (lf 8523603999) (lf 8523603999)) (node (lf 113038991888536552793096246) (lf 11007123492) (lf 113038991888536552793096246) (lf 113038991888536552793096246))))) (node (node (node (node (lf 548883) (lf 9372058511608756486326) (lf 1130511270958104632) (lf 548883)) (node (lf 3154485291) (lf 3539327) (lf 90170020102166) (lf 3154485291)) (node (lf 15503909063) (lf 15033171996) (lf 15503909063) (lf 15503909063)) (node (lf 15101305049) (lf 8264925065921484406828) (lf 15101305049) (lf 15101305049))) (node (node (lf 4899020807) (lf 1148555359906676926) (lf 15570526312) (lf 4899020807)) (node (lf 16308936883) (lf 107213926793244) (lf 127554489745446) (lf 16308936883)) (node (lf 59928551710789) (lf 123157382692916) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 9298122882434240004148) (lf 15638257863) (lf 15638257863))) (node (node (lf 14161191059) (lf 3457325) (lf 114358336749576) (lf 14161191059)) (node (lf 66524816023607) (lf 136350381572136) (lf 130856380121176) (lf 66524816023607)) (node (lf 14430134419) (lf 100059182333980) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823917) (lf 1130485978969063432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1573022) (lf 3211609) (lf 7305649321597894688782) (lf 1573022)) (node (lf 8523358271) (lf 1080973874818842696) (lf 8523358271) (lf 8523358271)) (node (lf 778333) (lf 1008893184392724510) (lf 778333) (lf 778333)) (node (lf 16577880275) (lf 828747553519894548) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 7158066364012550996100) (lf 136905775554777) (lf 12349038648) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 13087637548) (lf 6789149506826970382372) (lf 11611234469)) (node (lf 44535120437257) (lf 136350046027806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 8855355984270085161004) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 6051171642093026263048) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 136347495456796) (lf 9076734934150581715000) (lf 101716973740181)) (node (lf 130306960629957) (lf 112163071557696) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487820840) (lf 9298059838636526469184) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12080816274) (lf 3391803) (lf 6789068428839538032652) (lf 12080816274)) (node (lf 136352328261814) (lf 1144008871808360492) (lf 136352328261814) (lf 136352328261814)) (node (lf 65426915254295) (lf 1008901980485435420) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826572574823) (lf 1130534357481406472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29140078370853) (lf 3162467) (lf 8560117990604973473806) (lf 29140078370853)) (node (lf 17114325151) (lf 1117004870861127756) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 819750793317302312) (lf 1826971) (lf 1826971)) (node (lf 112434676557187077582258228) (lf 1130494776001740822) (lf 112434676557187077582258228) (lf 112434676557187077582258228)))) (node (node (node (lf 10000375941) (lf 1024123) (lf 16845930564) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 13691543628) (lf 7305793448880598712356) (lf 11142328850567594852366)) (node (lf 114912455614601) (lf 17046683688) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 900815588623450158) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891447050372) (lf 3162391) (lf 90169080578056) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 918823944785068062) (lf 9002947964452679057476) (lf 9002857885867424645268)) (node (lf 16040648847) (lf 13690896460) (lf 16040648847) (lf 16040648847)) (node (lf 7449960491) (lf 9298239987019668127816) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782145171) (lf 3342661) (lf 8707601870102859120652) (lf 118209782145171)) (node (lf 1564851) (lf 963869287243235380) (lf 1564851) (lf 1564851)) (node (lf 118211661586583) (lf 123151745450012) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114718443) (lf 1130512367516958732) (lf 17114718443) (lf 17114718443))) (node (node (lf 30239724216359) (lf 3211631) (lf 7231862348601457147924) (lf 30239724216359)) (node (lf 1630403) (lf 1117010366271782998) (lf 1630403) (lf 1630403)) (node (lf 6241755165) (lf 1080963973643681832) (lf 6241755165) (lf 6241755165)) (node (lf 2023543) (lf 1130504672546062372) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764917767) (lf 139104664527037) (lf 16846028880) (lf 4764917767)) (node (lf 12953444525) (lf 16107724912) (lf 129753378816036) (lf 12953444525)) (node (lf 8560226109437932765320) (lf 105564793733166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 7379562419573154644020) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222791) (lf 3227941) (lf 7674728314962298044424) (lf 11745222791)) (node (lf 135802102669463) (lf 94560953106467) (lf 9076843028238220197958) (lf 135802102669463)) (node (lf 12396716473473078755400) (lf 138552827412566) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930605) (lf 1117024657037197396) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10478164980977407000588) (lf 3490125) (lf 9002947933666353479692) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 1135014320695902262) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332425) (lf 1008893184392364062) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175194349) (lf 1130522263255973902) (lf 16175194349) (lf 16175194349))) (node (node (lf 1035923583015338118) (lf 3424633) (lf 8781532965983954173972) (lf 1035923583015338118)) (node (lf 1026932878649893058) (lf 1144050655733727352) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321375) (lf 1144026463994478632) (lf 15101321375) (lf 15101321375)) (node (lf 140204444672231) (lf 882796796832153638) (lf 140204444672231) (lf 140204444672231))))) (node (node (node (node (lf 1204357) (lf 66528440393785) (lf 972878684984377400) (lf 1204357)) (node (lf 11611234443) (lf 286748) (lf 7674728322658879438870) (lf 11611234443)) (node (lf 44535120453701) (lf 17046683676) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 819749695819005996) (lf 843877) (lf 843877))) (node (node (lf 9195012228) (lf 3195139) (lf 15838961772) (lf 9195012228)) (node (lf 8929043885775664726162) (lf 107215269134364) (lf 135251071254566) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 139650057355316) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 8855301946572114755638) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3506479) (lf 9003056017858387312648) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 783720904101576748) (lf 135255500439656) (lf 66524279119913)) (node (lf 64327403610181) (lf 131948911853596) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127590605) (lf 828747552714588168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15033958558) (lf 3440987) (lf 90169483231246) (lf 15033958558)) (node (lf 4228243487) (lf 1144024269602144328) (lf 4228243487) (lf 4228243487)) (node (lf 1007711) (lf 9371909846634584522782) (lf 1007711) (lf 1007711)) (node (lf 2007157) (lf 1130522263658627092) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 136905775325369) (lf 936856485035114564) (lf 2483101701)) (node (lf 11611185293) (lf 12080930868) (lf 8560036937906308562980) (lf 11611185293)) (node (lf 57730333810761) (lf 11677319208) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 8855401020266358947884) (lf 1892547) (lf 1892547))) (node (node (lf 5167489035) (lf 3211529) (lf 7231790284410349322248) (lf 5167489035)) (node (lf 103916265447573) (lf 138551552344092) (lf 127555697705016) (lf 103916265447573)) (node (lf 8707800064226900869260) (lf 131954281152576) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789404873) (lf 8855446067257749012544) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 3350935) (lf 8707529812508821061644) (lf 1237015)) (node (lf 499755) (lf 900827139535339566) (lf 499755) (lf 499755)) (node (lf 103367511432038939215151174) (lf 963870381587218460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826438291503) (lf 10402988040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88255274414891845003001860) (lf 3309923) (lf 108861181181966) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1144026468625399884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056395) (lf 1008901980485435432) (lf 2056395) (lf 2056395)) (node (lf 136905641320629) (lf 1130522263792844822) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 13221666949) (lf 2072827) (lf 1130534361642156102) (lf 13221666949)) (node (lf 16040452267) (lf 688195) (lf 8781532974780047196196) (lf 16040452267)) (node (lf 119311039013061) (lf 105564659515436) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 1008901980485746734) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3440925) (lf 7674593206973476683784) (lf 1171471)) (node (lf 65424767508503) (lf 963857187447791646) (lf 118760409858116) (lf 65424767508503)) (node (lf 1071978771065159822) (lf 136353133035596) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906726059) (lf 9372081006510169096264) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782145159) (lf 3260743) (lf 6789149493632830849036) (lf 118209782145159)) (node (lf 1466539) (lf 1144013272338382900) (lf 1466539) (lf 1466539)) (node (lf 8191327264458147414166) (lf 1117010363385823260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114718383) (lf 1130522263121756172) (lf 17114718383) (lf 17114718383))) (node (node (lf 30239724199943) (lf 3375473) (lf 90169885884436) (lf 30239724199943)) (node (lf 46734412161093) (lf 1144031961552699459) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 918844280247222312) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511255) (lf 1130512369127571492) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 10134560903) (lf 1139548160517701820) (lf 1130534362850115672) (lf 10134560903)) (node (lf 12886327468) (lf 16912449571) (lf 7231952430489609371686) (lf 12886327468)) (node (lf 1663051) (lf 117659421818926) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 7896107282434980642868) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435940877) (lf 3162407) (lf 9076680864566774104072) (lf 5435940877)) (node (lf 135801968320663) (lf 100066497314856) (lf 135253218738246) (lf 135801968320663)) (node (lf 15101206729) (lf 138553498501216) (lf 15101206729) (lf 15101206729)) (node (lf 68726792233005) (lf 9371954913417183887446) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302559) (lf 3244369) (lf 129751768203276) (lf 1302559)) (node (lf 8389107757) (lf 105564055699520) (lf 8389107757) (lf 8389107757)) (node (lf 12691900403601495457864) (lf 1144001175226744862) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 132507057856721) (lf 1071941932995690510) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 22542605918217) (lf 3375485) (lf 118757188632596) (lf 22542605918217)) (node (lf 1026932878448541828) (lf 1144052856904466556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2089183) (lf 1008923970718318632) (lf 2089183) (lf 2089183)) (node (lf 136905775440055) (lf 936839992360697894) (lf 136905775440055) (lf 136905775440055)))))) (node (node (node (node (node (lf 155653) (lf 140204310323383) (lf 1130531060959739942) (lf 155653)) (node (lf 31338833158153) (lf 3506557) (lf 7305649325995941199894) (lf 31338833158153)) (node (lf 12027736542807803314182) (lf 12080021532) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 1144037459110920232) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13355835527) (lf 14093884496544902529086) (lf 14496522328) (lf 13355835527)) (node (lf 1466419) (lf 17046986878) (lf 101166210285606) (lf 1466419)) (node (lf 15772262603) (lf 139649654702126) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 918833285667848244) (lf 7449927751) (lf 7449927751))) (node (node (lf 149538950201352) (lf 3424553) (lf 9002902895471056437256) (lf 149538950201352)) (node (lf 9076653869361651826838) (lf 109964249595944) (lf 127557308317776) (lf 9076653869361651826838)) (node (lf 132506252353737) (lf 138555109113976) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057873101) (lf 9372063014101892137072) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10551960982613777399830) (lf 3473749) (lf 6124994650483552600078) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 1144019869408149568) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043081) (lf 8264925058224903012382) (lf 136903762043081) (lf 136903762043081)) (node (lf 1990771) (lf 16845488142) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335431) (lf 66528306077753) (lf 1071957876786708536) (lf 1335431)) (node (lf 59926403964965) (lf 10603749406) (lf 114359276273686) (lf 59926403964965)) (node (lf 57729796874311) (lf 105563719991326) (lf 57729796874311) (lf 57729796874311)) (node (lf 843843) (lf 8855301941074556616748) (lf 843843) (lf 843843))) (node (node (lf 13422895236) (lf 3318163) (lf 1130538762775740532) (lf 13422895236)) (node (lf 31339638464533) (lf 112163272884252) (lf 9002893914660080746552) (lf 31339638464533)) (node (lf 100344827939109294114947084) (lf 117659958689846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 1135007169977679926) (lf 1908841) (lf 1908841))) (node (node (lf 46731190509573) (lf 3424567) (lf 134149546344456) (lf 46731190509573)) (node (lf 11511308769138242388008) (lf 94568939421740) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 102762974726248130400632900) (lf 963864884028997660) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007368016167084) (lf 1130512367248523272) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 352291) (lf 3375457) (lf 8560036925811680657422) (lf 352291)) (node (lf 12953575583) (lf 963882483530252364) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 783720896249823272) (lf 1810643) (lf 1810643)) (node (lf 68727597867093) (lf 1130534358286712852) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483200005) (lf 1121531563521933528) (lf 1071964473856475204) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 12886237248) (lf 7969822192339821985828) (lf 8707709974640019669132)) (node (lf 99135754527527676485861384) (lf 13690830888) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990851) (lf 9371954890327439704108) (lf 1990851) (lf 1990851))) (node (node (lf 5167620109) (lf 3375377) (lf 7674521149379438624776) (lf 5167620109)) (node (lf 134702859460773) (lf 774708756708950046) (lf 7674737355146901635140) (lf 134702859460773)) (node (lf 14966988999) (lf 13422461000) (lf 14966988999) (lf 14966988999)) (node (lf 9150666052579048063176) (lf 1117002666804412488) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47832447049751) (lf 3522881) (lf 82472767504396) (lf 47832447049751)) (node (lf 417835) (lf 1135002774548742190) (lf 417835) (lf 417835)) (node (lf 135804250415315) (lf 1080973869248479260) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175194347) (lf 1130484879725854732) (lf 16175194347) (lf 16175194347))) (node (node (lf 125906229436549) (lf 3260777) (lf 114358739402766) (lf 125906229436549)) (node (lf 1581245) (lf 136347495596099) (lf 1581245) (lf 1581245)) (node (lf 6510321741) (lf 900818886352863272) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461493) (lf 1130537656955863062) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543577607) (lf 68727329366109) (lf 16845946950) (lf 1543577607)) (node (lf 16040583343) (lf 14362894422) (lf 114360215797796) (lf 16040583343)) (node (lf 128106595131529) (lf 123156845821996) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 8855446057362144362542) (lf 16443580645) (lf 16443580645))) (node (node (lf 3154370575) (lf 3408159) (lf 7305739390291907379208) (lf 3154370575)) (node (lf 93694038668630720082395158) (lf 1080971123556745246) (lf 134153572876356) (lf 93694038668630720082395158)) (node (lf 5436448841) (lf 16107044948) (lf 5436448841) (lf 5436448841)) (node (lf 68727060930667) (lf 1144026463994544204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 963870386419851398) (lf 3457353) (lf 8707691942095406694412) (lf 963870386419851398)) (node (lf 2056347) (lf 100061195821110) (lf 2056347) (lf 2056347)) (node (lf 1777753) (lf 1135043453861691420) (lf 1777753) (lf 1777753)) (node (lf 62129856913489) (lf 1130537656284774412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88859811120685952352403462) (lf 3195253) (lf 8560117993903508357140) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1117024662070427760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338079) (lf 1117002666804314152) (lf 6510338079) (lf 6510338079)) (node (lf 69826975162455) (lf 1130531060825522212) (lf 69826975162455) (lf 69826975162455))))) (node (node (node (node (lf 286727) (lf 9372063017957968232630) (lf 11141341222) (lf 286727)) (node (lf 10920724715757726105608) (lf 3408255) (lf 8781388851895389683734) (lf 10920724715757726105608)) (node (lf 15503794375) (lf 13690830876) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401323098192) (lf 1135043453861691432) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 7305658333200028598407) (lf 1148555360443678942) (lf 1130537662458789992) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 107212987154460) (lf 8560226090190170095654) (lf 92487031301390908245950482)) (node (lf 1679437) (lf 112162266251316) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 1116991671688134708) (lf 6912794663) (lf 6912794663))) (node (node (lf 3422740499) (lf 3244331) (lf 8560226073697495678984) (lf 3422740499)) (node (lf 31339772813353) (lf 117658683621416) (lf 127557845188696) (lf 31339772813353)) (node (lf 7718215763) (lf 963857187447488540) (lf 7718215763) (lf 7718215763)) (node (lf 130307900154029) (lf 698136016694919176) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12819095695) (lf 3424599) (lf 6125057700878335901710) (lf 12819095695)) (node (lf 4362592311) (lf 963880282359513160) (lf 4362592311) (lf 4362592311)) (node (lf 136354006221000) (lf 8265042151815214858270) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577896691) (lf 1130493676355878932) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597579) (lf 13872496543862660726840) (lf 1130538758749208632) (lf 1597579)) (node (lf 11068532857727317475340) (lf 1597480) (lf 130851950936086) (lf 11068532857727317475340)) (node (lf 57729259986953) (lf 117658348077086) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 8855337969871575646252) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3449251) (lf 6051162634893771505672) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 131952334995484) (lf 108863999754296) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 138550679928886) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 7527172407557188288576) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645553156100) (lf 3277113) (lf 6789041407241773760524) (lf 10182981059645553156100)) (node (lf 136902151184565) (lf 1135001675037114412) (lf 136902151184565) (lf 136902151184565)) (node (lf 1761367) (lf 1135001672419213340) (lf 1761367) (lf 1761367)) (node (lf 9298240007367613317292) (lf 1044920334828765192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1400995) (lf 3490145) (lf 9076545759876487626766) (lf 1400995)) (node (lf 17114325175) (lf 1080976068271767619) (lf 17114325175) (lf 17114325175)) (node (lf 1827027) (lf 963864884028997672) (lf 1827027) (lf 1827027)) (node (lf 68727329169461) (lf 16845537300) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 10000343173) (lf 1121531562716496056) (lf 13153894427) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 13422362691) (lf 9002839860469435924516) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 16107044904) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7379517380278345973806) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 3195157) (lf 6789140484234552836104) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 864780749256523806) (lf 108864805060676) (lf 9002857885867424759956)) (node (lf 16040730767) (lf 136352864600136) (lf 16040730767) (lf 16040730767)) (node (lf 1117024664621465800) (lf 9150548940839411433544) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 10256777044239291965446) (lf 3227973) (lf 7305649320498383061004) (lf 10256777044239291965446)) (node (lf 1548459) (lf 900818892459933748) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 1008918473160097820) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114734831) (lf 1130504670935449612) (lf 17114734831) (lf 17114734831))) (node (node (lf 1026919682161262724) (lf 3195245) (lf 6051207677487115059220) (lf 1026919682161262724)) (node (lf 614467) (lf 1008923975214694486) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 918834384642424872) (lf 8389369941) (lf 8389369941)) (node (lf 1117027414004498612) (lf 16845553686) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 2617368583) (lf 14020088513050138345532) (lf 1107999867945271376) (lf 2617368583)) (node (lf 131403384938639) (lf 16107044899) (lf 8707908128071660404772) (lf 131403384938639)) (node (lf 128107668906121) (lf 139649520484396) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 819754093865517108) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3522847) (lf 9076626821371245559816) (lf 11745222795)) (node (lf 105015777091751) (lf 1144003926154002462) (lf 114362497499206) (lf 105015777091751)) (node (lf 6510223433) (lf 123159664394326) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930661) (lf 1117010363385823316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1269907) (lf 3391821) (lf 107761535320076) (lf 1269907)) (node (lf 4362575917) (lf 1080963977066709046) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 900806791724859422) (lf 53332287348809) (lf 53332287348809)) (node (lf 1657386792662138960) (lf 828747553117241358) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 127005875298439) (lf 3252619) (lf 7674728321559367811092) (lf 127005875298439)) (node (lf 125907840344261) (lf 1144046259834699888) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 1080976068271767592) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672243) (lf 16845668388) (lf 140204444672243) (lf 140204444672243))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2039929) (lf 891813891691561016) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 1335363) (lf 7674593214670058078230) (lf 7181033515)) (node (lf 14430036103) (lf 16107044892) (lf 14430036103) (lf 14430036103)) (node (lf 15101305041) (lf 9297942734051098345516) (lf 15101305041) (lf 15101305041))) (node (node (lf 2751537157) (lf 9408965512754617893054) (lf 16846225512) (lf 2751537157)) (node (lf 12282388627) (lf 95668450738204) (lf 129753513033766) (lf 12282388627)) (node (lf 51132727140421) (lf 131953475846196) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257831) (lf 8855446060660679245876) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3359023) (lf 8560262102494514708488) (lf 12013723795)) (node (lf 66524279136297) (lf 136347495456808) (lf 134154915053656) (lf 66524279136297)) (node (lf 1089988771729391762) (lf 5637472284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104396091597) (lf 738675560167014408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1835166) (lf 3277145) (lf 7674584203072756809742) (lf 1835166)) (node (lf 4228309039) (lf 1135017065582231619) (lf 4228309039) (lf 4228309039)) (node (lf 761931) (lf 8265105202209998159902) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 1130504671472320532) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1089541) (lf 136905775554745) (lf 16845832248) (lf 1089541)) (node (lf 11611234445) (lf 11678277678) (lf 7231871364596804927524) (lf 11611234445)) (node (lf 57730333745221) (lf 138549069316126) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 1008900880974118956) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3383707) (lf 6789041405042750504968) (lf 1155085)) (node (lf 99517816152213) (lf 136352529055772) (lf 114361557975096) (lf 99517816152213)) (node (lf 130305886822541) (lf 12885590080) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 8855355995265201438784) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 98966046916740) (lf 3473723) (lf 7231790286609372577804) (lf 98966046916740)) (node (lf 136352328261812) (lf 819750800632234030) (lf 136352328261812) (lf 136352328261812)) (node (lf 65426781003799) (lf 98961684070428) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129856897071) (lf 1130537656016338952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 55528357437477) (lf 3195235) (lf 101164599672846) (lf 55528357437477)) (node (lf 1581121) (lf 1135019264605519939) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 900815587817930792) (lf 1728715) (lf 1728715)) (node (lf 112434528969722038816768052) (lf 828747553654112278) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 11074117765) (lf 1040507) (lf 1044943975603830854) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 13690830915) (lf 7969876235535350530084) (lf 11142328850567594819598)) (node (lf 128107668906183) (lf 95669054717996) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 7896107279136445759534) (lf 7047258149) (lf 7047258149))) (node (node (lf 112161729912970) (lf 3277079) (lf 6789149491433807593480) (lf 112161729912970)) (node (lf 1499191) (lf 918821190502998046) (lf 9076734940747651481668) (lf 1499191)) (node (lf 1071978771065159878) (lf 117661435084876) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 109412288176133265261412394) (lf 9372026963314640552008) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 100615985488007) (lf 3162439) (lf 8781388846397831544844) (lf 100615985488007)) (node (lf 1564843) (lf 963869282075697204) (lf 1564843) (lf 1564843)) (node (lf 135804116164759) (lf 131948912214044) (lf 135804116164759) (lf 135804116164759)) (node (lf 16040943791) (lf 936833944040112140) (lf 16040943791) (lf 16040943791))) (node (node (lf 25841275035655) (lf 3244399) (lf 7969732111551181389844) (lf 25841275035655)) (node (lf 1663171) (lf 1117010363385823299) (lf 1663171) (lf 1663171)) (node (lf 8389369885) (lf 1116992771199516712) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511283) (lf 882795697320525860) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 4765048839) (lf 1139548161054703836) (lf 1044953871208480856) (lf 4765048839)) (node (lf 16174669997) (lf 16644333688) (lf 130852890460196) (lf 16174669997)) (node (lf 8560262138234951729288) (lf 109962840309806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 8855301945472603127860) (lf 15369543845) (lf 15369543845))) (node (node (lf 11745353871) (lf 3260709) (lf 7969876220142187741192) (lf 11745353871)) (node (lf 100617327796375) (lf 94568939094056) (lf 127556637229126) (lf 100617327796375)) (node (lf 14027432137) (lf 139652339056726) (lf 14027432137) (lf 14027432137)) (node (lf 62129722466349) (lf 1144046255204073556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10478164998020038606868) (lf 3539277) (lf 114358605185036) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 1144014371850010678) (lf 4094074909) (lf 4094074909)) (node (lf 66526963769429) (lf 1080950779504033822) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507192074449) (lf 1044920335231418382) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1035927981061849222) (lf 3449251) (lf 7674737328758622568468) (lf 1035927981061849222)) (node (lf 918844288368394372) (lf 1144050653250650179) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827031) (lf 117653516222504) (lf 1827031) (lf 1827031)) (node (lf 140204444672215) (lf 1130511269750145062) (lf 140204444672215) (lf 140204444672215))))) (node (node (node (node (lf 1335429) (lf 66528440295513) (lf 1130522266074546232) (lf 1335429)) (node (lf 15772000427) (lf 1335324) (lf 8560172038198548529174) (lf 15772000427)) (node (lf 48933166964805) (lf 10603528222) (lf 48933166964805) (lf 48933166964805)) (node (lf 876645) (lf 8264961094718503436332) (lf 876645) (lf 876645))) (node (node (lf 109960357789828) (lf 3219847) (lf 16846258284) (lf 109960357789828)) (node (lf 1482805) (lf 109955995164700) (lf 7305793459875714990136) (lf 1482805)) (node (lf 59928551661581) (lf 105565330604086) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 7896107283534492270646) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 3277107) (lf 9076842994153359736840) (lf 1220629)) (node (lf 66524816023593) (lf 819749701120606252) (lf 134156257230956) (lf 66524816023593)) (node (lf 48933972254741) (lf 136347495235612) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127590573) (lf 1130504670667014152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1835200) (lf 3473755) (lf 6789149494732342476814) (lf 1835200)) (node (lf 8523341871) (lf 112155823800355) (lf 8523341871) (lf 8523341871)) (node (lf 778267) (lf 8855446048566051340318) (lf 778267) (lf 778267)) (node (lf 68727597867123) (lf 1044920335634071572) (lf 68727597867123) (lf 68727597867123)))) (node (node (node (lf 4630585349) (lf 136905641238745) (lf 1130522266879852612) (lf 4630585349)) (node (lf 15906218149) (lf 12080144436) (lf 8707610890496253411364) (lf 15906218149)) (node (lf 48933703852041) (lf 12080021544) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 9150548925446248644652) (lf 1892515) (lf 1892515))) (node (node (lf 1946263557) (lf 3260681) (lf 7305577260705321746440) (lf 1946263557)) (node (lf 101716973625493) (lf 139648916504604) (lf 129754720993336) (lf 101716973625493)) (node (lf 8707854109071898132620) (lf 136352327729216) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835915977) (lf 918844280784126024) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 30238650327059) (lf 3375425) (lf 8781316788803793485836) (lf 30238650327059)) (node (lf 499739) (lf 918829992434565166) (lf 499739) (lf 499739)) (node (lf 103366625961301253300994070) (lf 1135007169977434140) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 110621361578709332567834670) (lf 16845438984) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 88255274414894044026257412) (lf 3342691) (lf 7969930266636251168782) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 117653516222531) (lf 175926223028284) (lf 175926223028284)) (node (lf 1663131) (lf 1080959575597105192) (lf 1663131) (lf 1663131)) (node (lf 139104664576181) (lf 1044920335768289302) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221798021) (lf 2089211) (lf 1130537660177088582) (lf 13221798021)) (node (lf 12819226791) (lf 1597524) (lf 107763145932836) (lf 12819226791)) (node (lf 128107132035269) (lf 109962706092076) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 8265105211006091182126) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080497675) (lf 3473693) (lf 8560036922513145774088) (lf 2080497675)) (node (lf 30239992635415) (lf 1008893184392585246) (lf 9076843027138708570180) (lf 30239992635415)) (node (lf 1071978771065127054) (lf 138552156323916) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943819) (lf 963882476215369804) (lf 16040943819) (lf 16040943819))) (node (node (lf 819742003734659206) (lf 3293511) (lf 7231871351402665394188) (lf 819742003734659206)) (node (lf 1466523) (lf 1144013269854871604) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061571222) (lf 1144031961552699420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372026984762366017710) (lf 1044920335097200652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 56628540203047) (lf 3408241) (lf 6789149498030877360148) (lf 56628540203047)) (node (lf 55531042086981) (lf 1144031966183538774) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553499295948) (lf 109956800512040) (lf 138553499295948) (lf 138553499295948)) (node (lf 69827109511223) (lf 972867685371379739) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 11208302727) (lf 9335178535360133824700) (lf 1130537661385048152) (lf 11208302727)) (node (lf 16107552940) (lf 16912769148) (lf 7674674288259443916838) (lf 16107552940)) (node (lf 7181279307) (lf 123156980039726) (lf 7181279307) (lf 7181279307)) (node (lf 7986815079) (lf 8855337974269622157364) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435940873) (lf 3211559) (lf 107761266884616) (lf 5435940873)) (node (lf 7010591510958326464662) (lf 105564055535656) (lf 8560262142076933308496) (lf 7010591510958326464662)) (node (lf 16174948553) (lf 139653010145376) (lf 16174948553) (lf 16174948553)) (node (lf 110016824881924623630630988) (lf 9298239994716249522262) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 34636696838159) (lf 3162451) (lf 130851279847436) (lf 34636696838159)) (node (lf 8389107741) (lf 963875884313002048) (lf 8389107741) (lf 8389107741)) (node (lf 12691900407449987498056) (lf 7379472335485979164702) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16175177961) (lf 1130534357884059662) (lf 16175177961) (lf 16175177961))) (node (node (lf 57727112241189) (lf 3391869) (lf 134150351650836) (lf 57727112241189)) (node (lf 1630279) (lf 10603446300) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 1080981565829988392) (lf 1826975) (lf 1826975)) (node (lf 136905775308983) (lf 1130517866820010022) (lf 136905775308983) (lf 136905775308983)))))) (node (node (node (node (node (lf 286725) (lf 140204310192311) (lf 1130533259983028262) (lf 286725)) (node (lf 57728185999397) (lf 3539325) (lf 7969732112650693017622) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 12214255644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348696) (lf 1117024657037197352) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11208417415) (lf 14093884496544902398014) (lf 16846094424) (lf 11208417415)) (node (lf 3691421747) (lf 17046683715) (lf 7674728331454972461094) (lf 3691421747)) (node (lf 13758980235) (lf 100067638165556) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 7896125296833490157620) (lf 7449927719) (lf 7449927719))) (node (node (lf 149538950184968) (lf 3457321) (lf 9076689871766028861448) (lf 149538950184968)) (node (lf 9076653868811560468630) (lf 112155286634531) (lf 134154378182736) (lf 9076653868811560468630)) (node (lf 1080987069898653896) (lf 139654620758136) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057873069) (lf 2056219) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960982613777399822) (lf 3539285) (lf 6789077437138304417806) (lf 10551960982613777399822)) (node (lf 16980091061) (lf 918844288233209928) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930377) (lf 810734799982854174) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986913395) (lf 698140415546802196) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1597575) (lf 66527500640313) (lf 1130534360702631992) (lf 1597575)) (node (lf 59926403915789) (lf 13087522846) (lf 118757322850326) (lf 59926403915789)) (node (lf 44535120453641) (lf 109961766567966) (lf 44535120453641) (lf 44535120453641)) (node (lf 942187) (lf 9298023798844391161900) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3326211) (lf 16846323828) (lf 1006739467)) (node (lf 64325255864357) (lf 13086916636) (lf 107764488110136) (lf 64325255864357)) (node (lf 100344827939109294114897932) (lf 123157516910646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642343) (lf 9150548930943806783542) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801187861) (lf 3473719) (lf 135249057988616) (lf 46732801187861)) (node (lf 106115288719541) (lf 963864889196724268) (lf 106115288719541) (lf 106115288719541)) (node (lf 102762089264516544363790356) (lf 1008900880973791260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8855504637150434525356) (lf 936833943771676680) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 417827) (lf 3408225) (lf 8707610878401625505806) (lf 417827)) (node (lf 17114341567) (lf 1008918477656555596) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 819749693805658152) (lf 1810635) (lf 1810635)) (node (lf 68727597867061) (lf 1130537656821645332) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 4630683653) (lf 1121531563521933496) (lf 1130534361507938372) (lf 4630683653)) (node (lf 1433647) (lf 12885450816) (lf 8560118002699601379364) (lf 1433647)) (node (lf 114912455614661) (lf 688168) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990819) (lf 9298276000423524368428) (lf 1990819) (lf 1990819))) (node (node (lf 5167751181) (lf 3408145) (lf 8559964864919107715080) (lf 5167751181)) (node (lf 134702322458773) (lf 783715955963707422) (lf 7969885260326791331908) (lf 134702322458773)) (node (lf 16040730823) (lf 117661166649416) (lf 16040730823) (lf 16040730823)) (node (lf 1117024664621465828) (lf 1135017065582329928) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 47832446984199) (lf 3547567) (lf 6125057699778824273932) (lf 47832446984199)) (node (lf 94905178124558540946620442) (lf 1135014320159031342) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441748119) (lf 1135017065582231580) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192090799) (lf 747682759690207244) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810742502000967812) (lf 3309929) (lf 118756785979406) (lf 810742502000967812)) (node (lf 1581241) (lf 138551552344148) (lf 1581241) (lf 1581241)) (node (lf 8389402717) (lf 98961684070440) (lf 8389402717) (lf 8389402717)) (node (lf 1135043461982863588) (lf 1107970730551590934) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 2617319431) (lf 68727329366077) (lf 1130531063778312272) (lf 2617319431)) (node (lf 16040452239) (lf 15033720928) (lf 8560262117887677497380) (lf 16040452239)) (node (lf 128107668971721) (lf 131952938975276) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 9150593962542034059310) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961448981879698046982) (lf 3440927) (lf 7674674271766769500168) (lf 9961448981879698046982)) (node (lf 93696104730989123407855654) (lf 1116999920575774750) (lf 7969930297422576746566) (lf 93696104730989123407855654)) (node (lf 62128917192781) (lf 16643981396) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722712141) (lf 8265105227498765598796) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 237595) (lf 3162443) (lf 101164465455116) (lf 237595)) (node (lf 9224227824150015983770) (lf 963870386754863158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287348821) (lf 1144052852273938460) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722695761) (lf 10403020812) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 100617059360903) (lf 3277173) (lf 8781478922788425629716) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1135039055815114819) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523604055) (lf 1135017065582231592) (lf 8523604055) (lf 8523604055)) (node (lf 69826975031351) (lf 1071946881670430756) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 548871) (lf 9150697582724241866934) (lf 16845684774) (lf 548871)) (node (lf 10920940896786378424328) (lf 3473791) (lf 9002749780780306956310) (lf 10920940896786378424328)) (node (lf 13490512007) (lf 688156) (lf 13490512007) (lf 13490512007)) (node (lf 15101321433) (lf 1144050653250650152) (lf 15101321433) (lf 15101321433))) (node (node (lf 1122313) (lf 1148555360443678910) (lf 1108013062084804712) (lf 1122313)) (node (lf 12282405043) (lf 10939072540) (lf 114360350015526) (lf 12282405043)) (node (lf 44535388921925) (lf 12080283700) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 1135006070466052148) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570224147) (lf 3375405) (lf 9002947931467330224136) (lf 5570224147)) (node (lf 66524279136309) (lf 117660831105064) (lf 9003074076237361938520) (lf 66524279136309)) (node (lf 102158438002440724053245970) (lf 1008893184392282140) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104396091621) (lf 1130481580922486792) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 8191210140077751713934) (lf 3490135) (lf 6789140487533087719438) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 963880277192015939) (lf 4362592303) (lf 4362592303)) (node (lf 1117015867454570696) (lf 8855337962174994251806) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443662547) (lf 747682760227078164) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1335443) (lf 13872496542763149099064) (lf 12348489755) (lf 1335443)) (node (lf 11068532865973856059404) (lf 11544059948) (lf 134150485868566) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 123155906297886) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 7896125292435443646508) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3482023) (lf 6789032397843495747592) (lf 11476787339)) (node (lf 93091568025198314593337364) (lf 131948912074780) (lf 7969930289725995352120) (lf 93091568025198314593337364)) (node (lf 121510062301325) (lf 139650191573046) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129453998121) (lf 900825484228100160) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 98966046916740) (lf 3326265) (lf 6051198665889813790732) (lf 98966046916740)) (node (lf 105565532897460) (lf 1135014320024813612) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254343) (lf 1144008871808172060) (lf 65426915254343) (lf 65426915254343)) (node (lf 1957999) (lf 1130531058946473992) (lf 1957999) (lf 1957999))) (node (node (lf 1466531) (lf 3514795) (lf 91268994875406) (lf 1466531)) (node (lf 12819226783) (lf 1080976073842098252) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 1008900880973791272) (lf 1827019) (lf 1827019)) (node (lf 112434676557187077582389332) (lf 738675561106538518) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 11074084997) (lf 1121530463204868280) (lf 13154607172) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 13423370312) (lf 9076626836764408348708) (lf 11142328850567594852390)) (node (lf 119311039013063) (lf 16643981352) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 7896026214343152943150) (lf 7315726437) (lf 7315726437))) (node (node (lf 94567463469188) (lf 3277077) (lf 7231862342004387381256) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 900806791725080606) (lf 7969930296323065118788) (lf 9002839869819446395028)) (node (lf 13624729743) (lf 138551887888456) (lf 13624729743) (lf 13624729743)) (node (lf 1117024664621449416) (lf 9371909869724328706120) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 100615985488019) (lf 3260741) (lf 7969732107153134878732) (lf 100615985488019)) (node (lf 1548443) (lf 900827139937992756) (lf 1548443) (lf 1548443)) (node (lf 119311441649815) (lf 1144026463994478620) (lf 119311441649815) (lf 119311441649815)) (node (lf 140203907735727) (lf 882790748511567884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8412526040113556504708) (lf 3244397) (lf 6125057704176870785044) (lf 8412526040113556504708)) (node (lf 680003) (lf 1008923977362178134) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 963870381587218472) (lf 6241820701) (lf 6241820701)) (node (lf 1135041812513980596) (lf 747687708499165220) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764852231) (lf 114852565098911132447113276) (lf 1130538760359821392) (lf 4764852231)) (node (lf 131404458745999) (lf 16107462768) (lf 9076843009546522525732) (lf 131404458745999)) (node (lf 8560262142083443769540) (lf 98967723868206) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 9150404814656219037748) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 3178789) (lf 101164197019656) (lf 96217938911367)) (node (lf 101717107859607) (lf 1144001175226966046) (lf 8560262136579375169606) (lf 101717107859607)) (node (lf 7583965257) (lf 131955757547606) (lf 7583965257) (lf 7583965257)) (node (lf 62129722662989) (lf 1080987063388209236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1269899) (lf 3440973) (lf 7969930265536739541004) (lf 1269899)) (node (lf 4362575901) (lf 1116992774085738550) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769431) (lf 918821190502776862) (lf 66526963769431) (lf 66526963769431)) (node (lf 1657386792527921232) (lf 936833944174329870) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 819750800901554310) (lf 3277175) (lf 7969876226739257507860) (lf 819750800901554310)) (node (lf 112713432342661) (lf 1135043453861691459) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843423) (lf 1117004865827602472) (lf 1843423) (lf 1843423)) (node (lf 136905775538391) (lf 828753601303609382) (lf 136905775538391) (lf 136905775538391))))) (node (node (node (node (lf 1106053) (lf 66528440393833) (lf 1130512370469748792) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 112161125400643) (lf 91269531746326) (lf 90068884478223274941366282)) (node (lf 8486466154191170060422) (lf 16643981340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101272273) (lf 7379508371979579588652) (lf 15101272273) (lf 15101272273))) (node (node (lf 4899282953) (lf 3162371) (lf 1130534364192292972) (lf 4899282953)) (node (lf 16308953267) (lf 107214061027356) (lf 130853024677926) (lf 16308953267)) (node (lf 59928820162629) (lf 136351522422836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 9150666023434607001652) (lf 16577847527) (lf 16577847527))) (node (node (lf 14161207443) (lf 3408175) (lf 9076770936559321677832) (lf 14161207443)) (node (lf 35737953542185) (lf 138549404860456) (lf 130857453863016) (lf 35737953542185)) (node (lf 64327135158341) (lf 117653515862044) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091565) (lf 747682759421771784) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15033958558) (lf 3359067) (lf 7969732108252646506510) (lf 15033958558)) (node (lf 4228309023) (lf 1135017070347386952) (lf 4228309023) (lf 4228309023)) (node (lf 778323) (lf 8855401012569777553438) (lf 778323) (lf 778323)) (node (lf 16309182643) (lf 1130511268542185492) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 872488965) (lf 136905775456473) (lf 891820488761327684) (lf 872488965)) (node (lf 15906218155) (lf 11677491246) (lf 7305658340891777351716) (lf 15906218155)) (node (lf 48933166948361) (lf 139648580960286) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 1080958476085788716) (lf 1925351) (lf 1925351))) (node (node (lf 1946263563) (lf 3522823) (lf 8559928836122088685576) (lf 1946263563)) (node (lf 134702322573477) (lf 138549404860444) (lf 118759604551736) (lf 134702322573477)) (node (lf 8707854109071898132676) (lf 117660629778496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751456828358694338600) (lf 1080969471202066496) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 98966046916740) (lf 3506491) (lf 7674512144379207122956) (lf 98966046916740)) (node (lf 516157) (lf 819750794189783086) (lf 516157) (lf 516157)) (node (lf 52232641372183) (lf 963869282075574300) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826572574767) (lf 1107970729612066824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139809902597) (lf 3228003) (lf 7674728318260832927758) (lf 29139809902597)) (node (lf 1441187619047702584) (lf 1135019269370642508) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 918829986595848232) (lf 2056403) (lf 2056403)) (node (lf 112434676557187076642734132) (lf 1130504671606538262) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 13221601413) (lf 1007731) (lf 1130531063107223622) (lf 13221601413)) (node (lf 11745452199) (lf 13691805772) (lf 8560172045895129923620) (lf 11745452199)) (node (lf 119310502125705) (lf 98967589650476) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852630117) (lf 8855337970971087274030) (lf 7852630117) (lf 7852630117))) (node (node (lf 918828891447050372) (lf 3375389) (lf 7231871349203642138632) (lf 918828891447050372)) (node (lf 31339772698647) (lf 918841536971112478) (lf 114362363281476) (lf 31339772698647)) (node (lf 999913480043151502) (lf 123158993305676) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960235) (lf 9298276015816687157320) (lf 16040960235) (lf 16040960235))) (node (node (lf 118208171532423) (lf 3211591) (lf 9002749775282748817420) (lf 118208171532423)) (node (lf 1564827) (lf 1008913530995081268) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 138546787287068) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718439) (lf 1130517865075179532) (lf 17114718439) (lf 17114718439))) (node (node (lf 56628003282983) (lf 3285391) (lf 8560027921910960783380) (lf 56628003282983)) (node (lf 1728707) (lf 1135024764781297750) (lf 1728707) (lf 1728707)) (node (lf 15101305037) (lf 900825483422728232) (lf 15101305037) (lf 15101305037)) (node (lf 66528440377431) (lf 1130511269615927332) (lf 66528440377431) (lf 66528440377431)))) (node (node (node (lf 79187223900077411688054791) (lf 1139548161054703804) (lf 1130531064315183192) (lf 79187223900077411688054791)) (node (lf 16174817455) (lf 16643981379) (lf 134151425392676) (lf 16174817455)) (node (lf 8560262142083443769480) (lf 112161863598126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 7527172400960118521908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206178758790) (lf 3309861) (lf 8560172030501967134728) (lf 783713206178758790)) (node (lf 135801968418967) (lf 95668450738216) (lf 129755660517446) (lf 135801968418967)) (node (lf 15101206733) (lf 131956428636256) (lf 15101206733) (lf 15101206733)) (node (lf 68726792429645) (lf 1144052852273938516) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10478164998020038606860) (lf 3178833) (lf 118756651761676) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 918839888039215168) (lf 8389107765) (lf 8389107765)) (node (lf 66526426865737) (lf 1116979577059868702) (lf 66526426865737) (lf 66526426865737)) (node (lf 16175194345) (lf 1130531059349127182) (lf 16175194345) (lf 16175194345))) (node (node (lf 8486322024707295297670) (lf 3187075) (lf 8560226080294565445652) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1144052854756982908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587351) (lf 131948912214056) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672183) (lf 891803996086911014) (lf 140204444672183) (lf 140204444672183))))) (node (node (node (node (lf 1597573) (lf 66528440295481) (lf 1044936279022436408) (lf 1597573)) (node (lf 15772016811) (lf 548892) (lf 107762206408726) (lf 15772016811)) (node (lf 57729259987013) (lf 94568603549726) (lf 57729259987013) (lf 57729259987013)) (node (lf 942181) (lf 9297978762848117375020) (lf 942181) (lf 942181))) (node (node (lf 109960357789828) (lf 3260675) (lf 1130537662861443182) (lf 109960357789828)) (node (lf 31339638579237) (lf 109964249595932) (lf 7674728341350577111096) (lf 31339638579237)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 9298059833138968330294) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 3391797) (lf 127552476479496) (lf 29139004465171)) (node (lf 11511308769138242404404) (lf 864785697394393132) (lf 135255768875116) (lf 11511308769138242404404)) (node (lf 64327403610133) (lf 783720896249823260) (lf 64327403610133) (lf 64327403610133)) (node (lf 130307497500845) (lf 882790748243132424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1335331) (lf 3490139) (lf 7231871352502177021966) (lf 1335331)) (node (lf 8523341855) (lf 112161125466188) (lf 8523341855) (lf 8523341855)) (node (lf 680011) (lf 9150593953745941037086) (lf 680011) (lf 680011)) (node (lf 66528306159701) (lf 1130531059751780372) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 1409392645) (lf 136905641238713) (lf 1044942876092203076) (lf 1409392645)) (node (lf 12684992653) (lf 12215148598) (lf 91270471270436) (lf 12684992653)) (node (lf 57729796874249) (lf 12214255656) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 9371909854331165917228) (lf 1990891) (lf 1990891))) (node (node (lf 3020005381) (lf 3293449) (lf 7674512142180183867400) (lf 3020005381)) (node (lf 134702591025317) (lf 139646432993308) (lf 130854232637496) (lf 134702591025317)) (node (lf 8707854107422429315212) (lf 138551351017536) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803301) (lf 8855355999663247949896) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 47830836371475) (lf 3408193) (lf 9002677717688710758412) (lf 47830836371475)) (node (lf 1007677) (lf 918841538044854318) (lf 1007677) (lf 1007677)) (node (lf 103367511432038939215151126) (lf 900825483422728220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13503521126143666995246) (lf 698136016963354636) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99517413499013) (lf 3178857) (lf 8560226076996030562318) (lf 99517413499013)) (node (lf 175926223028280) (lf 123158389325908) (lf 175926223028280) (lf 175926223028280)) (node (lf 9224371956932425629850) (lf 1116988373152940072) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104933028069) (lf 1130531059885998102) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 7231862348606289805445) (lf 2056435) (lf 1130538759688732742) (lf 7231862348606289805445)) (node (lf 11745419407) (lf 14362001443) (lf 8560181053094384680996) (lf 11745419407)) (node (lf 114912455598217) (lf 112161729380396) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 9150548926545760272430) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3490077) (lf 9002758780282980319240) (lf 3154239499)) (node (lf 65424633258023) (lf 1008913529518686238) (lf 127556503011396) (lf 65424633258023)) (node (lf 1071978770662473870) (lf 139651667968076) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943787) (lf 1008918473160163404) (lf 16040943787) (lf 16040943787))) (node (node (lf 963857191810515078) (lf 3342663) (lf 8781397853597086302220) (lf 963857191810515078)) (node (lf 2056371) (lf 864791194952532022) (lf 2056371) (lf 2056371)) (node (lf 9076770979996205891734) (lf 1080987063388209180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1974385) (lf 1130531059214909452) (lf 1974385) (lf 1974385))) (node (node (lf 88858040197222780681601030) (lf 3457393) (lf 91269397528596) (lf 88858040197222780681601030)) (node (lf 46734412128261) (lf 1135030264486920288) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 963880277192015912) (lf 1826911) (lf 1826911)) (node (lf 66528440148023) (lf 972867689868099620) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 13355786375) (lf 2089087) (lf 1130538760896692312) (lf 13355786375)) (node (lf 131954281660588) (lf 16912449603) (lf 8560118003799113007142) (lf 131954281660588)) (node (lf 5167996939) (lf 131953073193006) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 9150485879449511854132) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435924489) (lf 3260711) (lf 7674737322161552801800) (lf 5435924489)) (node (lf 9076653869361651925158) (lf 109955994943523) (lf 9076770976141740277840) (lf 9076653869361651925158)) (node (lf 16175079633) (lf 136355548954736) (lf 16175079633) (lf 16175079633)) (node (lf 110016382146554406048989228) (lf 9372026971011221946454) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 52228882882575) (lf 3375445) (lf 6051198666989325418510) (lf 52228882882575)) (node (lf 12953559221) (lf 1080969474624847936) (lf 12953559221) (lf 12953559221)) (node (lf 12691900407449987481672) (lf 8264916051025648255006) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16175177937) (lf 1130537656418992142) (lf 16175177937) (lf 16175177937))) (node (node (lf 31338833174537) (lf 3416479) (lf 135249863294996) (lf 31338833174537)) (node (lf 56630687883271) (lf 327708) (lf 56630687883271) (lf 56630687883271)) (node (lf 17114587295) (lf 1117010363385823272) (lf 17114587295) (lf 17114587295)) (node (lf 140204310421719) (lf 972868789379727398) (lf 140204310421719) (lf 140204310421719)))))) (node (node (node (node (node (lf 548869) (lf 9372063017957968363734) (lf 1071947981182058534) (lf 548869)) (node (lf 57727112224777) (lf 3359103) (lf 8560027923010472411158) (lf 57727112224777)) (node (lf 12027736550504384708614) (lf 12885426204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1585320401457348688) (lf 1135039055815114792) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13355901063) (lf 14093884496544365527102) (lf 1130533264412213352) (lf 13355901063)) (node (lf 3557187603) (lf 17047249022) (lf 107763280150566) (lf 3557187603)) (node (lf 1925323) (lf 105565196386356) (lf 1925323) (lf 1925323)) (node (lf 7986798663) (lf 8855355988668131672116) (lf 7986798663) (lf 7986798663))) (node (node (lf 1543675923) (lf 3162411) (lf 108860778528776) (lf 1543675923)) (node (lf 1515577) (lf 112163272884264) (lf 135253889826896) (lf 1515577)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 139104127639757) (lf 698134917183275016) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671546511) (lf 3359063) (lf 7674521152677973508110) (lf 10671546511)) (node (lf 16980091053) (lf 109964249694280) (lf 16980091053) (lf 16980091053)) (node (lf 123159866687688) (lf 8264961087021922041886) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852679251) (lf 1130485979774369812) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 1204363) (lf 13872496543863466164312) (lf 1130537659237564472) (lf 1204363)) (node (lf 11068316684945203691532) (lf 1335336) (lf 127553416003606) (lf 11068316684945203691532)) (node (lf 57730333745223) (lf 112160789856286) (lf 57730333745223) (lf 57730333745223)) (node (lf 942147) (lf 7527172396562072010796) (lf 942147) (lf 942147))) (node (node (lf 5033287691) (lf 3350935) (lf 16510050422) (lf 5033287691)) (node (lf 64325255864341) (lf 117653515821084) (lf 9002902921859335503928) (lf 64325255864341)) (node (lf 130305886871749) (lf 131953610063926) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642341) (lf 8855446061760190873654) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182981059645553156114) (lf 3178809) (lf 5534662810227242549260) (lf 10182981059645553156114)) (node (lf 136901614297269) (lf 1008900885470511148) (lf 136901614297269) (lf 136901614297269)) (node (lf 102762974726248130400632852) (lf 1080958476085461020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368015970476) (lf 1130517864806744072) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1351843) (lf 3440993) (lf 8781397854696597929998) (lf 1351843)) (node (lf 12819292335) (lf 1008918479804039244) (lf 12819292335) (lf 12819292335)) (node (lf 2056413) (lf 900814488306286632) (lf 2056413) (lf 2056413)) (node (lf 66528305913909) (lf 1130538756333289492) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 4630814725) (lf 1121531563521802424) (lf 1130537660042870852) (lf 4630814725)) (node (lf 61026049810471) (lf 13087801408) (lf 8707691955289546227748) (lf 61026049810471)) (node (lf 119310502125765) (lf 14362001448) (lf 119310502125765) (lf 119310502125765)) (node (lf 1597603) (lf 9372080991117006307372) (lf 1597603) (lf 1597603))) (node (node (lf 42334217805837) (lf 3457297) (lf 82472499068936) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 783713201077731358) (lf 8560181070686570725444) (lf 6936804533563976614036)) (node (lf 14027382927) (lf 123158724870216) (lf 14027382927) (lf 14027382927)) (node (lf 1080992019110461640) (lf 1144024264971288648) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10256777031044682629126) (lf 3178821) (lf 6789140486433576091660) (lf 10256777031044682629126)) (node (lf 1564861) (lf 1144009973803499566) (lf 1564861) (lf 1564861)) (node (lf 122610110881991) (lf 112155823800348) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175194343) (lf 1130494775330652172) (lf 16175194343) (lf 16175194343))) (node (node (lf 1026919682631049378) (lf 3342697) (lf 127552879132686) (lf 1026919682631049378)) (node (lf 565315) (lf 139646433132611) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 1080962874132037672) (lf 6510321693) (lf 6510321693)) (node (lf 9298276040563618513076) (lf 1130538756467507222) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4764803079) (lf 14020088513050675347548) (lf 1130534362313244752) (lf 4764803079)) (node (lf 96218744414351) (lf 15033172035) (lf 8707836070477622345764) (lf 96218744414351)) (node (lf 119311039013001) (lf 136350985551916) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 9371954891426951331886) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3473695) (lf 8560117987306438590472) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 1134993975838007326) (lf 8560226107782356140102) (lf 93696104730989123407855638)) (node (lf 6510223437) (lf 16912449620) (lf 6510223437) (lf 6510223437)) (node (lf 68726792478797) (lf 8855401037858544992332) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 253979) (lf 3293515) (lf 7674728317161321299980) (lf 253979)) (node (lf 1548349) (lf 1008906383028650038) (lf 1548349) (lf 1548349)) (node (lf 48934106603593) (lf 774706000279437342) (lf 48934106603593) (lf 48934106603593)) (node (lf 13577312605488510992464) (lf 16845471756) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 127005875364007) (lf 3342709) (lf 101165002326036) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1135039060579942512) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 1144024264971190312) (lf 6376054815) (lf 6376054815)) (node (lf 113039213253971786519593014) (lf 1130537657895387172) (lf 113039213253971786519593014) (lf 113039213253971786519593014))))) (node (node (node (node (lf 155659) (lf 9372063017957162926262) (lf 882806692436803640) (lf 155659)) (node (lf 1400875) (lf 3506559) (lf 9076536757075279380502) (lf 1400875)) (node (lf 127008023060679) (lf 14362001436) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321425) (lf 7379481350381815316524) (lf 15101321425) (lf 15101321425))) (node (node (lf 2751537159) (lf 1148555360443547838) (lf 1130538761970434152) (lf 2751537159)) (node (lf 12148170899) (lf 94568939094044) (lf 118758396592166) (lf 12148170899)) (node (lf 59928820162635) (lf 117659824472116) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577798375) (lf 8855401024664405458996) (lf 16577798375) (lf 16577798375))) (node (node (lf 10134659219) (lf 3391789) (lf 9076734907762302648328) (lf 10134659219)) (node (lf 35737953558569) (lf 131952334995496) (lf 129756868477016) (lf 35737953558569)) (node (lf 16309215443) (lf 95660598951964) (lf 16309215443) (lf 16309215443)) (node (lf 132507057823949) (lf 1130484879457419272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 15101075615) (lf 3539287) (lf 7231862345302922264590) (lf 15101075615)) (node (lf 4362592287) (lf 1080973869248479299) (lf 4362592287) (lf 4362592287)) (node (lf 136354476007624) (lf 8265060166213724373022) (lf 136354476007624) (lf 136354476007624)) (node (lf 16443662515) (lf 1130494775867523092) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1597587) (lf 136905775554793) (lf 12349300792) (lf 1597587)) (node (lf 11068532865973856010252) (lf 11543273516) (lf 135249997512726) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 131951999451166) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 8265060173910305767468) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3514795) (lf 5534662808028219293704) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 131954482479132) (lf 8560226100085774745656) (lf 93091568025196665124454420)) (node (lf 130306155323533) (lf 109964048269376) (lf 130306155323533) (lf 130306155323533)) (node (lf 108807751488355205487820872) (lf 8855337980866691924032) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10000416900) (lf 3359035) (lf 6124985642184786214924) (lf 10000416900)) (node (lf 136351858475188) (lf 1144008874291871788) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106488855) (lf 963865983540641820) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856929839) (lf 1130533257969762312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1351717) (lf 3539297) (lf 7674674275065304383502) (lf 1351717)) (node (lf 17114325167) (lf 1117004868713644108) (lf 17114325167) (lf 17114325167)) (node (lf 2056415) (lf 1080958476085461032) (lf 2056415) (lf 2056415)) (node (lf 112434676557187077582389300) (lf 747682760361295894) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 13221568645) (lf 2056315) (lf 13154345028) (lf 13221568645)) (node (lf 11142328842320922066958) (lf 13690830883) (lf 101166076067876) (lf 11142328842320922066958)) (node (lf 128107132035271) (lf 16912449576) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 8264961095818015064110) (lf 7852597349) (lf 7852597349))) (node (node (lf 112159649513604) (lf 3293461) (lf 7305649318299359805448) (lf 112159649513604)) (node (lf 9002857884217955877012) (lf 900827138461597726) (lf 8560226106682844512324) (lf 9002857884217955877012)) (node (lf 14966907023) (lf 139651399532616) (lf 14966907023) (lf 14966907023)) (node (lf 7449976939) (lf 9150666034429723279432) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 3293509) (lf 8560027917512914272268) (lf 118208171532435)) (node (lf 2056381) (lf 98966985932852) (lf 2056381) (lf 2056381)) (node (lf 135804250415255) (lf 117653516222492) (lf 135804250415255) (lf 135804250415255)) (node (lf 16175194287) (lf 1130511268005314572) (lf 16175194287) (lf 16175194287))) (node (node (lf 1368103) (lf 3162479) (lf 6789140490831622602772) (lf 1368103)) (node (lf 1614019) (lf 1080981571400237142) (lf 1614019) (lf 1614019)) (node (lf 8389369933) (lf 1008906378532012072) (lf 8389369933) (lf 8389369933)) (node (lf 1135043461982748852) (lf 828752501791981604) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 2617434119) (lf 139104664527069) (lf 13959913552) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 16107044931) (lf 127554355527716) (lf 8781505959233624260750)) (node (lf 7969930299079227113608) (lf 100067235512366) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 9297978767246163886132) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 3195173) (lf 7305793433487435923464) (lf 10671480967)) (node (lf 135802102669479) (lf 1144021518340046878) (lf 118760544075846) (lf 135802102669479)) (node (lf 7584096337) (lf 136353804124246) (lf 7584096337) (lf 7584096337)) (node (lf 68727060930637) (lf 1144037459110920276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478020865789331144716) (lf 3457357) (lf 8707800028486463782924) (lf 10478020865789331144716)) (node (lf 8389140541) (lf 1135007172595253302) (lf 8389140541) (lf 8389140541)) (node (lf 66526426882121) (lf 86867056066590) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507192107241) (lf 1130517865209397262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035927981531652258) (lf 3342711) (lf 8560172037099036901396) (lf 1035927981531652258)) (node (lf 125907840311429) (lf 1135043458626453624) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114603743) (lf 1135019264605519912) (lf 17114603743) (lf 17114603743)) (node (lf 136905775538359) (lf 1130504672680280102) (lf 136905775538359) (lf 136905775538359))))) (node (node (node (node (lf 1138821) (lf 66528440393817) (lf 936849887965347896) (lf 1138821)) (node (lf 11745468587) (lf 131954482479139) (lf 101165136543766) (lf 11745468587)) (node (lf 1646665) (lf 16912449564) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 9297969755648862617644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 1130537662727225452) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 105564055535644) (lf 134151559610406) (lf 16308920467)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 9372080995515052818484) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161436819) (lf 3457327) (lf 118756383326216) (lf 14161436819)) (node (lf 66524816023605) (lf 139648916504616) (lf 134155988795496) (lf 66524816023605)) (node (lf 46734814781461) (lf 123151745089564) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057627309) (lf 1130494775062216712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 15033958558) (lf 3391835) (lf 8560027918612425900046) (lf 15033958558)) (node (lf 8523341879) (lf 1144024264971190339) (lf 8523341879) (lf 8523341879)) (node (lf 778315) (lf 9298122870339612098590) (lf 778315) (lf 778315)) (node (lf 9224480056519836713138) (lf 1130512368053829652) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 136905775456441) (lf 1130512371275055172) (lf 1409359877)) (node (lf 12684992677) (lf 13087653934) (lf 7969741127546529169444) (lf 12684992677)) (node (lf 57729259970569) (lf 11543085096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 1144008871808499756) (lf 1990887) (lf 1990887))) (node (node (lf 3020005387) (lf 3178761) (lf 78074452492296) (lf 3020005387)) (node (lf 134702322573461) (lf 138546787147804) (lf 8781695115361749106744) (lf 134702322573461)) (node (lf 8117504253868195217548) (lf 123158187999296) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 8855401031261475225664) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12080816260) (lf 3522875) (lf 8559955859918876213260) (lf 12080816260)) (node (lf 499763) (lf 864786796906020910) (lf 499763) (lf 499763)) (node (lf 65426780905495) (lf 1080962874132037660) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438324271) (lf 1130538755527983112) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 88255274378863047984037892) (lf 3260771) (lf 107761669537806) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1144026466477916236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1728667) (lf 95663149137960) (lf 1728667) (lf 1728667)) (node (lf 139104933028083) (lf 1130511268676403222) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 11074183301) (lf 1007723) (lf 1130533262130511942) (lf 11074183301)) (node (lf 11745452175) (lf 1335380) (lf 8707745998485074772004) (lf 11745452175)) (node (lf 128106595147913) (lf 100067101294636) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 963865983540953134) (lf 7315693637) (lf 7315693637))) (node (node (lf 112161729912964) (lf 3391773) (lf 7305658325498614562824) (lf 112161729912964)) (node (lf 65424767508519) (lf 107212987596830) (lf 8560262135479863541828) (lf 65424767508519)) (node (lf 1071971074081079438) (lf 131955086458956) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726091) (lf 9372062992111659581512) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3227975) (lf 90169349013516) (lf 118209782210711)) (node (lf 2056383) (lf 1116991674574110772) (lf 2056383) (lf 2056383)) (node (lf 9076798002144061571270) (lf 139646433132572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16040911023) (lf 972862741059141644) (lf 16040911023) (lf 16040911023))) (node (node (lf 56628540153895) (lf 3342703) (lf 8707601874500905631764) (lf 56628540153895)) (node (lf 1613893) (lf 1135024766928781398) (lf 1613893) (lf 1613893)) (node (lf 16980386013) (lf 1080969471201902632) (lf 16980386013) (lf 16980386013)) (node (lf 66528440377399) (lf 891802896575283236) (lf 66528440377399) (lf 66528440377399)))) (node (node (node (lf 9597689991) (lf 1139548161054572732) (lf 1130533263338471512) (lf 9597689991)) (node (lf 16174817453) (lf 16644595832) (lf 135250937036836) (lf 16174817453)) (node (lf 8560262142083443753096) (lf 11677630510) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 900818887158333492) (lf 1892455) (lf 1892455))) (node (node (lf 1006739465) (lf 3326245) (lf 9002893888271801679880) (lf 1006739465)) (node (lf 105015642742935) (lf 107214061027368) (lf 134153707094086) (lf 105015642742935)) (node (lf 16174948557) (lf 136354475212896) (lf 16174948557) (lf 16174948557)) (node (lf 68726792429613) (lf 8855446079352376918102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 85837127663780156267462668) (lf 3211601) (lf 127552744914956) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 918841539252813888) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 1134993975837786142) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175194321) (lf 1130533258372415502) (lf 16175194321) (lf 16175194321))) (node (node (lf 31338833174565) (lf 3219847) (lf 114359142055956) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 1144052852273938499) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 14967038111) (lf 138546787287080) (lf 14967038111) (lf 14967038111)) (node (lf 136905775440087) (lf 1130512369261789222) (lf 136905775440087) (lf 136905775440087))))) (node (node (node (node (lf 1138823) (lf 66528440164409) (lf 1130531062167699512) (lf 1138823)) (node (lf 8633859947400709554314) (lf 1597468) (lf 108861718052886) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 95668115193886) (lf 40136939708425) (lf 40136939708425)) (node (lf 827459) (lf 7379562415175108132908) (lf 827459) (lf 827459))) (node (node (lf 109960357789828) (lf 3285391) (lf 1130538762373087342) (lf 109960357789828)) (node (lf 31339638579221) (lf 112161125400604) (lf 7969876246530466807864) (lf 31339638579221)) (node (lf 100344237589254090412032012) (lf 112162400469046) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 9371846809433940754486) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190509587) (lf 3424565) (lf 129751499767816) (lf 46731190509587)) (node (lf 11511308765289750364200) (lf 918828892922937388) (lf 135255903092846) (lf 11511308765289750364200)) (node (lf 51132995510293) (lf 810742494416699420) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127393965) (lf 1130511267736879112) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 303139) (lf 3539291) (lf 7674593210272011567118) (lf 303139)) (node (lf 12953575607) (lf 112163272949836) (lf 12953575607) (lf 12953575607)) (node (lf 104576584825608356753915930) (lf 9371954882630858309662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415253) (lf 1130533258775068692) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 2483134469) (lf 136905641107641) (lf 1130531062973005892) (lf 2483134469)) (node (lf 15906218125) (lf 12214362166) (lf 7231952429390097743908) (lf 15906218125)) (node (lf 57730333745161) (lf 12885426216) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 8855446056262632734764) (lf 1925315) (lf 1925315))) (node (node (lf 5167489029) (lf 3326217) (lf 8559955857719852957704) (lf 5167489029)) (node (lf 134702591025301) (lf 139651063988252) (lf 134152767569976) (lf 134702591025301)) (node (lf 8707854109071898083468) (lf 139650862661696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899593) (lf 963880277192114248) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 30238650327047) (lf 3473729) (lf 81373255860236) (lf 30238650327047)) (node (lf 516147) (lf 1008901984982138926) (lf 516147) (lf 516147)) (node (lf 103367511432038389123694614) (lf 105558753935388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13503584177088541540398) (lf 1130481581190922252) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 125906229502117) (lf 3211625) (lf 8781587005880947834894) (lf 125906229502117)) (node (lf 175926223011896) (lf 131954482479188) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 1135002771930857512) (lf 1810525) (lf 1810525)) (node (lf 139104933028021) (lf 1130533258909286422) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1105927) (lf 2056427) (lf 13288824902) (lf 1105927)) (node (lf 16040452263) (lf 14362632278) (lf 8707755005684329529380) (lf 16040452263)) (node (lf 128107668906181) (lf 11543412780) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 9298122879135705120814) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497671) (lf 3522845) (lf 91268592222216) (lf 2080497671)) (node (lf 65424633258007) (lf 1080953531370700830) (lf 129755526299716) (lf 65424633258007)) (node (lf 1712209) (lf 14362001492) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1080976068271833164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963870386419851410) (lf 3375433) (lf 91268860657676) (lf 963870386419851410)) (node (lf 1400987) (lf 900819991971561526) (lf 1400987) (lf 1400987)) (node (lf 9076798002144061472918) (lf 1144037459110920220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856946281) (lf 1130533258238197772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811084653856798556166) (lf 3482023) (lf 7305739396888977145876) (lf 88859811084653856798556166)) (node (lf 55531042021381) (lf 1144037463741677664) (lf 55531042021381) (lf 55531042021381)) (node (lf 6510338135) (lf 1008916274136809512) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260759) (lf 972867687720615972) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10134610055) (lf 69826975227999) (lf 14496235547) (lf 10134610055)) (node (lf 16107700398) (lf 16913031292) (lf 8707691956389057855526) (lf 16107700398)) (node (lf 12175328511995280900106) (lf 136351119769646) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7047274535) (lf 9298059832039456702516) (lf 7047274535) (lf 7047274535))) (node (node (lf 149534520999944) (lf 3309863) (lf 7969885227341442498568) (lf 149534520999944)) (node (lf 9076653869361651925142) (lf 109962102112296) (lf 118761215164496) (lf 9076653869361651925142)) (node (lf 123709085556937) (lf 138554572243056) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824868412175078228012) (lf 9372026976508780085344) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10551816850382935736334) (lf 3391829) (lf 7674512145478718750734) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 1116998271643877440) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509769) (lf 6715398556030482104350) (lf 123709622509769) (lf 123709622509769)) (node (lf 16175145169) (lf 1130538755930636302) (lf 16175145169) (lf 16175145169))) (node (node (lf 57728185999399) (lf 3441021) (lf 6125057705276382412822) (lf 57728185999399)) (node (lf 12027736550504451858498) (lf 11543085084) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1843297) (lf 1144031961552699432) (lf 1843297) (lf 1843297)) (node (lf 140204310421687) (lf 1130522264866586662) (lf 140204310421687) (lf 140204310421687)))))))
set_option maxRecDepth 524288 in
private def p38546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f5e1e38651085e0f929eac23506c94f4e3c685bca79b0a8c329804303714f0e32884330d69249e18f88f913ea249a9ddc217015a03d29dbc10f025d035e2fe83b11121034e069801701ad4e5e9cb8604a76b216c2fa8805111d4ece1d2885b0fd6223a7b7c38d1edd4ebe42987d911014eae1bc86f910d54ea63039397877626ac4d6894090f3216c1d285ef111e1a541c085d710f21b5409b44a58bde4da2250c4a10b2612929bec5cf0dde4cf29b4c85b074a2242909c53d23834e1c47251bf82ca181428e8172a37b176443c51b9890e217c2fc875111220d4c36f413790b221dc43c878b0cd21922098c131003204da051c1a7009a19c415e81ca8143028c00a80a0a36b01e405051af80b20fca44dc8b91133004c44d8898a357216c3f5888f0b561e5a8d4c607110e469e99889a2a3470ebc44951a18cca0fc28cfc6670d8d467632981b685ef06a417b519b87a24e5a17bc2ed03e50246048806305ee019c90f4ff98756223217bc09101fa018c032806100be0bdc90993ab119f06a434f81f09147228c46742f78122018c032806105ee4eda222c6d504850bde34f81a900be07c4048806300c24ea20e6c54b08290246032806701224a2404881cd00ce01848dc426783521a4c0f841cd80be061c0e6809100ce097407a816d277a0bdc179919b20c60d920e6c0ad04ce03d2048c0fd011e0244032806100be07342228ff9233e3fec8d7818722fe058c0ae83a704ae044c1b2919b8786064247bd3bb18e511160e6806500c2017c2638445102623dc8ce91a32336468430a844d0b19466e409881b104a20848d5919b23521a6c3c582f1101923de409854d0aaa46848d5881b102e468c8d4877f089e4da2222c06100ca073426393cd088a468430a93b2801b003400093ae888b131c03081cd00ca13148d3805f279a46748d1808f012223dc22251a58b7a045428948f78cf20194030808f01220034000865126fa23dc35a849b018a462c4df91a50476226c62d8c61129213e41f3856518c546be2048c40a33b0f4422786910829464e14682fc839b017c0d4869f039a07c28bfc18727aa03d27b7c36f077507369da82f305ee0be417693d301fa023c048806104ba097c12a8f6d1ede46bc8e091bf06ca310434081cd088e114c8da91bd103a23dc9be9193018a08dc61b41cd81fa4f4c030825d1ede4ed417982f71eda09541b283c30122023c620825f237e0be48e082ed235e06a405991bb103e31340e6844903362ff447080c31885073603091bb235e02348de8477109207348c9919d27860a6c8bf82c3821e016409941cd8cde016c11b82c3039924a64778928a7ab009c0ae499393ea26f244fc89f132615e29e9c69f00be0f449e6841509e6023c62180c317f94f460d481f2a79f043c0b053cd8812023c0488c409127216c449492b93aa24aa9e3c3cf278d4f2e1e781a700b600c29e4c2b505860d929e3c3f909e60fda9e1c2a3233b002c0008679104a194c9e14445a33a111462053c58cd612c41f853b580be4ed2465c9f71195273e4fa89ce9ef7130426185510b793de67bd8f790b794f0e35a81b9278323bc4df53bf8ce6016c1fa494f9342253a9dec18702b6009c07a53bb8e6a333a9dcc1a903d94ede263918291df27dc47753b583524e329d9c44d0b0d4ec61848c3aa72f1534226841491ef19e4328800b00024e5c35a80c5138e06dc453c8a711ed02c60b680b084b7096c12a8364a75f194435a937907cd349e06180c51a4d4eb64ea8992a757461c12e921291c3175424084f5096d22ce47088b31346181a4ecc9d90ed94ea612e9188a74f216c0fa86990d3a224a9d2c69d03e54e8e087815aa74318f43e3539f831e2fea9ced3890c0d4e6e42d85f90eb222429ccc1a90d3e07d29cbc67926f923364ea88cc939b27ac4e653958baa12da9c9c3852723216443c538f93ee25229c6c69f03e5261e5048986a717235c4d2490f93fa243a9c4d33b134926364d6898ca70f22ac4c55385929e268447a53838af24e064a489f713214dfe48f89f311b1223642d888ca6fb0034000865107ca4dee35a9379929227dc4df53778f4a0dd443453758daa1c8a503ca070ed11b3631588088d971b2c31586cca6e722bc50153718d2a2022503ca07141227624eec769115b22b44ee535386ee4d4a9b7d33113f14d8e1b99362a6db1e94644536b835606b41b253698cc61b329b3c8f913ea251a9b2c859070e1c7c43d534790a24d1a9b1c8510ba61e944345361915a231c080535f927a235e4fe88d6920f4d241db4897912e241c10a491d93fa24729aec3d307aa16f29adc5690a12149a9acc5090a794d5e06581bd04854d56378822ca6a7174c378886aa6a30a349a6534f86de0db46a2534d842e0e0c1b2534b82ca174c0b95349a67624f2725c38d0716392a9a3c5d310d14d1633783f6a68723b49a0c9f511f1250e50883b7116322c44a149b1912e26c4314491793be245a99fc25113b2244e5048912a67b1da443589db267727f44fd533982ce0e3c1dd8185266f24ec99aca0911c14cce50788e9935a23a2998ca09140d4cbe1dd932d940e282449d532b871a4ca61b68165077603044a08175115f22bc46e532782ca03040ba932582020efe46b89fd11890ef61df83350779182e0b285c706da05ca304c60b0b221822991c48709a5) (ReplayFast.packedGroup 6 0x1ec0f9490192722402a69c1ff29a55296025895380f2026247cc1a1079223e44a981e1294a1012aa3c04b2a6d55160278098aa87120425d5541809e11849ec53238daa4c8aa9fc07902c2006404c553d8d2a1b54324553b808a4f0c9bc946caa7301ec04c553780f6027aa9ac1ff103a5044a99d3fd0d694e960d482f9274954c6a3886b2aa5f22644aa552d8b661582a95c5fb2a53120426941f3835207caa93c5232a4b26944bfc9fd12fd51b61e3865128d9548e9af83b4aa270f24a8951a5a7a64692a90d47b100d0f9e1e383e6aa3f20fc2c5551d83420782a69c1a10cfe534aa5dc6d92975546e1c28364a9230684a5e8249292107d604281a905f207d2a8cc67d0805545e327882128694e360d4938caa2b00dc04b40eb81d600c2a89c52f0809262e2cf898b13e626629c6c2ed271951ce33e947283e71a740f95511a6f250d2a11d423117d468e3ac91a2a8a7021ca2944cf899e16f24f7c3d1010e155420a468983fa0194344881913dd46a62f091a8aa1f15c4672550d873e0bfaa85c7750d8d54261d98190aa0f0a9c40c8926939727dc4e544db890216f226bc4d70b5a136a493c1fd05ae249ca0848c193ea23024e9c9eb13a55126033810705c214dca249498aa0b1cf4480893913ad524e3329492aa07061c0ae5501809e026a497ca09125e0d12a7fc3c5050153f608394fb8a36011409454f98a3a15e2a7bc6350d8953d61c182cea9e717b430b54f18f16201aa77c271032153b633086d50ede1c920a5c0e3029553ae16a9498a9d3115c05054e78096026aa72c1a9271927bea0887850fd227bc48054e38ff60c02a70c7fb0ab90fde1e783f6a9bf1a3c36254dd8b6616b42ab54ad809602624a4c94913ee01cca5654db80920262a6cc0490135535e23194a2a9ab011428d810707ce05244a388d193ea2342a69c2d503c153462d98556a9870f3c02a94c28573095c1b242b1848a1cf2055c3c501560644199833107520ae41588364a99f120426c541183425042a66c9490a3627dc4c8857ca9971b3c37e54c98cca1b12a63c1070291514e34883d108a6514aa62c25d04cd51fea3f895aa98712cc1fa54c18c1a16320e6c3d10d1e114c0e654bf8d061cf2a5ec683080552ee12b8235015a087aa5cc7eb0c9152de033948ca96b1e3c1b249ef927227baa59c3c504fd26ce4fb89b30c5152c6390872510e24f52a57c6910892528aa56c955281902ae02880ab04660332a55c02701a952a633086c4a94f068403294118d1250420f9c2ef03e5529629582d302c1524e1e79492a947199436454a191ae238aa4fc21d06c9527601d93f0a937068434482e103c1524e02c9492a933068434581e0a92f1a4c17b54958d264f42a49c45f07ed52464ad947f03bd523e02893b6a91b0f24343852d0809522e12f8266a913105c0505345802a00949a2423d847a08cc1b25487a71e2552a42c0152907008409754819016203434a84a4a8ff268447f547792b651dc3575421a842251aa3ec6af048a1d7413f547b8c7a1d6a2a4c23f096603422a2c5490a8a16f2a3cd4710d6951de4d089c4a8eb1ad4a39c40328e34f844de53f1878e196c28c83e688030f24200455f87a2112c9f8455d8aba16ac2af546f8f1619bc324546d8a360f9aa35c3cf268951a601d8096a8b70b84a2d5467879210140a388d312b1519634385370809518ea1a8067138a518604b88bd934222f2181c69b00fa1052180c30106a20c0aa2fc66310761b22a2ec663107a1b229e6c19f2799516e0d0944ca8b30134a2bc07d013d5156321863728a7153420a5451803200540ad544f802a0572a00c1a103fa077ca008096a89b19fc03781e0a8971e2c419880ca893052447ec8fd11a72754469544788d60282168c7f30fea057a166c2d106920b32a22c16710a617841ce88852666060aa21c5f30812155a9c6c089271951062fc874b11154e6e1d7939aa87f116c33286c282c7012404c801f01a1057e0b1802102bd3fe63fa8ff8a87b0c543e4543b834e014c0e247cf86160c5464d47c9992a0c6c643472b89021352393c7cf0c5e1f22316c72b0c5a1c9aa1cc8510b9e03149d586f9045a50de500891193be2442057c4db09a602bc07a54358cfa1ad2a19c21104a150c605480cca85f19bc3e3542d874e0beaa15c10f02b950a631594278c5a1d6aa12c0c51a95508e49c89c6a84327d44a98402836f067c01f8225036d507e05480f4a83b02a4068480f8f161f2a405c80b0c6e203aa0dc1a903eb1a740fa4937868a251449b492393e6248aa0cc7dd0fb232b2a0bc809100e0be42ac541582da033a4f1c9f713c5504e0d582190061504616b81e0a81f008c324540d8d16100e1e48402a8170f240398404a81323cc4f2c9d513c9501e1468364a80b0164097540383521a643245401a68222da9ffc1150a8a144a9fed341137925d69f08974a7f7254c4fa88b6a7f3409c1518fa4a7ef148c4ff898193e6260299ec85126794fd63ac80f509a94fce1e7846127e3013c1fb53ef8c9221743c885bca7db117c36153eb8d1a1b129f4c19f270a06ea4fdc38d076d22a64fd88a9134a18124f8c9ff105222ae45589f0a7cf171443343e5878e0f929f2c3c907fd4f8e47693e193ea254a9efc5a90b7612da9eec2d71b914f6e0cf81b6a7b301e404d486790a2219a9e9c85d27a5)) (q (ReplayFast.packedGroup 6 0x4754ac6914eab1f19fc328958f271e26fc35780f909de4dec896558f928a563aa3ec07d295a01f4a6d806b2b2e19fc32880f9013244b41e28019128a05844a3938f05a64d044df947d03c55606050844b00fa560493149c7938e01f4931959129b6565aac8c1ff249d563602280a5092e564aa66c23f248d4deea668944938f0284225807d08aa105c93194db138e4994929914d0cfe4dea4e3c07d29b601ac0d09591138e5634903914f014a010424b9593295a4752ac9c3c7020e146c44a894707c5563603e867f278654cc4df938f28ce52b489649c7a9b601ac8a480a5295a495433f920103424744ac68107007a28a44e3559180fa536c03595912b26565e07c914eab2b159462355938cfe19449e1953303c226fc169938f279e563aac8c07d2b03536cac0558fa8ce44b2a98c4030ec654c2ac6c6b50ca2496aac5d3e1281956263c88512ab0f01aca8e88ff12b6503493055858baa12d2933c48b092a034411f9266ab07194441281e0ab0303e48a45565a48a451cab2923eaaff193c41186b4a8cf0104a33557d8cb60f9aabdc5fb07520632abcc347060955de02795758cca0fd2ab9c67f0d164972ab8c28d059155be34788370d9155b60279456a41b19943319201241a01149f8520fa40a14b4907556b8d1e20bca785569a90e1012ab3c481096d55960209467284319f4a10556380f6505aab0c9791295271e45289c6aabf26f4357524d8cd6550a40fc81f249a206c922555d80fa4ebaaadc80d100e0ea4aaac5fd031954d624280b09fb33f5c7ec85bcaa4317ec3955517a6f253aaa83d4eb0ca201144df938f07cd53ae32886b2a9631a5c20a5491a81a51bea3f9498a8cf125c9eb5465909a1e2c4255439807a146c24b83e2a4db50e4a06481f903e209493654638b5616cc26a537b892e0104328937b27ad50f61698810a873257448081dea82f097ca00c69903e14eae2d093aaa7db17b43954013919a004a9dec69f08294ebe3488414a757169426a53a78cd252c28dfc5c7237d46969ae91a4a6fb1a74a0b41ed810a07b29bbc07128cd4d560329400a6a710aca31532790a24df28cec377264d45fe33f953494131a54a9049fd8d065242493c065124d27de1bc943893eb01fc9de49f380fe45fa4f6c1a9274d27ae1bc935493c30f3caaa49df80ee02624eac4272a2d2726346950a8d130b5c34449bb80ca541a4dcc3cf28dd26de1e49464936b01cca7549ad876650f24d5c19f2339268642893aa90f321e4252499f8bca4eba4cec66527d9266e9cf8c0682e705940b9417f82ce05fa0c2c167030921b6428886c8377067c0dd41b9833e06e20bac16502e905de0b2817682df05940b7417182ca05c21f0c3c707c10f8e1e383e287d30f1c1f4418382ce060a0c0c1670301078e0d081e283bb06840ee4405879210120efc1a103bd220e42988829113214c444488590a62212440c853110126664289352932721449bb486990a221a2203c3c9080d21ae428886a910f214c44349458866264a03ac94500e923ae4a288ea91bf251446f48c9928a2322499c9ad126525c64d689aa927326b44b848a592722292496c939125922fe49c88be9217268448548a1934222824adc9a112b525be4ef896e92c7277c4b1490593be2412463c9df118d25864f98960923f27cc48f490393e6240a3c4c9fd0f1124c64fe8930916b27f445a496b93fa25aa369ca090da524d6504893492432824490428b93aa0a2a4cbc9d513d908564f5821492f327ac4bc489d93ee2272286c9f50a19246e4fa891a912b27d444a478993c21e22369c9c90da518a64dd8628932b26e4314497b936e18a24b4c9b50c51167e4cf859e92cf26642cf49659336167a49ac9950b3d24ce4ce859e9263265c2cf450d92f6143223fc96908fd246e4b2847e9217259c23f4345926a0d12484c933068922d649883448517246c14542159216085244ec909042901d645a8074802722740094895912a004a450c8a1002522964528012aab318f439154bd80da52f2a2ac08728a952de03c94daa93301cca4c430387a20c0a32cc429296d06de32c81b6a7ff0f549ff544190b65102a06c073281946f642c91bca79b08149e651af879e46ba9e2c3cf278946861e791a085ef021417b519b810e466a8cfc693233d04660b581188f2f21743cb421f8356087a445c85b1115223e42d888e9123216c44841f1835207c20f7c1a903dd072e0d381ca838f069c0e341c9834e07221f9c3cf07e50fe61e783f88dbf217c36f487790b221da43ac85910e921ce42c8872882b0f4420a4299835a0a62289c3d50a2507160d381c4831b05a40c6487b90b221ea9a3c37b268d0fd61e783f487e30f3c1f853a5810a4e928d1c5f9234527be34d89eea92f0214a4b54bb835652eaa62c08129894ed61d593b481af216c06b539981124e629dfc3cf277d4d962ec9364aaaf01b4039918aaaab12ac1fa553b86b20d4c17e41ed835207b40ab80f487ff19f41e4947907fd540603c9500aa6710cca9d41e18cfe0684a9981e0aaa701ec0d4825d03e14e069f893810af955363af86aea89b167c1a2954d133923f603781a1298e23f4a26546d886651b24c9c04528d923e633e88f9132650d2a61c66b2985554613f934d0501553e13f828126a30e9c9a848dd91ba0d14aa6c9ad1269552e14d8132aa93) (q (ReplayFast.packedGroup 6 0x3e428b80a700f652b4a0b80a124c6240c225869f03e2091410688251042492491f91cf07c619e43b1851f12890526053807b24c603e40a48517a9b645320a4d26301f2029c03d941712ae135c93180f9014e01ec0a4820da9b6453a0a4c0a700f6539493180f9295a505c05084170a2e19440a480692416472c33c87630419052632882d300f652b420b926329b61cfc8a0912d0cf21d8c9bd81490d5d255e053807b295a028420b9263296e1cfc8a5914f225a19e43b18517128a19440a5481f8cfa1944a3a473f80f6505ca6d91528a2f0284225925a880317ec0c643e39026207ca78924a8293139c32889bf137a4e3c46893d707c2000c2b28148841b25140a5d3790d5d051e67e856d19d902ae34686610ede1b12053d1990142105c931873f08d6115c23180a7246a48dc91983c900da08348ff852f080225544ac88d301f2451402494db0042145c0838045028e297406d8898814f028439f846b014e49a4050846308d6204c20b9263138e50344ac895d11a6240407c80ab2b26204c345940d12aa4e3c4ae890101f23f544ab897902961d743bd83e309e212548eb92090a5e259a0a5c68b281a25549c7895d120203e47ea895911a601ac4e98fdf2b32052c4b391cf1f163e241e283312a9e0cca7efc0f9281a25549c7943912ce44b27eac06b00f252dc4a98019006605849f882d322aa078c33182492b36454a055c68b00d63f547e99149296e4804297814b247e0f14055833123a20b4ca6343e38ae6139c8ec804507c5274e297920f23961a3c90686c4938f271c05049678d160f2403581a1020e011444c80db26ed1cfe0538967247a498c0508417281a25549c7873f1fbe4994230925501f2274a7efc41724c650344ae89010d1601b41fd88131fbe0f1419882d32922078c355824504f2491c2369477047e496c7f1849524e13f8e4ab897909e217fc2c44fdf882e3f7ca06895d120225549c7806d2422534c92184612aca48fc02494db00423f8c9eb8045025e473a7f1c48b092a53340b14fdfa96e51da39fc0a1082e498ca06895d12022564469868b00da0fec409856308da013c4a9873f1fc63f84903852f029649141e2833105a603e4a63914f0156475239fc06d1026208439f83c506620ccc16992110a5e531c8ec82bf24e93f6e07c914a92cf498c930807d29b651da481d25d104a490239fc825249d186e24a93d68a3f21f44a389cf0e7d029e050841724c6186c235845708c6029c8c591952322463caab868b0a3e4604297840512b24eb420b857b19de13bc3608cec8a6b146c2bc451fa96e254c89480330096125c8be851b12920f8a053c0a10c36118c22b846b082e498c0539235246e01b410691ff0a5e100407c91450092536c0109233246e498ca5f8517825e4732106d4b701f24512053c0a10c3611ac3518417011a498c92b958d2b1e03e48a6804929b652dc00f8021240a498c035940d12aa03e48a692671fbe3f6c4ae8901271e1a2c1e481a1025e474c022810707c6229428b851f014e037406d81e303be4ddc16a820d0a6a240c4b3558fab1e564e0259483a9060262ac7d2630142105ca06958d2b26563aacdc77527d556668e580450a360f8c245849502c608fc9045593a96e254c02580f9297e44b2ac7d40d12b24eb4908852f0af2146c8ec5439a28250e48e5558d8142118c92d5573847e058aa90c24504f552fe4ac93ad12aa4e3c022851b0afa139c1f1526b8cc61a3c41786c4a4b3120425a52578142186c4e3c45724c1186e30d919893830eac1b2461b9382271c050841724c6491c930923d281a255407c938f0c3649544e9d14f0092536c00f802113a649ac91dc23f0199274e24a865707ca011409791d48c3748f4a0693e1137a2574480895713a655ccacb9477296e48ec92783c50c361944357875d050208fc938461ba4ae08fc14082790eba1dc412286af24b2186ca5f547781f2455a92fc5ff0325491e2309268a47701ac91d94d3240148ee32881ff0d6a26fc4de938f2b26519c03c94db22ad27064e380a1082e158c236804f1382462c8cb91912ae6555c4a991810a5e10144ae890129a646341e291910a5e10144ac93ad24be498a91cd48d0a5a56324e0c0a1138e158c236841724c6270491c923500da19f420193e1137a565c91d80f9228a08fc2598162938302844e3856308da013c20b92632ae6491c4e0925d281a25649d683c5013201e4903852f24bf15ec2ff84e72a4206624e0c04f0142026400f80791381480e2eb88729383105c93180f92b36480cac7914b0a92497c32687650d5e27044bc84f10916033a901d2032b325034326876528ed566e93180f9078a17fc27784e703324984a0693e1137a1abc32695990a5e5486a908cd2ab3345042a49208ab0f19ac390524780d6271cab980a10ac611b40278417248e491492e940d12b225744698901013201e4903852f02970b540a581e2a48f02844e3856308da013c04c8079003e55cc20b92632b0e4904a0693e1137a03e48a38549248e565e32687650d5d561eab9841703fe484416a9586ab2701ac9a093e129a650349015591a65a221aac7d40d0a5e56364ac9581a75a15ea4e3d23d138e4662a3ec06f29a5271e050807d08aa498c4e3947d29b603e48a6547d814201f420b92632b0251f4a56807d29b601ac0d0958f240e) (ReplayFast.packedGroup 6 0x5a961049352ad4712a41fa56a180ce5a7e1018096ad3b07f404b569bad1a21dab4cc6350e515a5e47f895b080d4fee29693faad2b117c42086c8ad274fa41f2569182d25a3e30a8192ad1b198c41d86c29fa73f4c02d804f1e253f4e78e804d1fa55a2e2a582feaa0b54140ef5689871e0ee27a6d689093212547a656899ea6126c81c489f8a5a227ca465687857a071ab42c0c702e95a0e381870f0c915a061ea83d10ab11b6e42f86db0b7959fe0a78155006159f62f0885302ca171c498567b8b1e1572b3cc3cf07a612d2b3bc70d0e021922b3ac7bb0f861922b39c5e12b7a469c30256718c6e18ac3e5566f8e2612f2b36c5c72cb956f61cb95bcacd7171cb2e938b0c0959a62e3965d2ccf4e2c30356658c120404464c8c9135d08be04a8104845708bc19c822aacc74cc499a839d2c5a061439680d909b959862f9952d09b9597e27b94ceacbb0ddc0608174acb7120425e5659a59e442c20f92e6acaf10c4217911cacab4b5487d843d25b9594ea3a84d4aca30dacb07459d8b3a1234292564f8fe617d4447564d8fe65102b25c0830829592638984b4ac8b1d34b2256478fa20bf2b22c3af1121590e9968884ac831e943d38ec4ac7f175c9c8563d8d3a07bab1dc5c5132558e610889f68233144408c563787024e42b1ac081277158ce10886f3018e08b2b18c9ef277a0bf2b17c7352c5b0e742f48886ac57122405856298cda0722af0c11b2bc158361bb95b50f56237c502960caacb21dc9c886692aca1c92a3dc63728f5589e2e7886aac4b51d42c5562393e24d1ab10c5f926d1587e33681c6ac3b1fd4447561b90a6214476c491991d22462b0cd36f2b91585e25185970c01585639a8882ac27244c12856118b8215cc30055bd8bc256f2b07c2110459583637c85cf10d926862e789a0ac1714242b4853cac131efc43b560783ca50b2388c8a113291c1638887050c91579e2f295e6ac0b0e4444252b78d564adab01ca052b894ade16981d1062649f4af792b6aba30dd43d5886893b7281c3b485972ba2276aaf5c5d7070e17bc1d59391111e224438495eaab67179c1ce87d92b665712aebc3872bad0ede18a83b6ac031cd444355ff851a0b2aafec5ad097557ee33583f6abf3241c43455bf8bd256faafbd34910d557d62d984baabe70e1caf8c5d710ed56bead7849c90571aac415492392462392aebc5d72bad57be34c81eeabdb26cc4aa55eb8d2a04daaf4d331110d261646f8984abcf1f6444255e58d561db2af1c4110c9157863cc82caabbf074417255dd82360b32aedc735140d576648b8924abaf1c549c855d5940625c430055d38fb60b9a503ca07110d57464b584a292130a140e88909122e0932ae7c39d110a57369998184ab971b8425155c98b961e8c43455c78b2e128aae2c7a3268d570e4998a0eab73031cadc55c18fca2212adfc3972b7b1f6c44255bb850a24baadcc3d92b6a56c6ad884a0ab6f56c424f55b586e21724063812502ed56ce9b78884ab6325bc46d498d931a283aad7c939140556b633881c6a61b1e8c9864a01940225bc25141c580ae0712ad5c1390fa20bfaad4c667038d569e46388e6a7f70194214868b012e4fec20255a58a3615f49d68045129a46529c1c51b008a4e0c1f355a38cce568602681c8aabb115caae4929a4aa0a94494559f808e49549c293f0ab3b1a2c0ef551b8f961f14146951aab33094448b8908ab1f17bc447558d8ee61b1aabec5212af94f2600b80ad2792072a135c08104d5562e14d81b8aacb18f43e55557878a18540cc49d38cbe274aaa7c78f0531552e0288134aa6300540e4552f931214e2a8bc44707ed544e339805b07f1544649e83b8a9fb1b7410f54d38756223aa66c25d04f552fe08782bb02650b1602b82c523a552de9bc83e4a8ef19cc02d83f6a8eb151c2a085bca8730f140cd4979849225e29bdc6792a614dde30a858688b7199422d89e0a4cf0164a3549e180aa2782932c4a312de2592267c4cd099d497615d81caa4ab0a9492a52578cbe0f9292ac65d0371492620f8402a48f1dfc22d86c6a48b120c36f52378d221b1a91ac28d05fd24a6494831ea467562c45b520f80aa483633283f6a417210423286caa413114c364520785aa30f2902c4971885163629586150b1948061f293790d6547fe02282a30371476603782d52a39475620e8071103d474e33881caa3a30a341d382fea39b199c0e451cb92a2229c0dc51958a360f9a8c8c04d12a50c8e4948322a31f197c9ed938507cd462e23380a0a30311a48bec77f0d8d455633981c8a2a708e40e4514d8e7e14bc44fc89f12b1452e08380a5007a0f24a97873ea2930f1413c5145809a07128a0c045078e041c00994fca25317cca674fe380ee271a7efc04f1fb701dc04d4fd584420a0252ec07729b5274e023954b0371271e026809892f319fc10081de897f01941009514897312e42d284be92cf1944a88946684d709aca004957aa2e519a481c3a905fd029e05391988e7f01c4a8941498f6e1922053c0a70292028422b807b2916135a28fc9111211145e3028931134905260a483fb014e01eca0b84d688970a3416343e38d3a07c20a4c0a102921154053926300f6536c7ed42eb843a1922106c5ab0b6613620a4c0a700f602840a483c50132013c236938d29ca0bac20081908293029c03d92630292)))) (q (q (ReplayFast.packedGroup 6 0x9246d84faf8a4237161548dc49f37021cb534f9189e61caa7c4c2d503c13d2632f8f489ee7197c0238f729ef301dc26a4f4580e63d127a4c0471e9127f603989fc9ee755f415491ca9ed7011c32f93da95ef05ac0b68af515ee00c27b0c025281d3d261f2938527b53c5678a946111e93d16345926c9e2b197c8ff4e6b8ca20f92699d39d10d5228e193815e8483014c1204457a132228c78a84571cd6115c3bd8661289a08ec02b81c71e8a34cc7a486c506560a027a4c77b0cc20d342d4863510ee1c8a7a2c6610476071ca268f1900a61dec7a286350e461c943df93df09e61b2a7a2c6610476071ca268f1900a61decb5186c50f7e18b427993de88af16ec2d896c908ae3dac7ad8f491ed604fc78984571e8a16ecb6485a90b6216dc7bc8f611e293dae349941704be009404296b503dd3d8607b8f609e9316c439684572d9216ec7a48f5b889e13627a4d6c90b7616c439684dc9e8b08fc7a280d300aa12bc2374f2b80ae513278cc05b28993c5609f8f389a6704fc1a6835b1b0a0b2c11d95a891474264b6588a2939308fc25780d2914704fc4e4889f9146227c69948a39e32228c79549c9827e233ca26823b00a627243be94cd1e723dac78a80f71eb53c5610480f71e9127264678015282e2722789c13f0b760d342d4835b2d225b2c789866d289a08ec02b805300b6071c25b82cb1e2a233cb608f729e2b1decb14883b29ed233e4678f2b1e2a07fc78c4f738b765a44789944d002a16c4b684f6b9ee608247b54f13ad965a4409f85bb0b623614b608f891e32228c7898f2a9f135a4409f96cb1b0a5b042dd85b11f123c4c6994f89ad2204fcb658d852d8216ec2d8889f1e27115c22984d49b0b36147898f1503ee3c627a2c16d247539ae7f481f9201527262d885bb2d821362467c8cf139136166c2820303fa3f326c2cfed03f23f3a699d01d040e3f3a44fc209113d272680e82011fd92346829841f2079233e10481fd2001228e10282091e25227e79582031fc1115e3bd86932d4509063368241039104fe22b813f00f25b2c0b585b10b5205a40ae96d70142064c2bf86172db64e94467413fad9604fc02596dd08af16c42d481690142064c234846b0c2d04fe4519447027d05f634794d6827f04fcb65817d11a2118c22b889f00f6522a44fc5b10b6e1564b65835506b60bec44f8ff505aa07dc4e48d330a5e328a699c5bb0b6216a42db96d71fb12726b6b8fdc91a304fc33085bb0b62027403b807d1392137244fcfaf03ee5b5c7d6417d82fa54dc44f8fec82fb40647c88fb30b6216dc2318457201e15640be9012913f3ecc03781a120323e442d885b7013a01dc03e8f6b0ab2404c297868b113e1174a6190171e9210848a5489fa0323e44807851b08363afa09fd6cb009e1dec4688d33027e3ecc7c8900f1fda4064037851b1b0a48dcb5186cb20261a3c409841b113e40a26c2c0491e92013c80785bb0b5211a425b9017092e3342699c8d10ef619842d885a902d21a4c36384690c2e064a09fc04f00920d341ad96cb009a0b1c046835505f604fc7ee8fad1f123f347e9851b05aa328209fc169033e07dc7d78f8d1fe23d141518ffd0a3639ac6998d85027e02d48a048d180921dec02785bb0b525a4423584b72d35228eb6596df009a228c467c8cf203a3f840fb9000919f233c10281ff1f99233e7e781fb1fd9228e024804d009e00ccab188a31f363ecc7c888cf20e64062467c0152ac6408c33c804f201e00cca368433128e4f84468873f2026233ca7296d904ba0b4c2958f6b00d2531a7cdc0152ac6013404682051f5a3e247e9865120e63f744128433270614ac29796d91fad228e1a6835b058e3eec7cd901d1fc23d6c08382a3114641ceb4896be914740f432f8f9b20e653ec28d88a31a6623d406081baadbf5b2cb6ed6dd203a5b5c7f081f72a724002b6ed6cb2dae5b7410281fb2a723fb2b6ecfcf03fe54e47e656db8b6216dc050845108ce155ab6cd5630b7616c446793bd04ba114426c54df906e537ab6bc04d289958a63bd86610e4948de3bd8661246d513611d96289feb16dc2d881390ab23ff47fa8ff11f1a05f6297851b19bd05ee0bd817d28992c6654980c116315ace33796b2adab019c4a393e12491522e2dd85b1298a522c26e520b8efe482ab69c6912d2b1994b4a56d1a82e1362b67c5bb0b5205b406980cd00aa12d2b66c0d909a95b2e1e296baad9305b40b4808104ba03d2b60c25d0102505cb6056c78bd20612b62c69b08295b0e32682010d655b062dd85b11e4a134ab5fc5bb0b620284b5ec45509a53f162e9837b10d53db60a187e51f893cf699b83b89e4b02244674f079e7a3c1c07b80f91e493c1e78380fb1ea53cf67858f3d01fa3db2b5dc1690321004e00981289e3b3c7479556b982d2064ab5ac6d50d320d541ad86612d6a02aca0187ef05fd5a8e33086c688bb19ac027845d2d455ade1e884d2ad6b06a4b5a55cf8bd2573ab5ac66106b616dc36a80ab0c9220f441b8796ad6711641f8569b8cc20d342d486c70d9618d441d88770e414e869d08722a06b0d342d4969a9e43131478e8437085640d278ecf21083a3c7281cd6b3086e10f481c56b39e4a10bc78e5035898a40d2b58c06708095abe0b58057025d5ab636a9402ad570f3c1e88472ad5319ec40d86b4ad4f05ac0b4854d02b9) (q (ReplayFast.packedGroup 6 0x2546635797927a3dbabcac01d025d5e4e1b78868af232444473578f81fe07f4125578da02e59747174d919afa530c6c847158e2a4deabb4c72d2ed15e2e059816eac2b1f6cb0a5789851a4d441d3885f2d7d5e1e34a8810ad6b0e0cb5a82c6af0b59441b5890f2ebd3b962748ee4af07138c1175781ae1a1562bbfc69b09b95df6204846eaef74cd407182db0b320612bbcd735202d5d36ba68db8aeef4d7409b57759c7e530c77649ed876217f4af789ed2dcd5dce0619324ae9f1d2cba757718b9a4caabb7c5f92cbd5db638991bcaed70db480b576981b2597abb3c5f90e96404abb2cdb901c635c2250c40909ad04ae27183d90941049e26b94e504dd000e0958003024d5d8e9998182ab57560cad58182aebb17ec3a7975caec3168c2d984bcaebf24f41dd575d81e6597ab8bc1ad2e2d57f62d095fcae3b1d64b8e575b81b21002bacc85f04360d92babc383037e1f0416442db82ce4cd448982db125d5d562f9965eadfb17a4b7e42dd85ba0932b97c7f506bd398eb978e62aea734340718d30aea306fc3e082ccae9f17e44485361a6c2239ab96c0ef2e595d366b896db1bf15d2e141892e848f0d0c12382e4ae930e640c240eb81e203aaba3c16b051e4d32076c5d306f65d0c0b940e781da039aba2d28d24460b5495956db81c60e64b6d5743a6e64d1aba0d6512e7f244446d573d8f8a0b2ab9dc2112c265b22b9cc91311a95cde3e282ccae6b4d7c1dd573393ee3352b98d33703095cbe0718d9aae5b03a401849ed83ea27b404084b0ae5701440975729810a07c2b93c71d2d850d7e2fc888e85d70d641a5835f05d55c961ac834b0591039e0738030ae470a443cb572185920b2c02b81c8a3570a443dc91aaae3f12f422c84baae3b0ebcb73971b842e03cca5593a504dd5c6624386deae2f0a3c01857158f822112b89c383269a4dac1488648ac27584c46a42db84960b6c0bf505386f2174c82996c8ae231e6416756e390065b8ab87d39b04f15c362d984d2890b120c242821eae1716a42dd96cf09750bae9b582eb06c95c2602991ccae0f014ca18570581024f42b81d35f07795c061488364adff0f3c1e8846cadfb038c0c24edd828605fa6a8cd51202e3b72b7dc62f0c562032b7cc36526d6086c32456b787a65adab7bc09908e15bd64de93e129795bce02a83f8ade3009c0b05343a68606e2b77c7910c915bb603b84b0add701ec9dc56e986860932b73c5fd0762224ab72d39b04fd5b8e3ff8648adc313cc959569b8df25a6ab6fc0c502015b7627984b8adb7179c0c256d991ae405a4fbc36f134227dc50283412daf22c41dd56d187520d928a9c05322a55b2e0a185e70305589e3779626ad93174cb2e56c387d619d2b60c9990ba64dccb2e56bf8c925a740f382fcad6b0d6412156a78f3e26cab50c243042e09fab4ec7ef0ff21922b4dc0c504595a463a187470c91240e14689028e9317cc26c47458e8a1d2432453c982da4f22aedc39b2bb559be20c9472a353214c8d454618bda51824b2c41d12c9052e21f814a9faf1a2c7eb4fbb88463eea2cec67f2d85164e2c9859cac030194b4e503988525a82790cf212071259e211896692af10bc4ab4fdd88663f7240fc41d103d540e1cd9600a49b120492653598bbe4d627f6c6791fd93f4e3278fd29f9f19747e7524980ce4922923c5d92cdd12fe21f84bea32b1994923518f80fe540a4bcc06512f1215e023918e90ab01148ca454980aa1522369c8570da514361e6850c8f1321543c4428b834a0a2a44bc1a3112d08560d18214913b068c44e447f879611fa485c3cb1215246e1e5891aad0f0ddcae055838bd2560aaa6c3972a9953de2f694f6a8ff17b4a3f537b870a4dea8ffc37b23fd472e2fc91caa29717548a54ff180fa3fc292bc04724ad5676039959cad0b19c4b4355d18b965742b1fc435293955f6022957caa2f0164a8b49b780e226daa55c5fb2955455602d9154ac530e04b1f557788c655da9dec089277954f61d293692a7a223aaf0c5c309ca181aae0c5d12d09569e2e883b926be5a12ac1c39d110955561bd85d311ae4cec0b995e1268d55362f295c0aa971fbc3fc9682a9a717bca6954f7890213d426c54d78baa140430b54cd86d60ed2a61c5cd2cb952e62f493352662060c16c8884a02f174480b54ab875a03cc0c6524da49a12da7acc5df0b8e18123a6c74d01ad3d5e7ac8f570b79522e0ab957aa8ff175427a8616a427484c0c142dda662221c441859b05ba24baa36c1852b4e040aa30c4fd281f13642d286168027029401e8012a7bf18149e7d1a711094d662b29358a73b17f41d8888ea6f71efc43a526d8e96035a91dc36f2b9147fe2e98174a3971d543f8888aa297120427a84baa28313a4080507382ea414e46f8a0510d540f627e8616a027404c26c50298e3e46f2811c7510c9140764598184a03313dcaa15017818605d2809d41f0106134a807c7f1297112c61d89554894f129c25885bc92cb00ec328867d012e4d4c45c88b7271e4f841f385692d611cee367873a86770cf419d89649ffb00e432993529feb0144a55954a82971944a4e882102953fc622894d893a723bc4e94fed8c9a55322afc6650abd3f8634788350d913f760ff95829fb301e49e74fd78e7e51fc8ec4fd38cf6205435a4fcf855206e27ddc07326f53ece9c78e6a9b63) (ReplayFast.packedGroup 6 0x34945948b271afa384471980e3073217346d68e3f17be390c1d28e1b030a238c47388d7122e17e41d288912a7a1cb48de825106725e3229ec7dd0a1215a40a1853c9c371774b1588909b5b07bc692837d2eda034c86981ef06fa5db47178e111afa0e6472196fd11c6235c80b833911ce245c46380c303de38446be839901c61f0c42c8dad01fe092c8d581cf03a207e48958e1b228e0f04bc0807f216d226e44d8096afeb357c5ef8d5cae875d0cb6457efae7e089a436c8df10d95e6e060979aafd30e641cd8d9ea1a70e94ba750c9a1a6432410290daafbf13dc26c87470c925a0c33784b4afa7236c488822aa96f126ca5b57ad91aa0e6c99a96fcaf2b5034955578f8bfa4d7285ac68d21695dfe34e8844aeef1f74909c5090bce484a4edc4e907361cd44ed562b8ea25fbab0ad4e509b907be0f7819a83d358ac3ab803103d209ba95bc859273a035c2fe86952eed46ae80b80c306725e3a8aec3932c2907be1e281ee9b9f254cbd6809883df09c462481ef1b9e5fb41c183a510b2064c0b4939d26d6457414697592fea5b8c00e802f025d45761d2827722ba31ecbf697dd01ae1cb46528cf5256e33da8aec85907060e940b4936b0bfa5fb43df937b2fd246ac11d828f2a7a5e541664dcf9892064c1d1816904ee07bc42c838322ba0a34bf48365046208d416496370f7616842d2828d070605a4bac977f1e4a373cbf9818709b95dfe14682fd2f02061c0ab8a092efe201a8aed15d18f65f4cbef57f587060d9411882c6afbf5f6cbef8ca4afb75f6c652515d83de5fb41c1902910b205a49b587bf26f65fa443b8709047608fc148828f0b421694166812f003a005432493b918f65fd4422869519f6329467a8cd518221cd40e880c322b95fd635d868d0d22141426957f38d321d6abf8c5f91122223c3a896e2afdf1d54b3a57ed87061f0c38d8874afd71a4c36257e987061efc9bd823b05915f9e00f93b882e3030c0b84f5b9eb61372bf2c37b202d5f8e396962cafc31f64ae757d586f64d2abe4c40b09ad07be0f797c8ae47143c3f687b92e455f0e38297190c9107be1e081eeaec70e742f497632c5907be0f797c8af7703cc13749dd8dc227720f7c27103dd5e7620e90fcaf030a3417d56ed80f25bb2839c37b0ba641ca436ca0510d95d960e88ca4ae9b5cb420056618b424f262d284dc94cb0e0c53253158902137285bd3c901e942d63478892a1671024858c5f309a5398ebce90de9cb717ccbc041ef83de5eec1e28cb69bf342c48598205216929960df866305912236355911d2572080c93741ef83de064a3ffd0332126082479d41ef8ffe29940f787ff1b9e223463d4dcf82d20a341c182ff0d3a07c40108015010206342d78365046236e609782c6911b07bc14687ff2f9233e444697d504ee054c13394171b7233ec39a8cf49b734c5495e82092241364e34e808103e1223614681cf04ee0e0c6dc8e01111a5d946b8839917be380c42d93b52e9a239c48b825304961cb410797c326d1223613b8e01039e0e0c68b888d1c0629969ce80d7122b4e9413584b0911b0a341cd87352aaa282c48a950304a6179406c948b1bf107be3ff8f252f9209dc0f795ef2c7a5bac9dc96350d260214bf08a65111a364cb308e5a9b2742dc6e78e6301c6367cb3087351b261f9498f4a65911a2992bf0d7d30ffd42de85b91c7041246ca3ffc7ff03255f7e0e89282afa301dcbe88098afbb1b149f5868f11195f5e3478808ac070dec9a588df2c055f4600b80f4af3747fc1df80fea04717e48e590231121396e7278e5b1cce360c8d6c5e7073a55340a197629b9f3a9c6c38ea917bf0e649994a659b7238046e78d711c060e4c99947ffaf9209dc67c8169235a0a3417e82fb02ae5e6c0c38a6518921ffc5ef8c7a8fff0e0c14682fd10b61ffc1b2823105921f1467a866319ee1aacbe7d2b92b4b5694bec4bdf94122f7c94191b304924af25efc38317be0d9411882c92fb255acad2c1ff03fa44725efcf3b03fa4032554c39b2bcd299614682fd0fa20e0cbac97cf2eae2994b4e8b4117be2f34554839b0bca5f428d6cc7b235a32928eec2b306c946b68ee8c4914ca29a40e88169070646b480697d9037a08c4200972d051e0d928d6c1d1030e46b486f97d901ee08e48af51dd98923294050841703a25f7440997d72f3601e44a9828f295a05840de804f0b06477491e9287251e197cad257d783a25f74bad9283242a46b416c807725320264a5681bd2fad5f7694197db862633dabcdc38300f25e6c04c57d9a506437c101923cafaf4a0c91e82cd040a20bc94857d5870654e4bcdc1bd2f355f4e9dc9635010a1002be8c8852aaa282abe7c28d0fea0bf2be6c72d11215f2e03c8160af935eec65b57c78fa22222be2c085282d5f0e2d88364af8357bcb1e888caf7f01e403b818caf7b01ec9e853338e6a5bf4999962caf770ecc0cd57b98fea4e72b6bd6d714095ede28c92a4af6b025479d57b38bca540abd8d45112a54d361d6934caf5f1fec0ab82feaf5b01dc200579fabde5e7abd5c5cf093221aaaafc9b12abd5ea60429660af4f00549dc57a58bee1b042c184fb081211d4236804f013201e407797a3a8c61562bd0d63d27324ee4042855caf3f4e64b1a84d6af3b43440fd911caf130a34bab935110ba5e22b88c11b2e215e6e02582c6af33))) (q (ReplayFast.packedGroup 6 0x46ee00c8021013121b62e9837b10da47fa8b6c05323a51ed6014801b019d1ec60298051058d18763da861d0f61360e32981b89abf1374204850493930dac11641ef8dae1372093c127033505be3ee960a824f0f140b7939b024e357c0f7816f2fee272259fc385167e21ea4e4c3a12d720e1442c828d06ca527c9b5819304b6096412b978105fa360c0c4814d1a4a272431b862b0d36144c9e488592c6e16f424087249b3f46ec8b680f7221134969db964693930e1400e967510df0b2c02b82c8824f5fdc0b783a11abe0e140f7980306b20a44093887710ea16842d285d90326034c692980501e6585436a94ed0eae367c392412782de0e846af83850f7e597cc0187c305220d6442c96b926d607bc0c9980110de27240598d25091603ccb709753024d27266af87bf300a357c0b783a1070a600c14887bf0f8660040c9835910b25ae49b581ef139203ccbfc58039abe0e140f79803167e21d2c02d65f22c9600e0b783a11abe0e143df96b910b20d9412b8259293e5fdc0c9980110de4e9ca5585fb090213742de855123496006b2f8d5f070a07bc8de80d31a4a4592bffc02b003a0332bfec5e9073a060a093c481096e049c1e795e2a9730e74a5c57fb809254dabfcd7f9024e0074af156c7873a5b1abfcd431019a049c01595e2afef09d40b757f5ac8e013416357e9882e495abefccf719c215d466357dba6be5332be6c0d92c2b585413757af84de539498a57a383fe437a6afcd5f19f15cce2fe80f3295612043ac91a32b57136498a84f313dd357ead5819903de0a040b7975d1abe5ccc65b55dd8f325772ad5ccf902de09d4ad55799af3233d2b70d0ed236650e405091651a4a03e4b70579998c65b04608578d8cce198c166577f8d5a13b43b6577b8be65e8aba9cc4919aa13ccbcc571588f212f2b03c1532c0d5c063348722ada31adcbbf4d9fae2a367c42649439286221ab5fc5f51125597ebed8c4885c7248c17155cdac5a0e742f495ccac8f0b1c72c81c8ac3b19b43915613851a1f043dc96bea93f217ca4f55e38ea61d5c32455ab9abe3044b608cf4aa7b18d439154fd82a6053401842df872e17a4ac182df0305509642e97009c5f0e14b044d25a84a34940618e2e815b02b4a7e5439a9b6012400f80cca84b0304a12416fa87205ba366c78b0d9a1f12a98c7d92bce14244c6c98d0a71543628885bca3570a3459f50b7a65a3fe61b583ba9dff17cc98a4eef89e64ef2754c4d909ae121caf14ba787525eba5d2cba5174e00c2733c5e9073a4cd499895aa9ccb0eacb0e4e59858e19c41654e4f83124692721c3a905f91d0e24084f709b21d0cbef4e33851a5b42708d6fd068b23a41a24b3f859219b4b904485890a0d92593c7db01c6573a0b7c16f1821276e2e889da82df07bc0b7827a93b7030c4ed416f82de0e1459388752eda1b8463d8d5f06ee03041088b3f0e235cfc11642dd839e0bf20edc39b12260b720b7c16f182106be1c883ba82df066c67c8c7b035e0df45938d5f01820844708828d02dd07660ed81d90e21345e03f815a835f345c67c416f86ee0b2416581af023605ba68bcc7b06fa2c9c1bd8d5f01820844b6488db1222089c0d782c906a20a3468b4e1b8422089a708c21101820ddc0b288512d92235446d8911044e27ac0d78ea705920e4cba5416fafde05ba68bc16510a20dec6af80c104225b2446a88db1222089c0d782c9050624bcba78d169c07550c25a8dad80aa50c26cfc8110a9e366e2fb818c9b231b044264b27964e066a6bec72d1ff134c6a0f8015286134369a49346964f2c9c6be96b910b20df41d2936b14d234c2593cc111afa2c9c3e187bb0f7e0df40f78c7b1b22318c6868d9a9b3b0e6c39a82509b3708446708cfb19ea530c1cd87352c253436060837704225db46868b3f1226236c463891101fe089c67d8c49073607e41254d9186fa07bc06c8c63042236446708cfb19ee33d4a6188d526624574bd98ca5291633aa6c8c0c106ee21641d1816926d65db459f88db118e244411686e1272216842d28c4914d23354bc196911b5a331a6c7c6a90ed935f66be8c109b171e64ba14d878bf6597a6c1c5f702ae06326becd5f0f325d0c67c4d718d3620226afc1ef18c5352e20884d29a2f0e4c1cd8ea89a1b243446a837701822cfc11686e123792ca61cc93351226061412885dd2f992c9e5938b2904221f0c3dd87bf06fa07bcbf48d171a960a341cf8d5f1a1a367c6c88d9b11aa1cd49988913049a220c0e796469abf5fd4071821106ee03046af8eff1dde1734a61919d11aa236c489891104a21d841164d5fadfa238c46b8bdf2ee9352ebf48d4b1a1a36746cf8d911b36361c46a933122b9352ebfa821106ee35f446a94c32eea2f7c7774d17afd2084442c976d01a60f046b88d5f1a1a5d4c6a58d172dfa031447388c7122e03fc12581fd03f244ac8a39531216d35c6bb697e9042221641bb80c1167e235446d93351226231c488822d044e1b849c885a10b4a16a49b58d8315ba363c6b897831b16380c12581f901fd380e06c96911b5b13ec26c4d8381c65bf412580ff03f2380a6bed3352ef65bf47544b3f86ee530c6a84b29964e1efc59f8b411cb22ca4698d62b2c412ca669894c311aa4cc499a8e651b06399c2f4839d030604e4ac187d10fb6393c146950c964f1f0c3dd837d03de) (q (ReplayFast.packedGroup 6 0x5c00a80f4adf30e0cb7c584d8b8a35562e385c11aa9612e46b9686b0934b9497d842b2211611e7a69098b03f19ac1f856f38cd65bcac07c49b1c4d5cc61c79730af9f15cc60655a5b01e15b42b98cdea19701347ed49c190b60a344e050c9af9e569486581fb040e4322865d0cb040248c2c09cc410aee3132c07ccef0aca3392c03c35906960b3ac01c02d003604babeec4150c6e144a9f3c7a327cd5f4e2ff819aa6934d241de57998b4a134abbacc310ae630a2b6bc36f2dae5e4abb2d23b06de241ab9ec57318895bf620a84d2abbf0e4caef4ee18b8a170c2e08ee0ade31d2c2fc807700625adc27d809aaddf16cc26e4e5985961e2c72c560b99be15cc67755c192e21822a36c4eb09ce330272cce592e79509e2ef85389b1f007cb7844e189c2363a9bad68726be3fe28f2c0c70de65f4cb4351b9a39617e48f28707237147960a49813068e223a8f1c0c70de657025e6c169179a06328edc2110499471e2d4980f08ad46c69f5868d284d465e3d382aca31b19849ba50298ce21f1a78ac03b1e293bb624084f3096937e68e291c7104a46ca5b4c73316d219225e6c2f506c9203e07b917286bf0ec4bdc964f02c10d0e215949085eb0bd48f242afa3a6072c336887484a7199cbee413f83360f1409f4237a6ba5bbc2de413f827e0d0c157835f046e08ec0cd8127074a094cb1b88750b4219c4407888e86bf0d7c0c94b699ec200ac07a4b419bf208248cb4915a31a46c41038df886bf04fc157939d01ae24540cd82af1892049c129946d0262600c1af8eed19210d7e8ed91e303f6473a09fc19b078a04fa173c5f9098a4da209fc34306fe0abc1d2812710b6094cb058add027e08ec11881cb2c6e21d400c85a90f6e0a641b2413f855e0e941af834306fe0abc1d28c4904a62b7413890292c165f04093885b0fa21fac09f8d8526d60b9c5b4902285cf0abcb27812705ce408a09fc2af0fd60d0c1bf8c4904a62b7409390292c1609c4c1a8b41027e2da65aa830b16d12d0615787eb0fa20d0c1bf83a51892094c56e98352c9e049c173813e95bb1c6c3de8874827f0dfc1d2885b2dfa408c0d5936b027e090a173cadd16aa2d045b48bcd07320b9ab7ec7b5303e00ac811560bae5e0aba814c3c5055e5ee4624834304e227b4093960b0262597c776902923b55ba6ad6961f10e551b61d283812fba198c330887485cf0a1417351e5822633de3c98298853f074418996e92bbd0a7633487cc82ef059414e829f02ed0abe67d965f03360d0c1298cf506fe0abc13883c5024e3124c0191e525721aac67b51e598f61cd495e80ab27d6198c43a5029aeca31ea6a8c1fb2215247e071946c8ecf0e6cb7e42af86fe09c48148c49024e04c477682af0ece0f146528c7b0e6a07448f295ef23b51d9e1bf902904e20abc1cf83292ee90abe7768c49182231ec66a83731aa21cd41cd80c309d2235446d88d91226231c456891f020a080c0fe8209049a0abc3b35775ad723bb40938131205221646088cd519c2030c898823f047a21d4141879905593bb6c038c1086870d0c1d982809c7f38040d88e3e9c830a8445a4343acbe0a041a18eed2eea5e647204eed8686094c1c08eec9abb56b4b0f8874868731246ae8eb91c7e06c41a18252b08b1fec0ae57758702318c776cc490362304467080c12986236c488822b0dc21bcc8de8cd4868738fc06081271d260dcc1c08eed2eea049446d88d91222247c1158227055f1b841a182aeb087055ca71584182ae52aa045c1550826022ac1fc50f0b7960f63f6850f0aad60ee3cc8842a7df1a6c9f7583984220dc445a4d5f8be6357c3a45837a6ea1b54c0e42dd91c6239c45a891705060b741255835870e40a2c19c3870f6e21dac18c38706c960be33787cab05b19b439042ad86e60ab4bfc54a1a9425b6a399c029004603d2352c7330d4a1daac15c7090e365b8a95bc3b110b605a49b592b7272160a62a79820a56f1c2495b55bb872656eaba9c37b2ea51e563ca85110531609e18497f6b04b0a5417e42ab850a0aaa4a1c39112850a5e42e829706c90abe43a8799055d35461b997f91aa15de61b69778b0475fe49b995d0b043132c20042ad824a0ab2c0fc049019d6076315875ab03719fca8e534b93f223541b9934b05424d1ac0cc391062e0ee2c0bc71310e5605649d93312bcd604699a93312d8e58b406c9810b02760348075247879e0f4cbff9246b01b1764c064eef8902097c98a8eef09b16046396826eb01f1b84b1b580d8e321ef443941498bb246f443b87070e320522c05c6910c9160262ec87132031380e2ec87130902380a28fc0d929150a7e151829f0a3e089a14ec3710539601e0928ce0ab83583cb9f95c0ae5f0eacb97492386f6248a134c26504f902b613480ac853b235446d892f12220d0c14e8226b00b047409088a491031cb43e88880a74319a49d0553b80a6199c0e5425584aa54ea129ccf918226014b2f424f84a60d041275805b00a5fe4670580591be2814ae88ce0a32f080c8cb580399220c6467b5801a696493c1549346aff30dcc2e6812502e55fde1c583b8aea75f949b99626ad970e54b6556e18f465d0a686c3b90f323432491c8d726764d2c153934685cf050c2f382e71246060ab2fc1271921582e652830b192153b633187c6a79309940c6537f9a1a0ed2156d37f0559) (ReplayFast.packedGroup 6 0x24b6496838b1c623a3c8748e3f0ae23a22747d24b247e14646a98e352b4e3b7a718d29f24863a1c0d88e3507b238c2743ce8907b23a1a496c92d256938fe71f8e92925b24b475085711d4d24b63fd90e3125a43a4747856b1d2543a60d88e3f0ae238d2871c347069227bc9de82faa1bb1af467f50d7a4a210d4a72923f03f249e2191d0e10a3243a2173c6610d7a20bcc6c965b19fe20d441786bf0cc20c8cb2d92ad012a0b9c0509116a1ab106c95391df0a3263f2496d23f0836490218ed28908364a1a173c6bf105e20dc33386610646596c05092ad012a434487688350d7e1a3c41788370cce198433283232cb6028431792ad012a13b417398d90766204c0fb831d0ff65f649d297052f425394c54825f2ddd0c760fb80951022437416982a52fb24e949de831d21de43042978cf0863b146430e89e7125a0c72173c7f501424e6c173963d2536498a866c1f721b10b9e173939b219a58f486a81f721c2106c87150d5a1ae106c86a58fd85523a32956d8d91999433e931910904064ab2866d0cd0836433ab2dc835105e20dc35f86670cca0c8cb2d80a131f563869899275257e4b8c2b381f707b2106c773929731c24bdac7dd26131de1464891927504064afab2dd65b0d7a338ac77d8ef21f54a6e86c81f721c9494621a84292536080c9285103a20643440fb90eca2075f6487d93bd0836441a86ed0f721ba106c9de9102b1f3025466458e7812a44422d5c5ab0c2d637e27584e71d794c6ec6f931ab1cb1afc0504d279a4e335ab30cce319ea15c4664565b906e199c33083232cc2639488f98e72cb64a4ac76c04703ee63e494b88f50a32253c1f45661906a20dc35e98e70d4620bc32586bf0cce1984332832331da5982c7cc1bb03ee0a9494b58f789864a240fb92aab1e30e5c9e7c5e1279d63b624580a131da63c4378809521f64344876912331eb011c28c82a527d163c63788c5ab1db0dfc13898ed28fe04fc63998f104865c9464498f39812608c66158f189de17140598c0906f605d446d88d7115a26943b586070e5a1cd42ee9369199d63be92d82032549639eb3083230cca199c35f883731ce1bbc3788c5d31de63b613898ecb1df1bbc66058ed8142025487d90d121da106c0fb91071e4a437ac75d26325aa4c14c7480470a324fa69f483e8b1d3498c98282a52565639e19186610cce1afc41b98e6a5274aec93881f72525639ec7280a1223d639693882032575638e9de98e18ff653929c0c5192701598619186670d7e20dc41a80a124c34ad49309268acb71a3c03d93d10ff6557433286610d7e5314ab197fb2cc2596a930c203222d0c8e33286610d7a199c41b882f106a4984c70947f106a20bc41b86bf0cce1af4330866524c263843258813064662fc09f432389164b6498998e325b21eac95a92690766011c19181b8b1c749a498992b5008e49549c2d38507d163866258c430dde0ecc409931b257649c496f82a5008e0c8c92a58dfa61e146496f58dd8ae24b62c6dd4090c394986417866131b2313a261d2610836496a260c34b068e1afc26084c70986585413787fb277963661c08874b1af17841b783910c0e268c4d289af26624cec458960510d20ee43e88799060e21224f8c9f12f2563561b786f12bee3fe2c4ac7bf3129634e3b498d1915a26a2c67c3812ed9633635d846cb1970e74af358c98bbe15b430258c78b02064ac4fc37302e5099e0408266aaf7627c26b4b419b2655ea48acb41122963161cd93de8a7b179c29e41718ba205c2b8dc3ad2e35259603389649ffb081c7fe5039807240e256ec38715b93b761ca8edc9f9f010c7e748f980e623e20bdc16702f524261c98908aacb175cab256538be6594ab31c5e92cc553561e394d49a6717146995631810e58c2c61ccaf0ae232cac5ac36d31690a5e0b58296b1271784c498604b1831534c5358bf988a15c462058bda1e610bc889550f8aee543ac5dc2c924ce0b1ac5cc5c50b8e2ae2c5bc37702e962d6a918174b167625c1fb58b18b5e13529b9d373134162be042942ab15b4ef426b574981c65d22723ce472fca34b2c55c5af0b721362c54c5f30ab15bbe2d596eeb14f021c20a58a5803e005406658a38d3e1922c50cd050aee333ac4fc74908295bce25996f2b13b081c0fc928aadeb5bd47f6589b9fda51c492446758f8206fc33a57c38c92086cbe158998b823112c4bc62b082962561c2887aa79f4f3c3035893abd2268aabdd3a52af658f2c48c351068e0b22c47d5ef03e20ea40a98400a9a3534426e588d8bc20e441b593a8b11717841c893a8b11317046685887822204bac42c391235161ae040986ab10716bc2dc84d2b1031ec4a18587f886e4b32719c1691c6561f6a3b8239097161ee1ea86430c7220242ab58799c1a15dc6f34d4b8be6352ac3bc0b330eb0db40ba5873b0e64b5c20f92ecb0e710ac21b92c4b0e30dbc0d7586f8cda1ca2c36c0f304f161aeb1a83e324695e663489798ae1b5c342b053bfa77e0fc48d7866f059961a6b9086370f89619e33186670591619665985651969618e1c896d6b0c3339c2b28cf0b0bf171c2e185c11a8d569e1bb95a6b0bb0e14b3a887aaf331684bcc53df8bc24f7ac2dc5d9096961660979646b0af07d42ab585590464d4ac29c37706f631a2c28c3f500361922ad0c66d2b415a663159698b09f))))) (q (q (q (ReplayFast.packedGroup 6 0x7dcbec910701124f4201fc835105e198433282e7007e4b641e380e50646199c325868f24d24c4c987819f03ee011c15286ef0dc61bc494781bb2ac65ef447688f526221fec4a7955d07d24bbc3cf8683136100fe07282e70646199433386bf0c9620dc417868f02161bc40bd92e324b6371c0fb9287298a5fecab193a52f7a46dc8b592e1243a1fec034803f2aba06ec96588ed0a5e1a0c9f0840682f70b9c191810b0de21bbc07281b50cca199c35f864b106e20bc3478835085a106cc75817b0ff65ef4c7b98ed247a27bc7f884c7098a1eb48ab9199242201bc939804105aa092434283e926ce078a0bdc41b0c9655746a198f525ed042e0da86650cc2199c41b868f25be4a4c20d807b27a24bd43fd955c81cb0b9c0da8665106e20d495a92a5086a43b40da8835105e20dc33092b50cca4a9420d842d078e214419186670d7e192c73992b32556493c95d92bf098e27bcaae8ff1033e011c37786e30de2219443191b3242e13143fd916507d201a405292bd29ca251c44a92831182246c086810b0492039444b817a85cf0c7437f82e719790c7639886ff036a0c8c3328667106e20bc41a8c69063a639426084ed219e4a7421a90e489830c5418798fb1d1a38fc751431d906a20bc41b86bf0cce1af433282e7036a1bfc3988c69098663ec13f84c11ce61eb418a830f03ee18740259537063a4a3a30ec1b50cca20dc41788352f1a39bc3fd8e910ace4b64989852123f1130e41a882f106e199c33281b50e62192c4098b89106a20bc41b86bf0d7a0b9c0da86ff0e6231a4409827f09821994333864b0c3a130c69e804b2a6e63dc18e841b03ee4a9269ec6670cca130cbc68e8d062a435495244c1842e19843338ff1098a13041214b8d808e06ea30ed26925b24c4c95a8047054a18725c4d8ef24c210d486890ed2246011c18a861d8c3a50240dd47ada4b649d428c92688e630b9c35e8fd48dff0b9c35e8add0501075e0d891e4836b0c8c17386610cce1afc0eb81b51d6237549bd8add301a34f47388ead1c3e3aac09281b1018e1bcc8eb8ff522a106d60eb83230cca198435f882f106a06d46f28add301a376c6d38b891bb106d641a882f106e1afc33386610cca0c8c0eb8731062a493c4098835105e20dc32586bf0cce1af433086650646075c39886ff062a4ad40da8665106e20bc40992bf27024a9237fc3150bfe4ad495f92a52576493c6fd804703620f9c4a5894d139a27943d686250dfe122c272850531d11cc63988e7f15ba603473b8e151cea2e26379931a8e634dec66641d786460b9c33286610cce1afc32588371d1e32bc5c481d71b8639ec1878e6883af2e2441788370d7e199c330866505ce0c8c657836f0c961f445c6831503ae4a9495f92bb249e0e441e387a10dde1b8c0cf83b724ae24ec4a3933113621cc44414b8d9b920c2495292bb249e1bbc3788f4883af2e24191868f105e20dc35f86670cc219941738caf0c960c5495292bf2576493c1e387a10dde1b8c0cf9257128e4f844d88e792506075c5c6852b1c6139e6b8294e52c7a46cc955825f297a4af25c6c1f90d1643b4aae92aa97130c8c41a882f106e1afc33386610cca0b9c7478caf0fa21fec3fa8e791712379c18a92b51bf63b1a5c4c7d1105e20dc32586bf0cce1984332832305ce3a3c65787fb0fea39e41b783911d0237745c48b8d062a0edc95292bf2576493c49d87a10dde1b8c99892571106251c39889b09d031afc1738caf0fa2380273cce811c0239e2747ccaf0536192c3e88e7b1d0e32743fd87f5051a331466797570722179462d88850de23024505933b1f893a1e1878c409cf74a9495d924f0dde1bc402396928c175cd43054e739bf64ad271fc28d2ead38c671887fb0fea3b32718ce9b0fe63a7a711c5651eb138061c885e52c8661c2496d2ef13de539491282d5251d0c8e41788370cce1af4173892d064632e4c488e01194e0a34164834d069e5542700c30f18950c8e191882f106e199441a86bf0d7a4ad47608dfbaf6e4afa191c92d105e20dc33382cd0d7e1af43328835256a312c671856719da1fec86b832300964a9420d84352556515c876492d8d7a24b46494dd791ae5f52496c6bf0d7a24b46644dc7a54a0a9492d4d438cca199c934925b098610d4aae90d0925b20d441788370d7e199c35e86610cca0b9c49690dd1a86375c6fa87ab1b8e37441848e229b8f1fec7188dfa9a87350c41a882f106e1afc33386bd0cc21994173892d21ba371c75a87ab1c020c2c74c87fb1d6e38c62b393129c034ad42b8947f1d71371e41a882f106e1af4330866505ce1afc333892d21ba371c18a92b5083610d47008e23905e20dc95f4e01a1da493c95582a900fa539c8f34dc79b8e3ad418a92a49a8720d441788370d7e199c35e86610cca0b9c49690dd1a863ad46fa8edf062a4ad495288370cc210b420d84352576126c87692b325563fc48b24d438f5663846a14dc78f564b649518567062a0c2c75b87fb1d31350e3d58dd71bd60f6496c92a30ace0c246fd87fb1ba124b69bd8add10ea603443985d7125a3ae47598e731c463abc6eb8eb507b206c42b89252925b24b46f08d431cf63b047158ebd062a04940d880c7239e3fd48a3492d925a34646e38df51b5e37ac7008571024a031c1ec91ed1fea45a2496c92d062a3a4c7448e8731b9) (q (ReplayFast.packedGroup 6 0x10d421883d7082e419483a87b31b623ab47de8e7b211e539480182e106c20d5c26284c7211209bc7ba824918dd3ab673d835706ba0c1479294ab2aad36c62a693768f67023420b836106ae0d7480f8ead0f66021c8cd854d211e52c434f9631098e4224801826f1eea07f416b8db09d5b407c1ab835d1f7a3ab480182fb03fa481a44ac85d10b61a6c44a4eada9ca5a2c9de4eab80c6225a753c4c71ef93a8e01d861a9d43217c42e83d13145272e4e596a70df53a6629693e49d271714c6b4e918a9e217442d869d05f22042747c85d10b61a744034e8180ae52fa73dc85d10b620e473a4d7190ba216c6b84e79883a55f271fc85d10b238fa73ac69b0a96201a739c821278539c68238821207539be82d881520b939a642e8859057a20fc8144e3f857a40a2460c77111811ece20b89ef0f6538c642e885b100e202429582d31bf5387e3ec90a89c2b218c8314dfba8de0fa26eac85f10ba0f44c054dc780a608e4a0e4d438856019ca394d3da0822e263be88c093cb217c2dc83630b5e169c824903713230f449f7498b90621f1201ac035006e3d0a496c49b07c9230642f88591181246e42f88590eba1d7c79788c18476587244bc43728d122562a5881090cb19343af86b090c7414420f8f3a90af40cc40e90a88fd3207440d901a8f67415481f841f1e591eb6328864f208d02761c0887680f701ec026809c8f0f25cc46f96868f0713943778d328ee7194420e94348e63146432d87b28dff14b434387e88c4319fc35a461d857650ea128c3bb067209422bec7352351152627780e30a9115e61bc86f11a6515262f185c5203906d636581b50d1e1b1a29fc3850bae582229ac8d7267625c4261d1bf268d130618897f688c70e94447444f8076195c1f344078cbe4fa2191c46729b10ace15e916c843b0acc20391068153105c072868f106a1b1c054801d002a006c191804f08c6638c0f893d1089e5a743bc8773043a49148d04463906a000c054832300b2013c417883700b600543478449232a0b3420b844f07f610543fd8c3b187a63a4496843b22460a94868444f889e118c977842525fd118e214843b25d5113e88b91110842441a224d7d903fa07dc8684323882e20d422480a1064505ee0bd92eb259610b4977444981ca1a3c20b917c8153039434784170d8e20d4a4480a90efe0c8a203d2cb086a4bba191c32321f6445c216911086470c8c21d843525a90c8e96c843125fd0ace1599117083e4b62159c41b085243ea0bdc17b25b2106497f417b87f610840bd40a9882e03941fb400381ca20dc3478835256a000c05482b321da157c955842109810ace347843b056502a641b8003015243b418ec463014102a600188370d1e02a48b280fd0567465495940a9906e000c22d92b300aa20d495a82b3242e0c74955852f105e4afc07d91b3298a02a4941854907d24aec4aa865511de0b9ca18924f044200e40fc93da863b20dc00180e5105e11241fb92bf00b2016c16691e7249e0aa464442b3800620dc15992ab089227ba159c837274a4a0c00188370d1e48cc159895d28190ace15991b3232a03ec95942e784724552159c07f1202061c15981f9249e46548aa92b3047203f48b242b380ce5454a4c91e705a64e8a001c837254a20d495a882f257e101c876963f12a222fc01d82e706464acc001921700c6025c07d80fd23664594a62928303f2493c007c2392e11000e41b832325664a9441a92b5105e4afc20390ed2c7e251c9f082e701ca1a3c3e8881302720c7423786c107f60f449d2928300064af426880fb2365000e03292b3254a4ad495f963f129a27949d688cd128e4d0401d865b1bf640c4817902d0e5a1a14261924f034e113c14d87b30c4a1e0c3c386490006479c795805705820accb8c81c906a65d62001d4f9000604a42be85c7001e177c273891b131614fa227d2b3256a37ec95295a92a7608ec8b284b92576125c3b08ede863b27bc18e92aa86470394347877f0d8e20dc9528835256a20bc95f840721da58fc4a693ad05ce37ec409844f255615e4876963f128e4f8419144c383f2215c0ef82212a41101e173882f106e20d495a8dfb254a4afc072868f1026101c260d1812565101e32d84c10a565574955852f242e4e9494184c3080e2552261d55d2f29130632d94e92556130426183e1128e4f841f4928300f652b429a91e68987122c24a8497257655cc8b244c18cb62644203d38f07c24fc424a8497008e4aec8b28241249d0fa6345940a864714bc90b831da74a503494142e7906e4a9441a92b501ca1a3c20b842d22fa4aca0bdd2d508364baa072d8e5007f199441a80e525b220d40729117106a20dc35f81b501ca4ad401f8667105e00ec20f881324d24c4c49482d31259039601f81b50646199433086670d7e192c41b882f102603940bd82e72246434487680470a320a94c6d925485cf20bc41b864b0d7e199c3328323036a00fc33080e521f605ee214843524b64b8c952881300720a940dc892911da23cc169934113ca1ebc31092cb13de539494391d92439042ea0481b881cb039488f843525bd039640980e5085210d495292cb25c6496c4f78039243a24a416982d529ca4a1a072c6f10dde434489190fb0a323dac0239384807f06d433286670d7e20dc347883501ca00fcc779261086a106c88190d10ff6) (ReplayFast.packedGroup 6 0x39a4052908b198614847408f9c974716bc3e885b507f615849bb47e9a0ee454c5d1407b80161d7434381b507f602948288ecd20ea406c3f486511d8e1abc7ff89bd27c226dc7dc8ecf1da6082403d8f289da741d43f487d11096378a767d19108e53b3601a905100163b3c328875d0d0e0294819881d1d8e082435789bd27c226dc7668f3a9d9f1d7434380a529d626f49f089b71d9e3ed475892491e353b3e05286870eba53ac4de93e1136e19447638ecd24923cea766ceb111ee3ec2764cff320223b1e039917e9d73013481d86510d0e0294051907b102a1abc4df89bd271e4f8473c89b71f3252fc7dc4eb7847212f275ac85f10b6097cbf94eb1809a119c9ec400b801606d48499085214241441918b892136029442f885b1d6218ac3ad824504be40347a2820123163cea758c651014a3ac48a98f67093639ac4a3938f27c226fc4db94351f963ad475b97c520193ade10089531e753ad642f885d003a0134a018eb39e7608048064eb1806601040e48be184723d9a191c7d1174a39a442b400b806a002c3af8e14801706d4005862b006a421405283231d6239a45f08ecf1c0a119c3ff4eb18d0e06d40528ba50f5a3b3c70286af08ce26fc75887fe864706d4005862b006a1a1c3e880a510260c8c3d688450d5e26fc758d38f17c63abe85290511cf23eaa5f1c05724b90c8e40983fb036a002c3158035210a1f4439686a10d0e029442f8859058a39a48288fab0ca2011435789bf137a4e3c9f083e5136e122c7e58721010a426c24d8f6706461ffc9a98f3a942f40841048f2e91ef01342339536806b06d4849400b836a217c42e81a7142e002c3248f61003a07245f190931cd21a1c1e480a510b62f8401a864d11ed2f863e88856806b39a41628be11cea2e2411c9041204200d432896a497c300745f04be3834e217442f8649036a2f8c8494e7597123cba5f1c85b014a0f2434381b5174a1eb470a88f78ebe23dc5f18583172138565c4909a97c3119c04f400b836a19b4005909b0ebe424a005c1b50ce22e94336864b0d0e029400590872082425c35789bf137a4e3c9f08e79136e52f47cf8fbf1eee043c03f918f138e14acb588f2e80171b3c0da8a170ce22e943258687079202940058be10b0633225f0c85917c23c047789093214a1e7caaf4ba5a1261cee40a90a4801719c43258a17036a029484986cf0d0e0f2442d86af137a4f844e789b7297a002c4d887851f863df403f8ba50fbe3b4c39d8e0908ce091479981f11a8f08048044ba59d925ac42338f3280171a1c35789bd27c2002ca8c4a178d0e1f440da83fb079202942d785b520ea40ec2ab8651142e19b4338907720f61d7c3678785102a1abc4df89bd13664f840d08be1136e3ffc42482f71f71285e32880a510be217442d81a70c9223dc5c4907691ef1d7c3678a1717d62f3c3ec87df2abd06d60da84650cce2e243bf88f70d8a1a3c5dc8ba50b6a16bc1fd8557212e410483b8e1526392e960da84650cce2ee473a8b890efe4fac362868f174a19dcbf583c90d9e351c823903b1fe6412432a81a10cb21e14af64d47a10a199c3bf86c50cee2f5c8524bdd83fa529a5ebd6d52c7d2ee642e88590f892e96052904520f2425484f803b0cae19644aa938f27e2215484e82c51f4523de6a3877f171206d42328e750cce029442f885d034e1aec3248f61003a072411c8a71174a23dc5dc8a5510b21bbc53f4bb9a12a3d7c26580f71eed2e9642c885b17722fe45e486ef208241dc28d85191f3e0b1484b4ba389363d5a47bc6830e5a11940338735080625549c788f7105e27668289085293a429247bc46507f616bc2da855708ca16e42d788591eb613e4a6288f7178a2f5c5ee8565210923de017801d005623dc84d86eb0dde2e8c5d28b9f0aca024c1f2903a91ef276458341b59cea199c35183fb014a16e42d7885910b6374c0da8b890efe351c8cf84dd11ee379c6f28de11bb21cd44ecc6ef1e8a401247bc85b11ee03cc42d835711ee137c1b0885931f230946678ccd1982604437789d891ef23dcc7c4e839bce378439a8db2836b199c6e98e7500ce02943bf8d470d9606d42828813213e17fc30a923920f139d679d866707f616e42d784691ba6432c26e4e158a32205c2968eea9ba71a34ac64d47973616e42d38b89001e12f2052d489014a105ca3b8e14973716e42d384b7048212d2173c5b90b4e3c6417384ba814b029420b87b293af204c42e885b2076246c73a90489237204c40e8815202238fc82347b3a8ee41420f1c6cf0ebe1bf20e1c2d71ba502960d3885d10be0f4405286490d2e19dc2d785a70b720d8c9f78ea10f6610bc21984370ca20f1c20b94591e523c9c78b8f371e62131c786824900d6068448d8b891e5e1b3c39e89d113ae26cc480878503be3ccc0ff8e691e3502963d9842f086610dc20b806928b23c9a034c6710cda19441e3835706ba131c034805f010e022403e8f111e2e3ca47978f331e1a19fc2628f310d9e09240528f371cf60bec44a40a583421e1417086291202078a034c62b098e19c43368651078e0f5c2dc85a7082a1314757804d00ae014c0e18f291e5e3ccc7868f311e1e3c2425e98c10a9619e43678521093602947888f371a8e3a0c5cd80690f0a60143144eaf813e3cea3d9cead0f663cb420b94589d5b069c3338dd48f67))) (q (ReplayFast.packedGroup 6 0x69c3d6800d1ce2411c35a89bd13864f84495873f1f6e028c28e8f95232211cc78f83230cb25ac414d82bb209214ac8088ecd063e18aca1e40a38ac602947678dda801b002c2b180350cfa00240da83fb014a259400680a31bb611cc026807b038a275441089bd2a664f8439f89531f0d071633e8fa5128a251c9f087fe8147146428d8f3300f63e92006c0350012002c4b2867d014a003428c90271e6620948c893c31f8626f49f0873e801b00d40058563001206d41fd80a51bb611cc8c8867d0ac60fec2d785b50ab237cc2978fb5104a003440f4009836a424c004800b0ac60fec42e85af10b616d405188131042206c0a58f33214608049be9008829719c45dc40a38cfa002400580a501463c7c1008ff3136a2e2482290411fda26f49f086590e7e41249d28fb68147028c33e81b50016158c1fd800908e6217442c81c50296186633882bd0f99052e5c4800b0cfa00240a5909717ae3cba0a5c00b0ac606d400483fb08e619f430c814b1a8e3cca0a5c0a50b72169c42c85191d8a052c37886ef1c523adc75d414b82963cea30cc00b136a3cec33e80a50c32626c84e46198cfa052c3ae875f1d6a42820e2cf1b1712080450b8fef038a409c0a5875d0ebe3ad481241c5814a16e42d38671058a454c7c984bd038a3d2a051c67d036a002c2b183fb001211cc05285b90b4e08240ff88251e3e3c5c73a8b89014619c416291531e1e12f478481c58a36126c75d40a39e3e0c1c2b183fb08e63ccc28c914d1d863c449d288488013002c0da80a5009a071433882c51772028c0e488130c321bfc32880091f2607fc7c78b892ac608e47cf8fa31e863fb402094b68dff02940da800b009a071416286711772028c30c867d1026404469e81ff1fe6558c8228fed137a4f8439f8fb7274a3a648244009814a06d4005804d038a0b143388bb923a60a6c30c8945128e4f844a688cd29f60024a8c4619902640fc7ce851b12a63ef4297914d0c324e0a0e2c00b036a071481f908b0dfe46447de46ff8a32158c1fd85af0b6a04e4297855919bd0716005804d014a19f43d681c5208e1bfc3ffc73f12a63f0a37fc0a512aa256c9c789c510aa3e9403d902703fe20948048b892ac6425c7f6909c838b071437f87ff11ee029433e800b0e7e25549c7807b1d5d23de00580a50cfa1cfc4ad89c50b6a0fec2d7856302721564410885d06ae216c1ae82fb10221a5447b81ff204a3fb45c4902091ef3fcc28c914c8fff071402687ff12a63ec40ff8fb48fff013400580a511ee46447d8807300f63e1ca1089448dff07143d6800b014a1bfc3ff85190a3a41247db8f951d023b223ffc1c50dfe002c0da87fe91ef254c7db47ff9042271c2d783fb0ac616d42ab80791f8e14b43ff46ff8b5e0fec00585630b6a155c410867d036a0294297873f12b2265c37f85190fff210c77546ffa0923fcc3c282e10dfd071602695388017029400581c5131600d43ff903b203641f441188f7041207fc7948fff0d3a2e24ab1955320ee41e4b7a8f7091ef406c411907d0c9e19f4abf89bf137a4e3c9a093e11cf23b4c7cc8f2911ee3ffc9d291d51f7123de039947d03c20fa47dc82d30a563f623ffc0351316071405288f708ce1ffc79d90330cfa55fc4de93e11da641423ffc8f708ce07140da87fe91ef00d40e281b52066377c0ff87ff11ee40326efc03513160714819882320a21854327867d0f32002c052885910b60d7435a8de51bce377c4df89bd0b8a63149ef938f27c236cc1cb839d1d5e3b4c6e48d6b00ae3cecb03809a936b1ddc75a498b801606d442e8859136a41d4845908f0ce2262a4dac9b50ca241424dac1c51d7226f49a093e1210a3b1c81390471d663b4c7998eb11f8626d47344ed38cfa4922763c00b1d8d3b369f0885f10ba2c0c324869d281a3fca763c67110ba21643e2883121511fa62dc85af0b4e16d45c487e89d73421433e80a510ba216485286711d721ad440987c49d7319c40e2800b10ba216475c898b20553ae610481ff1d72462c78b4eb98ce2217442c88f713163cda759c20903fe3ccc734c8f7201107168428e69214a002c0e290a8936f217442d869d05de20220e2d085107206d4052885d10b607144db867d1d72201c404852b0a9e0bbc7598ff31f1e3ec4abe80712ad13ae634e900d210a02940da8839038a26dc759d0851cd201cc0529519174725549c78eae936f40fc7ce957d128e4f844db869d281a400a4dbc85d10b6201c404852b05de0fa480141c5907206d4052885d10b62f8c15d81c50c9618ac336832f100e0bbc295918b136e40fc7969087200600ec1f48955271e08e41f2849b1eb926de79d900d040238c248dceb30d650c8e6f28ddb0f56370a03dc04d057646ec099400b836a0fec005875d00f6246c19190751d7211ca191c91b00f6002c3ae8687036a0294734846720a20c8c7968f330ca2205435789bf137a4e3c9f08e79136e3c3c7408f108647002c82881b52126019c34380a50ca251cc191491b80f6002c3ae8687036a02948428e69174640fc48d87ad0d5e26f49f089b71f6e3ac47698f1e974739a434381b5014a2e8c7588ec70ca23b347408edf1e660c8c4de93e11de10c8e3ae80a506461aba778c6871da53b7e328875d0d0e205429086af137a4f847878ed3ad6214ac9bb4ecd814a330a763c1b51746) (q (ReplayFast.packedGroup 6 0x25141628f92857b41c470a82b300d2014c79d81c5014a0af43cc938f13b10af68388e15056601a433c80531e7607149c786cf0c9a029442c844d056208243d98de515fa2c04b53844e8563385432680a5202200ec02b8e6b057a3d2a0e2c6790ebe1b3c32680a5137e2744359859d04120ac47f740698566014c33c8e150ebe1b3c32680a500d226fc4de938f2682273c30c82b1038a3c7c79980572afa3c2418f8f0e85630ac479241c58c324e3c70a864d014a07144bc8ff32012015cabe8f471f1e0c7e11c861c838b385430c86790d9e029475381c503420804032951d05a60c7c35c461990ba216430c46b9a71e19e436787990d7239ec4ec46b98f32193435186b90f0a26cc5808b13089a210a35cc4c71efd0c7e9c78e150c9a0294409831f1c7e35c482490a3078e113c3ce89b280d3385432680a50d5e204c71f83d11c2a029442f85b906c616bc2d381a7063e1ae441090a927de39ec4db8fff0b3a01a44eb46b99e66428c2ce89b720110c7e4098e3f0e750ace02986791c2a1d7c3268009014a40dc791831f05664e3c4df859d0d5e3fdc40989b71c7e39ba159c0a500ae3d4411c82b32876416c15d957d1f2d0c7e01d86790ebe19340529015041253ac4df938f00ae39ac7a882bd891608e406940538012014c83140699e52113403441c5898e3da20dacea11f1d01ee9f893791ce5014e2289458808b3aac7df403590be2164c37400d801a36a457886e71361003637486f9160a26c2004c1b500120fec42f85b90b5e216c18f800d0d1a1dd435c400d863e41440298495092e00340048b9b07f602942dc85af02c600d48438f5f200a08e48a98dc703fe50ec3388f7720420aec5d1804480a70c7c82880091736014c03d87ad210e195c0528eb5200607146e388491eb901ee029800917360fec052807b1d7a11c402689df057901ee18f80531d6a00245cd87ad001a0fec2dc85af0eca40141008f2f1fc61352029c7ff063e00340048b9b07f616e42d7803500a6207c03d8dc71e8e08047f18f0880f73da479f820100f63c3240fc3fb0b7216bcb66405387f616e42d78f5d00a608e4a0e84d48fff1d7418f905100120fec05285b90b5e1ffc01a881f210e400c460c6571093252402b481f8b5e16e41fd8009063e00d482880f928ce4e3c4df90510ca219f40528f831fc6246a3ffc0090fa72e6c0b147ad90be2164c164773873617149ef46ff8d1a1ae63ad832384ca135218fc3fb0012620a15ec009038b0fec2dc98b082c7217c42c866d057901160369518806b09ac26a400da0a200245cd83c9014a217c42e885910b6069c01a8045001a195c0b18667036a12546ec8def160e2c146f883e50c92251c33b86bb0d1a1a3c35c8ded1bd61d84371909f0fa626c20dac00920e1058e0068035008a00245cd80a510b2058c33881b50cfa071483485211bee37a43779506838b186c9bc81c4836b419484584950a4237a20b1c00d0cae00d4022800917360f24052885f10ba216442d81a7036a058c83284951bde2c1c5828df107ca37ac3718649128e1d8433b9341211226c4a0186952006423c3f0949882c706d400680091736058c24a87651bd5058e33e800d0cae00d4022800917360f24052885f10ba216442d81a722a6058c7aa875f0936015c8338def160e2c146f88947271e1b8c32489bf13621a543b987d320d906d60068035008a0024052875d036a454c0b141b58eba003432b8035008a00245cd83fb014a21740d39065092a376458383e508e2252c02689cd03920884a6596912111058e32b867d0d6626fc9c7861b00ae3d52006c00920e200d40048b9b07f6029442f885d034e0c7c0b186710296204c0da83230a36376c584800c8647217c42e885920ee41d439086b70d822c0c32441b58b7216bc2d385b50cfa54cc4b3907704823d5a0b1c035063e00241fd80a502c61a8c2368ddb0a36148483d4163806a0c7c0048b9b07f6029490281630a42376c584846d0dfe06d218fc03500122e6c052831f064648140b185211bb62c2437f81b5210d1bfe42f885d10b2069c120866d1eba192435c8720864700245cd831f006a19f4191849712ae37a43b18521213a230484b4323806a00245cd831f0cfa02940b185211bd213a4a83431f90ba216433887c5102620ec8498967213609047b342bd84761ca20e2c67d0eca53aa0b1d09704823d8a01ac009006a41c203dc23902c5015e020892c806b3eac01a8495092e015c03d41b58cce454c7af405780ae199c8a9944d1ebd01ee24b8495058a029403d81b51bb60f6c1ee80a1038a3d2c7b18f5d1e12208c033966f0ee5071616282412042421c84b98551e5d06d602b800907f6520c23840a3a9b63d7a03dc2c500120fec052885917c60aec3369097064601ec238403580122e6c621400db19a1922005c6c12dfd0026052800b001200d433e800d058a052c40980a3278654cc4de93e10e7e3e1c0da8fa7274a50347c741b58cfa3a62051c00d0ce2217442c800b0ac60b143e682bd006a19f400483fb014a217c2d785b5034e3e5480880a30ab23edc038852f0e7e3f5c58689591fe61924469869d298e0b6482440a3801a19c400582c5034e02940da80091f2a46442b183fb08e63c7c0339515116e4f8476686592091003601a867d0012002c2b181b507f6029442e885910b6) (ReplayFast.packedGroup 6 0x2efa24dc3d1004a00741e785030b390b1618f82e7058a18241588a5a858b0b1452a8a4d079e269446b933b23fe3f1405986e12db90b1618f82c5134a113e46b933b23fe126c7e242c585ce29342e986090c0e158c2ee85e30bbe178422784c30c3a0f441e984fb0589130e2618bda8c3b5d4c538444f8bc2177c2ee83d107aa186c27d844f0aae1fccba98bea8c370f44012801d079e167604c846e889f5d4c5e743e7818656da18fc2e7079e4b541f382e7038a29a452685d323fe236c46b896f134a181c2cb849f063d0f9e0618a4d063f13cc52a41c5863e184c0e2431f879e4b52159c4ff05650b9e526831f05ce0f9c227858514d1113e52d88610c62190c3e2844f14ed0f9e27383e6889f0f3c3d192e287cf0f9c26f83cf0c390b9e526831f09be174c1e782e7089e16745de861b134a187646b933b0a5d186e2b184df07a218142f185e115ae2f245cf952b0e9613bc5df459d89be0acc5cf444f85ce293415e83e7934a0f9c18f856309be174c1e88a5514d218142f185e1144a2a1ca95874b089d0f9e26f82b314a90c7e18f84df07a20f3c23683e70d82167230cc3910771167630c801d0056137c15980cf0c86218431887c5079e16745d887a325c60ac4989459d879e167230cc01d0056137c15980cf079e2e7c2cec0c305ce45aa18fc31f14d10f9e18f84df14d20f9c159c5d505650f9e430863f0c621c84538837b07ce237c502962714a90f9e8ff80b314aa0b9c1f34499824e2d521f3c3cf07ce126496f43e7879e45aa18fc4df079e0f9c18f89a511ae4cec226852fa3fe3f1405986e1097229521f3c4df079e0f44236846f0bba178c2f083e7089e1b0426184df0c8e0f44017801d07a600acb7884d489875a041e8987b02ae2bba227c4ef14e10f9e2f085df0bba137c1e883d317b6134c3a584ef179d0c7e2e98605063e298c2b28a5a863f174c30284df07a20f5418f83e7056616842ab844f14b615cc53b444f8fe62a1a226c37b11ae4cecbd591fe87cf139c52a431f94b60c7c1bd88d72676130a18fc4df14160c7a1f0c4e715a90c7e1e983d52886220485942e7892e125483942c58e96134a15ec8d726765f54290934685771e6408d80ec85670f4c1e79679096e1b8405990728563146428d80ec838b0f3c82690510c1e4d720dac3d1079e10ec21492c282c707dcacf414b88d21dfc365410b8c5618d439240a58cba011c0858730813b018c04e40a38ca61aca04ec0392d3d01a61bc86f10b8a21aa02dc8231251015e36a981d0e41014e02383e68013175c04e4005800a0022022c52f1f9500d6819882521250016002805b0ce64f1a006c37b120e3f12004c00505ce544a002c05309be01a40028f2501120032002c0691d5a424c82880a5000a002402987651d464e3c4df859d201900260da80530012410424b8f5f000a137c5cd80fb1b8e3dda004c05309be2e6c0a580691d5a014c26f8b9b038a001401d808d00d23ab402984df001211dc5cd885b0ca24f5c4a38951271e4d0445f89bf006a37c40da8651006a01a400280a5008a401433f80650c42547416987db112a4c72022c651006a01a400280a5034e3a8433890971fa64c747488044806b01a4002805309be2e6c05282090402058c81090050c3239ec0449417212e4c7484a867b102a1d8c357400980d23ab4002805309be2e6c05285b91bb2058c8438201200a3c9434f8089282e0974abd4005800a00247568f232b46088481b866700a6137c5cd80a510be16e42d7885b034e058c8a990571ea2195c24a80571296273401a875d0ec21bfc82c403590be2174a6590590d1a1dd45d68648800b00240028f23009a026402984df0b7216bc7bc400580a6137c5cd8005056200d40b18f2e806b01f40da80a3006a06d484a805309a203e47bb41b580a6137c3e9403580a6137c5cd80350297058c8204035814a19e402987630ca206d401a86af137e4e3ca33807d09be2e6c0b180a2806b0f4402984df173621740d3881302960acc410881b212e428c3d680350d361c12159c3d110be16e41b185af0b4e069c83b907b0cda20549f7907c8563001402984df173607160b19086800b0714002400da82e0974c55400585620f4402984df1736029442f885d034e3cb47988f1f0c9a1d9434b83c7092a19243388f3305660c7c78482c52b2e26fc4de938f13c6186cabe83e1000a3c3c4e58625057a3c5c11c943b05360aec3d78f1b03fe0032162c2c51e590c7e3b2864d28ce4e3c4df86af058b19fc78b82bd8112505a159c8151042208c79b8f291cf63c6a158c053014a1b3c3b081c51e5a3c7c3268679092a0ac4784895728ce251c4a5938f139a26fc37d959701f23c341598f1704ba3c92159cf1f078e06840ff89b11e361e6c30c8f328563014c39684df1736371cc5541c580fa271a0dac45528b1014e03480531d5a424a029c05300d30024831405380a641c4030c4c52141014e83880690566014c33c8e150ebe193405288591e7607149c782bd00c2113415882091bca1ecc01d80571cd61be45f08da680c338543268009014a069c18f82090d6626f44e29341117a018482386711d4227945ee8ff280c31934052803b00ae39ac030907b0ce21fa2030c0a5007639ac2458209128a580444b8061036a3d8c6e38f7c836b069c33882c503690c7e808901b204e)))) (q (q (ReplayFast.packedGroup 6 0x5bda158c6390c7e1d6c06a83d307a20c8a06ac5490c2a13242a480d50b3a105c15885050c3629a426f85630e5a0f441e9860913464cc41ea85e12cc6221c1c48397125260842c3815713862dc230dc4170a9218e41e883cf0bb24d7481a8f2111a23c722cec0d514d2132426f85490ac6186c28286570c1217644d1935d02d2167230dc5490e5a13cc26f856314d218244d19331150e1784443833514aa158c5348609134a235c80b8a1e81ab18e431f875b0a921cb40cd8a6910b2158c37f865709e6296c13880d48b3b0f441e98b992cc62b3a2a4c61b0a92167432184f31539190e2ce861b0a9205ec32184f31729190e0e28a690b8e167430d854910b2176432188f70992132c3ac84f326ba2ce456780e31f01190e2ec88590c36137c0e28a690a921cb426484f326ba2e640b491a9073a2b3a2cec61b09be0714534872d123e190c2ce8a2b14fe181c4d189a52662235c5459017173d2a2e19a8887179129fe0e28a690bc22f2252dc17b123e137c1ea8bb50bc246a430383352db22692515c59d0c36137c2a4872d153a28ac55f459d8c861674552476186ee478a2cec59d0ec124b635591768c870714534891f0c36137c31f86310c860f3c52d802f15161c842ed87c5128a23dc2b9892d14fe059c2f189a5156605ec5da931b21064b6498984910a2a24c2559c1c514d200bc31886430f8a18fc39083cf155e2ae455186ef263516760e2859d14d12a2e52d81c514d2167450f4a7f8c12181c2b985e315c9296e30d84df038a1cb42828a8714570714534891f004a00742f08607135222b404c96ab0d461dac53843d587aa2fe2357c5190d5d27964d1933113c9186e2a4861b149928961e883d30bf603cc26a4a17a6c206124f2ca252c5a2a1a4ecc71f30b512de31f863107a60f3cbff84b70972176439149d789de139c5d6492d8c7e18c439081c514d22b8c5728ad515d22b5c3778573261916760178a7701ea29c400e802b09de1674531925f076223dc2ec80cf14aa24b4061939d139f45d4c1491728b3b00bc53b85ff0a5615b42ce88f7032516762ec8a550b121672017c5ff07a200bc012801d079e497c2fe83b111ee5f4c9b4964f06be1d842ec982114c6296c52a8a1f0aca16744a896f70b0d272e1b79396938705ec50f494da192253458149b589be25e24d8c28d2c8d265e248851693170e540a19212930b2a540bd8b4492f317e41e8802507a600ac9fa84d292cf13bc557496589de637a4a6c3d1079e2534b2c841d12af10ac8784951906a4e724a6c3d1079e4b0c0d292e6929760d492348f782d223da4a4c3b32fa52516559817b17dd24b62b98a5a925324a454540f587a200941e9802b0bf21d2c26e926d273603d2494c17b15d1247e2e385c31545246e1cc891e920f4cd4ba448f790b65e3a466c3d92265184e2ec8612917f0d1cba748b5aff226142934881927a5332412c391104921260e482cc85970df4165481f8f46207a412c369302a606240fc36f2bf11ffe9af817285970a3419282ca81ab2a8c55c863f0c6200741e7802b01aa1ca454889a10df2280c96f917912e2125c30447e9851a0c943e9c39f05f51ece0638a308f5b4e2c304479b8736624a3b0ca1f0e7705ec53f46ff882e0f4483183cf004a007404d88628d73269499d95d08d67139c303459d818600742ec802b019e45d224dd1a70c0107162ce849b03891abe28d91fa8c270f4c1e796488b3b0714359877f29e6152435741c587a2009400e83cf038a13e42ce43d582f62afa0e2c5490c621acc31c86c30bda00bc00e947f170a1ae430983d510b214fc0e28b87169a505454e8135018604947a043d5970a2e4431f863107a60f545ca87210dde426484d85bc8d7315245c8947f170a13a42f6863f0c62007401586170bae2e543908a9d019e1ae2312c5d710b20f4c1ea86248df7175c373c5ef0c2d1ae637780c322dd1ace1e883cf0d6613e423646b38a922932357c5d70caf2e540bd8a9c8c4b05a4312464da6de48ea323c7cd109918962f885bc8a93007420b80250136152230ed5c11405183ec398429087e10d49634407808e101a2a4c3d1079e0872297c17b1545113e2ec8876838b0f4c1ea81c4889b13bc5f342b38baa59e20dac5ed2d6d05ee159809f036a0f441e983d502f60c7c30686110832417c83185bc82f706d41e8844d02f6420420d905e889b06d41e890850836418a0bdc3d107a60f3c1ea817b038b184c30785bc836b0f441e781c509be05ec1e7860d0c224144826935c834b10dcbce409f8566105c012801d013e069415981b522220f442268419220d11361e790fa836b069415983d1079e29a422689a5036a18242188425259506d621a81b4889b0f3c46b933b0a5e0f3c226844f25a9130e9b996868933177430342c587ce5f92158c025003a026a0d2c2b114b5068e0d181a511690ac615882c50566105c31c8631079e29c43638a2b0d5a4b72173c3990a910b1626f82b3058a15c430489a509ee235cbf28a54858b608c24c42bd8ba656bc7e242b1b046137c15e82b1134a182424c42b3858a29a417382b3063f1854306861120de41c49ae42b3949a0acc18f82e7003a00ac067861d0c4a0ac426146258c264bfa30ec31f0c3a0ac484290810bda4d7230ec01d0056293415980cf05ce130e5cf84c30186140c8b944c3aea6) (q (ReplayFast.packedGroup 6 0xd8c2d785a7201a287c854877720c6021c44a8d7127de3f2c84280e5109a19bc16a90931fba41423bbca1f2152403481980051fd6028479d820310be16e42d7885b07f61a2c51288ff2b3a47641228fcb00fe3e0c12490a10d2a1d6c3bb84d4944b40343458a1f215240cc0028feb01423cec101803910ba216c45e9039210a2894852925511da4d04ace91d91f9601fc2a78f831022092434a90a0944b216442d88310d99287e806805f206600147f580a11e76080c01c82d7282223ec4779255214a287c0439063144a524250fd033000a3fac0508f3b040600e4806805f282223ec4779255214a23fc45e82d71f96027451290630826287a512d34510c5287e7e5900d00be00147f58039033e0d842d7835701063e0c0c680fb20e21314850826f04922cd46bf8e4d027a036c45049d990ba21644ec49e5800a3fac42e885905360a94852883b29d9276633187c493af217442d97d6939700147f5885905360a9485288310e4d270e00581a910be2174213841b2126414434986650c91116e0028feb0842109c20d90712126414422d845d1ece06dc84d49b58d2a217442d9371102214ac20284270152424a4c2c62b100d259e1ab835d0fa20bf49ee494b800a3fac4b39033040607dc4a54979885a41c24b3c00b000a3fac42f885d0b5e16d40508f3b040e07e4849900d298a06a4a4b86931f063f2c324945d0cca4294828894d24161dfc842879b0a3210d4854855b0a623afa4a6c0fb20e1252e79d9547201925160028feb2416028484982071e7524a6828909b000a3fac1b085b9069e169c7b38243097a0894c07491fac824db473f48f7ae6a05d2468cf6f266e1d9a40ec4ef275120561d296be8f670d641a582c68f371b2c347803f0d8d1de60d8822a8eb330fc626831718751cee622959518911bfec328cb68d670064a2746578ef221d231fc78b304918e66478e23192118c618d83bc876f0da41db44c186da130200ec98112d9002e005801d14d118962e298628c370e442f085c51395002e2ff800b03350f5629b90a887a317bc445417b86da186207ac2031e29002e00e8193001616fc54380f50c3605ecc1a827107a905ee1e880f5155e05ecc1a8be68c37007453485e107a203d45388a552bc2268c998950304e228da1eac01d14d213bcc5c83d509322612309c335202d16fe2fe936887c30e7c1f04549864a464a297c5e12a0512de2778499873615f2226c5e10d650f4e24d95bc87a309dc07ac01d14d203d426f800b07a20f4c5188a1f0b8e59748ce88d701b2269424c84dc87c30c9491a43cf9cc607e41039290863f1b0442542b3932615b4aea425182ce214c1ce8e10838b5d2c1b241b58bc259aa07ac3d100160f4c26985fb003a064a017c8a910d50096211843d21dd007600580250369002e017801d001629a42808771056500ae1e290c8803b094425b801d0a5e2ed2012c6150389007618f825101ea002c53481c5005e18fc318801d079e00ac308860d019e09dc394984726ba1ecc1e780251ebe12547a7431f84a203d40058a69038a00bc00e802b096e184430680cf04ee2ae431f8631079e1ca454898470df203147af935c81eb03d45234251801629a40e2860d0c2200bc42c935d069a1dc49c840f581ea0c7c12883d4863f1d2c0174251801629a4312819081eb03d40058a69143e0db40e2872d14aa138c80b8a4d11aa15fc2c2933114c6267c53b40f5801629a418f81c4804b071430a81c51ea63d54308860d26b9002e005802f04ee094425b802f0c62009400e87750a920264a0b83c503922532005ca4704a203d4005872d089a2952128c0f50bc212dc005802f0e5a0f441e984e70e9e2cf41cd8887141a283c508891711d222c43b383e10bf6135406c85bf04a22dda2dfc72d01ea1784273800b005e1d3c59e839b110e282c46b8aa32cda09dc5904549805e0f44012801d079e1dd4b7b40f5805e03d454344b78eee00ba226c5c331090ac63e8983a81ab0e5c8d4400b805e252c39d802f01ea0f54005872d157217148d4839107362a6413a8a94813f43ec25b9106801700bc1e983cf09be184c04f84b5005e03d41ea85bf09be00bc39680d5089a13ac0bd8a9d00161d3c2b182b0889b16fc06a802f0e5a25140bd8aa50ae61d3c158c79b1529035626f802f0e5a2f143a784eb168a2e541cd98930ac615cc0058944813f137c01786130dc21c5c04f802f01ea1cb455f8ab9152217842e283790e9e21ac54a89f9073657a204fc02f0ede1c5c26f86130bfe027c01780f517f22cb42f084df07a20f3c2758b9508da158cb35402f81aa00bc2a482b10bb223dc4da42b1856229a4017861b02f6113230dc2b114d2259c0174549856200bc4eb8a68899313242a4931910324ae22a4c81510464b02264d2bf2642207498b44b7883a4472017c549063e00bc0cd4323871a0eea017c0d5074a1524534802f0bf2223c0c9858f0b12153cc1086390c620f44012801d079e1322158c0d50a9218544bc861111ed035653886390c7e1d6c06a83d107a60c8c15886390c7e1d6c06a8a250a92158c3968a69096e186a321d8d30c1112de27783d3079e12dc30489a3266258b44ec89288c370f4c1e784b713b20f52191c5ed06451676b2b9654856318fc31c82b10bda1d6c06a8a250a921cb4534856313ae279430444c98d8a) (ReplayFast.packedGroup 6 0x4292054c0fd20e101ee828807b212610dc04e407ba0a201ac842803500f63cec21880a5a41641c203dc69120a201ac84280051fd60d3c1ae807d29ce517c7d582cf1f5e4292035c05f215216bc1ab835d0b6a158c035905100f63f2c2ad8531277a403418282e11d3610cc21a90932aba3cea03dc06b20a201ec21a809d81423cea03dc00b00be42a4035807b21261a4442f885d014a414433190a50a32376a03dc0051fd64144023803510ba216433d881b086601eca9993c3214a3eac4df82bf021e274c028829d125101ae02f806b0d3e1a44849809d015210fc0ac40a980be01ac34f8691013a40340548159aa023cea04ed0a92126206c80685630b5e0d5c1ae85b51f96156c182853105c23a9447e81c3108501ae2b1805f215200147f585af0b6a0274849865300d65aa44de934102b23f2c2ad945b277a40320acc05f013a01ac01a95011e7602a417b900c815300147f590a92126194cb5489bf11de00e40dc829b138a22f425f82c31f5501ae02f90a9013a424c40d867b0ac600d42d785b5087e10e479d907100fa131422e84c7082a428484d8f830ab621949c689bd201a4d04124806b03bd0276005885f10ba1994513864880bf027402f8c40814b2924324405f813a27bc7e58035060e017c8498003136e4034037885b10ba1a6c403852b13ae0b4c73d9085129652bc3648fab20a2192ca6a409d806a0c1c02f9093000626dc8068e7b210a1a6c0028feb014a02740fc94af1e7641440a58978814b217c42e807d1ec23cec332843520a102760058035060e017c84980031cf6421434d885f10ba027479d8435087641448388665287e13dcc28409d806a0c1c02f9093000639ec842869b000a3fac1a7835d295e5174a739051214a3eac16786af1b89017e4f78fcb006a39ec84280051fd6017c79d9549201a07ec33f806f013a10e4219907120a2131422e84c72142426c7c186cf0ebe0924a82409d93de3f2c01a805f1e765524806806f000a3fac0fd807d0ca6027431081e1137e0b4c4778d71106642947e794ad1f5502760028feb006a017c79d9549201a07ec181852b13de3f2c73d908510b2204c4108d71214a0b4c47e8fab057e1c9a02fc9ef1f9600d473d9085000a3fac01c820700c610fc04b88b72682017c40989b71ae24034169981a80bf00d473d908513de3f2c0028feb007210fc1038063012e22f44e286530c42403404481f2806b00147f5903301423cec101805f006a016c05290930ca602a40ac9063112a27bc8428fcb087e018c04e8f89117a40344e2941b0d6a19e412f90a082b300147fe8fea815300147f580a5212600d402d80a11e7602a40ac8ffd20c502a605290a9015221148499033000a3fac0508f3b040640345ee896711f610dc4779051279a070e9338faa82b300d4a7240a9814a424c01a805b01423cec0028feb1ffa418ca72805b206600147f58f3b0406070c80640a5806a016c81980051fd6028479d8203069e0d740ac9085015242a40e690a50592211c15287851cfa2d5c49380a50852403482890630cca3a820e6c00b015242a40508f3b2066056484280051fd6080c01c885f10ba198c0e686491baa1a4c83193fb2019073605490a901423cec8198159210a00d402d80051fd606a480682d7124e2d7c15184351f56499c82840a9801600d481980051fd6217c42e834f06ba1a3c4eb80e5105e02a432490a505920a945a54159806a0564854883513ad056601a805f206600147f580a11e76080c01c81591076429492a88ed26822f74a4a900c82b3002c81989e5006a016c050800510be21741a7835d13b20b2473e8e6d16ae0b5c16c900d1f961a4cc60864920c61994431405ba066204c02d89d7215220644ec90a480b7204c819885910b6424c41188570d9a429201ac15903ca418c9de81cd2126016c01a88570a96421202dc0a11e7607348498159035207948318ea1000a3fac819803904060b4c02d90a50cde414421b93bd0a561a7c1ab885910b60d7417c8fcb05fe02742a587fb1176421476b8ed512564eb419086250af50be64f798c11096332a0e6c159035207948318ea10d3e017c81980051fd6028479d820300720d5c1ae86630cca4294828925511ea253cb1f9085039a630417f41e5801605640d4885f10ba079484986930d3a19220f2c3fb02b240cc0028feb01423cec101803910ba16bc1ab885b06ba16d4215865303ca3f2c17f809d1ffa22e440988ef26fa272c0dc41e5800a3fac0508f3b02b20be442b8ffc82b30b4c81980051fd6028479d820300720d5c42d835d201a0bf417d89ef20c6526447d88ff11de22f492a9039214a42144e5854f037255ac329909280bf40cc0028feb01423cec101803906ae216c1ae805f05a60d8c0f2900d05f605640439063293223ec47f88ef117a495481c90a5210a55ac4e58d832125079602f9033000a3fac0508f3b0406217c42e85af06ae0204044808503d607947c1818d20c63d8434e9093085636cc0718d6a8d3b40cc0028feb01423cec101834f06ba198c3329867214a218c1528dc286c70d5c1ae82fd010a0bfa02fd033000a3fac0508f3b040616bc2da805f011202148318fcb06c642a42b082d90a6e37321b1c08920c63cec0028feb10be217442d869d1ec2202401f88131ffa424a02fc00b00be008c819885f0b72))) (q (ReplayFast.packedGroup 6 0x216c2da956f215201ec7e585610a6e37fa04bd0510832106c838920b210901ae01f80452126010c83180350b5e16d4035868f13ae011c17885592d2a025a035c03f008a424c0219063006a16bc2da806b0aae158403d8097a88e218a03dd5411e761094052406ba15201ec01f804320c6025c03580a39f9642a41ab835d1386403418282e11b99025e03d803f008a424c0219063006a525c8068dfd0fb6526447d88ef0b164214214845b1e7501ee02290930086418c2958047215214b4035c58b2109011e42e885b0d1e201a01fc0452126010c831803510b600fc2958063008e40347478de71c3e378a031c837108242a42969084808f002c022909300c64284346803f0a56010c8318035000a3fac42f885d10b2216c57f8de51bce517432490a50c961994828804711f6526416987e5102242a2031c0452126010c831872d00c63d1201fc0452126010c83180351bba00fc850868300a62574480805f201a01cc0ef8063848a16e42d7885b1d061dfc269405f8b5e16d4a4b85610ab220e44db405387d210148068071292e3f2a01fc00b1bba0114849804320c600d40028feb10be21742d788590b6a1a3457f8de528ba1924852864b0cca41447b98fab008e25541f4900d292e551c2b0803f136d011e023938f11de014c3d581b8808b010c83180051fd6194c0319085084e0114854852d1036017c1ff4045806a00147f5804503f6081c80695491e75011603d90a10086418c0319085084e00d442d8097136e4034718862b00d6202c16982f1008a37ea035c04320c601ec8508063210a109c0028feb0cfa16bc2da852b0ab20fa48da806b00723cea04bc4270cfa00147f58653102620cc35a90a5137e26f447793e11f9e1cfca5e8fab1f963e0c08782f100fe23e40b0900d0a565524b588f3a80f7010c8318063210a109c33e8035000a3fac42e85af10b616d403d900d0d32025c9be82ef2a9220cc4088f3b214a14ac10396b128e2275204bc00b10ba217c021906300c6421403d900d2806109c35185af0b6a42a42ab852d10363b2c421866f1d7e414428d8fab1296377203dc427000a3fac32981fb00e601ec85496a928e2523203dc073000a3fac0fd84270cfa194c34a8e31102618840f089bd05a64f844da4063813a00d40318839136e403402f804320c619f40028feb0ca600e42158e310c561a548508fbb20e201ac2c696b080d700147f5885f10b225544ad88ef138a26ac05182210eba1d7c391909a80c7017c02190630b5e16d485480a11e7610ac0318fcb0ac214dc6ee40638086418c0508f3b085600147f580392152017c33e86530d460f240cf885910b6018c8068d43286a204c5d2807b05a601aca4c8dfb213623ec48087d90faa23bc3148ed90dd226aa03dc04320c610ac0028feb007219f4329885b00f602a43ee80972d624f8c9ed40a99bf61f6474f409784421a8c5d28813085600147f580390cfa194c1e4819f10b21f743eb96b112aa256c47789b3138a06e437480a30536426c3ae93a080f7216442d8ed90fb63a72035c85d10b219a43e24063800a3fac329804320c600d442d82ed085619f46f38dc90fca1f6ca3c96b080bf00147f582070139010e01a80051fd616e42d785b500be010c031909303f6081c8068f3b2ac64ef49c6869f2aa6156c4a2874880c7010c4a58fab00be42a401a80051fd60d3c42c835d0d22517485282cf0552018c82885211d1a2d3c73b8dd50cc2426c0359085288e5ed2035c7850cba205c3988e8b13ce1af44538e890de22e32031c00b1f5600147f590a505520d741a782cf10be217433296950c92421428e8b4e808700d4035908500f6010cb69909280c30b8451e404380f6018c0219071087a55b479d4043806a01ac842807b000a3fac32980611f56010c47789bf11e2273402f90a9098a428405484ab012e3d9a054c67b000a3fac32986a310be2164b598ba50d6221943ae95872135025e0028feb0ca6122c254909b044a078a030c0051fd6194c03d806b210a16e42d395170cd646bc84d848b012e3d9c25d8225036e23c44e681e300c1025e03d91af00c612ac838843d1e7601f4a6c4063800a3fac329807b00d6421402f90a9006a16e42d38063012e3f2c05480431f56545c33591af09765214a6c8f3b026200e4ac540a991da23bc9a089bf28b63f4c80690a5035219bc7504043800a3fac021885d10b206e47e7829b214a20fca17409780d6421403d805f215200d40028feb31821534315951f2a2e42947d58fd327823f3a031c4df00be42a433d806b210a00147f580a11e7602a47e580630c2a00e442c885b012e33346678cc7117222f42f088ef138a26ac2bc80a2815301ec0359085318218ac26389e11f0603dc7b3407b80d6421402f90a9006a414403d80a11e7602a49059093021a36c47e5410d9d5619ec0028feb0cbe011c42c88b9117a23bc4e281b91fa61ad414d90a510261c9a054d07101423cec03d905100d6421402f90a91e0a217c427885910b602a47b38de51bce05646ec8493092a123484d823f2d321ca431692371b4e63043348771212626847e590a52142280c3c28fd310fe24cc4de810d0a2a14cc286415980f6028479d80a91ece00147f590510cbe011c02f90a910be16e42d38859091612d492b823f246e4e3c84989bf0cf648047e9875d2e02) (q (ReplayFast.packedGroup 6 0x2b2247dc85b07624daa45dc8bb14ad21e643c8a3c91eb23d45a787a316ad23e6185924e91eb1e943d58bc0917722ec51c47b58c8218cc0d581a70f6a1c8412148f18352008c01681ad02ba390c0b0487f96de2c6c4fb8b6090433deca6840cf956a1bc4547409b9436026c41080cf060e0ef449e88d726765f941f48a508137026c53d4821819e0a9e1e28a4282670c241de40cf819e006c0168132819f033c51c809b0c6619141e183c110424dac3e68046819f026c53d8a39013621fc5218a1b14da033c52882a711de2a0a153c375034e12341538a3d127a609a477d87111db24f4469c8d726760fa2153d33b11ae0dd446940cf8c8218cc00d802909161bbc06180cf0e42458c89c82a710d921fe5218a1b1472069c4768a830bde1234b22887f07160e3459948ed86ea61c449e88d72676234e491980090ff0dd4246887f11ae24f41da8309147923360bc81908fa706a40d687d2917b17b481e48b7871e0e44575409b916e161400d80230136295c31d8581082a18cc1fb802d0266185451c8a49117222ee0928a1a917322e445d91f3086247a245dc41f084a47aa45cd0bb2172106485e48b79472006c016812d1436295c45381250bae18cc00d947f0b6a0fe45288a490186233245aca8f018a2a7a454c4ff0c2d229e00d8029019a60d43da486590c6219451c4897a0664daa44ac1a9034e4324546487faff2295a432ca1b10ca00b400d8863025a295c09291e690cb00b443188210046069c432815b10f20e8c9b5887f14720a8c7f5487f805a006c0968faa90f328e41848a4290cb00b400d8863025a20840d481ab035a219443c836514720c241e08a4290f33e3c16a8f8690cb219450d812514ad21964318a389043006c0168863025a219451c802d004605a4410815b205e06a40d3887905463eb416a8fcc90f33e3416a8f8490cb28f4410c35502d206a4011802d035a2082431c01b005a06b40d38db890af18ec0d48645035a0bec18083ab100d21565398a390f4a29ea427c5010971210eb9883bc904720148d1482185f6611417e481b874e09ba40ccaf301822a3240bca1b0dbf030451645ad8e02205c44885a10b5a4e441a586de902f0d1c1a993910b4a1b7a405c0c5018634b2400c1031192181a00fc01f002a033a3ffc5f308123e423fac5692eed1f5679e81828eef174406198b48e8b21442e589308e870e3c1b6932e8e7f5dec26b81390e5a5d8a398c8c902051c16249888e8d9f177c20246cd90021ff403146b5abce4cb40bd46afaf9600649ec469d8bc65d2233fc0c10e2259b233ec36f2bee0eea33cc5e10b8222a4ae8465f881262a2293c5650a12180ca9285268cb31204ad546498bde118a312c36d0ffe05ea310c11b1bad16d627c94f28b5f0e1443b458d8bde175c4478493112115ee2e68125116914ce3aa875100c514b6347879300c5146e00d8023013114662fc93b284c7098c13f83a50eb506de43b85a10b52223c9b581b68a2b518ca21450d884613c44ba9518897f19440328201112e508c31044b5a2aa568425c44abae06597224ac38730662b749c8870900c5124e34a93910daa01aa246c7f529a5117636a869700c5116e2c286c1108510162e0860480270614bea801323fd0f562f483d487ff23544fc83e9a3fe3f141f1c0b30dc2452a1eac39d266a4cc4b63888701b21cb4a7b435d8a12177c29d434f86ba21641a78005058e1f321b1c80d1382201a005c00b2df10c8600597c28607002cc2e42f980165c5a17bc00b23710bbe005982a85db002ca7e414980160522175c00b2c250b0e00595e2857f002cb15429d80161d0a0f4c00b03d108960058ea8840f002cb4841f38016408a0f2c00b2e99078e00597f081d7002c07541e180165cb2073c00b01cd077e0059712839b002c17541c380165e220dcc00b2dc506de005900e833f002caa5417d80165ab20acc00b0e0904de0058744821f002cb4e410d801659fa054c00b2ced029600596828147002cb3a409d801657aa04bc00b282501ee005887880d7002c09b406380161922018c00b006100be2e285e1005d017e0c981870ac1014e1f182ff2771011e00280471fa23f9c1538f8a808f4fe415282a91f250116c1c893c808701f4aa2403f8c5607c201ac5d33169000e0028feb006a010c8318045212600fc4a58fab00a6414432f806b210a106c42a894727c2000c806807307d252342958063008e42a2001c0350086418c0229093007e01ac842894b1f5600147f5805320a2197c20d8855128e4f840018f3b0a36525c02f95491f960f5475f4003860e00147f581f90cb240348548003136d01ae01f8045212600d40028feb01423cec0fc900d298a482c4a68f8280a700fc0229093006a00147f580532d2a1a4c80681f90139014e005804320c60114849803f006a1994ab790a90d0e252c7d580051fd6217c42e85af0b6a42142ab852d00d6014c5c589590c92234c349900d03f201cc79d804f27b23f2c17094c680d7421402290930cca010c83184291e76013c1fb403f808a424c0219063006a16bc2da803f00d620dc42080630aae4214051842908363ceca80905080d700fc02290930086418c01a85af10b616d4035809700f6421421484211e7641c4abb817d0d963834c3c85010aae15bc77c407b808a424c01a804320c600fc04b86650b5e) (ReplayFast.packedGroup 6 0x89e1b881b1062a089c1a095a68d6b0dcc80b4515876609e2153c4090a2904d61cc8aca825b04b435a814116fe2a5c09a8b7d114e18ec31986c515f60a04355983516ea030c8bb4141835621641c081ad07820d948e38a26826b229c42c801b0356008c0d68135031e0e04b1482750e661df41e080991e0e0d9209ad5d7114e0a9c3e28141025a1ad4319801b005a191454b8b7f16921f2c09a8b79024a1e9c89e42a7825a06b40d3838530060a9c1634141828222d23e2c6b50bae18cc32287130f9621ca096c12d0d6a175c31986450f8a1c4cbb68873070a1f2a3e2c7c5077a24f446b8a512ed6286a3e2c6b511ea04b4aeb86b50766229c42c81ab03221f141c28e328577038c27497732ed504b61d981910766175c42c864502d217c40968307077a24f446b82bb06ce0e1c13e94ab102e286c80b8a50902f51fc24093ff0b790aee320863b11f606ac42c8169035a0d941d6875b0316229c1d986b50bae006c0118099057645ec8e480f7224104b60b483b30d6a175c42c86410c7606ac0d6812d11f60d941d683a90eb623d415d92bc825b229c00d802d070e0e1409687c51176479a3e2c02d003604b40d388170f8a455c89f82a316ad1f1618b8a388d871b0c35491768d6b14fc04d4389835206ac40d42bb868e0e241d683a9272209f415d871f06da0eec49d893d2662235cbb58b3b17522ebc5b0915d176d15f6277857c8c4b2cdc5be8acb26662e0a310c0e326c10aee5498aab0e6a2aea097c1a906fe0f04806900b26d500ae0d481a7005503b60d681a707060b1a009ca1b14f628e4c118a56801b006c016800d002604bc07688bb0b02215431986450f8a47ea076ca1b14f6174c00680130b0223f418386330c8a1f14016801b025e0ee42b180ed14e65d943d1838f072227c43e888be81db174c2558b228027003450d86250d6a29ec00980ed035206b40d3885711e20aec310834705fa20145414621834e23c43108b1b16e6130c4198b6112562daa310c36d07165fdc310937e90af215c47aca73062228f242bc1a9035a069c15d83472f020bf440288f510ad23f6319801b005a19140d3812f2e6d03b653d86b501da286a009ca7b0d6a286c0768a7b0c4a004c50d47d58166238235ac09b0c4a218c1c1800d143629ec51685eb09862944a6b87d48c4b003450d86b501360c9c53d8a3d07160c1c1b6801b005a4dfc09787990c491ad650d86b501da29ea35ac3070d6a29ec5108a73071e5d9452b46b594360c1c53d85d3095628b41c186b511f62a0a312c09b035a069c16783472c9e026c193862491eb0e2c1c888b702ae2dca45fca21273a2a0a312c5d3060e17ac1b68633003600b445f94d707f204bc1dc88f5072218949bf88fd0a42147496c48fd973a130c59148f5976e130c59748bf860e174c51e8a83071622fc35a48578ba60db41dd86212dad0d7e2e69328828303040618b1e827b5284b64401387060aea006c35f143629ec2e9800d002623ec539813d062e28e41c18a2d02821f56b608a6c828324a49958a32827b29ec1af8a1b001a004c47d85d3027a21541c184ab145904f69a49346802700b4011815d06da06745398a1314be28841c785e710ae23d4b4497650faa0a6c49d893d027a050499a88d70025215e53983070622215c51e48f58ba60db447a8a0510aa21a247ac36d11625a2451048bf870622fa419d349133103b647a88bb01d90ee60d681a729e90d7e53d800d0bde286c31d801b005a06b40d3809b1cca0d7c1dc8833111e24cca25812f11fa0b3a499ca1b001a17bc732835f14f60ee404d886311fb0e0c2e988fd117f28b4c6a8a6c90670d1c04d85ef1cca23f4431830706da006c01681ad034e04bc68682ce8773003445f809b003600b40d681a710c604bc167883328810d7e006926d001a0ec432283b30136216c319863b035a05a400580d7004600b41af82690961003653d8a83001a026c1dc83071436069c2e9986330e218863cc893d0c420b3215dc1ad034e0b2415d82c68773003404d8a1b0c7606a432281ad07721f44408832710c60d1c1c182fb12662fd459785d3095524ce016802302ba026c43183831436069c4788bd50bca2cac0d38a1b013623c41c8886307060d1c0d4801b035600a406080cd22b253340c3893b22564cc4444872d049209bc5a148f187220db42e988f08773003404d8a1b07720e0c53d809b15061ad61c889328773003404d86b51436297c4a28a7b07220db42e983b912764cc4aa69329163525165fa8b73165e0e2cbed96c892670db40d681a70ba64dfcb88862491e34dfcaee86248d6b06a419388f0801b286c0068a730c8a18ec40381a90d6a0c1c478c8f106011ad6541839112661ad45ea493395060e441b681ad034e174c499937f0c4a1e643d2811b16a20b3c1c184ab164924ce1c886b4801b286c1b681ad034e00345fa8b7317e225141c584c126fe24f43cc87a511ae2d64bea811b059e0e0cb648b2e801b0db40d681a70722251c0bd893b127a4cc446b933b1266579c5ea800d26fe5f548ff93630dc21e6408d80b316a20b3c8a583831742031c592494794e60c445b78b650fb238024a2cb7306222fc2499cbd12a9a2db2495c5ef29ad24a62f79644924f4e24c6448fb82d223ea3fac1430fe924061ea893a91ff1764c0b44058ae6101247ec38f0716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18458e8023025a1904319801b00521ca40688b750df203148bc40618056004c006874f019e22dc011836f04e604b41dd893d11ae026c0308b2f2d922aea04dc36f0e9e033c45b83bb127a4cec49d81a9003606ac01480d1013603b4c0883a701b621fa076cb2f13ee2eda06dc16726624cd43a780cf116e0dbc428875d048a18cc0d4801b033a5b1cbfe95832c5a0b7c06f80db05c204ec34087e1125e1b4439e89d1113a27dc50a889913662e741fc80bd07be456a067c1a903560eb4bdd409b95a226845614061804661c449e88d7001a004c139975d00c22b0cb648a1a80c3003427b8481004661c449d9331266a0e44009874f04e606a40d585e93022060cac183d5074e09843a4809b235a0184592409b96ce2d94298861a80c361c449d93312b060e442f4933503065b1c0b3894112e224fc482836f10a252e48d682df05c22f2c585892f0b8a181c4b3822301f6082a016c5eb0b02535a011c12d14f50036016800d0bfe066440b83c50352006c01181a7144e0264224402d801a00b42ff801302d201845be82710dbe2aaa030c013075a05a4096800d0bfe19043198061078609c49b587230dbe033c84d4061afa6003202dc6f1267900b64a4800c80574e6c009400d825a04fc015801300b604d409780ed001a0eb4016400d834e3fa4320863b0c6619140ef800d01361f1c51c8b8116fe1e9493a402d825a00ac00986410c7618cc0d38263074e09840168b7d170253dc3908b750dde49c2016c1a9034e48f400d8023005a02640ad819721a248449278201066249bc41b806124ed04be096802b025d03b609f802b0026016c09a81a90036008c0d681a703b206ec941844912a652b4a1680ed10f106ee0098221027e18ec31981a90036008c0d681a701320f3c86f86c50d8e20f442094df0072204c04d8327082e0ee494b928f25320a6c4a293a30cba06ec90a88f30a6256020ecc013005607641d6819083b307e4015801300b604d400d80230132190431d86330352069c1e78f390d8a077c04d4135825a06a400d802303b2403409781f9136904be0068afa80b70a04015c013025a18ec319801b00460f141e1827101322064362802b112a2c5457996c1161d004e31d86330036008c009851b136e0f141e1805b027e063c04c88190d8a00ac57a8b17161e2f7c560405b8a2a26dc1e183c1078a0ecc320863b0026146c3ad8135025e1ed42e2881700b62d1c58b81d116e5016e0d4801b0046069c3e982d705aa5114312816926d60264432805b08922c42312c62515bd205e1e2902f112d1f4e59984b716d515f61cd85c50af9146e28d812d001a1f4c09a81a90036008c0d38b5d078a0f0c40b897515f11f4e0968515026a146c0068a43004600b41e283c3031e205c097815b205e0b547e447b5826a14540968b8116862dbc09781d11629146e0cd8013025a06a40d383c50786205c09f88fb0f6a146c6c247b5962a270c57a4135802604b40d4801b0046069c09a89bf078a0f0c3e987b5027e254c47d88631b0a2bdc58a89c3961e0b9c56049bf826a066a3dac6410c76004c3ad81350a2a04b40d481ad078a0f041e187d305fa1ed40c98187031219624dbc01304fd04d600994b30269218e42d83ab26d504d60968135031e003452141358352008c01681ad026a0eac17d82fd100a057209ac6410c76004c3ad86450c662da428a812d001a04d41e194f70f69065e1878a3c8027145413b8a4310c6145413b812d001a065c47d83830025218e28a8277025a26dc5c18b4717ea3dbc49e88d72676218a4dbc515136e26fa4e0d33507fd26fe13b8a42936f04b453d9871127a4cec46b812d0a2a218e50d97d5268e046c3cc83b900252066431809a8a2b14541e183c1078a006c0148819136e4dac0668b191ec926de0d4900d03b240cc0fb8af49033206432286330c8218ec5b4851507820f0c4db83c50352038c4df889726d640340ec81f7158126fe561801b0052033454489bd81823d924dbcf811f064daa40cc1690352006c0148515078a0f041e1889726d6033480681d91ece07dc40c45158a2a290a4dac0991e751b7e00d8029019a066c1e083c326d61b7c7b349ab8e965dba44bc3c10786225a2bcc4ef0af125e62e295d52ba1207e18d881e8c4b06a45648ac10c4a2b124bac0991b09259e2e2867c92b70e040a4487b8bb221ea445d5ef2c7a222a221c6ad012a110a4acc1bd05f1046614981188fdf1fbc14a82fe929f4eac4fa8558929b17c40c8494b803200540b049478d1a199ca8542eb864e0baa1a7c85d069d0d762b2835c8feb0e543fa494582d24d320d2c42f034923c613588f08a5b06b429649338ede46322a4c39f0a9107361a981cc83b300147f5417786ee05da0d0c1a103b10b6e1c982da853f0e4c14f41e98c7607a20edc85303b523f61c0956485d70e9c17542258be6089247ac38d2f0923c634c988e8643081c19048bf847661f245dc25d1ddd22d61bc969a914f0314bc141c3864e070a123c393048d022e077808a86c30e1c95b41e38756078a0e6c3610399215e2fa86cd111d21562fa8381074a1c123cbc2950f2d20ce27584ef1bc11c16382936890370e94b274817835606b442d83a506c91f1642c98308e6752c439546258e6a074494a41358c4a04d459b460b8bc2576a0a0c36d0c1504b609681410335) (ReplayFast.packedGroup 6 0x206c32e86df0dc217a4b148ae68aeb063c51185e90aea2fb403d8bf28aeb0f1c1e486a90ae919761e585d1078e030c24f897311be1ad440d865d0dbf1c8c5fb40f989be110c2f5861b09d21b7c2e884e3171e434c30b818f0bae138c5668b93172e586c2f4839d06f603e236fc4e3153512762eb96290c2e1b8424e88530dbe18ec27e8aac8dbf17a427e8ae0893b0f1c1e58abd17d21744aeb849d0f0e2cc232ec85302ca218c32e46cd8c361b3427190d3171d1b3603d848b0d9a434c5f28aad058b0f1c1e582c480d70e04383806a8d9b1b7c55b85d117650f9e30d8a4b113221e4432861102d21c841f3887910ca158c409861b10fe1b32390ca6f09020f9c409861b0d52000cb1287209133226451146cd8d9a296244cc1792a11225e24084f50baa4e6c4d59767309e238492683f690470f541ff4575888215d452c4721878e0f2418192f325961a344ce453b8bce14ea1f4d1d114750f9e1f38a5310ca0fa4a848a75112e29f4428858102d20f341e58a5914c228742e5816524da2a141c885e530464ca44118935147628bc51f893b032e1c8244bc61b10fd22563a589ab2396592c181487f890214042ea87133012616c439805528d521e61f38a5287d30fa4432c3e7088751fc52943e987d229bc53a8a23078e158c30d8a4b09da1604530886512be110c51448658bce0e3c1f38a53266a4cc4b658185147e036424694f72fc62a121f4c3e714a6186c1908a1d146a29641b6838d0b9a0eec994893d145e235c99d983507d229f2190c4810baa05a42f694ab01e653dc1908757314e154400185bc8acf29642b38a6090c717a4511456f8ade29d242bc4492a5d1b363668a7c907b0fcc1f88015312d0f9e41e83e7143921563378872907b186c2718a4a803b127400e85229047214c1e683cb0bca570caa642bd878e0f2c15e481786aa0d3413047238a7e2d6a1d7c3af04c118ce9b183172691186e27c87230c66186c40b8ae70bae16d240bc5f10e46205c40cc5d70c2d205e3198a7c8e53253430b47238c661ca42b185850afe287453a881707221c8c53048178c360f3453e8a8514b2288c1d88261070a28ec3e9c7a70af51c8e1e683c90bca1f644c695e68c6718cc2c285630e522964366c6cd14e918ce50e86330e5223bc39483912ef2294a319ca1d0c662a143e9872314a51f4e394861b0fa62b4c570976b1252235cbcb8ac68fa70ec4ba78a6e8c67175431947b5851a2e9a3a4c8ed07791cfe2e983c7079a148c3d18a748e5329140c787288e7b29d42e983c7079a57143d193f68e53186c5114723878e0f2c27482bc8c77059432e43e7878e0f2cbb585d107cd186e31d85d70c3616d232ec3cd0796174406192648c83190406c81852b9e23a43e88a0f2fc613e42048645a9ba42ca31dca7d0cba29641c7885102ce0f341e585cb0e461d1449a88e313f2060c91d8a750c761914542463b891a18ec51f814314c11c8e1c785e90bce2a14530863b14ea48ecbb28a05062222c451f88230e433dbc51a465d8c3629645228a1d0cba17742f485e7150a298420484f90b6a4e6c9da85a3129d19762e5885102ce0f341e58745126a238c46a97492cba1972382c5d5115103e60b383cd0796167c47588df030a03e40ba46df8ba6173c55046d18dde3f1215ec6ef05791b361e383cd0f46172c9fb923a8cbb28d41388a2e8c8b21441e683cb0b3e22c4c38464188121cfa31dc61b0fe6510c2d185b48c671b9c5424625879a0f2429dc1430a76263c47596ca8c37158c2c2857f14c229d452c87f5147e179c0b383cd0792189429c89890c36173450e46258fa21f64a698a848c431e8c2e585228c370f2c1e6874514fa175c4bf83c70a461e643d385af147516761be94068b1b522caad4533a57244740fe92908a6314c496e841f25e514c621b842b2595146e4d687588a2b030c3109748892b0e24249d38b0d6911761c981d1049511362e7844c88930f2c1e6893087bf13d49f643cf8e0e018a1dcc083275d0e262e1844c85d70e941c085d905d50c8627a872a80371bbc00d43038bda13d4a9442f789de59a2177cc891812049466141ef8daa07ba176c6690dae018a006c00d12b50bae006870485bf003442a42d7801a215a16ac00d08b90b0e0068532857f0034366429d801a124a131c00d09290986006858c846f00346ea4225801a0c82105c00d0605081e006823683e7003417b41e5801a26420f1c00d05dd078600682ec829300340a441d9801a0baa0e1c00d058506ee00682be8373003414e41ad801a08920d5c00d040d06a600681f2834f00340f2419f801a078a075c00d01d5067600681e081cf00340734197801a070a0acc00d037104de006819e826b00340ac412f801a04da087c00d021d0436006810c8153003405440a5801a0292051c00d01450276006809c825b00344dc407b801a01ea035c00d00d5018e00680628063003401840ed80de526a06dd4b510ed03461088d9c819f0c54ad3409b818e5d04b434061acaa16749818437222100ae2249283249e07e4876402983ee4a42011d2b9250607ec927401b8b9e19f2009c3cf1cc648f4100926e801b06a40d58013001a09d4139802300561d3c067806115962c745c1801b090213dc014826130222354b648a968053033c56583890e922d748d68b7a8037004c006827504e6)) (q (ReplayFast.packedGroup 6 0x66467541a9850a577a0ccc19919e206a41e58c0f0e9a33b4b60971d18c10f2e0d48cf1033233cc1e5862399da303cb60827118c10f2e60785e10c4e188c64784952eba334a0d4ccf1033218940d490d3181e33b42778cef19be569430e95c486c750941b141a9af7227b463c8ca30352323c62381d106160f2a0d4cc0f2f72328c06b85fd27660e8c19590d319da13bcb608c61188e074494681a9304206fca9f802a8c4b33c43128cf319e2303c313c5e119de0dec1cb8cde8c4b171463c8cf30c4a12dc6764625981e17843118c8f3046337a311c32b04ee3184b3497432cd613ac3cc85631b223312310c4ef09ce3b9a16ec3750f05066616e81988adf0a34aaa40f9864a03e216ecceb05ba15bc2eed39b19e515be2b78cf1185631e41738cec8adf0b748698cf285bb33ac16e85dd04e215ba30dc4ef19d915be2b785c50c36187e63c8bdf19d9186e6c084b71b29177613b82dd99d60b742f08cf118c215e4676456f9b2e397c5ef8efa85bb09d41e083c519e230ac6308c79188e0de43b380e304220b744738ca3122e117216ec39d02ce214c3b380e30422573c3e882dc880f0c4c0e8927d216a1b1433086630cca199c93f928124f248c437787a50f46101a2a4c1b111f114961f098af0a91127e27e8134893b17e41e6444995ba0f321f4c5d926ca120438f85bd0f1a5d84aa1866f278e0f9e00c8512879b223c3f581a887970f1494143c987224cbca814397ab924e2420242bd8d824eba0cad1cb04c504d6a20874b0fd6472c09a82250d7a1e02094d34b307103e61be828d2aaa00764718a0b2b065ff43e8813907c1001e003801d033500460df96c2800f00440ca849d143a171c1e683cb000e29f442881650a2e177c1cb8a590c422984277881b0c12549439f4007832a004424e8a1d0252177400382eb0c12294c4d2896b01f104a60ca8011143a12742e38165003a0f341e483cb0a2e0f9c8419061088e163c40d8586800f1774175800702520af456941298bba0bac24e84e7093a49b42778baa800f287424e85c7000e04a4224885114f906561cb8a84800f001c24e85e302f20e5c50e85c7003a0f24094844907ce420c8308447032a163c40d8a84878f0e1cc1a83f1303e19bc43a412982f200740ca8011872e127431d865c800f12742b78a1d093a171c224833d0bc618144d288d702e625fc4d1898707d221841cb8627079a188c1e4849f0c4a509c3f389e91196278c00397f9178e2f0cb978b62800f287424e85c70c4e0f1c0088007079a187c09487af0a45127e50e849d0b8e0f242928bd31c5e4dec1f390612106111c9e243e9943a12742e388130c36112400e858921050e5e1e683cb093a2874b3e8a0b0bc20e5c2e389a50c0e137c42981650a2e158c52c856f0ae219145254397893e215c3c388df143a12742e383cd0796214c0b285e10a2e0e741cd8397144628d451f832914b215bcbfc81570ff60fa224fca1d093a171c1e683cb2cfa26945058a75319256f45308a3f10c60e741cd8a23093e52ac51a4863943a12742e383cd0796214c0b285e10a2e29d42bb8a4b2cfa2694c648a610c0e137c2b18a0b0c89215e522849d143a0f341e5967d127a1fb61b681ae8f2f1d4416b4787943a12742e38165079a0f2c42985e10b3d1d0642286bd0f2e018a292cbbb16a6127450e97f9024a23644c085248e7b1fdc3f68062861b0a1418691968b5b1d042d64723871a5de2390c409090213cc85846dfa6621912366c5f7021a0632322c409110e221439687d10c89197652c857314e918ee5428a59103615945304621950a434c537461b8c362f4c2b98bba8c3715b42b28bc28adf15bc5304575881602922b7c56514b1159ec1e846d07d606aa292c3c7079a1704292449f82ae288a24ec01d14cd11261e683cb02ce178c28b4443a73a153c2aa92ee88831714493899287cf0f1c1e683cb209e412c28b433b8bfa0baa162c83f10ed0af600e8adb09ca434c570401d803a0af450e401d803a186c2b38a4a857b0b1452c85cd02ca0f9c15e801d078e0f341e588530b3e24d446f897d2ff21494291811b0f32298451d82cb06750b161628a8487cf0b1400e83e70bd2179c5ec43e7858a0af40c7801d15b2179457642c5858a0af219dc85302ca0cec3f28a3e858b063c1628a2286770f341e48856858b01ec53e801d14c221440b386490fa217bc30d83cd07920f2c2f38a4b143a174c2cf844911d62624b658539147e39942b7401d858a294c00e8a5881f30f1c1e580c30ba2127a00ec44101f216042b1801d0b92110c4c1833b0e7e0f9a19dcab706762ac2221c441078e0f2c4b7849f0186287200ec5c9057a03e42b183c7079a0f2cb1480090dc21e6400e44418c36292c16284e314a50b1652c80f90b02158c50e873d01f2160453a8a1d07ce29f44c18963057a03e42b1861b319e0f1c1e48a4b14de13b416243e78b9a0af407c8563078e0f342918799001229f219dc3c7079a1882162c6a9088103e607c82bd87ce291207cc4430bd603e415e86cd143a174416285d1031e0f1c1e683cb0186127c4b9896f11be405c19d849d15ce17a45fb449d831e01ec24e42bd831e03e4221861b143a0af42ba8b93159a01ecb148b970dc2214c2f4863a8aeb17440c783c7079a0f2c061849f12da25cc4b7896111be405c35a833b0aea) (q (ReplayFast.packedGroup 6 0x1afc031453188221fdc2ae44c58c12232408243cb84ba538a04fc531013d0f26888880f23850d8604b953486bf086c121433f9a0a15cc67441e3abde58f440a4195812e0d9209dc7a50f56339208ac4fb0c8902fe05f8277000d02fe92f800704e20654003827119da0f8c003939d0276078cc6c82d30bfe045404d8589306a4e7493580d70bfe02fc97f930b0a0a13145a0841725de33bc94786ab1bf504ee08a83e3000e4e7406b8695074605a41c08859101a1e2c3c993d531b104561f18007022a60d413885ff017e24c409d411587c62b7408a8006857717846794195981e186c2e3813b99e631e424c8cec822b0e9424e40bf9152188477b409bab4a33aa003c3e30336175c00395d701361c4c43985012e1617b480c81b9013b36b492c409b8322066c00383e30bda175c27e8617022a575c45980d3196a026c09d809d017e4e441a3834b057603cc3a7833f03290aee669809d07963184ad38c0e817f0f8c0cd80072bae034c08a84fd0bda175c30b8cb5013604ec370809d0c5222cc2c5833f18c20aec7428edb1dd202fc6a4433f81e61d3c26b84550666458489580fb21590aee31483cb18c20ed4ad3893d1a5e243cb28413b8336001c1f195d7196a026c2f685d709fa185c1c288772722162c3e187bb015206acc3697c881370f8c2f685d709fa185caeb853f0b0a026c90187bd0f6e20ec0d587808137334c45980d307c61b84386981f18c204c41f1813b0f6e20fc41d81ab013603cc26b81c701424ef48648c468137026c8b9413b90ee0d1c1a5813b01e61d3c0cad8ad04dd04ee09d81950137138c6a0809b1ca506568b891670a4244d209dcd4f0136395a08ac00724da064205fc3172986465c46b833f2a21001e6768007032102e61e4965c800f32d41f1819b000e02e46798391027602fc44e872d0f3a24ec99888870b22303c9948c60817f32d405f83e30336001c05c813b19e60e440ca84810bda175c42c81690b7a31847fc893b127a4cc448988d7022a5974a6185912a06395a0cacd591c760d7c77541158bda34bc108915d1b3a34e406c83a929ee0634a3d8114827712042f685d710b205a49b283e901664694a5583cb181e337c1b685cd11ed02fe1f1819b000e175c3129835064209f205cc4810bda175c42c81690b7a13d40f9939d01ae1bec1b087910eaa0b0c9ff8513101a16349268019286102766778317191d001e65a80070bba0e443b6400799da334c65a813b000e0e4405c4007996a02fc30f97791ab632d430f84e907c6066c2eb86ed04fa5de41c3809d154e34bc68593911a72038c370800682770f8c0cd8cb509d2175c29f862902760e4413e977907760e1c697893f27221cd44ee413b996a04ec0ca8d5b1cc20aec6cc419587c6066c2eb819504f904ee67983e30336175c1b0827c817f32d41f1819b0bae09f41b083cb2ef2356a05cd779181d001e1888843077a164449d893f05264cd446388ad017202fc0bf813b000d257e36b84d892b7008420a4953af221d9a0dcc48127a606e23ebc8d72ed51e767fc8c608c530db41b48d348a17047c43c86290f3a142c3eb8788929f0e442e39328929b0314379822c928b1e4408ac1150a2524c62e385c31a911c6e38d870900c51db6607977919a51bb672e8ee90e463562353c6a70dda1db23a1c7432b05226e32a889a889b5f949c5844c81230e44bbc400782061db4af280910d52001a1e6c37302e900462fc83cd111e039438e87c10021249e3179558920324041dd490589d20a4a47dc4f702690f2e1c883ca9137226ca6542e583420b92083c999286e27aa06fd7fd2c5a1e1434080df020e23e63f5886291e7171430393891341232e2759668905b1aac18c882c91870824bd148b7af5a5f9245ac0e30cb922ce45980c50186348a459ce2d0182352234ec5e311661a72454c4ef1dc90f8e1f18cf0914b03343d743399186231459488d70672405a44ac6e71129228605090c887c706641f188a519e6228460788ef19a522969cd88a119a631e444c8c0e914327dc63088a118f2303cba9827319d922863918c0e913b03cca7b43c98b220f2237ec6fd1137273443243e787ce0fda44cc8ed1edd001e003889a8343001c0d04879800e2292432c00712d1218e00389948c53001c3144857800e25ea3f5c0071141188e10c81e08c3f0e3c1c68d8087c732d41f182750c450f8e65a819918f2303c1f1861f031e30ac07190d319e62704b63461f98f2303c66987eb2fca235499a90d30ece33ca1f1c199196a31e46078ced10ae17544318cef031e30ac071861f2d8233cc63083a50bde1294324837f0e5a1f4434a83e3198a13fc30b8cdf0ac657143d19603304627e4b11811b191e2ca4183820f1cb20d6c1b143e381c60dec2e984ed267a0f8c32e486399da215c63c818f1856187c67983a50bde192473286e71946331462397c10142074404a86ad0f36436a42bcc79181e174c66986ef09d21f9c3f5c18f18551f9e06182928f5f452cafd88e08f0f16146c84627a296189c47047838006133a3a6c6ef09d24c9c3b48339066a4cfa3a5c21111691cfe3dc87c103551b9e2ea84ff0b0a1b9a32ed32523fd18ee9b096c68c4f613cafd46258b0a16d2149c0e30202230c462933512d6571cba440e78526039a1e5c38d1cc106660cc819a82c35d1c9a881608333) (ReplayFast.packedGroup 6 0x9c4be9804d0b0600fc56e8277021a081434986c6840b17fcbe9804d021a3c942c1803f306a26dc13b89650a0a0284c2f83c715ba206c1af8205014204c44cc82ef23ea478410490bc821b01342c1803f306a5f4c2ff837f04ee141456e810d10761b1c43b868d2f3104364db803f15ba0434102d37b0f7e1c2439e8844821b01342c1803f306a5f4c1bf89b704ee2594050985f103626648e390c9055e08ec11898c70782006443a87c53086553a01fc04d007e0434a6289d12916631a086d7d3009a00fc2ff88410b060284086881b04ee137c28282a7040a20d401584810be608ec11c9477128e5d8402f84dc854f61344cc42058a9a131cc6383c10801043602685832fa600fc42080a104ee20d441d852b054e0ad4050827706fe00ac10282312d5e043215ac8332566444494693070d124c12153c04d0b065f4c01f8841014209dc41a883b103604c44e68205805623dc45f8964807f5f4c13b804d007e08143ce98c6840b01342c197d3103626dc05089d103de61340ffc103133100fe02689b703fe1fecc6388452916055c5d3878f01de538c01f87cc83ff01342c197d3136e028440d89d1020627320f7c103106506560ca90e503f249ea0cac203219904361e0861e805307f494680fd22bd008e011802903fe081491e41038a66191487682012505015e9318057040a07dc9454057a55e07ec93d404da4be5f4c13b837f02d217dc1d189b7032a0134204983d00ae1aec131871b0b4621d441789b880af2b74425884d0ff61fdc39e87bf2eb226cc17a865e809b0654be983a306fe17dc204983d0206163402b84870436373c2348049009a111485940578bee0654204983d0206163442f816900ae13cc3ff977d030e0fb432f85a30a21015e2fb819502061024c1e858d090e015c47894c51eb5015ebe9837f103609dc0ca81030d7e17dc204983d0b1a086c243805709be217c0b485ff0bb616f41b083a3021a1fec4d58553034e06f437689d2821b5f4c1bf881b04ee065408186bf0bee1024c1e858d0436121c02b84df074605a4bac89b7108e1f3415a802b13a5015e859977d00ae0fe4a8980550485040e0ca84092fa626dc0f783a31b9e013c23684f309be02344268799309a09dc40d810d01b2040c462933b10021784433410dafa609dc4db819503de0e8c1bf8dcf009a012442587f710361024027846d09e6043426f884d168217dcc1e84dd05da274c94989d9054e00a40ff875f252900a6014926e854f4af43af92b883df212c5a0840904ee206c239847509be13cca8981ee832b5f4c1d1837f136e09dc2ff80a1032a60d42828add056e1e6c36382a7030e14c215bcadd10b217dc0b4884b109a51943fd87f70e7a1efc38d821b2eb226cc5e6971905ea1344c5441efa192274a0cac9b72fa60e8c0ca879d0c7d0656be980a1074626dc0b48277103617fcbd0808b032a061c074853103de1e6c3638663108d07bea32884d0142000c0f787c1001625641ac82f9005662fc421876d131907be42686470ce200ac4e6419581420e8c2fb8277031a06543cd8847054e26e433185051ba6154498a4195874617dc0c697a1011605a413b881b10961fdc2aa8553032a169c2dc86db09b906561d185f7031a212c2a985550fee5194426816906fe06543e0800b056e1cf415a848703de16f426a96b5095a176a0cad465109a212c1d185f7031a053c0b481310c8e33dc0ca81c10cde08f402e48679a0e4d1c4338d4d0dde35824ecccd71a02304c4ebc44d19fd06561bf83a30802053c14c819493ab061c0c949d39dc2274c4cac9951871274e68c8deb1c12113470349d1a73258d4af793b92c7a5ea2323d4650c8d273661d8c4518a2313cc5f8678939731dc2b88c72938b11d423780e507f11b6e36d875a9373211c425866313710a9e423884b054e198c363868d0c6e06b24e1d2b32f3e27d4946974503fa30f24dfc02b08e662fc42142b78f820adcbac873c937730e434e8c1a937317cc42585572886104436347ef9b761a746b9463f8ff6211c42586630f9a18dc31f97290fdd26de1e297d29333266461c49b58b7242cc00149b38a1e1e544d6d75900c526ae39e8cf72eb126666258995893231424c8c4ef09ce37aa219c43f086643c229ac37b0a69263e27284988a6b282c29a8a0e931b0e0c9ab498986c203aa2cac7c10d7a2132202c5950809182e277860a930715cc668497d837e1f0435f972684171764105497b8f465b5a2bbcd630aee35124bac93d064525ceae2896d8ae618724b4c5c70b8234fa4b3ce971dea5fe46b24963890213dc26945678b06159a4b0ccdd19321ad460c456789ee17cc20486c10ace1c824abd33526625b1cbb4962c908717fc421493181ae0ec4c1048f7a60a4acc946930723ee26ec88848c981ee45d2461c19d01910d860b5950c85871204269924d058503261b080c9006122a6a3b95fb048522760fe8dfa908714144b292fe906f36dc6b78df705ce37d2407c4ef09ce335a3dac26b0f251e7619387b48f270a34182476d8e3a1c2c031436186c200c2398d175238a03dc88b46ed802600ac42088370ab9191646185328c531efc9b246218e62182230fc00523b90d7eb2c81a512ae4b0a086c75b00ae0d7a04bc155021a025c058461b995a0c2464c45ddaba233a2288c19d0a22133cc54458d8d76)))) (q (q (ReplayFast.packedGroup 6 0x27e4fb8d06813332c463896391979025ea1482d4811710dc25f405f802609e200fc5f32732007cc544059ac6a00fa025d7bf05f100fea4597e70409007e9cc985680275f4c1388013003e1c843ff840909e617ccbe982770bfe00fc4ef80cb07da559c25c85a30e161c74025875b0d2a017a01fc013003e1c843ff840909e6105cbe98277007e14ac1768563078a497c13580d90746061c02c84ef1896040c0158253236101669758621251a4accba2889c802717fc0c997d30026028413b803f0d96007cc1a85ff309a01644db8187054e07bc0ff40598bfe163c1d185f304ee1b2ca45818d13a20f140a781550206230cc0980cb0e61004e2ff8193003e5f4c9da81e301420e942f98891007e09dc3658059099622fc00983c51066025a02cc08b0be60e9444787fd11221d543b6804b031a0f140a785551186032c0e083ef013e110a02bc10d0ab9007ebe9805700b2028403b801f007e02644e3984f081258841e2818702320544235814b1cb5054613b8023046504662048b4100f2119c2ae4059a4be5f4c01f805900ae007c07480ef074605a413b94c52c420dfc1e28187023200ac11941198d9610242f98005047608c4333971906ca1b142968959078e04642b040598bfe01640c941198a860c043ca40798be6046202cc057030e5f4c1e280ef0746007cb108277007e01e426f985f00b2040c5a081f130d659c410d40798be601e4081811996823c94b8640799322310c62585c31329015ebe9801f2c4217cc13b803f06fe17fc6af85b30b4a015c365840909ae137c23484653152155c0fa926b0d1e21dc362862f0cce2024a4582f10056046202bc0572fa609dc00f85ff1abe16ccb1085f3007e028420484d709be119cc54855700f207d44e3985f082e0f1401184ad081e37e494792ef13fa4c4202bc5ff03265f4c13b801f0bfe357c24485b90b7616942f9803f0746063410286cd078a053c0aa80571ef614140a8854f08e64f2c02a90c9081e1cc20a8c3a309120814b10837f0d4205442dc85bb0b4a4e4411a80db0e3505461e2810302a1015ebe983c504ee007c2ff8d5f09120e8c10285a52c4200fc26b840912ca0f2411c823f00ae58dc4e941638daa1a343b7875a803f007cbe9826b04ee132c01f89b702fa566c36586650cce198c20b819508d6203c0b19262832b5f4c01f817d04ee26dc8d8801f276a132c407809682fb26dc00f97d304d609dc26884cb01b205f404680a100ee02644e3804f08da158c16f89910c4105f64db801f2fa609ac13b84d1099605f4a14819508e2544c1fc90c9309e26440c39745048506562ff801f09961344be9826b02fa09dca3d89b7007e25940ca82d304874444981928d25d6040c1a1419589a24dc44fa967a82fb26dc00f97d304d609dc26884cb276a012c0be84710ce643244c8809682fb4ed4be9827712ca025e4e1911080970e943cb401fafa609dc01f8195009608e400f94db282e50a4acd83c505ad016620782ae80975f4c1e097d304ee0654a3d804b06fe17fc02c8193000a17cc0b4948b031a025c1b2814f037a0a6202cc03f2fa609dc0ca94292b3651ec025872d06fe090c370817d2fa609dc01f805929160f14011899130be103c25686431c1259cc6e8421b899214c202cd7d304ee0f140118058832b17cc02597d306fe17fc42d83a5276a223c0f18751057e06540df97ed04365f4c00f94db04ee0f1415a421b8ea217ccbe983a5111e0afc2ff837f007e012c42d93b5032a06fc0f18243015619a433585f32fa609dc2ff83c503260b340c695930a9e15544df4195979a064a02cc991090d015e2ff850512ca015a025c2310432086c1a983592fa609dc01f837f0bfe0cbc0ca80592852566c0c986cd078a0b1c02582d7a19208ce2078991055d01662f9805904360d4c16b97ed04620d64be98277007e0f1453280230465016610d835305ae223c118821906b25f4c13b837f0d9a06341e2854f0aaa0b1c5328059294a26fa197c9d1276a5fca0cac23504365f4c13b803f06fe17fc0ca942928f61d6cacd84110d2a11140c982312fa609dc01f948b078a0cba222d67110e90cbe3e3832f05be1324299432f8be617fc2ab844528c506562ff81950325015e365805685bf00aca2380228467264408c4195afa60d4c1bf803f276a0cbc2f9888f0eaa08c411a82330432086c13b85ff0d9a06342a78555032a0b7c43a93ab24d604b428284170887153c011840f251e4c3c96c8443118245d20cad3b50bfe203c0ca84458a0a0cbc22284690046160a222c32f056b00ac2c14195a76a0cbc93181950142013c20b872702c74a3497f93052566058c96a4195856a367c0ca981282333b8422281188b072ff46218c4b2ea6313a299ce051c16346cba98dec8a63341463f849919f914465fe8c4f2b8a3112256ce0d1c0a12646de4445888a25b441b4487b13226ea222d8990fde20dc243869d1b6a11146df44879ada35dc222c6ef27cd103eb9e8c4c812f10040a786cd0912025a1e3c40f0d1e157217cd4ad138e0b32176c47508de19949f542b78a1e129a15ac4090be611d4bbe90b529910abe30489a3266202be6258c390a5e3142040cf2504d6020405742a79e4a364cb3d4205a9165e9c3664151989e31445fe844d188504666de869d1ae904362878808809b054408c403fafa6) (q (ReplayFast.packedGroup 6 0x119e37c837904090f2e1c287bf26f60c9c8d542c1870605a41d48327051a57fc43782c92eb25d5c160810f079511961c18e3287bb16248ba423186fe06f4192844a84330dfc0de83252ae107fe23e81fe83c308c43d941b78706216c3df937b15ba1c240db41bd90b60e0c719821907560a340b49759037e06f40ac81e12dce1ed42584115851a0ea40b487c504320e0cbac811482c30eb407994ab0bf60582145c28b10ad0f2e311890282c3085c1379615010a16e40b042ff8682253208ac3270f7e5d5c437810f03c248d202cc84b05fe0bf435b9728803f01649cd801e80b3016406a8cb119ba17841c8801318ba0dac08a8cd73112207208ac0593112016406a8cb1002631741b58cdd07220eec49d93310bc24e5cc46856309d6045466040d580b2007c06a939b19b9035602c83dd19ae17840098c5d09de03520d3cc5d01ab59a460540a9a916055c19483ca80b3139c00f939b00b2119406285c301aa340460c86f32cd202a4b4340d580b2007c92f984108ca031407985c30bfe17841c49669134a304c602896b0de6069c06a405988ca497c00f984101e6004c2e185ff18ca315c63580d50bc20e2439689a51abe25ac99d84790b4a004c2e185ff03362ffc02c96370186572a232c01f0bfe112613a819a80370e2c00d44458bee03cc20884dc815302a446d4443abca306a207c66b0cde6362200cbff078e31521f7cc672d0e30521d3cc652d0e304a02cc3a700b10f7613a801e87b7139c47943c7aff2317a1d3c5c30c0e23cc4d2984b182d0d4e1d39406868752b4bfa431fb1a21802178c39303a2476a158c5c312e224e4b0b42678ae225e2124d38b04850816b4380c70e2107c606081f083eb059446e965c83e306c489641ed8fa20c7a02fc6c10561007e00f8c75003e6224009801f00be31740f68cd7096e337440d8cd9181613bcb2e88d7134a260c30441ed803e004c02f90d319ba31741cd8c0b0bc25974b35966911aa158c26f82f082a313bc30e806881631b7c46a407982ae0f8200fc4e7003e01e405880c502a232020d3c72d094611e46af41518b8607d2058c0790026314a03cc01f00f202c4b1c8cff0ec2305a058c013016231a20a5cc670ae6317a058cbff2ea63192054c96f2b8d01e6054805f00f202a4009801f0bc202c44798c80816334742268e128153004c00f805f0152206c0588c6b021b58e468340b1803e004c1c489a511ae04342e180b117fd0436c29901681635974b1c8c168153004c00f805f21a6054405480b1021a628427d83c6821b170c2f0839b07124f3c4d189a513521f4499888d7118e04540a5810d2cba58e42bb40b18152017c869801f016102a6009801f0b861a740548c1c82a3017c869801f0ac6497c058c609134a235c00985c30162391cb2e96391ac902c630489a9118e269446b85c3318a1f440a580b12cba58e469d96731ac5052e0ab948b07c20364b6f814b1a56125470b414ba676235cbf28d292c76347a058c5c30162113470e96731c8902c6694814b1a4102a6b1c8c3280f3434c641404d85fe01341ac80b080b32ffc3688c68807f1bbc3798c68803f139c02f801f00b2158c0a8834307a6272c1cd85c3279e1f4403c801324be62fc050803e80f31efc1958846807f0e8c1c08d5d078a0cbc4258267007d0166273815106a6007c0098609134a235c0698059101645cc3be937b12c101661a1805f06a6007c1c082490b860e6cc49872d24be0e8c05098c50fa2004c06980a902623574102832f1e4a00fc02c80ef01d207b419481a703e201e4a7096d12d660172197c3c5005508165fe84951875069e0ab804d034d02a61c087bf01520cac1024249802618244d288d702f9007e1a1823309ce0d0c2ff858f00be05441a1832f0026034c42c85c30bfe420497f91750326202c1d198c50736624c3e8872d07b6522c20091c5056a09242d1801f251d0f6e26389d52cf50cbe1a185ff00260cbc069858f22e90f4e667857119d10f262ff9660878f202c069917286a70544009835309ce17842e18607134a235c1e3849902f90f1e609966918c90d4e2e184e710163064635965d2cd2236c2cb896f09461bcc680434389ce0d0c27d84090be605442e185ff0026034c8b9880b065e0e6c9e791a90fa21cb425090b313aa54b21a1c01304f50cbe06180c51a3908cea8782331995054692f805f0bea0e9444793691036434c009832f09ce0542197c32f18ee15cc63f432f865e15cc60a8cfd0ec2319a197cc0d19c61d8462f41518026034c3968609135222b44e78d2702a20be60618bfe85e31b7ca3642ed860e1912035c5d900d50abe2ef82ae812f51ec04b42c18582187a16fc5f908910b5e2b286ce858f0ecc28d42bf873e167205fc013017d0ad62f98820855f170429341e981d607a2153c5ed281d094e1bb867e8487171c30142338ae6330a058c0b10061060e1ce818281535c8c9bd8e2f0e1a02a42d281ab1a95060e20485f3266a4cc40c2818301b204e425094630e5a5f1c2b0421b870a028c43b42058cae21120ffc3dd07b623e20fac8f313421be42cb8a0083df171c1b6988a82830e340a041e3980207062618c80832b300464086d118f905f66299687180105561c287c310e905463798768829f0dac4fd414b8bc20f4a08cc5c3118a231c4b589a92c2d043663395bd18ad) (ReplayFast.packedGroup 6 0x23547d083c10389017629f813100f6034c17c805d18a631ac5ff8c5518be1cd4092913a80bb0be429f96290dc2175c31284e900ba1d846368c772b7231ca02ed6290dc2300460681cf273d0136068853f001258a433481c70262034c0268c5d1816322c6688c43024a07c2026d629001219a406880d30a7e071c03d805d009a306464c81d718a1017617c813117fe100462a8c5f186e13a446d8125118e44b408283c5040644c2026c0d105f2034c29f80092c5219a40e387250db21b5c36a810b0dc2175c0268625031e30942748bfb184256e4614404d82620e842f686252d460284c0f805d03b65a1c46a93352ffa5b1c09c80d909ba09bcb0a98e3277a0224194804c83b7300c5fe8c090d5a06c48a740d1ac521b8403d81db0532317463a8cdd19b2302c1cd837701a22434060960e8533076c03d9629001219a439286d50dc2034c14c82e9190630643b08c6a85d30be48bd873502fa236c27488ad22e6138427c8c728533319c24c8c7e83b758a408580090cd2034c0ed8c5d19b2302c06086c5125a310a0edd6290216002433480d305f2076c63384e922e613e43618c5a83b758a40c786e10766076c4cd8c312d0e13a446d88ad0885076e2eb838100f60be42f681db18321744b4384e9233a236c06c88c7012213e4667822f18a1076eb14810b001219a439286d50dae1b6406981db053623f20edc5ed05f20024b14866910b2076c36282991eca45dc15f86ab18750a6642c8c95189a471c15f41db8bd20e741d084e92f9a285a030c06105010346489933104221cd40ed95e72c5e034464f8cd30a3e309a131c309180908763188c36842f530c668409190ee4e4433487250daa257a030c27f0036018465c8387075e34041c8809119ad018600d8387075e175c10b853f272201843708cb119ba310c6458391076e24fc45686252efe330210bc01b070e0ebc0308cb119ba310c66c83910c620c6c49d93311242579c6698217119a309a10bc21702d20eb4c2094ab0f8a327c09c82832ba507a665d97791829058665f87231831044e65d87231829039e96792fb086a442a030c161003609fc0c881690bae60cc131838727221c2443b8669042e0eb43e2823f047608740c8853f0262175c9c888770cd2039c39482c50b0a02840308339195e322418a8c4081cf0eb42f8861502261634073845123760a6408781e710961a8417493c881cf0eb402e84730d2e1a6c34f884b04de039c1964113875a0284a55805d022607a210ec62507e10186030883b246e087218ccc07056b32cc0928c8682c309fc00d819102d20e1c2eb9391046a21dc3348859075a036c38d8161056a1ca41f883f92a3615fc4a594aa856b06441d68169046a18540e194ab01e613e4b8d82b504de13241fa416180360e1c2eb9391046a06440b48859075a036c43b823f0cd2132c18c8353038603cc0d681608997006c1c385d7272208d40c8816910b20eb406d871b10ee1c249d3823f0cd218540e194ab01e65c6c08982b504de07a4264c1e7129512fe682831b18a1125e6388c7f063630e218cc33306721d6416387c9063232ea19cd2a522ca125c95942d18ba21f9a149d7791801073e2e48292803704fc00d81cf05a20ce466b8c5d0de2414c605433980360b443168339039d0be606282f889331d8460a4339867231942618c1286731bbc0699179018a5d4c5ff42d1839e0ce41688407831e309a168ccd705a233741388bdf18e90b46605817906fe08841d285ef0c924e6c63a8c43078a101c66c848d10360b4464f888b19a607440a19214880f31d42e98407276a334cb6d88e311ae4cecbea93471326046c3cc95ff1915101e66b8c430d56204c63a8c9f1116101a19cc339039e304cbf288d511be4cd45028499031e30ba24cc4991a0209c43b38c7c893319249cd8c7d2db633b43f98cfd2b8a338a19cc1cf067209c424c81ce895b2414641449989325d4c5ef8c0089335d4c60c8c01094a038c396874c86730eccba9899a839f336c0e78c69018a33fc01f862d01a645e20e7c1cf1a0e33fc66d82711902085427485e90a2a305a0e7ccff19b6305c1d2939b1902073c10ac18f1865073e07180c30672450206fc723182d02eebfc8ce681235de4609401badca006c66e8c191a025d4c683401b803612b405d809119b502ee05d8499196102ee429839106de12fc5278c0b02ca174cb608c5d30e2618c33e893b127a1bac37193311226235c0b98175016a02ec613816901be31d4c208cd30bca579c700888719b21a043c2819710ca322c10a8e4081bf0ea439a97b31106334c3e8815729160364668824f3046073c3c98c8a81770dbc2e99871127a235c0ba80b5017605cc49d9331266a0e4433e86e30dd6618c2f4874301be4ce2256c4ad19ad1226243975e8037006c66a8cd719b632c466e8c0b193e174c1c8836f31aa3174c3898630cfa24ec49e86e12662235caa6817302ea334c0598489191633441c1897b0a3a1484b508cd92a26160496c401b899232fc6568d010036341a264c4ad0992024665e8091182d132624c84bf8dde173c1c8867c895b32e40488c1289335d4c6034489b0463342178d5d905e1055642d83851c6616fc192939d0dba200c0ac80a302aa19b4b92428b90a60e6cc6289370fbe1f8c1454487864e15ba16fc3a305bd11b6719832503c1))) (q (ReplayFast.packedGroup 6 0x31d427e809319b204d466e8cd111a261c42e58c27127624f4c31933111ae1e643d58c0b191605cc1608c432f3e147464f81d12a9a4a3c2c08cd2812732c47b780c712790166038801b009a016463880c52bae32f460380c32fca236c4638093195e138c1178c3e8127233461197a5000e575c65e84fd180e5f9446a81650b9e49b465f85e510a232cc284893508fa11ec36088d91302236c463892112264cc4061839b148230fc067886d0dc21bd424784910f02197408285290e5a0384049811f11121fac3f187df10c5033e2c2926d197e0e6c65984fd2bae32f43cc87ab0f0e116c64383070fa20b044448c9b0e5a091c15380d908b903164668cbb2bae32f44cd97e511be2814ae28cb2813f1eac2bd405980e2006c02680cf07220a4c06880cf119a037c02c85cf30e2618c391893b127a1e64998933b09fa30345fe95d118060b04bcf8c0503a25534946800709c65e946044059872205a4aeb84fd182e030c1b6976b11ae24f41da8307018a027c1d4838305820a34bac87c10f721cfc031810f0d6e01643c08585047e042a06fc72317f5033e06895d7019e320c6408c39091a0dbc6378c0107160582067c8cd01a2575c06780df09fa0e340974161aed60c3ca91412f86de49b46288c1901865dac46b893d076a0c541878c99195a0b043cc87c10f721cfc43682250dc21adc3c040df893e30d2068c0d10722037c24b87771801037e08980df0b9e0e44391897b1819037eaeb80de81a3034463f8c390c6230043eb893c81a323343918bfb24da0582067cd0724da30ca062cc4f061e32aa04fcc4f062a325a030c15929a50136038801b04f224a40268cb118ba33741c880611816027c66d85d32651027e62e8c0b0182034c6218cb10bae14fc0e28c8b1982028418a81b101a2025437090ad21565a144394061809a310c6588c5d19b218c449e88d7042e302a026c04d00c2316461f8c072d0e236c46388a7195e16143a780c5032101860268c5900c232f42618c0680c3175c0268cbb125232fc4298c59180e05942e8968711aa236c4c388c7187e229c65785030e52158c2bf800719661f642f28509126a14e423c83fb0bda1d3c269404d809a24a40bb404d809a0184494809f072227dc6278191182e569cb4380cf060e236c64b88c7114e33342c286c10b2a519409780c581e6518204fc0c506d6341c6288c190df25a1c436820511b61e641a088c72b4e229c1838787199d013603085d7009a0be45ff81c52ed6316c46d84e3118e041404a8c36809b01842eb809f038a0be4069853f032201346018c3b19125a1c1df88a6838b16142818728809b0e44429853f0bae071437088732b5a04c402681b122ad01365fe8c45009a0494111912c838b0eb40688bfd009a569c1078307061230f427e80f329561d3cc20862509ae09bc1799630813f018429f89291932031460c896111b624441138c5080c324a40bb80611252027c1c8937513ee305a0c1c5e903050186494806102ef31ac1c8977917fd01860bb85d700c223341c88859038a30c460a8c4d02d2569c163830f070a32a49c883532976522a0e2c2f901a60e4442c937503223d945fe83ad06364594198833329160a341c282b882ef24a4003817718d6319c1c895e7142222c410e4177800e01841c881e9216e579a068c779062a243c44040618bae24a40628c192d0e236c488836b18a212fcad383411392018437081b101a1042e6738ccd277e138c1ec916681a34e4c64c40c7a67648ec668408d91ae0f1a040c37704220812038c19b003609dc00d819b04ea318c66a965f18f60dc41088c4903623044030c0c72fde5a1a022c38d06120a14022814e809b174406381772b4d006e09f801b00c201ec02682710102335c6808c1318fa01c467e853f1926338cbfc88d5266a063c3b38c2e80e301ec680839b0ba205944298a6b2c521c2400487990dc2175c0c78c2f0bd21d9c06188e311ca23a447588d712d625fc9c38a0f0d6a05c480b8c93066e086c6718677023e04ac66485b50afe158c67687d90a1214e444492130a461e242cf80710e6e07fa040c04d04e201ec040853f011a31d466e8c0b19163344bfc88d5266a02463b38406811b020429f804d04e258a4370807b0bae063c274862501a2023460c82d118690236b1486e1009a09c4040853f031e13a403d981f01a2042c04b8163011a4e7c6108c2901223092046c4e90bd2246c28a808d18120d7c30a860e82171cd429f813102164e7c6108c29184a04941ec91f0821713a42f4891b0a2a302404a8bfc81a330046398c6d18ee024606183d92b621ad2040c04d04e201ec0408c7519ba2f7c2034081809a09c4b1486e100f60204396818f012213a4085839d0bd2281a040c04d04e258a4370807b031e0204048cc19186a174406184ac81030134138818f0bda58a41c085d710b20f0411a823b078a02448e380db0e36034427c97c92fa2020419740d1812213a436580a1111a30c42f480d082172fec4ed8c1e81a3305428a8c7e812330e45ef8c1a80bb0ddc102404d80f601346808c6519ae0e042eb80c5074e235446d9335118e17b40c78c2f2d8e036404884df09f20414c7c8c4a809b58a400486690e4a1b6436a807b07022164068853f009a04c402e8c5d18ea33746058c8b19a2084439a839b10a605941bb97f9024a) (q (ReplayFast.packedGroup 6 0x268c4c383a301862a042fd81650bfe34048a0810501b203740708037031a04e4674850906ba047c9ac83fb0d0e21e44ae8403082e088428b8505009900be2f085c70c0a269499d989310a605941bd802f10d2068c44d4029929200a4058848b00f2042401e838500ea02fc71e91bd011f0844370825280eb02c40848f59134a235cb3680b1021234042ec8859090217ec0b484ef197e31ac1d183e926ca02cc8d2975b2cc900f61f185c71eb2269446b933b1a02268c99889af0bbe059465f8a811a0e33a41bd91ff2faa21a443585090e8a00f405a811b023e1e643d4879f0dc60b2c485847f195a02bc43188790342023c070814507fa01d2084c5ff044206642ec810880f3171c1cd8079035a17640849893318a1cd415387d918ca18a467e42a7817e38e20d6c39b0bc2171c1f181ad3126631430287350fb21f944d28cb906fa33fc67e8487194d01e62f080790bb259ac084ce2f2b4901e62e383e300f204240d6c565096e338a058c013035a02c463585d9054e340415cc4ef0f5a59b2153c33f04061b84c4a40b18bb2004c2e3839b01620a9cc49873518c90a9e717814a835b004c0d68c6b035a341c0fad6c11a0106b600985c70bc206b405881f50a6a14bc63241f5896e38d2058c5e12cd61784b3484df0ac60e6c2f085c7096e59b405883c8835b171c25b8cfe8053084c4a4802903ea06b46358277197d06b61cd88530eba122c2e3816507c60a2c1bd82a71eb2624cc62802f134a1cdc39c87df03590a9e2ff856518be09dc37f429984ee32f2145ccbd04ee31a20fac21307c6177c0fa966b0443159467441f584260f8c1088853073601e408481f52b4904261cd885304220ddc2e381651eb2624cc62802f134626944d787370fca1bdc49788d703460a2c084817283eb08842ff85630dfe07d419586c11b16213203cc3e30bbe6184b3540299292004c109802910260a640a58c6b0b8e1784c6296730fa20a9c1bd83971c3201e471042a79c4a01e470e4299929200a410984f70532341cb708ce88533204c2f0839b052500a60148d05002631ac2b383d3199e59b427587ac8053004c27b839b0052319c2f08293acd617842b18233016259b2014c013042613dc245879d0ace0a4c6348c5706f60e6c2f088530eba171c0b2802931266314302802f0e6e1ce43f089a5035b4cec0d188690caa1bf2014d7230f3a004c2b198c306561654050979f317e06ac0d681d10056437c941970700510a4e2b3839b0bc2214c009821309ee0844149966b03eb0ddc2e3856331860df419581f52e86165414187992e410a4e3ce829306565e7c14c88cb1d390a66b3580a12e46004c2b198bf0b2a074401580c1035606b4b83915e8527630cb3542618ada31e211dd54d18dd08be63b856518f108b62b68c0e84575a1c630414f860e053a113c31f0ed108962b28c0c84470e5c63b421f8fb24f7a10ec5ff0b12569497f421789ce334210ac63118a1084e1c2976c840b0124a1842038422094a0dbc3b1036d07fe25b85c1191907c62e08ce883d3176471741e3817e09e20edc9270a25075e14281d12d96050c17141d58ef25cfc0ba412994164cc409441c1839e07020e9c3492af1073e0e7843301cd073e2168439087643d20e2d10b3092109c87e41c1b17a4422096d5fd097204b4447417d86ee58ca010c021002a61620bbc5bd0aa21caa0b0c9192865056642a9258826b1c1c38c8158825f16840c6412b8a7a470476e410f83a6075447c410d88f61cbc37282130da5042e28485690fa503fe5fd8143180900fe17c803f22f103463f28ca8819f0dec1bc8bfe818b1cd406240c786ea0dec601409187221934af3404d88f2135200dc38504c1005e00d804d04ee005a040c3b909b101c660287e5181d017665587e519e1005e0268071003609d404880170102031c02e80ff019e084406840df999a025462740d18766063c4cd846718650176063818f183a017460f40c785f2031c0688c53190205f460086f911b621b44b7879918ee58340958c6d18e60cac3c340d18bd203445ff88b718d1031e17c853f2c521b840638c3918a605f4636973f0ef1031e1ce85e905f2031cbd68400802f005c048cc5d18ea084460590d319ba037c471809081bf0ddc06088d7121e5b241168cdb0dc258a200bc081002e037c07fc18f1839037e00b83b301be033c02ed6290dc20ecc108805d1335037e4cd81c106ee084410286f90429033e0c78c1e802f005c0678c5318ce2c9c62b40cf8bd2037c00b839d0bd20be4b1486e1019e31fc0be8c0118de235446d85d10fb64cd4998896f2d8e5b2c44480d90bda13f463c872d09b2128423c8c7309c6128a067c39d0bd20be406340178bd20e7c0678c5317fe5d2447188d72fca405c35a817118d20d9c62a811b10b2175cb14828d064a22f43808c371e26591c1b28017043d033e1ce85e9019e037e0f180d1ae92238c46b890f2d0e1d2c60b40cf85f22164b1486e1018e05f46008c3911b60ddc8e38911040a1de410782bf18d9031e10880e32e92238c47388d7121e231c48b9687045603fc12581f917f9020604090d318d60434641408180f658a46358c8318321b8404040c598fe1f6463c4059982a1f64607404d8036013413980588127024c18793b0812730f418a8c8480b301c400d804d00b232c4aeb8cdb06de) (ReplayFast.packedGroup 6 0x32046418c7d0b8a17842778c012d82181c62989a3134a02fc99884870475004601480d5005e01d40088c7d180231d4ba98c8105be09ea008c02901aa00bc03a801104f501d603a8109003e31d463c8c8318fe170c27385df0ada18044d189a52662235caf386131801042603a837d02d2320c63e8c7f0bc213bc60085c72cd2181c62989a3134a004c05f933111ae0134ade833518de05cc0ba85fb051a0c9408d80b32aaa112c640800507d101d61d18c7d18fe13bc084801f18ea31e413085c30bbe18044d189a5130e4cec0ca81550b7e087463b8c6f00ea6082084cc7d18fe13bc2fe82eb190230044b98c7682034e2cb3640d5a4da00a401780d518ea139c6008c830bc259a413b8c5281ab17fcc6781010332177c06a8c7f04c209dc06e4101b19e0354640801318fe320c06785e1044503562ff98cf01aa06642ef8277045e0376600966b18a5035613b85671396300464181b518a500be014894918e100ae2e3802e805303540148949005602fc2ef80130762216c0b485ff190e300c2e390d3192613bc30389a513524cec46380dd192a15b40808c8b0186450406c84b10b124e7417a823d22e90406c1a8c972b8a323206ec029129200ac06a8c030bfa004c64390d3192613bc1d88e6508c60b7c61d963d190a325c0e8849d2ea64a340728c8b078a24c427986af02050356014802b0bfa25246438c55180659b446d90d31222324c0be8c8b05d60372015c029129200ac06a80bf020232641cd81ff1d2a043469b4101817e0424080410d8b8e013206ac02901aa32642f08c9318aa0bdc60140d5805600a44a480d50213321c64a8c991806633c1cd85c7003e013464740d581aa17fc64c8c55180604042f0839b09ee0a4c0cc4101992a326464b856d0fb21dca015c0290056040408498351916617c64c898f1925042664c8c930afa325a080c02b04f503766498c55192e5b04601402b929200a46438277129200a4643802b319e007c645985f191e31546018c8d09ce177cb2e8565049100ae4a48029190e0f1401480d501ba00ac61d40dd8bf63c94478896281ab322c64b8c99089a300a015c02b228a02843608022805700acad4810280f30f9c2534075827205ba01ec9a505ad00be277919c8053042405f97d3002600a41be802f02aa5ee414683250462086408d87990bbe5694c268605134a25fc01e95551a064d6c673403d982a4d6c606402f93da49b400980bf01aa00bc01e880f00f215b42ef985f0c0626a445688c71346261c4d2837d076205a408f807511ae261c4078cff14f232ac66d8ce70fba030c086901702e21a9c9ac86a502020cdc091814501ba142a08fc3b1180a30343ee85bf043a4d6409c982080f3004c1be83b102d2340c03ac5bf037621d49ce8755046a0d8a01ec5fd05d635546818cab3192268c4c387dd0bfa0bac6739359027212c406c8079189d00be93680d5017e177c43085c5005e203c30389a51352269c46b88ad115600f4bf28cd719b2327c2b687dd0b060c4c415403d90c230546098c0b0dde57942c1402fa4da17fc06a88610b8a02fc2ef80130b12569430289a5267600bc03a803d03a24a3a017d26d0bfe035400995a5005d03562fe83b10656118c0db8011093a1f0407281bf009643242c1402f8022035c9ce87552df620349f5878b0b124a3c989930b005e08040fd911701aa49a2008c5fd07620cac28c846300221fc424e80a10f361db4bab97510cea0a3ca024109805249b413d40e181c231a460b82b919fd0386070810902261e8c4b9974309de3192089cc5f2d82338a084cbff02a2304a070ccfd18ce5b0460a40d5adda271a058c3a719ad02be609966b18c901e6490891306260a7c123845c809b15b410f402f9a361e8c68940298052252460c8c07005e178403c801f1816303c2e184e7009a3054554822d0935013603c8c0b09ce170c00f839b26f61b8430593cf1826013403840798bc21764c678e2f1826305429784ef141e25c4b088c0c805f301c03c8c19182e00bc06a801317fe02bc609856709ee2ff460480a109d6639a057c6f10c1500be60b839b06560f8c2be8c1304ee2ffcb1c8c0b044a00ba04cc5c1096d00be2ff85fb309a624c9ef872d0fa2361c4b180ef057a212c422802f0b0d01e660c85e100f2004c5ff8c15182e0de41cb8c0c80f3305460b8059045a1dca03acca92b8a328201ec511189900de2dc8484805f1b0427b87b90e7e54ac2ba8780805325240148037007a00ba026c277079500f62f0801f007a02fc6698c6109ce59a201ec5e1007a59acb348565042d00f601e839b003e171c026856d0aca33442738389279e26943f288d700ea1c54ad2404d870a216401e85e10b8e631430287e50fb2269446b804d02e2046c03a8715022611b4654407587de0f2c62b402f807a007c1f1839b0bc200bc2b1856d0ad601d404c966d2cd22354273933119b23304442832b03d901d6145844d009b317413b8cb0805f1d741cd85e10b8e624cc6286052cd61cdc39c87df134a235c02682990bc2171c30289a511ae59acbf2802e809b31a4bf28c5c807b0e6c2f0801f0b8e12dc66b8ced007a139cb3493cf18ca1f943ec8ca7022a33f201ec9d719ad00de00f8cdd197e33cc27385df2cd231ac13b8cdd003e33cc2ef85c709ce181c4d288d702e2405c19e89a9118e))))) (q (q (q (ReplayFast.packedGroup 6 0x47415080b50392328203ac4ef309a0f8c2ef8011028a181c4d288d72ff2087c1598ce480d300ac00983e300b6004414d85fd06fe434c1d2885b19fe2144063844119fa5ee423180d70e5a030a02dc02b21a6004c1f185df00b600bc63e8c1f19021714277860703f6268c99a96cb2e5e31ba02dc02b00260f8c0e690d300d2016c1738223184101a68698cff00ea30ca02dc1ff192500ae869802b00b631f460096c118a5016e92f80110056089c92f80110056055c00280c710a261343788069042227e482984ef0af2016c2cd85df0e5a56ec6078815100a30120abc005018e434c6328c1302ca084442890d32e8659b43d288d519fa56ecbdc8ca68057497c00890d319fe31a46408c1702ca08441b8802b05ee59b406c85990bbe23542588cf12b76055c6554075b09a01d2113cbff3046317a111c1a31851087e60b8d0302aa339a107c5df057508262ff975d0325080e0cc81b883a306c41e29263228e1dfc104914e82336294a6c4105acba5fe471b408b8fa20a6c6558c81189e0e4c0e881a9124a245c045824c81871f4414d8c7d1896304c65381d1035205944928909122e022e107824f01b22f3201fc29b0262204c2ef821f0116314c63b8565007d022e1018c5f18ba04942b280c3023244cc0829137011644ba10fcbff180a30045fe82f103530c2c0d4421d850a0c2c156421999fa042c67141d786160e640eb41f98a5617fc37f89690bbe32c46038cbf190e32cc18c81f902ca214c28488d511b2235c49a8981134a164c301409f8a12027a10bc0d909b104a60b288510251082e6098cfd02aa338a0ffc1a319c507ee63c8c81088231fa0becc79181e33b466f817d18c107e66598c072b6a31620a2cc1705663052032c565028900e601c806483df203c00b41ed803e334a0e7c563039d07a63ab844483bb593444a41d984665f7a0e6c29b005d07261c982e4837f17e416141bb8b9625ea06dc85d01b506de27396672fc906d615282a3055d06b637984e5044d06861b881b10341068e35c82d683430c2c155419989ee380a0c4c4e703110656106809728c505f6ada973f02f90626249860682ef13bc0f74155aff2235c4d28573080a1f4a099d54d265a04ca02dc37900b500de2dd803680a7182430284ef00a505162e082d70a12549a097c22119e5047e2ef801f023d040600f8cd30456303a058c3770e2262da032c06503f24d0c0ee404b8d66591a020c0410ffd0016002925e808317cc2408988807f04041214005853600bc2ff8449053600bc2ff816f00960014770880f003e0f8c2ef8607134a235c31680d3034e00fc0584005853600bc02085ff0f7e0e142fd94ab01e60eb40b4819b06564e6c9bd8e2f02aa04bc00285a505220514b0a8661038504be3df834b06b22cfc0aa812e80970a6c017975d009505ce21292ec81c3168cafa404b853600bc9cd829b005e010402583ad02d217fc002c327051a065c0cd837d293e07640aa82c9000a03820b8c83b0599012e020804b06565f4a025c29b005e17fc025816f84e2066a0a2c84d108a153c0a2894b02e1012e14d802f01e60a6c017804b29550216c339720809717fc0cd837d053600bc1d6818902de012c0aa83592f5d012e0c4829b005e0eb402580850d4617fc0cd837d008207a40b4872d04b2097c499942503865e3433386bf0cca523c19784b9317e137c30489a51352235c456876b1c0e36bcb648d1882e34edc424416f8312021414d802f008205bc1d697af0f721f040e68691262905be02087b90f820a6c0e1802e810b0a6c01780f3053600bca5585ff03360df4020829b005e0eb4042884d108a153c9d2894b1a4a0d64148978704dd02160c4816f010a53949e88699262905be02087b90f82062414d802f075a05bc9db81c90f66070c137416f8f721f041d6894b0902070cbd78445039905564378d2481ef15942b58cc2808317fc14d802f08920102068d41901a2341204dc3ef19b1010614d802f01e6026c02085df0a560a6c01785ff0b1256942ff985f0c0a269446b819b04e2034c8ba82f91816597462e409b853600bc04d94aa81c30a341be825b0fd1026e020852b02d20a6c01785ff0b1256940c4809b210a4d442ff819b29fe0afc12c865904a9026e020852b2b4a17fc2c4829b005e363c4a591c5033654fc1389117019a2322036c48102d2393a020c29b005e5f4c13a85ff017e010400f80d31166026c1ee4041afa60df414d802f01c20f8c2ec88772c6e1f0c3dd80f307c61c1c03186770bfe162404d91c5008217ec0e194ce8083122c25484af25b245d402080f7222e02842348451082e4c2c9778e6b00da55a2070c29b005e03cc0aa80bf01c21ffc1194155853600bc0aa80f30bb221642fb829b005e0eb40b48d9b090205da0aac29b005e17dc1d6816902aa366c2ec885909023dec77f85bd0eae1d4c287820b0e32018a0aac29b01e600ba02bc0570ab10546be78c14828b18bc3158810824718f4403411f8c0a63240a395e119b1045642d85f909b50436ae28d048213491403140dd89ee496206ac3ed2acd01d6277869c80a7171c2e08d52805f004492f402980a61fa2008c02918da00bc06a802900ea0044084801f190631f463a880f01ba3204ba98c0081bb31e42ef937b18021b8411780c30562037450781150475042603a837d03d2) (q (ReplayFast.packedGroup 6 0x178404782f72cc21d5c390408f98ae30dc10e8c5e80db0dcc2e3801318d6314406081d480b7016405f8013025e178467682f718c101662ef856500b612546689835319e015a026c0110702158c00985ff0652013413a8271025e1cec6ae85e100ae02bc00686370c6a1fe40f3884b065e163405040578aca317c17b8ce280a70044be98041005617fc112806d301a014c05f81c7009a2ff4602808f17fd014e1128c0e80835f4c008802b00a609d442c81510b8e00fc2f08059017e02bcb0585d90ac6004400985ff03b212042f9840900821c843ff8361002a1d5c079815b00ad0166009852b0ada03440a38ca909de63c2029d7d3002209d401580530bc2016405f80a9015e582c2f080110bfe052c0ec966d05ee13ccc2088d5030630ba057c01f03de59a463040a982a200aa036c01f181d016602985e12fa600ac008852b0ada051c60a82f704e2319a029c02b007f004c19f403d929e317a017c0131a0d00ae015984d002200bc2f08605134a26bc46b88b1007a627cbfc80bb12465b240bd8c5f04e20c6201ec02b005e3034c2685e10c0a269446b8679017500be01580b500b6040446f8a0500261774683402b8056030c2f0802f007a02fc036803f07660da400382630c32250c4a0872d12e20474029403f81861784015802f007a01b401f802b018600bc01e85e100da02fc2ec85e10c0a269448e8c05180e2ffc1c0887717fa1e640d0403d80b204cc054803d194102a60998c0480b3016401e8f5913464cc4aa68ca080b3178402c89a326625534602405985ae34fcc678052805f030c2f0802f00b201b605f85c70c0a269446b97f92cd6317a02cc03f005e030c01597d3319e02fc2f080110bfe303460780af00b2013460a40598bc218144d388ab0f4e20b45fe404d8152064a017c94901861784026803d196659ac0178c5e809b5f4c01f802b0a5600bc1c098cf0186176442c80110bfe01340068329032621dc3fc81e700da0c02026cc0d0bc218144d388ab134a243c4d193310a5602bc60a805917fe13bc026899f0f4e20a4413837106821d7c0da822880b7004c02d40c3818600ac008801301a65f4cc67810511ae269430286090bc612040a084ef001a3bf40f48da0820b034c05a8101817e030c009810481a7004c60c805b807a33a2015c01f30be00ac1f185df0c0a269446b805b003e0f8c05d81a3181a1254668405b8026259c0d181448057617c09085e10c0a26bc458802b06d206ba015d85f0242178430289a511ae016c01580110026026c13a81f8813709cc008405b817e0402015d85f0242178430289a3266255340158c05092a327a015d85f0242178430289a511ae0044015838103de016c19482711aba034c0d382f9079a455c8b281b51819016e0f7985f0242178430289a5121e235c105802f0136069c02d804d06e20bfa015d85f0bc218144d288d7005504a61628300823f09d4658409984e2321a047c3c50a91022e64c83bd00bf0c54628402f84e20046045805f24be0044009808f03c6320c6008c77005e608cc678c808117022c2f0805f0132023c05f409998a631f417b8c00811f017c92f8011180200f463b408b8116017e047813b2fa6047c2f0925f0022026424a805f017e07b4c6783e32f4a03dcc118c5f1196330a07bcc691196333202fc4950736178401e8cd1319e339c13b8c5f2cd604a4ba1856301ee017c4424099811e04ec92f97d3023e17840088c0d0132303c00f97a5319e302460b84eb04cd026614d81a30aca305c1c098cf181609dc6ae8bfd09ce0be45ff80d303a21312047d7d3023e497c00880990b8e125425b8cd719c6608c01e8cff017e1764b1b808f18c902666098099181904eebe9811f0736497c008815502ae12540be80bf03da633c10f813b30465d0c62f417d8b8e013401e8ce482af303460a85c12f9e013433c9893017e303c10f872d023a007a0aac11f24be004410584b70b8e00fa05dc0bb182d0506009833f0c1213bc7798d6102aa3c0a08fd25f0022004c0a0811f183105160098861003e0f8c2ef85c51dc606dc6ab41418026051460c8d0724be0044674812502ae050465f41578bb2004cc1a9637011e31aa0a2d25f0242004201ec03d2ff104860908013003e306466e820f0311048600985c70b86353208fd82319d104760cc9754818f159c1e940c3802607c2017c02f18ea125460040b580263062045c013190501d647d970e80d35ccc63e406599620b7465e403d91ae00f202dcbff02aa317a01fc5c1181900ae60386b51961004ebe9939b005e00fc009925f0676617c2df872d0056434c40d82df1816304c6078c0d17fe177c2b281ac807f004c92f833b30be16fc396802b21a617fc00f81ef1816304c60a8c0f181a1624ad285df0a121e9c032907f2106265c321402b8026434c1d2802b1036497c2df833b2f724e7439689ed0fa20b7c0f780d3093a039420787bd31b21b8401f817d03d900ae009925f0676434c015801f03da02fc0be402b853604c41b985c70bfe14acad28589023e47e44d2812511ae405c66840138056004c1f185df00b6004414d85fd06fe0e9442d984d00d213bc03a97b908c6035c3e8872d0116031c24e864b034634cc3718c770536031c2ef86070346268c4d28921016a2ff40d48c04816b4cec43487a111ae248cc4f81750242) (ReplayFast.packedGroup 6 0x24f446b815a827f02e40db8ccb1bc202e41c8813f1d8106de0d680b9192606ce1c1836f072212220d6c13331e63332099c017026601940d68ccb036606d6aeb85010e265c2c47f85d70bda080a0d9c0b900ca36341ea893b0c6237820d6c0b902123322099c017181201942eb80b909ea0c84099887f1caa38acbb88ec081ef13d404e954301ee53da099c71f070e550c92c80cb026506a6604934f077606b449e40b9802e30240d487ed127a235c0d980b91af6530c6c440b980ca0c8405c85cd30ea030462d40b986da38a405c8e50836730243f6893d00ca60d40d6c8d3199906a61b68391120201920d3d4a12985069644b8016823b047403241a3ac620f7a0d0c5cd30ed05de2d185aa828b05140bb91eb087a47ba0bbc437086247d2084c10910c21d740bb4109802e068438981090f0104a60e9812882131adc35e81a111fe5db43db834b021106860d088ff002d05de27e817683431edc3de81aa833749640ccd477317505864768e2682b70bbcbea8e7e80530a341cf8028824f1e6408d812682af0de40d986f7045105460a8815b02ae058487f41938c5e2612017c5d5090200ba0c4c91f23f5060ebae801682fb13dc00b40bf82fa039c05f9823011d05f60bb875d007905de00b806d0132633c0cd41738e320f3a0b3c5ed0b0220620b0c15b0846444a0aed263313a354486c415b82a2055c21c84212201055e21e843b02e50556223858a82a30714c24843f08524b9a09dc0930f9e321a012c13b06be0694012414b882610342c541478a96111cb624145a17242f421790be828351d4bee413f8b96207a09dc35f027610c420c9100827743d421292c6826757ec1f9946b10f504be3159868825715a4a98412790b606f4c0384648243175c2d7411f80a6005a08ecccf091a332a089c58509fe206202bc57f09f2015a025c39f06520df41468525009648d2082c0c304ea00f204bc48109ea17b404b410187aa235204bc3df012e136204ec4f50baa02748a540f7b14a52c41ef40f18c5654f203fc5d524b101be1cc80e302c25b6a019c27104ea53fc078825d04e200cc1d0826500de01fc0b5834d06b605b40b4803102ba21bca1696b90f165204418947f002d01fe07b85bb069a16c42d4835b2326224c03f84570dc2040400a83431b0a455425e80168203277c080407f82d205ac68b807f01ef0d341ad988080ff31447b2807f018205a46848d111eda345203fc1691ace36947b68daa80df00cc13a827104ca09742dd816b069a16c41ad85b702da05a406c83a100fe464c4498d170ac2156c04184c7006242cc3d8886f08220284b4688cf00de36bc4de8d1880ff099403f80f70a9609942dd85b102d25a3c26940f78b6216a42db8559098e185cb5c407f8aaa16c42dd84d302d203da019c27504e2099412e85bb02d60d6c0b483a1006653fc17d82fd00fe05742aa90b101ef064c07ac4f5002d00ce13a82712d7253fc13284a504ea097413880f702d2312c06c803300df31045fe8c1b186e314427680c10c7500ce20b827504e2099412e80f70b7605ac2d885a902d2036412280f101d613e431285b502b600cc26990b30262111c2298455020a587c79c902f00de312c08990010d0a4d52037cfc12086401c7f28fa100de03d2089c76320dd04160b490992c525b3cb8583e31e9a041207bc5bb0b6216a40b480f70142064c27c96bd0b6903dea7f80f6820b372c6f48d6d025637b2080cd85239a233a07bcd852b52233a073c02b0169034e07183992cba5ce4a194005800a1432068c0051859031e0028c628187001463d40bf800a338205dc005196d02d60028c90815f001467540a9800a329204dc00519f502660028cf4811f0014608406d800a33e2032c005198d016e0028c4880b3001427840578bd21902029c58128fd00d61c88034809b217442f8062802f001400b4041899a51d201fc1c1039e00fc073843125ad00fe21e987e807b001409f402f8bda16f2015c005024d007e0b3837510a20a141a28edc80270e3479e96da80231e342894005800a004c015803f089a178401e802f003e00442ff8c55191659b446588d7191226943a787210c72323201fc02b0026178401e97d3005e007c64b8c55319e59a42738c8a807b5f4c13b802f8056004c2f0801f0022324c17b817701323152015c01f1805004e0098c99003f007c0158209002100ae020802b007e00bc00f804d00a600f405f9823022500f6c11852b00ae026c00885ff007a09d437f40578bc2015c29580110bfe338c0bb82710dfd014e2f08053017e0f8c02c856701ed016663482f719fd014e2959860809b007c01785e1007e01040158c17044a02fc1f1804d0ace30242b88c0c809b2ffc2bc8c12803f00bc01f80410056158c008801f07c615ac026849500a6026c62e894f023d014e24a85e1002207bc66b81a702ee09c4032404d8bc2305c6058c0907b6139c16e8bff18261b047498277180d00be01f80410056048405a802f009a02fc1f180530026031a029c01303ea31aa026c013044100fe020802b02a200fc0268053017e0f8c00885ff03b2052cb3684810be610243ff88d52cc603ccbba40538a565692026c01f07c615b424a8cd880835f4c00882752fa601041c0802b00a6016405f804d00b6007c2ec800d237a21dc3708799003e00ac00885ff00da))) (q (ReplayFast.packedGroup 6 0x2f42808481008e17b4a6780b70ee21dd46b3914b2872245205ec01700b6175445e8501031e09dc13a81e9011a0274ab38771088e0c0a05bc5010902011c2f694cf0e5a1dc43ba914b287224546b48d771a1235e41cd973a811f057c359942b1361012e1be801700b614040c785d504ee09d41cf828d009600dc09b84ba808f4554ac282412729007e1e2801f002e016c280818f0baa011c04781e9117a452cab3877102aa0c0a047c047002e016c28085d504ee17b445e94cf07be1dc406e844701ed011e00b805b04ee007c0c798cf04ea12042ea88bd053614042bf87270262011c04694f72ca61dc4b85408d9a62189a03acf0b2ca5007e13a8277002e633c02d818f003e02346198c4f18d232ac6408c1703620dc4060848d00ea341a046c01700b6063c016801f319e09d41f18c33189e075c640401f80b6063c1ba808d017a02dc04680bd0422005c02d802d011e633c1f180e3027a007c602408f811e02f602d808d002e00b42ea827704ea02f42e980c12cba236c4888c390ef21b840f340bd84ea3002047c05b011a005cc67802d07c602f409e8211091a28645fe8c190362023a05ec08d00b60dd40c780b798362fec0d881f0811b005cc67805b005a0f8c0c7827704ea2ffc6298c1d2db60234471408f81c60e641ba807504a25b1c05e80b705120a1c47188e7121e245c0ab822904961ba4087405b80b6023c07382770362031a047c1ef01ce09dc0478375020a031c0f8c0c11c365cfcb6441ef802e633c03641ed9b7e343cb648da283d309dc13a8d3083cf189407b41e38d2e629a0f0d3d302e5077e20b83e480b3105c02c401b886a006a0ecc4370035025604a801a83ab13b400d41d38862006a0e8c42f0035073e21d801a839b10ac00d41c98852006a0e3c42500350716211801a8383108400d41bd883e006a0dbc41d003506ce20d801a8353106400d41a5887e006a0cac43d0035062621c801a83071aa400d400188460002014c325005104ae1c8812a803f0e5400f411b8236086a0bdc55312890486090802a809b14fc015400b809a002a0bac04d040d04ee02681de8127024c09d8c3e82c3001c03d83e282a310b400d411f823e02fa0a4c109007905162f585810e0a102431284f92756168c0a2865f28861feca2889c4810b0df404286630d921decb14812e828b510c32f87fb030e5ec2020c611008104fe020841480e701ccb4b41338d3e1a4c012403f807e11dc00d4011899e0104008412d832a070c106411d803605149d788b88237175c015410b8cd64fca000c059000a25dc0008fb2814b1c3c052804d307d03e615b80a4816b02a418480b4817311d40a8801a804b11c4012801a80cb15a400ec5d306f61e8cae4850913fe280c4c088af0a4605d41eb87d48037006c6578065031e0072029c37701825974b078591120e243200ec0531912302400e97f91985014e00e80531812005c66198352986316a029cc2500a6302400e8cc32986316c1388c7317be09dc6644053984a014c19580651026302400e8ccd23fe02ccbea811b06fa059400b8ccf198604742ea85ef0c92206c9d987f1298632741f18c5b03c25b2c2f385090eda263445488e32e2a1d12029cc09003a3334bea811b06fa01940298c9d051a0c9407c8e590c92333a029cccb181233341bd80532b7e586466140539996302400e8ccd23fe02cc0328017199e330c32484a529861fd434a8c5b198a1ff43b6914a803b019409680531912019405c85d700f6235499888d71c5e332c6679583003a1f6c64e40b981723334604837b1996237c50295c9198502e646a933500ca063c612801728fe160409f405391aa4cd402980b9021604cc09fc0651026302400b8cc5199a5b2c64e8823023904ce032812d831e3092085c0b911aa4cd4032818f184a019403d8ccf2d8e03640328381002e0524a7b869707bd02e60328053199602e4666807b199e2354998818f184a632c66240b991be28149b18c0880a7302405c8c9d00a6332c1868cc280a7005c02980648173019408f8065031e309414d93b511aa333c098806505de332c05c8727031102e61cf9629001219a43e58295078a399a03ac9531c35006e0328161071a006c0d48016803704fc00d80b90eba0ecc13e401b82c204cc00d926d026601940d2801b8036302400b806511323b4200dcc090266005c03a8ccb00ca0eccc1a812d000e042c1c681831c5605ec471893d2db653346c683170762006c6494183802e019409980750b1624aa085c01700ea332c05c8e55042639240858e50825b01d46658133276a327418880b91c9630241b683b5127a235c096817b802e60d471588d729863b02096c065026630241b6801700ea1404bb682130e2623fc2d6834705de59c4bc5812c80eb04cc1d9801700ea33220b0c0b918e504fec1a8016817302e49cd8cce8267333c05ccc09026604fc1c880650ba64ca405c8e0f1ede1c8c0b040b982f604fc09983910ba64ca46bd80b9030638aa0bdc13f18b601941c88ff912760f5400b413f827e04ce0998ccc827f302409f8c9d03663a1c0bd41b3802e24f44698064835b130449e815b91a6005a09fc065027e056c1c1828d035a332c0d9893d11ae4cec8ff97d51f8a4d1c059811b0dc21e64167801728ee213a0d9c631188106b60d9815b86de06b409983910776) (q (ReplayFast.packedGroup 6 0x17bc00b85d5002601b49da80f50b16185a036c1910056005c1e2827709ea004c36580230bde222c0508017009a432411c914a809b1b2c6268075189500ae9cd80228027008c0268013273600aa02fcc05194232ac04f8c8480a7329c6178ced1316338a015c0170dce12342ea802b306a127ca3f84f503220e942528649093a57bc050879b1072493405982392192312c6278bfd1872306c0ea88b48057005c01583a5094a17bc37385d5023e127427a924d1a626294399402b84fa077400b4013809a008c08f80d1015e014c063939b01860524036837900be02ec015801300de35f405a405fa1a600f2029c023009a05bc00b983500da047c05780d10186014c1d283ab017602a4b65933512763dba029d74f00790136011926d007a005c02683b102d2047c42d85d5093a13d4017958f249a562408b823c809b01341d8958f002e035c37385d5023e127427a80f7249a039433598a5023252c4012404da4da00f2011c07300be036404d8079186a17c400b80231a0e044cc1a8c1900a631ac047919c8047306401180a31279008e0118cbf0116008c65f80b700f230d460c836d00e601346838169014e31ac0cb83831906121c4ba40a780e601346838079186a30642e9805f004632fc99580bc80e7341401180731a0e029c65f40bd81e6320a039c023197e01e461a8c1906da017c079807319060c8c49e88d7011e61d2029c09b002e075402940a382b6026a039c09b002e02cc060914b0e3e31aa02fc0b7014634040398d070136005c02f84ff00f230d42f885d5075206340a9814d18325b0463580c901960352039c09b002e017c0398079186a17c40118cbf022612fa02fc073004632fc05e805f193102f603c8c35013617c405e80b7291606340398307002e0a340d140b7804632fc05b8072817b008c65f80a300e60c1c03c8c350136005c1a8834707520eb430d85d509ea025c0cd40a380e6026c03c8c350be2008c65f80a3031a0ea405bccad061e3142051c09b00f230d42f88017016e535c0518073060e05a42ea80bd28a627bc0dc8844817b005c1ef809a816f028c039809b002e0c1c03c8c350be2008c65f8d0506220c5c6568c990752522c14681a30319028e039809b00f230d42f88023197e005ca6b8585097d01ce0118cbf0136005c0518c6b18320ef449e88d7016e341c38f8073229502de0118cbf0136005c3a48c18814f029c49e8214814f008c65f933b247633a2051c023197e3064255808f8b9a33a203cc17900460642039c1a119d1014e0da8d008047014c138805304ea34040118c6a80c3115422990c880a7014c00f8d0080a7320c00b809b09ea17543ae805318d660d40398061186a038c03c80b3229649344708097309e0fdc042c57f28fd01e604d8c191a0e47fc32e88df03aa281467481450219014e04d8c1906ee030403c8d072c52063c3708c352c1e5cfc02940798422041a011c0170902026c2f68c190baa5b04683800d2c5200243838d0500f205cc05193d3193204c40118fa880f313d43ab830308161a4403ac1d503064c0a039ccf300c230d42f38c19002e60d41388d07186a026c00b8c8313825d22030c18f0135008e67481251831003600b85d9009a04240a498352dd2003461d806100120e0413d947f0bda1604162883b1176008a006c017306a04241408017029260d40398109001a063c03d827b188a306c6288bfd2ff20e742f488d5266a17b427a84810eae085c0c240738292005c27a801700c2003431b8149238e0e040049629009a1764c1a96e9301a21640b380730b0a0b1441d88a1014204cc306807880e7005ca3f814880c3005c0849835050100163b2800480b31a2c039404ba7ae558402c4037a6324c1c3b1931e805b60dcaa14029988a311c6268c511836313cad98bfc8043175404e8eed088e0f7a00fc02d0052007c06c801700b6175413b82750bda22f47c883c508aa0082016c0b7003e038c13a8c38805302dc00f80e3002e633c13b8275005a00a40f690d311aa255c6e0402d8bda016a014c3c50142007c06c801700b609dc13a80218a02120407f94cf008e62943ba80e6803f02dc00b805b0a021754c67827704ea00dc2f586170afe007c01080df012a21440678c39186e2ff461e82112d920b6c46a402180b600dc00b85010baa17ac30b857f0142120405e8f0d00e9007e02d8037002e14042ea85eb0c2e15fc00f98cf04ee008464b8c031876315404a979a8043016c00b85010baa17ac30b857f01420f141e1802d319e09dc13a828d004204bc0cc8085005263040124037802e633c1f180b7003e016c0c7827704ea029c082828d06fa0c9401b8021011d00de13b82750052629413a80290fd207ac1f0832506fa0e7c02d801704ee012c14685010baa00dc25d828d0e061c3c03094f12e41041664b8c6d180604f462a40ff8a02533c3b8914a814f02dc00b98cf00b614040c7827704ea02f40af83e301fe0f142f39187230a041405980fd215e12d405396eb230607dc6278c372f362ff2082d127287262949dc810481ff050c07f8cab18de04f462b4105830242bc8c188e3078a235c8c281fd189e47fc5fe40e7a802432205bc0b701b2005c02d8501031e09dc13a85ed0902533c1ef83c5008e1dc43ba8f25229650e48648c1a816f005c02d818f319e09dc13a90d3078a) (ReplayFast.packedGroup 6 0x2fc24084f50baa06940ca906b25fa41b4058d475316502b605f80af09ea443c88d8189015a44542c098b2815f02fc24084f50baa0064057910f22363cd479b8189005e050488a40af817e120427a85d5015e4234980908f005e073c0a09308815f02fc24084f50baa06940ca906b25fa41b40a0802e80934b6c87c819525a5010e05f8fdb0092010c47040ad817e12042ea8f351e6e589488a40a981524bc497481d1032a4b247ef9104815302b40e280a9036e3f6c02792d2815b4c040e381a922363f7c96d40a9838a073488740a7817e13d42f6872b04ca0c0a016c0bf090213d42ea85ed005a03dcc52983701e25bf2039c073017d028e30a80be813f238405f409b890217cc0524099a75e0054aba4091839e07040a890ee804f016c013408f8afe16d2046c5e507224cbcb024079981a14ac00e8c17180e024460a4027804e4b5200dc01b259a43c40e492c2803701e400d81bd25c901e687e81b3221101d62a394c080df01d403781d303a2439a03ad29d21ca0764957406fa1c20654950406ba442074c90d4069908205c2016c5d5005a452c3d780f1002a1054181405b80b606a40e390fa80b7441c0e992ca80a707440ec910c809b4ac487581c72551011e1b6836b17fd00f6985819525fd00a601492d925fe074c88b402980524b540e790fa8053054400d9110804f44440de92ea803b007401e805b003b005c2ea801d0c4a011c0c78027011a0f7ca7b94b1002a62943d74027802e13d400e85d50c4a011c01080f7001a09d402289270006144c01781d520dd0086013801911490076023801728fe158c0c7858b00520084026805317fe318460e8c5f18a600740718c692fc201ec01140538dc2063c035805317f630a40348c1e80d7303c63c8cdf00d3030410885cd0161014e370801700a6300463b90532986320446a807b07aa008a029c0e300de5f8439684a5004501366778c31182a31fc67281a718cd011e0c7801f009900a60298033002e51fc2c585ed031e09d49cd807300420e8427a85d509020f141e188bb04ca095c023830300c2102c01480db02e5014e00b947f0b1617b40c78275273601cc01080230baa12041ef94f70d2e115422983c51176040c6238029189a00240b9806b0fb2429c9e94045802e026402980450baa13d4a3f8069237a4964439838510621e2cc1740699826014c0228017306a319404c807519721b84034808b18fa030447a40698e321c1c24085ed0baa0f7ca7b81e5069a0a72029c07500a633fc04c8017197223bc6094045802e0264a3f84f50baa60d40229259229621cc337805500420fda022c01710b20264a3f805309ea17b403a8cb900d257c4090834d19260114a678303008233b4412800d19f901160348c1302ca048464980992be20d341a38349002e1c1cc1a8c6528fe01d465c8053072221f4429872d00f203640458c7d2fe60114a198ca7122e0bf449f814e811703cc0c84079802e216404c84f509021754b298ced001a0862034c0170e32026424085ed00ea1754034807901160f7c16a96bb27a5022e03c8871002e1c64c1a8c6510b2026403a80d9015a022cb5d802e81171cb403a8cb906d6014c1c888530b6e1e341b281c3050631f410894332b32245c2cd8a0d110d01e600b8859013251fc27a84810bda01d42ea94cf06065aec9e9804102e6102c04c801728fe00342c54069802e1c64c1a8c6510b20264a3f856300a621f427a84810bda17541aa802f27a6141c9ff8173025a03640c58c2f2d8e239c48b806906060fec2a0840b277a33b42c5853b0252329a034c0d900ea32e402983910e5a09b4a198c7c80a7005c24080990bda01d42ea802300d2205c029958f07a20d1c3aa939103c2113a029c0170132008c03a806900f2216c40b802f09ea1bec2b180130fa2150c0bd805300da12c203cc4f50baa534c09a8159033d01d667180750132304c2e6801700f230bc0268c650202597203cc18f013101d604c8c130b9a008c0c78099094a1cb46098c2f009a3194069939b18f901a667f8cb900ea01a4617407599fe32e41c7887d002633f40dd8ce280d321f40098cfd182618cc649836f002e01d46538079127a0c8c03440798ba6235c99d96c92faa5e4c0938c6480eb21f40098cfd013206b4609406d8bde216c2ea8169090216f406b939d0a86134434a8791101a175427a819f01d206fc2c583eb2b123bb400c876d0199013603985ef10b6005c2ea8191074a1294324837f0d2a0134382857f02c201b424085bd00ea1e443b6407589fe17bc42d85d50b7a5614ac4879107d6045c4d6406d8b7605ac1ad80170bde1c142b184ff0c920dfc43e8013306a17541e2806d2e3e561411c972b08c2117c72c889f1876313c5fe809f188901b643e8013002e1c74789819f183630f462287f5189901360398191094a192434a887d002617bc00b85d500da1b84385871d090213d40ba8457009901cea778023002e60d42ea947f09ea01d4039808b00f20364a7b80972852452c92c80cb07ed022e0508c1b03aa02548884079802e5734b63873511c632044698c0080eb158c01180170b0a15fc1f1807501b201e461797e119f901e600b8079186230cc6148091003a266a03cd5cd018a573a03ac4f50bda17543958097088e4962039c017185e33fc4118c1280730aa401c406d8046)))) (q (q (ReplayFast.packedGroup 6 0x550c092805514ba0024907947702ba01341b0819d0321009606f80bb015e559c52e80248017006c07280bb015e029c005803300a619cc78c91532a8500ce05380e501be03540068011017602bc019827f017a0024be8954301564322019c0e501be004405787710eea406452e90c88017035400680af078a0cc4199827904fe0a3438b87470322406406e83a9047a0fac42e800a80370354006801101761204057814b00360494ab38053047e00cc03083c529fe4524bae8190806702bc24080bb00220354006814b00360494ab3823f00a603142c592371142104405294fe80370034a578447028e162c01c947728ea22841ab83c50219006600692088023004479280890176031445d941704ba44a2008c0df04d60392004c017017a01bc004801100ee0814a0f875700b9004600484d100de12cc012868d0ede004400694a8802311bc00d400980de120405780bd018a03948098275006608fca1880190022198411b84cf001203fa008c0af00de12cc07280bd018a12048098275006608fc1029431003200fc00489b50039002602084cf002200240ed406f890202f4062809d04e2404c05e809d04e2507c03b84d1024a0354006806f08be1a34a51406f803a02bc093810e80d703a4505405d874202f41bf80cb27761db414b80ea80a70494120809e80a30444c43940500a2027a024c00d0a1e162a01ac00d005b035400b4021a5f24c1c0e39124802b03dc006c0a3001a20fc41c88410186032440980210eba005402e93bd0142012401a805300de01ac016819503b24a141008070805b00b488840538ca2193c029819525a101c633d86b127fa03b201ac015001a210401a92dc80df030c051800d108200e201ac00d1082030c0508035001a2104034c0a3260501760068841002a030c0518086809b01340e3819520a9013679681c51e450056061800d1082028c0508015021d00b60e8802c806b074c034402da1f6065496e40218146003441c8841018603240098021000621f400e8007002e0c1c016807302d2039c017804d0e3a025c4f9818b015203bc3f2806f277a5f7400c811701e20c14059805d00e200d464d406f821e4fcc043404d80060484050810e805b0644073802c8043004c43e8017015e032400e800d107e030c42c82c501a2036c1a68191004200bc0738513012e18dca3d808301c900360518017009a04a406180c9001a0494037807d03e6058c073819080fb003400b804d024a0324061806f013e08fc499406f8902031404080e4801b030c01c804d0126030c03580c302520134049806f001a0644056807d189d02b606180c9009a024c01293bd05da01ba03ec0130192001c61f8c4517fa0e441b785cb2652608c0469863186e30ec16c8799058230f2021c07d2962010c06b4093802e024c03e807701bd024e06194d9009a005c0579566810f02fc0434091a9b2027a034c1d12239017e91181d1244d013600b80a3002a030c026810f009e0242026c0c3241a01540898951009a039c056816301a5013609480c9000e030c9068055292651dc034831d106a20ec05a80a3002a158c08486b7002601343bd812c809b024c02f87e5009904b625d80e109061d02089c1290321005609680c9018620f409780152bf6000c089412f8192030c41e80af082a52c431b862b01ae0f9c3c1412dad7604a6064801c8207040c90f4127819a031c05b411d818a134a01cc0392a82043c2a698a703c620f431580d707ee00648c740bf825206a40e892f2810f4b540939302807346d4012854d03c600e400b818701ad00e6012945527fe1534c53862b277a3e6c04381e3017e162c0af86b32856228c41f82d30396047405a8017018a1204ab3802f202609140968ffb1e4e498c83290690ca600e2096c12d1e5a074478f412d832a074c81f40bf804a51549ff854d314e18ac4f78f9b010e162ca158845069e00bc00b406b817e01ac0ec81952431043e097810f025a071c88e412fa6064bac0e69110825b07140874129a5aa4b2c0e292dc824f06dc9754125815e02ec92c4121817601fc24080af28ea044a08fc0bb002d04662a0802e8227034c017805507ee18bc315895b0a25043e9798195220d043619987930661041e083810d220e0704888410d839e07249754107a5fe445c0e392ee820b026c03f4103a43a06a49114101818a02da05fd0c3218207448624053a232014c87b4083810604fa048cfdb01bd006e00d8091003602fc87981a921fd02fe00d81c703a64b12042c085017d01fe03f80be811f023c05f4021804202fa036c06d017d019603280be8083010405f40ff82ee02fa017c02f017d027604e80be80af015c05f4097812e02fa07bc819017d03d641180be81e31ebc05f40e991a602fa073c321017d039618180be81bf0f7c05f40dba40602fa06cc3ff017d002600480be81af53dc05f40d5a8fe02fa069d14b017d0346af980be819f575c05f407b80f602fa066c5eb017d03262c080be818f15fc05f40c58bda02fa061c585017d03062f880be817b063c05f40bb89ea02fa05bc617017d02d630880be8163175c05f40af8baa02fa056c0bf060653dc1dc85810d9502a605f84f50152020c02180ad00930124057910f03a2446a057c1d903a64c02056c0bf090213d42ea80af015a02d48469301211e073c0589308816b) (q (ReplayFast.packedGroup 5 0x5c00c801706da0c8c49e800b01d2313a00dc017001630e2001c01b000630fa00dc00d0036007e0018c4c8037006c0018c39188a0e342e681bb2656313c0678c368037005c00cc00b17f9004600f8190801f32f43788c5880130e7402b400580a200ba001c00b002d000605080050146001400086a3021e000c00b8f390d46003c0874003801a000c0ca906f0012005a007c00d0006002608c858a8003002479c911d000a003400180170d960004883801900ea00a2000c009223a00140068001002e003c88883fb2946016a007c6930d221a3c00590df220e00841708537004900260028003000200248379303001e524c8fb801700324bac013930700221a4c00594492519004600c800d133a004406680f900361582013c6651fc10066057800d0d22006403a8083299d003e002800d004e1b2c03a906f006100260028009001e009c00680750d96074c8268031802e00a634880af00fe12043b7809b0101003e0028017001a1b2c057877b001d006600686cb015e1dbc007d20f2a85002600b8005001a162c848810f00060462002c11f020e00a40028009001e4c0c0e7911c801f06940c491108013041c0148005007a445a002c005019a02dc05791a0800b035404c40018002047c9114001802e000490e800500121994007921f0382071c91293f3218d003e00486910002487433280050abe431c0e78019244900260028001243a489c0ca81c5218e55b490f40058002487400280d48003002400b80af00020f5c26f8fc902a2074c0819225218e1a440068043020a1b2a004c017015e122c00083d709be3f247e58009218e00ec0168453243e003c915868d018a01fc240802f0cc24c8c03181750f1a48bc91686870cb64924a4381de801f005c24580010d06492407e895522864e3c00797e92421002600b800108d60352000c01707ae027c26f805f244e00043ae87650ec648a4915823f01aa0314018872b001209a2018c4d108aa462407d90c68003137c02f9227002e122c00090c70076012a000c01701aa005c245922709be017c22a8001243d001623090c7088e487c03384592446117c9138017091603f48a196f3000a48a2008c01700220fec0be80c50e5601dc7ed804f012100461fd817d0022005c05780c512c612043b784bb241e01fa008c3fb02fa004405c402580b2526200dd20f01c10046006858a801702ec05780d5001a002c0b4816d02d6115c3709543024a0154018814b01be00240c8400b81aa003400880bb00360394005803301560094085866b28ee43240ae804d005e01240d581c3296500ce06a800d0016162c00d80df002202ec24080c5015e) (ReplayFast.packedGroup 4 0x158c0074001817a005c05d8009000200d4012801d005a031c0c181d51836028400c80952215004601a8018801f00240ea818300d24c2a000c001002d00360048cbd00ca32ca000c035015e05e405d80d50322003400c803900010036047801c80174e740b480d5001a006c258879127fd002600b8009002a007c1d680f3017a05a405d80e701be035c008808508161cb43a98007001e002c019801300620da41b78c96806725f409d400f801202f400a80e7010a001c07980d70e5a007c05d80110026003c0238030801f00946038cbd18b2003c8294027804e301a00ac009017a0052013c017197a009c6384031872206bc2f29590805f03140f2400380062822015c0c50e5500a6001827c804b000c02240098006011400181910012009403d8072804b00d46188017006a305401880f5004a00ac01a8c7e804b036499a80e307325b6c0bf83e302720092004c191001200a40178031806a340a017c0352d82319a014c03518290026014807b10b202c400e80170046002401280d5017612040ea906f0a8900a601a8c30804f01acbd94025810a0002006c00d00d900862f2812a803702bc08a401980061b2a00ac00304fd004606280148007000c00b975d04ea0642001c011017a000c00b8011018205f407b801b0032002e0058c3e8033))) (q (ReplayFast.packedGroup 2 0x148fe801b07f6102c2298447004200dc0928c07056a1b5408d800c803700540048035000202ec0078011000e002c011802509020474015872d0116267c50888b1005260d403c87ed004d00660b4801580020642009c00900021f646068cb306da0232008c085002d003e0078017015e0402007c011004a) (q (ReplayFast.packedGroup 1 0x12040058005000e0474015808b0005001e00c80350022064c2058123005d001600a80190012000405d800f0022001c06a800b0046004c3ec80252152) (ReplayFast.packedGroup 0 0x5c00a8035000202ec0078011015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38546 : (runProg 6 (evenMask 217) (s38546,get4 s38546 0) p38546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h78 h80 h84 h88 h103 h106 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3042,Z6426,(R u1 Z3 1)⟩,⟨Z999,Z3877,Z7310,Z999⟩,⟨(R Z1787 u39 39),(R (R (R Z4907 u12 12) u76 76) u78 78),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2456 u64 64),(R Z5408 u84 84),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z126 65),(R Z3232 u64 64),(R (R Z6650 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z4117 u12 12) u76 76),Z7585,(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4977 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),Z5616,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3506,Z6850,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1410,(R Z4275 u84 84),Z7806,Z1410⟩,⟨Z2070,(R (R Z5053 u12 12) u76 76),Z2070,Z2070⟩,⟨Z2762,Z5869,Z2762,Z2762⟩⟩,⟨⟨(R Z746 u16 16),Z3710,Z7054,(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),Z4546,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2274,Z5229,Z2274,Z2274⟩,⟨(R Z2887 u128 128),(R (R Z6166 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3066,Z6516,(R u65 Z25 65)⟩,⟨Z1095,(R (R Z4054 u12 12) u76 76),Z7371,Z1095⟩,⟨Z1823,(R (R Z4924 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2496 49),(R Z5457 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3325,(R (R Z6700 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1317,(R Z4155 u78 78),Z7691,Z1317⟩,⟨Z1947,(R (R (R Z4995 u12 12) u76 76) u106 106),Z1947,Z1947⟩,⟨Z2626,(R Z5689 u106 106),Z2626,Z2626⟩⟩,⟨⟨Z476,Z3572,(R (R Z6880 u64 64) u128 128),Z476⟩,⟨(R Z1438 u12 12),Z4336,(R (R Z7852 u64 64) u128 128),(R Z1438 u12 12)⟩,⟨Z2156,(R Z5090 u78 78),Z2156,Z2156⟩,⟨Z2781,Z5994,Z2781,Z2781⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3756,Z7100,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),Z4598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2313 109),Z5309,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2953,Z6218,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3098,Z6552,(R u1 Z42 1)⟩,⟨Z1140,(R (R Z4077 u12 12) u76 76),Z7513,Z1140⟩,⟨Z1839,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1839,Z1839⟩,⟨(R u113 Z2517 113),Z5501,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3382,Z6769,(R u8 Z261 8)⟩,⟨Z1350,(R Z4190 u84 84),(R (R Z7732 u64 64) u128 128),Z1350⟩,⟨(R u103 Z2004 103),(R (R Z5012 u12 12) u76 76),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2671,(R Z5770 u106 106),Z2671,Z2671⟩⟩,⟨⟨Z530,Z3618,Z6918,Z530⟩,⟨(R u29 Z1474 29),Z4404,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2217,(R Z5151 u78 78),Z2217,Z2217⟩,⟨Z2815,Z6034,Z2815,Z2815⟩⟩,⟨⟨Z928,Z3795,Z7150,Z928⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4662 u106 106),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u45 Z2330 45),(R Z5339 u84 84),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2987,Z6278,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,(R (R Z6599 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u88 Z1182 88),(R (R Z4099 u12 12) u76 76),(R (R Z7538 u64 64) u128 128),(R u88 Z1182 88)⟩,⟨Z1859,(R (R Z4960 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z5576,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3460,Z6829,(R u8 Z306 8)⟩,⟨Z1380,Z4239,(R (R Z7765 u64 64) u128 128),Z1380⟩,⟨Z2042,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2042,Z2042⟩,⟨Z2734,(R Z5800 u106 106),Z2734,Z2734⟩⟩,⟨⟨(R Z562 u76 76),Z3654,Z6984,(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z4478,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2241,(R Z5189 u78 78),Z2241,Z2241⟩,⟨Z2843,Z6086,Z2843,Z2843⟩⟩,⟨⟨Z960,Z3835,Z7240,Z960⟩,⟨Z1733,Z4709,Z1733,Z1733⟩,⟨(R u45 Z2385 45),(R Z5378 u84 84),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3012,Z6378,Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3047,Z6440,(R u1 Z9 1)⟩,⟨Z1009,Z3881,Z7315,Z1009⟩,⟨(R u103 Z1796 103),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5414 u84 84),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z3237,Z6660,(R u65 Z130 65)⟩,⟨(R u29 Z1261 29),(R Z4122 u78 78),(R (R Z7604 u64 64) u128 128),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4981 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2590 49),(R Z5634 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3519,Z6856,(R u1 Z414 1)⟩,⟨Z1414,(R (R Z4288 u84 84) u106 106),Z7821,Z1414⟩,⟨(R u45 Z2084 45),(R (R Z5057 u78 78) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,Z5956,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z757 80),Z3718,(R (R Z7067 u64 64) u128 128),(R u80 Z757 80)⟩,⟨Z1553,Z4565,Z1553,Z1553⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5270 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2916,Z6178,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3075 u64 64),Z6526,(R u65 Z29 65)⟩,⟨(R Z1117 u24 24),(R (R (R Z4059 u12 12) u76 76) u84 84),(R (R Z7391 u64 64) u128 128),(R Z1117 u24 24)⟩,⟨Z1827,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1827,Z1827⟩,⟨(R u49 Z2505 49),(R Z5466 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3331,(R (R Z6712 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1327,(R Z4172 u78 78),Z7703,Z1327⟩,⟨Z1962,(R (R Z4999 u12 12) u76 76),Z1962,Z1962⟩,⟨Z2645,Z5701,Z2645,Z2645⟩⟩,⟨⟨(R Z483 u12 12),Z3582,Z6887,(R Z483 u12 12)⟩,⟨Z1446,Z4352,Z1446,Z1446⟩,⟨Z2161,(R Z5099 u78 78),Z2161,Z2161⟩,⟨Z2785,Z6004,Z2785,Z2785⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3761,Z7104,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1591 93),Z4606,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2317 109),(R Z5318 u84 84),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2963,(R (R Z6230 u64 64) u128 128),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3102,Z6564,(R u65 Z62 65)⟩,⟨Z1167,(R (R Z4082 u12 12) u76 76),Z7518,Z1167⟩,⟨Z1847,(R (R (R Z4947 u12 12) u76 76) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2521 113),Z5511,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z283,Z3399,Z6793,Z283⟩,⟨Z1355,Z4206,Z7739,Z1355⟩,⟨(R u103 Z2011 103),(R (R Z5017 u12 12) u76 76),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2678 u84 84),Z5775,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z536 u12 12),Z3633,Z6949,(R Z536 u12 12)⟩,⟨(R u93 Z1485 93),Z4426,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2222,(R Z5159 u78 78),Z2222,Z2222⟩,⟨Z2820,Z6058,Z2820,Z2820⟩⟩,⟨⟨(R Z932 u84 84),Z3801,(R (R Z7169 u64 64) u128 128),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4672 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2334 45),(R Z5353 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2995 u106 106),(R (R Z6290 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3181 u64 64),Z6620,(R u1 Z99 1)⟩,⟨Z1190,(R (R Z4104 u12 12) u76 76),(R (R Z7551 u64 64) u128 128),Z1190⟩,⟨Z1863,(R (R Z4964 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z5588,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3465,Z6836,(R u103 Z341 103)⟩,⟨Z1389,Z4248,Z7774,Z1389⟩,⟨(R u8 Z2046 8),(R (R (R Z5041 u12 12) u76 76) u106 106),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2743,Z5804,Z2743,Z2743⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3670,Z6994,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z4496,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2245,(R Z5194 u84 84),Z2245,Z2245⟩,⟨(R (R Z2864 u24 24) u64 64),Z6120,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z981,Z3852,Z7248,Z981⟩,⟨Z1737,Z4719,Z1737,Z1737⟩,⟨(R u45 Z2398 45),(R (R Z5383 u84 84) u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3023,(R (R Z6398 u64 64) u128 128),Z3023,Z3023⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3051,Z6496,(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),Z3886,(R (R Z7319 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2474 80),Z5426,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u8 Z148 8),(R Z3261 u128 128),(R (R Z6670 u64 64) u128 128),(R u8 Z148 8)⟩,⟨(R u93 Z1287 93),(R Z4132 u78 78),(R (R Z7622 u64 64) u128 128),(R u93 Z1287 93)⟩,⟨Z1930,(R (R Z4986 u12 12) u76 76),Z1930,Z1930⟩,⟨(R u113 Z2604 113),Z5641,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3531,(R (R Z6862 u64 64) u128 128),(R u65 Z441 65)⟩,⟨Z1420,(R Z4302 u84 84),(R (R Z7829 u64 64) u128 128),Z1420⟩,⟨(R u109 Z2122 109),(R (R Z5076 u78 78) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2773,Z5968,Z2773,Z2773⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z3726,Z7086,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1557 29),Z4576,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2297 45),(R Z5293 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2933 113),Z6190,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3081,(R (R Z6531 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u88 Z1122 88),(R (R Z4064 u12 12) u76 76),Z7490,(R u88 Z1122 88)⟩,⟨Z1831,(R (R Z4934 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2509 113),Z5477,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z244,Z3339,Z6734,Z244⟩,⟨Z1336,(R Z4179 u78 78),Z7710,Z1336⟩,⟨Z1967,(R (R Z5003 u12 12) u76 76),Z1967,Z1967⟩,⟨Z2650,Z5715,Z2650,Z2650⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3591,Z6906,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1464 u76 76) u84 84),Z4367,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2199,(R Z5110 u78 78),Z2199,Z2199⟩,⟨Z2792,Z6016,Z2792,Z2792⟩⟩,⟨⟨Z894,Z3765,Z7122,Z894⟩,⟨(R u93 Z1595 93),Z4612,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2321 109),(R Z5328 u84 84),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2969,Z6244,Z2969,Z2969⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u45 (R u29 Z3115 29) 45),(R (R Z6568 u64 64) u128 128),(R u65 Z66 65)⟩,⟨(R Z1172 u24 24),(R (R Z4086 u12 12) u76 76),Z7522,(R Z1172 u24 24)⟩,⟨Z1851,(R (R (R Z4951 u12 12) u76 76) u84 84),Z1851,Z1851⟩,⟨(R u49 Z2525 49),(R Z5544 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3422,(R (R Z6805 u64 64) u128 128),(R Z296 u72 72)⟩,⟨Z1359,Z4218,Z7745,Z1359⟩,⟨(R u103 Z2022 103),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2694 49),Z5784,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z554,Z3641,Z6954,Z554⟩,⟨(R u93 Z1489 93),Z4446,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2230,(R (R Z5173 u78 78) u106 106),Z2230,Z2230⟩,⟨(R u103 Z2827 103),Z6068,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z941,Z3820,Z7205,Z941⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4682,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2338 45),(R Z5359 u84 84),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z2999,Z6360,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3202,(R (R Z6628 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u88 Z1229 88),(R (R Z4108 u12 12) u76 76),(R (R Z7560 u64 64) u128 128),(R u88 Z1229 88)⟩,⟨Z1867,(R (R Z4968 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z5598,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3491,Z6840,(R u103 Z345 103)⟩,⟨Z1396,(R Z4253 u84 84),Z7785,Z1396⟩,⟨(R Z2051 u39 39),(R (R Z5045 u12 12) u76 76),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2749,(R Z5847 u106 106),Z2749,Z2749⟩⟩,⟨⟨(R Z693 u16 16),Z3677,Z7013,(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),Z4508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2253,(R Z5203 u84 84),Z2253,Z2253⟩,⟨(R u88 Z2870 88),Z6144,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z985 u84 84),Z3860,Z7253,(R Z985 u84 84)⟩,⟨(R Z1759 u106 106),Z4726,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2412 109),(R Z5389 u84 84),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3030,Z6410,Z3030,Z3030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3056,Z6506,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4049 u12 12) u76 76) u78 78),Z7354,(R u93 Z1076 93)⟩,⟨Z1819,(R (R (R Z4920 u12 12) u76 76) u78 78),Z1819,Z1819⟩,⟨(R u49 Z2490 49),(R Z5447 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3319,(R (R Z6686 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1304,(R Z4148 u78 78),(R (R Z7632 u64 64) u128 128),Z1304⟩,⟨Z1940,(R (R Z4990 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z5659,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3542,Z6871,Z455⟩,⟨Z1428,Z4314,(R (R Z7842 u64 64) u128 128),Z1428⟩,⟨Z2150,(R (R Z5084 u78 78) u84 84),Z2150,Z2150⟩,⟨Z2777,Z5986,Z2777,Z2777⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3737,(R (R Z7094 u64 64) u128 128),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),Z4588,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2304 45),Z5302,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2946,Z6208,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3088,Z6538,(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),(R (R Z4070 u12 12) u76 76),Z7495,(R u88 Z1133 88)⟩,⟨Z1835,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1835,Z1835⟩,⟨(R u113 Z2513 113),Z5495,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3352,Z6754,(R u8 Z251 8)⟩,⟨Z1345,(R Z4184 u78 78),(R (R Z7722 u64 64) u128 128),Z1345⟩,⟨Z1973,(R (R Z5008 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2660,Z5743,Z2660,Z2660⟩⟩,⟨⟨Z512,Z3613,Z6912,Z512⟩,⟨(R u29 Z1470 29),Z4384,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2210,(R Z5132 u78 78),Z2210,Z2210⟩,⟨Z2805,(R (R Z6026 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨Z907,Z3773,(R (R Z7144 u64 64) u128 128),Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z4620,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),(R Z5335 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2976,Z6268,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u109 (R u93 Z3141 93) 109),Z6588,(R u65 Z70 65)⟩,⟨(R u88 Z1178 88),(R (R (R Z4095 u12 12) u76 76) u106 106),Z7527,(R u88 Z1178 88)⟩,⟨Z1855,(R (R Z4955 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u49 Z2529 49),(R Z5567 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3454,Z6810,Z300⟩,⟨Z1370,Z4231,(R (R Z7753 u64 64) u128 128),Z1370⟩,⟨(R u103 Z2027 103),(R (R Z5026 u12 12) u76 76),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2714 113),Z5788,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z558,Z3647,Z6960,Z558⟩,⟨(R u93 Z1493 93),Z4466,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2237,(R Z5180 u78 78),Z2237,Z2237⟩,⟨(R u103 Z2833 103),Z6076,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z953,Z3826,(R (R Z7214 u64 64) u128 128),Z953⟩,⟨Z1723,Z4691,Z1723,Z1723⟩,⟨(R u109 Z2363 109),(R Z5373 u84 84),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3005,Z6368,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3208 u128 128),Z6640,(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z4113 u12 12) u76 76),Z7578,(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1871,(R (R Z4973 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2576 49),Z5611,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3498,Z6846,(R u8 Z357 8)⟩,⟨Z1406,(R Z4266 u84 84),(R (R Z7796 u64 64) u128 128),Z1406⟩,⟨(R u103 Z2061 103),(R (R Z5049 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2754,Z5856,Z2754,Z2754⟩⟩,⟨⟨Z724,Z3691,(R (R Z7030 u64 64) u128 128),Z724⟩,⟨(R u29 Z1509 29),(R Z4526 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2266 u12 12),(R Z5207 u84 84),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2878,Z6154,Z2878,Z2878⟩⟩,⟨⟨Z992,Z3873,(R (R Z7277 u64 64) u128 128),Z992⟩,⟨(R Z1763 u106 106),Z4732,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5403 u84 84),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3034,Z6418,Z3034,Z3034⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3043,Z6428,(R u1 Z5 1)⟩,⟨Z1003,Z3878,Z7311,Z1003⟩,⟨(R Z1788 u39 39),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2457 u16 16),(R Z5411 u84 84),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z127 65),(R Z3233 u64 64),(R (R Z6651 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1254,(R (R Z4118 u12 12) u76 76),(R (R Z7587 u64 64) u128 128),Z1254⟩,⟨(R u109 Z1905 109),(R (R Z4978 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),(R Z5618 u106 106),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3510,Z6853,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1411,(R Z4276 u84 84),(R (R Z7807 u64 64) u128 128),Z1411⟩,⟨Z2073,(R (R Z5054 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2763,Z5870,Z2763,Z2763⟩⟩,⟨⟨(R Z747 u16 16),Z3712,Z7055,(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z4550,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2276,Z5230,Z2276,Z2276⟩,⟨Z2893,(R (R Z6168 u64 64) u128 128),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3067,Z6518,(R u65 Z26 65)⟩,⟨Z1102,(R (R Z4055 u12 12) u76 76),(R (R Z7376 u64 64) u128 128),Z1102⟩,⟨Z1824,(R (R Z4926 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2497 49),Z5460,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3326,Z6704,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1321,(R Z4156 u78 78),Z7694,Z1321⟩,⟨Z1948,(R (R Z4996 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2628,(R Z5691 u106 106),Z2628,Z2628⟩⟩,⟨⟨Z477,Z3575,(R (R Z6882 u64 64) u128 128),Z477⟩,⟨(R Z1439 u12 12),(R Z4342 u106 106),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2157,(R Z5096 u78 78),Z2157,Z2157⟩,⟨Z2782,Z5996,Z2782,Z2782⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3758,Z7101,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),Z4600,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2314 109),(R Z5313 u84 84),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2958,Z6220,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3099 u128 128),Z6554,(R u1 Z43 1)⟩,⟨Z1146,(R (R Z4078 u12 12) u76 76),Z7515,Z1146⟩,⟨Z1844,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1844,Z1844⟩,⟨(R u113 Z2518 113),Z5502,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3392,Z6771,(R u8 Z262 8)⟩,⟨Z1351,Z4194,Z7733,Z1351⟩,⟨(R u103 Z2008 103),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2675,(R Z5771 u106 106),Z2675,Z2675⟩⟩,⟨⟨Z531,Z3619,(R (R Z6931 u64 64) u128 128),Z531⟩,⟨(R u29 Z1477 29),Z4414,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2218,(R Z5153 u78 78),Z2218,Z2218⟩,⟨(R u103 Z2816 103),Z6036,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z929,Z3797,(R (R Z7151 u64 64) u128 128),Z929⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4663 u106 106),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u45 Z2331 45),(R Z5342 u84 84),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2990,Z6284,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3175,(R (R Z6600 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R u88 Z1183 88),(R (R Z4100 u12 12) u76 76),(R (R Z7545 u64 64) u128 128),(R u88 Z1183 88)⟩,⟨Z1860,(R (R Z4961 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2550 113),Z5577,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3462,Z6830,(R u8 Z308 8)⟩,⟨Z1381,Z4240,(R (R Z7767 u64 64) u128 128),Z1381⟩,⟨(R u8 Z2043 8),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2736,(R Z5801 u106 106),Z2736,Z2736⟩⟩,⟨⟨(R Z563 u76 76),Z3656,Z6987,(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),(R Z4487 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2242,(R Z5190 u78 78),Z2242,Z2242⟩,⟨Z2846,Z6092,Z2846,Z2846⟩⟩,⟨⟨Z962,Z3843,Z7242,Z962⟩,⟨Z1734,Z4712,Z1734,Z1734⟩,⟨(R u45 Z2386 45),(R Z5379 u84 84),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3016,Z6380,Z3016,Z3016⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3048,(R (R Z6446 u64 64) u128 128),(R u1 Z10 1)⟩,⟨(R Z1010 u24 24),Z3882,Z7316,(R Z1010 u24 24)⟩,⟨(R u103 Z1797 103),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5415 u84 84),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z139,(R Z3258 u128 128),Z6664,Z139⟩,⟨Z1278,(R Z4124 u78 78),Z7606,Z1278⟩,⟨Z1924,(R (R Z4982 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z5635 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3521,Z6857,(R u1 Z420 1)⟩,⟨Z1415,(R Z4290 u84 84),(R (R Z7822 u64 64) u128 128),Z1415⟩,⟨(R u45 Z2089 45),(R Z5067 u78 78),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2770,Z5958,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z758 80),Z3719,Z7082,(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z4566,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5272,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u113 Z2921 113),Z6180,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3077 u64 64),Z6528,(R u65 Z30 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4060 u12 12) u76 76) u84 84),(R (R Z7394 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1828,(R (R Z4931 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z5469,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3333,Z6717,(R u65 Z226 65)⟩,⟨Z1329,(R Z4174 u78 78),(R (R Z7704 u64 64) u128 128),Z1329⟩,⟨Z1963,(R (R Z5000 u12 12) u76 76),Z1963,Z1963⟩,⟨Z2646,Z5708,Z2646,Z2646⟩⟩,⟨⟨(R Z485 u12 12),Z3585,Z6890,(R Z485 u12 12)⟩,⟨Z1452,Z4362,Z1452,Z1452⟩,⟨Z2189,(R Z5100 u78 78),Z2189,Z2189⟩,⟨Z2786,Z6006,Z2786,Z2786⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3762,Z7105,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1592 93),Z4607,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2318 109),(R Z5321 u84 84),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2965,(R (R Z6232 u64 64) u128 128),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3103 u128 128),(R (R Z6565 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R Z1169 u24 24),(R (R Z4083 u12 12) u76 76),Z7519,(R Z1169 u24 24)⟩,⟨Z1848,(R (R (R Z4948 u12 12) u76 76) u84 84),Z1848,Z1848⟩,⟨Z2522,Z5522,Z2522,Z2522⟩⟩,⟨⟨Z292,Z3413,Z6795,Z292⟩,⟨Z1356,Z4210,(R (R Z7740 u64 64) u128 128),Z1356⟩,⟨(R u103 Z2013 103),(R (R Z5018 u12 12) u76 76),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2679 u84 84),Z5776,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z537 u12 12),Z3635,Z6950,(R Z537 u12 12)⟩,⟨(R u93 Z1486 93),Z4430,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2223,(R Z5160 u78 78),Z2223,Z2223⟩,⟨(R u103 Z2821 103),Z6060,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z933 u84 84),Z3811,Z7174,(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4674,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2335 45),(R Z5354 u84 84),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z2996 u106 106),(R (R Z6292 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3182 u64 64),Z6622,(R u1 Z100 1)⟩,⟨Z1193,(R (R Z4105 u12 12) u76 76),Z7552,Z1193⟩,⟨Z1864,(R (R Z4965 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2554 113),(R Z5591 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3467,Z6837,(R u103 Z342 103)⟩,⟨Z1391,Z4250,(R (R Z7775 u64 64) u128 128),Z1391⟩,⟨(R u8 Z2048 8),(R (R Z5042 u12 12) u76 76),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2745,(R Z5840 u106 106),Z2745,Z2745⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3672,(R (R Z7000 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z4498,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2247,(R Z5198 u84 84),Z2247,Z2247⟩,⟨(R (R Z2865 u24 24) u64 64),Z6126,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z982,Z3854,Z7249,Z982⟩,⟨Z1750,Z4720,Z1750,Z1750⟩,⟨(R u109 Z2409 109),(R Z5386 u84 84),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3026,(R (R Z6400 u64 64) u128 128),Z3026,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3052,Z6498,(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),(R (R Z3899 u12 12) u76 76),Z7324,(R u29 Z1057 29)⟩,⟨(R u103 Z1809 103),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u80 Z2476 80),Z5429,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u8 Z153 8),Z3263,(R (R Z6672 u64 64) u128 128),(R u8 Z153 8)⟩,⟨(R u93 Z1292 93),(R Z4134 u78 78),(R (R Z7626 u64 64) u128 128),(R u93 Z1292 93)⟩,⟨Z1935,(R (R Z4987 u12 12) u76 76),Z1935,Z1935⟩,⟨(R u113 Z2605 113),Z5643,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3536,Z6863,(R u65 Z446 65)⟩,⟨Z1422,(R Z4303 u84 84),(R (R Z7831 u64 64) u128 128),Z1422⟩,⟨(R Z2133 u106 106),(R (R (R Z5081 u78 78) u84 84) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2774,Z5974,Z2774,Z2774⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z3729,Z7087,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1564 29),Z4583,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2299 45),Z5298,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2934 113),Z6192,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z35,Z3082,(R (R Z6532 u64 64) u128 128),Z35⟩,⟨(R u88 Z1124 88),(R (R Z4066 u12 12) u76 76),Z7491,(R u88 Z1124 88)⟩,⟨Z1832,(R (R Z4935 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2510 113),(R Z5489 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z247,Z3341,Z6737,Z247⟩,⟨Z1341,(R Z4180 u78 78),(R (R Z7711 u64 64) u128 128),Z1341⟩,⟨Z1969,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1969,Z1969⟩,⟨Z2651,Z5721,Z2651,Z2651⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3594,Z6907,(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1465 u76 76) u84 84),Z4374,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2205,(R (R Z5120 u78 78) u106 106),Z2205,Z2205⟩,⟨Z2794,Z6020,Z2794,Z2794⟩⟩,⟨⟨Z896,Z3767,(R (R Z7127 u64 64) u128 128),Z896⟩,⟨Z1606,Z4615,Z1606,Z1606⟩,⟨(R u109 Z2322 109),(R Z5330 u84 84),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2970,Z6250,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u45 (R u29 Z3121 29) 45),Z6578,(R u65 Z67 65)⟩,⟨(R Z1173 u24 24),(R (R Z4087 u12 12) u76 76),Z7524,(R Z1173 u24 24)⟩,⟨Z1852,(R (R Z4952 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z5545,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3427,Z6807,(R (R Z297 u72 72) u78 78)⟩,⟨Z1360,Z4219,Z7746,Z1360⟩,⟨(R u103 Z2024 103),(R (R Z5023 u12 12) u76 76),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2705,Z5785,Z2705,Z2705⟩⟩,⟨⟨Z555,Z3642,Z6955,Z555⟩,⟨(R u93 Z1490 93),Z4447,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2231,(R (R Z5174 u78 78) u106 106),Z2231,Z2231⟩,⟨(R u103 Z2829 103),Z6070,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z942,Z3821,Z7208,Z942⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4683,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2339 45),(R Z5360 u84 84),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3000,Z6362,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3205 u128 128),Z6630,(R u1 Z104 1)⟩,⟨(R u88 Z1231 88),(R (R Z4110 u12 12) u76 76),(R (R Z7563 u64 64) u128 128),(R u88 Z1231 88)⟩,⟨Z1868,(R (R Z4969 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2558 113),Z5604,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3493,Z6841,(R u103 Z346 103)⟩,⟨Z1400,(R Z4254 u84 84),(R (R Z7786 u64 64) u128 128),Z1400⟩,⟨(R u103 Z2057 103),(R (R Z5046 u12 12) u76 76),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2750,(R Z5849 u106 106),Z2750,Z2750⟩⟩,⟨⟨(R Z694 u16 16),Z3679,(R (R Z7015 u64 64) u128 128),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z4510,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2254,(R Z5204 u84 84),Z2254,Z2254⟩,⟨Z2872,Z6146,Z2872,Z2872⟩⟩,⟨⟨(R Z986 u84 84),Z3861,Z7257,(R Z986 u84 84)⟩,⟨(R Z1760 u106 106),Z4727,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5397 u84 84) u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3031,Z6412,Z3031,Z3031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3060,Z6508,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4050 u12 12) u76 76) u78 78),Z7356,(R u93 Z1077 93)⟩,⟨Z1820,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2491 49),Z5449,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3320,(R (R Z6688 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1307,(R Z4151 u78 78),Z7688,Z1307⟩,⟨Z1943,(R (R Z4991 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z5666,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z3559,Z6872,Z459⟩,⟨Z1431,Z4322,(R (R Z7847 u64 64) u128 128),Z1431⟩,⟨Z2151,(R (R Z5085 u78 78) u84 84),Z2151,Z2151⟩,⟨Z2778,Z5988,Z2778,Z2778⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z3738,Z7096,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1568 29),(R Z4593 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2305 45),Z5303,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2947,Z6210,Z2947,Z2947⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3092,Z6544,(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),(R (R Z4071 u12 12) u76 76),Z7496,(R u88 Z1134 88)⟩,⟨Z1836,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1836,Z1836⟩,⟨(R u113 Z2514 113),Z5496,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3355,Z6755,(R u8 Z258 8)⟩,⟨Z1347,(R Z4186 u78 78),(R (R Z7726 u64 64) u128 128),Z1347⟩,⟨Z1974,(R (R Z5009 u12 12) u76 76),Z1974,Z1974⟩,⟨Z2662,(R Z5754 u106 106),Z2662,Z2662⟩⟩,⟨⟨Z524,Z3614,Z6913,Z524⟩,⟨(R u29 Z1471 29),Z4386,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2211,(R Z5136 u78 78),Z2211,Z2211⟩,⟨Z2809,(R (R Z6028 u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨Z908,Z3774,Z7145,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z4651 u106 106),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2326 109),(R Z5336 u84 84),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2979,Z6270,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u109 (R u93 Z3147 93) 109),Z6592,(R u65 Z71 65)⟩,⟨(R u88 Z1179 88),(R (R (R Z4096 u12 12) u76 76) u106 106),(R (R Z7530 u64 64) u128 128),(R u88 Z1179 88)⟩,⟨Z1856,(R (R Z4956 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u49 Z2530 49),Z5572,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z302 8),Z3455,Z6812,(R u8 Z302 8)⟩,⟨Z1374,Z4235,Z7757,Z1374⟩,⟨(R u103 Z2028 103),(R (R Z5027 u12 12) u76 76),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2719 113),(R Z5796 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3649,Z6961,(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z4467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2238,(R Z5182 u78 78),Z2238,Z2238⟩,⟨Z2835,Z6078,Z2835,Z2835⟩⟩,⟨⟨Z954,Z3827,Z7216,Z954⟩,⟨Z1729,Z4692,Z1729,Z1729⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z5375 u84 84) u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3006,Z6373,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3209,Z6644,(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z4114 u12 12) u76 76),Z7580,(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u45 Z1879 45),(R (R Z4974 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2577 49),Z5613,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3500,(R (R Z6847 u64 64) u128 128),(R u8 Z360 8)⟩,⟨Z1407,(R Z4270 u84 84),Z7797,Z1407⟩,⟨(R u103 Z2062 103),(R (R Z5050 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2755,Z5858,Z2755,Z2755⟩⟩,⟨⟨Z741,Z3697,(R (R Z7033 u64 64) u128 128),Z741⟩,⟨(R u29 Z1510 29),Z4530,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2267 u12 12),Z5212,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u88 Z2879 88),Z6156,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z993,Z3874,(R (R Z7291 u64 64) u128 128),Z993⟩,⟨Z1765,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1765,Z1765⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5404 u84 84),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3035,Z6420,Z3035,Z3035⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3044,Z6432,(R u1 Z6 1)⟩,⟨Z1004,Z3879,Z7313,Z1004⟩,⟨Z1789,(R (R (R Z4909 u12 12) u76 76) u78 78),Z1789,Z1789⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5412 u84 84),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z128 65),(R Z3234 u64 64),(R (R Z6652 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),(R (R Z4119 u12 12) u76 76),Z7589,(R u29 Z1255 29)⟩,⟨(R u109 Z1906 109),(R (R Z4979 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z5619,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3512,Z6854,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1412,(R Z4277 u84 84),(R (R Z7816 u64 64) u128 128),Z1412⟩,⟨(R Z2082 u72 72),(R (R Z5055 u12 12) u76 76),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2764,(R (R Z5950 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R Z748 u16 16),Z3715,Z7057,(R Z748 u16 16)⟩,⟨(R u93 Z1533 93),Z4556,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2285,(R Z5240 u106 106),Z2285,Z2285⟩,⟨(R u49 Z2895 49),Z6170,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3072,Z6520,(R u65 Z27 65)⟩,⟨Z1114,(R (R Z4056 u12 12) u76 76),(R (R Z7382 u64 64) u128 128),Z1114⟩,⟨Z1825,(R (R Z4927 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u49 Z2499 49),Z5462,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3327,(R (R Z6708 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z4164 u78 78) u106 106),(R (R Z7696 u64 64) u128 128),Z1322⟩,⟨Z1950,(R (R Z4997 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2633,Z5695,Z2633,Z2633⟩⟩,⟨⟨Z478,Z3577,(R (R Z6883 u64 64) u128 128),Z478⟩,⟨Z1440,Z4346,Z1440,Z1440⟩,⟨Z2158,(R Z5097 u78 78),Z2158,Z2158⟩,⟨Z2783,Z5998,Z2783,Z2783⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3759,Z7102,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1583 93),Z4602,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2315 109),(R Z5315 u84 84),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2959,Z6224,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3100 u128 128),Z6556,(R u1 Z44 1)⟩,⟨Z1148,(R (R Z4079 u12 12) u76 76),Z7516,Z1148⟩,⟨Z1845,(R (R (R (R Z4945 u12 12) u76 76) u84 84) u106 106),Z1845,Z1845⟩,⟨(R u113 Z2519 113),Z5506,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3393,Z6773,(R u8 Z263 8)⟩,⟨Z1353,Z4198,Z7734,Z1353⟩,⟨(R u103 Z2009 103),(R (R Z5015 u12 12) u76 76),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2676 u84 84),(R Z5772 u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z532,Z3620,Z6946,Z532⟩,⟨(R u29 Z1483 29),Z4416,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2219,(R Z5155 u78 78),Z2219,Z2219⟩,⟨Z2817,Z6050,Z2817,Z2817⟩⟩,⟨⟨(R Z930 u84 84),Z3799,(R (R Z7157 u64 64) u128 128),(R Z930 u84 84)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4668 u106 106),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u45 Z2332 45),(R (R Z5345 u84 84) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2993 u106 106),Z6286,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3176,Z6608,(R u1 Z91 1)⟩,⟨(R u88 Z1184 88),(R (R Z4102 u12 12) u76 76),Z7546,(R u88 Z1184 88)⟩,⟨Z1861,(R (R Z4962 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z5578,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3463,Z6831,(R Z326 u39 39)⟩,⟨Z1382,Z4244,Z7769,Z1382⟩,⟨Z2044,(R (R (R Z5039 u12 12) u76 76) u106 106),Z2044,Z2044⟩,⟨Z2737,Z5802,Z2737,Z2737⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3661,(R (R Z6991 u64 64) u128 128),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),Z4490,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2243,(R Z5192 u78 78),Z2243,Z2243⟩,⟨Z2852,(R (R Z6098 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z979,Z3847,Z7244,Z979⟩,⟨Z1735,Z4715,Z1735,Z1735⟩,⟨(R u45 Z2394 45),(R Z5380 u84 84),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3018,Z6386,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3049,(R (R Z6448 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z1015 u24 24),Z3884,Z7317,(R Z1015 u24 24)⟩,⟨(R u103 Z1798 103),(R (R (R (R Z4914 u12 12) u76 76) u78 78) u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u80 Z2468 80),(R Z5416 u84 84),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z141,(R Z3259 u128 128),Z6666,Z141⟩,⟨(R u93 Z1281 93),(R (R Z4126 u78 78) u84 84),(R (R Z7611 u64 64) u128 128),(R u93 Z1281 93)⟩,⟨Z1925,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1925,Z1925⟩,⟨(R u113 Z2602 113),(R Z5636 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3527,Z6860,(R u1 Z421 1)⟩,⟨Z1417,(R Z4292 u84 84),Z7824,Z1417⟩,⟨Z2107,(R Z5068 u78 78),Z2107,Z2107⟩,⟨Z2771,Z5960,Z2771,Z2771⟩⟩,⟨⟨Z776,Z3722,Z7084,Z776⟩,⟨(R u29 Z1555 29),Z4567,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2293 u76 76),Z5273,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u113 Z2927 113),Z6182,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3078 u64 64),(R (R Z6529 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1119 u24 24),(R (R Z4062 u12 12) u76 76),(R (R Z7396 u64 64) u128 128),(R Z1119 u24 24)⟩,⟨Z1829,(R (R Z4932 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2507 113),Z5475,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3335,Z6720,(R u65 Z232 65)⟩,⟨Z1330,(R Z4175 u78 78),Z7705,Z1330⟩,⟨Z1965,(R (R Z5001 u12 12) u76 76),Z1965,Z1965⟩,⟨Z2647,(R Z5710 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3587,Z6903,(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1460 u76 76) u84 84),Z4364,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2197,(R Z5101 u78 78),Z2197,Z2197⟩,⟨Z2787,Z6008,Z2787,Z2787⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3763,(R (R Z7106 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z4608,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R Z5322 u84 84),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2967,Z6238,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3104 u128 128),(R (R Z6566 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1170 u24 24),(R (R Z4084 u12 12) u76 76),Z7520,(R Z1170 u24 24)⟩,⟨Z1849,(R (R (R Z4949 u12 12) u76 76) u84 84),Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z5526,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3417,Z6796,(R (R Z294 u72 72) u78 78)⟩,⟨Z1357,Z4215,Z7741,Z1357⟩,⟨(R u103 Z2016 103),(R (R Z5019 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2680 u84 84),Z5778,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z550,Z3637,Z6952,Z550⟩,⟨(R u93 Z1487 93),Z4432,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2224,(R Z5164 u78 78),Z2224,Z2224⟩,⟨Z2822,Z6062,Z2822,Z2822⟩⟩,⟨⟨Z934,Z3813,Z7202,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4676,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2336 45),(R Z5357 u84 84),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z2997 u106 106),Z6350,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3183,Z6624,(R u1 Z101 1)⟩,⟨Z1194,(R (R Z4106 u12 12) u76 76),Z7555,Z1194⟩,⟨Z1865,(R (R Z4966 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2555 113),Z5595,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z3488,(R (R Z6838 u64 64) u128 128),Z343⟩,⟨Z1394,Z4251,Z7776,Z1394⟩,⟨(R u8 Z2049 8),(R (R Z5043 u12 12) u76 76),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2746,(R Z5843 u106 106),Z2746,Z2746⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3674,Z7009,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z4502,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2248,(R Z5199 u84 84),Z2248,Z2248⟩,⟨(R (R Z2866 u24 24) u64 64),Z6138,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z3855,Z7250,(R Z983 u84 84)⟩,⟨Z1751,Z4723,Z1751,Z1751⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5387 u84 84),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3028,Z6406,Z3028,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3054,Z6500,(R u65 Z19 65)⟩,⟨Z1065,Z3939,(R (R Z7331 u64 64) u128 128),Z1065⟩,⟨Z1815,(R (R (R Z4918 u12 12) u76 76) u78 78),Z1815,Z1815⟩,⟨(R u80 Z2479 80),Z5433,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u8 Z160 8),Z3317,Z6676,(R u8 Z160 8)⟩,⟨(R u93 Z1293 93),(R Z4136 u78 78),(R (R Z7629 u64 64) u128 128),(R u93 Z1293 93)⟩,⟨Z1936,(R (R Z4988 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z5647,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3538,Z6867,(R u65 Z447 65)⟩,⟨Z1424,(R Z4306 u84 84),(R (R Z7839 u64 64) u128 128),Z1424⟩,⟨Z2144,(R (R Z5082 u78 78) u84 84),Z2144,Z2144⟩,⟨Z2775,Z5978,Z2775,Z2775⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z3733,Z7088,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1565 29),Z4584,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2302 45),Z5299,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u113 Z2939 113),Z6196,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3086,Z6534,(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R (R Z4067 u12 12) u76 76),Z7492,(R u88 Z1125 88)⟩,⟨Z1833,(R (R Z4936 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z5490 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3349,Z6742,(R u8 Z249 8)⟩,⟨Z1342,(R Z4182 u78 78),(R (R Z7717 u64 64) u128 128),Z1342⟩,⟨Z1971,(R (R Z5006 u12 12) u76 76),Z1971,Z1971⟩,⟨Z2652,(R Z5734 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3595,Z6909,(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1468 29),Z4375,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2207,(R Z5121 u78 78),Z2207,Z2207⟩,⟨Z2796,Z6022,Z2796,Z2796⟩⟩,⟨⟨Z897,Z3769,Z7129,Z897⟩,⟨(R (R Z1627 u16 16) u24 24),Z4616,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2323 109),(R Z5331 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2972,Z6252,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u45 (R u29 Z3124 29) 45),Z6580,(R u65 Z68 65)⟩,⟨(R u88 Z1175 88),(R (R Z4088 u12 12) u76 76),Z7525,(R u88 Z1175 88)⟩,⟨Z1853,(R (R Z4953 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2527 49),Z5547,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3451,Z6808,(R Z298 u78 78)⟩,⟨Z1368,Z4220,(R (R Z7747 u64 64) u128 128),Z1368⟩,⟨(R u103 Z2025 103),(R (R Z5024 u12 12) u76 76),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2708 113),Z5786,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z556,Z3644,Z6956,Z556⟩,⟨(R u93 Z1491 93),Z4452,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2235,(R (R Z5176 u78 78) u106 106),Z2235,Z2235⟩,⟨(R u103 Z2830 103),Z6072,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z943,Z3823,Z7209,Z943⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4686,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2357 109),(R Z5363 u84 84),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3002,Z6364,Z3002,Z3002⟩⟩⟩,⟨⟨⟨Z113,(R Z3206 u128 128),Z6632,Z113⟩,⟨(R u88 Z1236 88),(R (R Z4111 u12 12) u76 76),(R (R Z7565 u64 64) u128 128),(R u88 Z1236 88)⟩,⟨Z1869,(R (R Z4970 u12 12) u76 76),Z1869,Z1869⟩,⟨Z2574,Z5608,Z2574,Z2574⟩⟩,⟨⟨(R Z347 u72 72),Z3495,Z6842,(R Z347 u72 72)⟩,⟨Z1402,(R Z4258 u84 84),(R (R Z7790 u64 64) u128 128),Z1402⟩,⟨(R u103 Z2058 103),(R (R Z5047 u12 12) u76 76),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2751,(R Z5852 u106 106),Z2751,Z2751⟩⟩,⟨⟨(R Z695 u16 16),Z3689,(R (R Z7021 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),Z4518,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2256,(R Z5205 u84 84),Z2256,Z2256⟩,⟨(R u88 Z2873 88),Z6148,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z988,Z3866,Z7266,Z988⟩,⟨Z1761,Z4730,Z1761,Z1761⟩,⟨(R u109 Z2420 109),(R (R Z5399 u84 84) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3032,Z6414,Z3032,Z3032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3061,Z6510,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4051 u12 12) u76 76) u78 78),(R (R Z7361 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1821,(R (R Z4922 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2492 49),Z5452,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3323,Z6692,(R (R Z190 u72 72) u84 84)⟩,⟨Z1309,(R Z4152 u78 78),Z7689,Z1309⟩,⟨Z1945,(R (R Z4992 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z5670,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z465,Z3564,(R (R Z6873 u64 64) u128 128),Z465⟩,⟨(R Z1436 u12 12),Z4326,(R (R Z7848 u64 64) u128 128),(R Z1436 u12 12)⟩,⟨Z2152,(R Z5088 u78 78),Z2152,Z2152⟩,⟨Z2779,Z5990,Z2779,Z2779⟩⟩,⟨⟨Z830,Z3739,Z7097,Z830⟩,⟨(R u29 Z1569 29),(R Z4594 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2306 45),Z5304,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2949,Z6212,Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3093,Z6546,(R u1 Z40 1)⟩,⟨(R u88 Z1135 88),(R (R Z4074 u12 12) u76 76),(R (R Z7500 u64 64) u128 128),(R u88 Z1135 88)⟩,⟨Z1837,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z5498,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z259 8),Z3357,Z6756,(R u8 Z259 8)⟩,⟨Z1348,(R Z4187 u78 78),(R (R Z7729 u64 64) u128 128),Z1348⟩,⟨Z1975,(R (R Z5010 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2665,Z5757,Z2665,Z2665⟩⟩,⟨⟨Z525,Z3615,Z6914,Z525⟩,⟨(R u29 Z1472 29),Z4388,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2212,(R Z5138 u78 78),Z2212,Z2212⟩,⟨(R Z2810 u39 39),Z6030,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z926,Z3793,Z7146,Z926⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z4656 u106 106),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2328 109),(R Z5337 u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2983,Z6272,Z2983,Z2983⟩⟩⟩,⟨⟨⟨Z87,(R u109 (R u93 Z3150 93) 109),Z6596,Z87⟩,⟨(R u88 Z1180 88),(R (R Z4097 u12 12) u76 76),Z7533,(R u88 Z1180 88)⟩,⟨Z1857,(R (R Z4957 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u49 Z2531 49),Z5574,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3456,Z6815,(R u8 Z303 8)⟩,⟨Z1375,Z4236,(R (R Z7758 u64 64) u128 128),Z1375⟩,⟨(R u103 Z2029 103),(R (R Z5028 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2720 113),(R Z5797 u106 106),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3651,Z6967,(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z4470,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2239,(R Z5183 u78 78),Z2239,Z2239⟩,⟨Z2840,Z6080,Z2840,Z2840⟩⟩,⟨⟨Z957,Z3829,(R (R Z7226 u64 64) u128 128),Z957⟩,⟨Z1730,Z4704,Z1730,Z1730⟩,⟨Z2382,(R Z5376 u84 84),Z2382,Z2382⟩,⟨Z3009,Z6374,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3211,Z6648,(R u65 Z118 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z4115 u12 12) u76 76),Z7582,(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u45 Z1880 45),(R (R Z4975 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2578 49),Z5614,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3503,Z6848,(R u8 Z366 8)⟩,⟨Z1408,(R Z4273 u84 84),Z7801,Z1408⟩,⟨(R u103 Z2064 103),(R (R Z5051 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2757,Z5859,Z2757,Z2757⟩⟩,⟨⟨Z742,Z3707,Z7039,Z742⟩,⟨(R u93 Z1527 93),Z4538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2268 u12 12),Z5217,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u88 Z2882 88),Z6160,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z997,Z3875,(R (R Z7292 u64 64) u128 128),Z997⟩,⟨Z1785,(R (R (R (R Z4905 u12 12) u76 76) u78 78) u84 84),Z1785,Z1785⟩,⟨(R u109 Z2424 109),(R Z5405 u84 84),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3037,Z6422,Z3037,Z3037⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3046,Z6434,(R u1 Z7 1)⟩,⟨Z1005,Z3880,Z7314,Z1005⟩,⟨(R Z1791 u39 39),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5413 u84 84),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z129 65),(R Z3235 u64 64),Z6656,(R u65 Z129 65)⟩,⟨(R u29 Z1260 29),(R (R Z4120 u12 12) u76 76),(R (R Z7596 u64 64) u128 128),(R u29 Z1260 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4980 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2589 49),Z5621,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3517,(R (R Z6855 u64 64) u128 128),(R u1 Z408 1)⟩,⟨Z1413,(R Z4280 u84 84),(R (R Z7817 u64 64) u128 128),Z1413⟩,⟨Z2083,(R (R Z5056 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2768,Z5954,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z755 80),Z3716,Z7060,(R u80 Z755 80)⟩,⟨(R u93 Z1535 93),(R Z4564 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5253,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u49 Z2901 49),Z6172,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3073 u64 64),Z6524,(R u65 Z28 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z4058 u12 12) u76 76) u84 84),(R (R Z7387 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨Z1826,(R (R Z4928 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2502 49),Z5464,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3328,(R (R Z6710 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1323,(R Z4165 u78 78),Z7702,Z1323⟩,⟨Z1956,(R (R Z4998 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2639,Z5698,Z2639,Z2639⟩⟩,⟨⟨(R Z482 u12 12),Z3581,Z6885,(R Z482 u12 12)⟩,⟨Z1443,Z4350,Z1443,Z1443⟩,⟨Z2159,(R Z5098 u78 78),Z2159,Z2159⟩,⟨Z2784,Z6000,Z2784,Z2784⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3760,Z7103,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1590 93),Z4604,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2316 109),(R Z5317 u84 84),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2962,Z6228,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3101 u128 128),Z6560,(R u1 Z45 1)⟩,⟨Z1161,(R (R Z4080 u12 12) u76 76),Z7517,Z1161⟩,⟨Z1846,(R (R (R Z4946 u12 12) u76 76) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2520 113),Z5508,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z267,Z3395,(R (R Z6778 u64 64) u128 128),Z267⟩,⟨Z1354,Z4199,Z7735,Z1354⟩,⟨(R u103 Z2010 103),(R (R Z5016 u12 12) u76 76),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2677 u84 84),(R Z5773 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z534 u12 12),Z3632,Z6948,(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),Z4418,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2220,(R (R Z5158 u78 78) u106 106),Z2220,Z2220⟩,⟨(R u103 Z2819 103),Z6052,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z931 u84 84),Z3800,(R (R Z7162 u64 64) u128 128),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4671 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2333 45),(R Z5348 u84 84),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2994,Z6288,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3179 u64 64),Z6616,(R u1 Z92 1)⟩,⟨Z1186,(R (R Z4103 u12 12) u76 76),Z7547,Z1186⟩,⟨Z1862,(R (R Z4963 u12 12) u76 76),Z1862,Z1862⟩,⟨(R u113 Z2552 113),Z5580,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3464,Z6833,Z340⟩,⟨Z1383,Z4247,Z7770,Z1383⟩,⟨(R u8 Z2045 8),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2742,Z5803,Z2742,Z2742⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3668,Z6993,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z4494,Z1500,Z1500⟩,⟨Z2244,(R Z5193 u84 84),Z2244,Z2244⟩,⟨(R Z2863 u24 24),(R (R Z6100 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z980,Z3849,(R (R Z7247 u64 64) u128 128),Z980⟩,⟨Z1736,Z4716,Z1736,Z1736⟩,⟨(R u45 Z2395 45),(R Z5381 u84 84),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3021,Z6392,Z3021,Z3021⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3050,Z6494,(R u1 Z12 1)⟩,⟨Z1042,Z3885,Z7318,Z1042⟩,⟨Z1799,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1799,Z1799⟩,⟨(R u80 Z2470 80),Z5421,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u8 Z147 8),(R Z3260 u128 128),Z6668,(R u8 Z147 8)⟩,⟨(R u93 Z1286 93),(R Z4130 u78 78),(R (R Z7617 u64 64) u128 128),(R u93 Z1286 93)⟩,⟨Z1927,(R (R Z4985 u12 12) u76 76),Z1927,Z1927⟩,⟨(R u113 Z2603 113),Z5639,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3528,Z6861,(R u65 Z434 65)⟩,⟨Z1418,(R Z4298 u84 84),(R (R Z7826 u64 64) u128 128),Z1418⟩,⟨(R u109 Z2121 109),(R (R Z5074 u78 78) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2772,Z5964,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z813 80),Z3724,Z7085,(R u80 Z813 80)⟩,⟨(R u29 Z1556 29),Z4575,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5280,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u113 Z2928 113),Z6184,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3080,(R (R Z6530 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),(R (R Z4063 u12 12) u76 76),(R (R Z7397 u64 64) u128 128),(R Z1121 u24 24)⟩,⟨Z1830,(R (R Z4933 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z5476,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3337,Z6732,(R u65 Z233 65)⟩,⟨Z1332,(R Z4176 u78 78),Z7706,Z1332⟩,⟨Z1966,(R (R Z5002 u12 12) u76 76),Z1966,Z1966⟩,⟨Z2649,Z5713,Z2649,Z2649⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3589,Z6904,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1463 u76 76) u84 84),Z4366,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2198,(R Z5109 u78 78),Z2198,Z2198⟩,⟨Z2791,Z6012,Z2791,Z2791⟩⟩,⟨⟨Z883,Z3764,Z7120,Z883⟩,⟨(R u93 Z1594 93),Z4610,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2320 109),(R Z5323 u84 84),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2968,Z6242,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3105,(R (R Z6567 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R Z1171 u24 24),(R (R Z4085 u12 12) u76 76),(R (R Z7521 u64 64) u128 128),(R Z1171 u24 24)⟩,⟨Z1850,(R (R (R Z4950 u12 12) u76 76) u84 84),Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z5527,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3418,Z6797,(R (R Z295 u72 72) u78 78)⟩,⟨Z1358,Z4216,Z7742,Z1358⟩,⟨(R u103 Z2021 103),(R (R Z5020 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2682 49),Z5783,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,Z3639,Z6953,Z551⟩,⟨(R u93 Z1488 93),(R Z4442 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2225,(R (R Z5172 u78 78) u106 106),Z2225,Z2225⟩,⟨(R u103 Z2823 103),Z6064,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z936,Z3818,Z7204,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4680,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2337 45),(R Z5358 u84 84),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z2998 u106 106),Z6358,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3201,(R (R Z6626 u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1200,(R (R Z4107 u12 12) u76 76),(R (R Z7556 u64 64) u128 128),Z1200⟩,⟨Z1866,(R (R Z4967 u12 12) u76 76),Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z5596,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3489,Z6839,(R u103 Z344 103)⟩,⟨Z1395,Z4252,(R (R Z7781 u64 64) u128 128),Z1395⟩,⟨(R u8 Z2050 8),(R (R Z5044 u12 12) u76 76),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2748,(R Z5846 u106 106),Z2748,Z2748⟩⟩,⟨⟨(R Z692 u16 16),Z3675,Z7011,(R Z692 u16 16)⟩,⟨(R u29 Z1504 29),Z4506,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2250,(R (R Z5201 u84 84) u106 106),Z2250,Z2250⟩,⟨Z2867,Z6140,Z2867,Z2867⟩⟩,⟨⟨(R Z984 u84 84),Z3857,Z7251,(R Z984 u84 84)⟩,⟨Z1757,Z4724,Z1757,Z1757⟩,⟨(R u109 Z2411 109),(R Z5388 u84 84),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3029,Z6408,Z3029,Z3029⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3055,Z6502,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z3958,(R (R Z7352 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1818,(R (R (R Z4919 u12 12) u76 76) u78 78),Z1818,Z1818⟩,⟨(R Z2482 u128 128),Z5441,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z165 u12 12),Z3318,Z6680,(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),(R Z4146 u78 78),(R (R Z7631 u64 64) u128 128),(R u93 Z1299 93)⟩,⟨Z1937,(R (R Z4989 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z5652,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3540,(R (R Z6868 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1426,(R Z4310 u84 84),(R (R Z7841 u64 64) u128 128),Z1426⟩,⟨Z2145,(R (R Z5083 u78 78) u84 84),Z2145,Z2145⟩,⟨Z2776,Z5980,Z2776,Z2776⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z3735,Z7089,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1566 29),Z4587,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2303 45),Z5301,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2942,Z6200,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3087,Z6536,(R u1 Z37 1)⟩,⟨(R u88 Z1132 88),(R (R Z4068 u12 12) u76 76),Z7494,(R u88 Z1132 88)⟩,⟨Z1834,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R Z5493 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3351,(R (R Z6747 u64 64) u128 128),(R u8 Z250 8)⟩,⟨Z1343,(R Z4183 u78 78),Z7719,Z1343⟩,⟨Z1972,(R (R Z5007 u12 12) u76 76),Z1972,Z1972⟩,⟨Z2659,Z5739,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3596,Z6911,(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1469 29),Z4378,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2209,(R Z5123 u78 78),Z2209,Z2209⟩,⟨Z2802,Z6024,Z2802,Z2802⟩⟩,⟨⟨Z906,Z3771,(R (R Z7136 u64 64) u128 128),Z906⟩,⟨(R (R Z1628 u24 24) u64 64),Z4618,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2324 109),(R (R Z5333 u84 84) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2973,Z6256,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u45 (R u29 Z3125 29) 45),Z6584,(R u65 Z69 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z4094 u12 12) u76 76) u106 106),Z7526,(R u88 Z1177 88)⟩,⟨Z1854,(R (R Z4954 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2528 49),(R Z5566 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3452,Z6809,(R (R Z299 u72 72) u78 78)⟩,⟨Z1369,(R Z4228 u106 106),Z7748,Z1369⟩,⟨(R u103 Z2026 103),(R (R Z5025 u12 12) u76 76),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2713 113),Z5787,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3645,(R (R Z6958 u64 64) u128 128),Z557⟩,⟨(R u93 Z1492 93),Z4458,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2236,(R (R Z5177 u78 78) u106 106),Z2236,Z2236⟩,⟨(R u103 Z2832 103),Z6074,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z945,Z3825,Z7210,Z945⟩,⟨Z1712,Z4688,Z1712,Z1712⟩,⟨(R u109 Z2358 109),(R Z5369 u84 84),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3003,Z6366,Z3003,Z3003⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3207 u128 128),Z6636,(R u65 Z115 65)⟩,⟨(R u88 Z1242 88),(R (R Z4112 u12 12) u76 76),(R (R Z7566 u64 64) u128 128),(R u88 Z1242 88)⟩,⟨Z1870,(R (R (R Z4972 u12 12) u76 76) u106 106),Z1870,Z1870⟩,⟨Z2575,(R Z5610 u106 106),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z354 8),Z3496,Z6845,(R u8 Z354 8)⟩,⟨Z1403,(R Z4260 u84 84),(R (R Z7795 u64 64) u128 128),Z1403⟩,⟨(R u103 Z2059 103),(R (R Z5048 u12 12) u76 76),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2752,Z5853,Z2752,Z2752⟩⟩,⟨⟨Z696,Z3690,(R (R Z7026 u64 64) u128 128),Z696⟩,⟨(R u29 Z1508 29),Z4520,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2259,(R Z5206 u84 84),Z2259,Z2259⟩,⟨(R u88 Z2876 88),Z6152,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z991,Z3868,(R (R Z7271 u64 64) u128 128),Z991⟩,⟨(R Z1762 u106 106),Z4731,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 Z2421 109),(R (R Z5401 u84 84) u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3033,Z6416,Z3033,Z3033⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3062,Z6512,(R u65 Z24 65)⟩,⟨Z1091,(R (R (R Z4052 u12 12) u76 76) u78 78),(R (R Z7369 u64 64) u128 128),Z1091⟩,⟨Z1822,(R (R Z4923 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2493 49),Z5454,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3324,Z6696,(R (R Z191 u76 76) u84 84)⟩,⟨Z1310,(R Z4154 u78 78),Z7690,Z1310⟩,⟨Z1946,(R (R Z4993 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2617 113),Z5671,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z466,Z3566,(R (R Z6877 u64 64) u128 128),Z466⟩,⟨(R Z1437 u12 12),Z4334,(R (R Z7851 u64 64) u128 128),(R Z1437 u12 12)⟩,⟨Z2154,(R Z5089 u78 78),Z2154,Z2154⟩,⟨Z2780,Z5992,Z2780,Z2780⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3741,Z7099,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z4596 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2312 45),Z5306,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2952,Z6216,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3094,Z6548,(R u1 Z41 1)⟩,⟨(R u88 Z1137 88),(R (R Z4075 u12 12) u76 76),Z7512,(R u88 Z1137 88)⟩,⟨Z1838,(R (R (R Z4941 u12 12) u76 76) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2516 113),Z5499,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3359,Z6758,(R u8 Z260 8)⟩,⟨Z1349,(R Z4188 u78 78),(R (R Z7731 u64 64) u128 128),Z1349⟩,⟨Z1976,(R (R Z5011 u12 12) u76 76),Z1976,Z1976⟩,⟨Z2668,(R Z5768 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z529,Z3617,(R (R Z6916 u64 64) u128 128),Z529⟩,⟨(R u29 Z1473 29),Z4402,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2215,(R (R Z5141 u78 78) u106 106),Z2215,Z2215⟩,⟨(R Z2812 u39 39),Z6032,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z927,Z3794,Z7148,Z927⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z4660 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2329,(R Z5338 u84 84),Z2329,Z2329⟩,⟨Z2985,Z6276,Z2985,Z2985⟩⟩⟩,⟨⟨⟨Z88,(R u109 (R u93 Z3151 93) 109),(R (R Z6598 u64 64) u128 128),Z88⟩,⟨(R u88 Z1181 88),(R (R Z4098 u12 12) u76 76),Z7534,(R u88 Z1181 88)⟩,⟨Z1858,(R (R (R Z4959 u12 12) u76 76) u106 106),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z5575,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z305 8),Z3458,(R (R Z6817 u64 64) u128 128),(R u8 Z305 8)⟩,⟨Z1376,Z4238,(R (R Z7762 u64 64) u128 128),Z1376⟩,⟨Z2030,(R (R (R Z5036 u12 12) u76 76) u106 106),Z2030,Z2030⟩,⟨Z2731,(R Z5798 u106 106),Z2731,Z2731⟩⟩,⟨⟨(R Z561 u76 76),Z3652,(R (R Z6970 u64 64) u128 128),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z4474,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2240,(R Z5186 u78 78),Z2240,Z2240⟩,⟨Z2841,Z6084,Z2841,Z2841⟩⟩,⟨⟨Z959,Z3830,Z7239,Z959⟩,⟨Z1732,Z4708,Z1732,Z1732⟩,⟨(R u45 Z2383 45),(R Z5377 u84 84),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3011,Z6375,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3228,(R (R Z6649 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z4116 u12 12) u76 76),Z7583,(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R Z1894 u39 39),(R (R Z4976 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2579 49),Z5615,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3505,Z6849,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1409,(R Z4274 u84 84),(R (R Z7802 u64 64) u128 128),Z1409⟩,⟨Z2067,(R (R Z5052 u12 12) u76 76),Z2067,Z2067⟩,⟨Z2759,Z5865,Z2759,Z2759⟩⟩,⟨⟨(R Z745 u16 16),Z3708,Z7045,(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),Z4542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2273,Z5223,Z2273,Z2273⟩,⟨(R u88 Z2885 88),Z6164,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z998,Z3876,Z7307,Z998⟩,⟨(R Z1786 u39 39),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2435,(R Z5407 u84 84),Z2435,Z2435⟩,⟨Z3038,Z6424,Z3038,Z3038⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38546 ok38546)
