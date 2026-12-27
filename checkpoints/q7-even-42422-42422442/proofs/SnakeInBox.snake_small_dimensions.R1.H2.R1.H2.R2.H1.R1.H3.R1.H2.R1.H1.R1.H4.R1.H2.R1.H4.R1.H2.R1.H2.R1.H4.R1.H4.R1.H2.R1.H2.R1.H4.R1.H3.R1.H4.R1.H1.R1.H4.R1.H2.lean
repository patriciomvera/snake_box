import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s38324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 9076770943156391444500) (lf 57349)) (node (lf 95119232770189) (lf 900827139401121836) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 9297978762848117375020) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038111) (lf 1130537658029604902) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3457325) (lf 7305793448880598712356) (lf 13624270987)) (node (lf 3691421747) (lf 1135012670153392192) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 9371954891426951331886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944167) (lf 891789701160681484) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691175955) (lf 3490135) (lf 9076843027138708570180) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 819749693805658128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309182611) (lf 7896125303430559924288) (lf 16309182611) (lf 16309182611)) (node (lf 1648386740300103726) (lf 1044931879700856880) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 1351717) (lf 3244417) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 7379481342685233922078) (lf 4228243487) (lf 4228243487)) (node (lf 5973385289) (lf 114358336749595) (lf 5973385289) (lf 5973385289)) (node (lf 69826975162455) (lf 6789194529629104635916) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7231871356900223533078) (lf 1597579)) (node (lf 26941189349415) (lf 963865983540813870) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101532535098123534404) (lf 9298077842039919706156) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 876645) (lf 1130522266074546232) (lf 876645) (lf 876645))) (node (node (lf 25839664226311) (lf 3424567) (lf 9002947946860493013028) (lf 25839664226311)) (node (lf 31339638464533) (lf 954875276826345539) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 8265042163909842763828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911015) (lf 1098956383531728910) (lf 16040911015) (lf 16040911015))) (node (node (lf 963857191810515078) (lf 3539297) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 532537) (lf 864790088797028368) (lf 532537) (lf 532537)) (node (lf 119311307415701) (lf 9298077857433082495048) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040960233) (lf 972885280779075652) (lf 16040960233) (lf 16040960233))) (node (node (lf 3154436103) (lf 116559171977232) (lf 3154436103) (lf 3154436103)) (node (lf 4362592305) (lf 7822239229252087496734) (lf 4362592305) (lf 4362592305)) (node (lf 1007709) (lf 1130500272888872972) (lf 1007709) (lf 1007709)) (node (lf 140204310421687) (lf 6125057700878335901710) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3440913) (lf 8560226081394077073430) (lf 13221601413)) (node (lf 97318524477583) (lf 1008913530995081268) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 9371756733043346669614) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 972886377069330459) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854093) (lf 3227973) (lf 8560081975002093977638) (lf 26939175854093)) (node (lf 103915996881045) (lf 1008923970718318659) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071971074081079438) (lf 7379562420672666271798) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040960235) (lf 891795198718820374) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220749) (lf 3244399) (lf 1220749) (lf 1220749)) (node (lf 2056381) (lf 918839882200645648) (lf 2056381) (lf 2056381)) (node (lf 65426780905495) (lf 8265105227498765598796) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1071971069651173456) (lf 7986913395) (lf 7986913395))) (node (node (lf 7046832167) (lf 783715955963707422) (lf 7046832167) (lf 7046832167)) (node (lf 1613893) (lf 9371846796239801221150) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 1130500273425743892) (lf 2056403) (lf 2056403)) (node (lf 135256306679992) (lf 7674638246268285353998) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 7674638258362913259556) (lf 11208351879)) (node (lf 3288719405) (lf 1135007172595253302) (lf 3288719405) (lf 3288719405)) (node (lf 1925323) (lf 8265042160611307880494) (lf 1925323) (lf 1925323)) (node (lf 7315693637) (lf 1130537661385048152) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3457357) (lf 9076734929752535203888) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1144052854756982908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101206733) (lf 8265096208204882935862) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639725) (lf 792724803009511462) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14966579343) (lf 3309943) (lf 14966579343) (lf 14966579343)) (node (lf 1581245) (lf 1008922871206674448) (lf 1581245) (lf 1581245)) (node (lf 135804116066455) (lf 138002668584987) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549875) (lf 6051207673089068548108) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745452171) (lf 963859941058854942) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 7084333445201925619756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810645) (lf 1130500274499485732) (lf 1810645) (lf 1810645)) (node (lf 8389501021) (lf 7231862348601457147924) (lf 8389501021) (lf 8389501021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 6789140491931134230550) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 1135001675037114412) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646665) (lf 7822284272944942678060) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 1130504673351368752) (lf 1843297) (lf 1843297))) (node (node (lf 24740152582149) (lf 3457327) (lf 8707745998485074772004) (lf 24740152582149)) (node (lf 7717969971) (lf 1144019866924638272) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323589) (lf 7527091336166825705524) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986864231) (lf 1062926487001071628) (lf 7986864231) (lf 7986864231))) (node (node (lf 3691175943) (lf 3277145) (lf 8560262136579375169606) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 963864884028997648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040943791) (lf 1107982274484158512) (lf 16040943791) (lf 16040943791))) (node (node (lf 88255274414894044026257412) (lf 94568939094032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 8264925058224903012382) (lf 12953575599) (lf 12953575599)) (node (lf 119311441764553) (lf 138003205914712) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798732086116386258998) (lf 8707691942095406694412) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1089541) (lf 3514795) (lf 9076545764274534137878) (lf 1089541)) (node (lf 61026184060943) (lf 1135002774548742190) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 9298113870836938735660) (lf 128106595147973) (lf 128106595147973)) (node (lf 876647) (lf 1130538758749208632) (lf 876647) (lf 876647))) (node (node (lf 9961376916589078724614) (lf 3391803) (lf 8781623046772594769956) (lf 9961376916589078724614)) (node (lf 93089501971846011145191444) (lf 1135019264605519939) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14966988999) (lf 8265060178308352278580) (lf 14966988999) (lf 14966988999)) (node (lf 9076870068535266164902) (lf 891794099207192596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 3309923) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 963869282075574288) (lf 12953526453) (lf 12953526453)) (node (lf 9003002018649834406084) (lf 9298113886230101524552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040927409) (lf 1098986070345678916) (lf 16040927409) (lf 16040927409))) (node (node (lf 127005875364007) (lf 117660831105040) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575601) (lf 9371765731446508404766) (lf 12953575601) (lf 12953575601)) (node (lf 680011) (lf 1130522263121756172) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 7305649321597894688782) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3391763) (lf 9076861016248450646038) (lf 1105927)) (node (lf 96218744414351) (lf 1144021519816441908) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906121) (lf 9297978763947629002798) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990891) (lf 1130534361642156102) (lf 1990891) (lf 1990891))) (node (node (lf 1225005488064806924) (lf 3211591) (lf 8560226090190170095654) (lf 1225005488064806924)) (node (lf 9002857885867424759956) (lf 1135024766928781398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1712209) (lf 9371810780636921724982) (lf 1712209) (lf 1712209)) (node (lf 9224444023324234301610) (lf 1062931984559210518) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1810573) (lf 3342703) (lf 1810573) (lf 1810573)) (node (lf 1466539) (lf 1135012667535654928) (lf 1466539) (lf 1466539)) (node (lf 103367511432038389123694614) (lf 9371954907919625748556) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662515) (lf 1062968268442927192) (lf 16443662515) (lf 16443662515))) (node (node (lf 7046897701) (lf 819744752982736926) (lf 7046897701) (lf 7046897701)) (node (lf 97926681079912863791333380) (lf 9298077834343338311710) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321749) (lf 1130522263658627092) (lf 6510321749) (lf 6510321749)) (node (lf 134155989614776) (lf 8560117990604973473806) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 8781442902787499622436) (lf 13356032135)) (node (lf 3288719377) (lf 1144014369366499382) (lf 3288719377) (lf 3288719377)) (node (lf 44535388921869) (lf 7896125293534955274286) (lf 44535388921869) (lf 44535388921869)) (node (lf 6778560549) (lf 1130537662458789992) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704425491) (lf 3211601) (lf 7305793459875714990136) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 810734797835190288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843409) (lf 9298122883533751631926) (lf 1843409) (lf 1843409)) (node (lf 16980484301) (lf 936839991085629478) (lf 16980484301) (lf 16980484301))) (node (node (lf 1843359) (lf 3375485) (lf 1843359) (lf 1843359)) (node (lf 16980091061) (lf 1135024762163740688) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 137998776729622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 6789140486433576091660) (lf 16980549861) (lf 16980549861))) (node (node (lf 26941055131685) (lf 1008893184392585246) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172895966150788) (lf 9297942734051098345516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 1139548161054703836) (lf 8560027921910960783380) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 8389402689) (lf 7969732112650693017622) (lf 1335429)) (node (lf 130303739076749) (lf 810743601377476654) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852103) (lf 9371810775139363586092) (lf 48933703852103) (lf 48933703852103)) (node (lf 12986944728738600517712) (lf 1130522265537675312) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11610988683) (lf 3375413) (lf 7969885242734605287460) (lf 11610988683)) (node (lf 16308936883) (lf 963880277192015939) (lf 16308936883) (lf 16308936883)) (node (lf 130306960629957) (lf 7379562419573154644020) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798631) (lf 747675612596191246) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 3490139) (lf 9002983999846767853648) (lf 100615985488019)) (node (lf 3825655861) (lf 864786790262095888) (lf 3825655861) (lf 3825655861)) (node (lf 102762089264516544363790356) (lf 8265105220901695832128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089199) (lf 972878683709308984) (lf 2089199) (lf 2089199))) (node (node (lf 125906229436549) (lf 100060054863888) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819292319) (lf 7527082316872943042590) (lf 12819292319) (lf 12819292319)) (node (lf 123709622493385) (lf 138004548092012) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577880279) (lf 9076861010750892507148) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 9076590800270807924758) (lf 2483200005)) (node (lf 91276186993368266130636814) (lf 1144009971319988270) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 9371909854331165917228) (lf 128107668906183) (lf 128107668906183)) (node (lf 942187) (lf 972885277557686299) (lf 942187) (lf 942187))) (node (node (lf 96217938911371) (lf 3408193) (lf 9003056033251550101540) (lf 96217938911371)) (node (lf 101716973740197) (lf 963886874261880899) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040681671) (lf 9298113875234985246772) (lf 16040681671) (lf 16040681671)) (node (lf 1908967) (lf 1062930885047582740) (lf 1908967) (lf 1908967))) (node (node (lf 5973155861) (lf 3228009) (lf 5973155861) (lf 5973155861)) (node (lf 516147) (lf 864791188308672528) (lf 516147) (lf 516147)) (node (lf 9003002017000365523092) (lf 9371909869724328706120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 15906513073) (lf 1044943974328762438) (lf 15906513073) (lf 15906513073))) (node (node (lf 1035927981531652258) (lf 138549404860432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565315) (lf 7896071241543333707806) (lf 565315) (lf 565315)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 16577798361) (lf 8707601871202370748430) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 2617434119) (lf 3473689) (lf 7305658340891777351716) (lf 2617434119)) (node (lf 131403384938639) (lf 918834384642531382) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262138234951729288) (lf 7822284274044454305838) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990819) (lf 1130531063778312272) (lf 1990819) (lf 1990819))) (node (node (lf 1225023082331250700) (lf 3342663) (lf 8560118009296671146032) (lf 1225023082331250700)) (node (lf 1499191) (lf 1135030259721961507) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 8265042165009354391606) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429788191944845590604) (lf 792723703497883684) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10551816850382935736334) (lf 3228021) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 1135017065582231568) (lf 4362575925) (lf 4362575925)) (node (lf 122610110881991) (lf 9371909876321398472788) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 1062977064535949416) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1333122668064800806) (lf 864777994370547742) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 112713432342661) (lf 9298113863140357341214) (lf 112713432342661) (lf 112713432342661)) (node (lf 8389369941) (lf 1130494776001740822) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 6493929535256949604372) (lf 2072827) (lf 2072827)))) (node (node (node (lf 109960357789828) (lf 3309863) (lf 7305739405685070168100) (lf 109960357789828)) (node (lf 35737416605713) (lf 918839882200670272) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162573) (lf 7896161322331974303790) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443613413) (lf 639588122027474956) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283283) (lf 3424597) (lf 7674737355146901635140) (lf 117110136283283)) (node (lf 101717107859607) (lf 918821190502694928) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 9372080996614564446262) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1071947979906990118) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 303139) (lf 3473789) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 1144052852273938448) (lf 1564735) (lf 1564735)) (node (lf 53332287348821) (lf 138000521560112) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 8560027917512914272268) (lf 16443547829) (lf 16443547829))) (node (node (lf 59926403915789) (lf 1135014319085289502) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 7896017206044386557996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8523604055) (lf 828753594659684379) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 6494001592850987663380) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 9002749780780306956310) (lf 1335431)) (node (lf 8707709976289488486540) (lf 900827139535339566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 9371846803936382615596) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305041) (lf 1130538758212337712) (lf 15101305041) (lf 15101305041))) (node (node (lf 13758734477) (lf 3506485) (lf 9076689887159191650340) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 1135017065582231619) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 8265006135112823734324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257863) (lf 936826796946096142) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 3408225) (lf 9076861052532334362712) (lf 118208171532423)) (node (lf 466999) (lf 1008901980485435408) (lf 466999) (lf 466999)) (node (lf 102762974726248130400518164) (lf 9371954901322555981888) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114718439) (lf 1098979473275912248) (lf 17114718439) (lf 17114718439))) (node (node (lf 1026919682161262724) (lf 109964249595920) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325151) (lf 9371756724247253647390) (lf 17114325151) (lf 17114325151)) (node (lf 1008925627905638600) (lf 1130481581190922252) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17114783927) (lf 6051207674188580175886) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11074084997) (lf 3293455) (lf 8781478923887937257494) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 900827139937992756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 7084360467899201519662) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581))) (node (node (lf 10671480967) (lf 3522881) (lf 6789194543922755797030) (lf 10671480967)) (node (lf 134702859493557) (lf 1135023662652096579) (lf 134702859493557) (lf 134702859493557)) (node (lf 14966907023) (lf 9371909858729212428340) (lf 14966907023) (lf 14966907023)) (node (lf 15638241481) (lf 747680010642702358) (lf 15638241481) (lf 15638241481))) (node (node (lf 153937533927446) (lf 3260781) (lf 153937533927446) (lf 153937533927446)) (node (lf 94905178124558540946620442) (lf 1008906378532012048) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 48934106488855) (lf 7896161338824648720460) (lf 48934106488855) (lf 48934106488855)) (node (lf 1071986469257216176) (lf 1107994369112064070) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3288653861) (lf 139646432993296) (lf 3288653861) (lf 3288653861)) (node (lf 1614019) (lf 7822320294045380313118) (lf 1614019) (lf 1614019)) (node (lf 1827027) (lf 1130533258372415502) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 6494001589552452780046) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 8707610890496253411364) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 963877534855512118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12175328511995280900106) (lf 9371810776238875213870) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7852597349) (lf 1130538760359821392) (lf 7852597349) (lf 7852597349))) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 7969876242132420296752) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 1144037459110920227) (lf 65424767508503) (lf 65424767508503)) (node (lf 1513262256791060496) (lf 7896125297933001785398) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16980484331) (lf 936838891574001700) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546511) (lf 3211639) (lf 10671546511) (lf 10671546511)) (node (lf 8389107765) (lf 1008918473160097808) (lf 8389107765) (lf 8389107765)) (node (lf 135804250415255) (lf 9298167937122211463254) (lf 135804250415255) (lf 135804250415255)) (node (lf 13724936101522781798452) (lf 1108015259832991852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7181033515) (lf 900827138461597726) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 9371909846634584522782) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980386013) (lf 1130517865746268182) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 8559964871516177481748) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3457321) (lf 8707691955289546227748) (lf 1006739467)) (node (lf 12953460911) (lf 963877535526600768) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 8265105211006091182126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 747674513084563468) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283269) (lf 3359063) (lf 8560262135479863541828) (lf 117110136283269)) (node (lf 135801968418983) (lf 1134993975837704208) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309199059) (lf 8265042170506912530496) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 882802293115224112) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1351843) (lf 3441023) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7895981169550786134046) (lf 8523358271) (lf 8523358271)) (node (lf 6510288983) (lf 107761267335236) (lf 6510288983) (lf 6510288983)) (node (lf 134705544077493) (lf 9076536751577721241612) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 90673421238059478307651596) (lf 783720904101576748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503794375) (lf 7084369473998944649260) (lf 15503794375) (lf 15503794375)) (node (lf 1843423) (lf 1130522264866586662) (lf 1843423) (lf 1843423)) (node (lf 8523735135) (lf 7305793440084505690132) (lf 8523735135) (lf 8523735135)))))) (node (node (node (node (node (lf 90117) (lf 1148555360443678910) (lf 9076861015148939018260) (lf 90117)) (node (lf 130303739125925) (lf 1008900885470511148) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503909063) (lf 9371765739143089799212) (lf 15503909063) (lf 15503909063)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183))) (node (node (lf 909820592747806859) (lf 3506477) (lf 7674728330355460833316) (lf 909820592747806859)) (node (lf 3557187603) (lf 1135012667535679552) (lf 3557187603) (lf 3557187603)) (node (lf 114912724082885) (lf 9372080992216517935150) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986815079) (lf 936825697434468364) (lf 7986815079) (lf 7986815079))) (node (node (lf 5838659603) (lf 3539287) (lf 9076861041537218084932) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 864785690750451728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929188018558074372242) (lf 8265060184905422045248) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1648386740300070958) (lf 1062946278210371632) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 3557138469) (lf 3277185) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 7527055295275178770462) (lf 8523341871) (lf 8523341871)) (node (lf 6510288969) (lf 114358337101904) (lf 6510288969) (lf 6510288969)) (node (lf 69826975031351) (lf 7674638245168773726220) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 3326211) (lf 7674593214670058078230) (lf 1335443)) (node (lf 26941189349391) (lf 1008901984982138926) (lf 26941189349391) (lf 26941189349391)) (node (lf 12101532535098593321028) (lf 9371864818334892130348) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181))) (node (node (lf 25840603766799) (lf 3506487) (lf 9076734923155465437220) (lf 25840603766799)) (node (lf 64325255864357) (lf 963882476215304259) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 9298059832039456702516) (lf 14027415751) (lf 14027415751)) (node (lf 16577781959) (lf 792714907404861460) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870386419851410) (lf 3162467) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288719541) (lf 900818886352863248) (lf 106115288719541) (lf 106115288719541)) (node (lf 134704738771093) (lf 9371864833728054919240) (lf 134704738771093) (lf 134704738771093)) (node (lf 16040960209) (lf 1044942874817134660) (lf 16040960209) (lf 16040960209))) (node (node (lf 6912598055) (lf 116553870237712) (lf 6912598055) (lf 6912598055)) (node (lf 4362543153) (lf 7896026205547059920926) (lf 4362543153) (lf 4362543153)) (node (lf 761883) (lf 828739301008433164) (lf 761883) (lf 761883)) (node (lf 140204310323383) (lf 6493992582353198022670) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 9002983967960930648086) (lf 11074183301)) (node (lf 131403519221927) (lf 1135006073083625524) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 7379517380278345973806) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3260741) (lf 9076590809066900946982) (lf 44531361898509)) (node (lf 134702322458773) (lf 1008923977362178134) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978771065159822) (lf 7527136373262611120182) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906726091) (lf 936831194992607254) (lf 15906726091) (lf 15906726091))) (node (node (lf 1548437) (lf 3260783) (lf 1548437) (lf 1548437)) (node (lf 1564851) (lf 954868679756480528) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151174) (lf 9298122895628379537484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896947) (lf 1098992667415445584) (lf 7986896947) (lf 7986896947))) (node (node (lf 7046897703) (lf 783713201077731358) (lf 7046897703) (lf 7046897703)) (node (lf 46734412161093) (lf 7822338308443889827870) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056395) (lf 1130504671472320532) (lf 2056395) (lf 2056395)) (node (lf 135256306548920) (lf 8560081961807954444302) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 7969786163542802956324) (lf 13355835527)) (node (lf 35737416622125) (lf 1135007169977540662) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663115) (lf 9298059828740921819182) (lf 1663115) (lf 1663115)) (node (lf 7315693605) (lf 1130538760896692312) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161207443) (lf 3490125) (lf 9002983982254581809200) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1144052852273938499) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712333) (lf 9298113876334496874550) (lf 1712333) (lf 1712333)) (node (lf 16980484325) (lf 828753600028540966) (lf 16980484325) (lf 16980484325))) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (node (lf 16980123837) (lf 1135023662652096528) (lf 16980123837) (lf 16980123837)) (node (lf 9076798002144061571270) (lf 137998105640972) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443662549) (lf 7674521151578461880332) (lf 16443662549) (lf 16443662549))) (node (node (lf 15772016811) (lf 963857187447791646) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 7527055302971760164908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 1130504672546062372) (lf 16980353229) (lf 16980353229)) (node (lf 68727329366077) (lf 7305649324896429572116) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 8523849825) (lf 7231862349700968775702) (lf 1106053)) (node (lf 130304812916909) (lf 1135014320024813612) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 7896071249239915102252) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510321753) (lf 1130511270421233712) (lf 6510321753) (lf 6510321753))) (node (node (lf 42334217707533) (lf 3506479) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 1144021520621748288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 8264961099116549947444) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927751) (lf 666610819303374862) (lf 7449927751) (lf 7449927751))) (node (node (lf 5838659591) (lf 3359067) (lf 8707836089169320017990) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 1008900880973791248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718439) (lf 882806691161735224) (lf 17114718439) (lf 17114718439))) (node (node (lf 99517413499013) (lf 95668450738192) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 9297942726354516951070) (lf 12953575583) (lf 12953575583)) (node (lf 14564384981) (lf 127552476479515) (lf 14564384981) (lf 14564384981)) (node (lf 13798700558169410289718) (lf 7969876222341210996748) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 6789194535126662774806) (lf 1409392645)) (node (lf 25841409253391) (lf 1135002771931029550) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 9371900847131911159852) (lf 110514274869385) (lf 110514274869385)) (node (lf 942183) (lf 891820483057057819) (lf 942183) (lf 942183))) (node (node (lf 9961448974183116652550) (lf 3506491) (lf 9076770951952484466724) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1135019269370642508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16040730823) (lf 9298077846437966217268) (lf 16040730823) (lf 16040730823)) (node (lf 1908841) (lf 936830095480979476) (lf 1908841) (lf 1908841))) (node (node (lf 3825393685) (lf 3342691) (lf 3825393685) (lf 3825393685)) (node (lf 105565532897460) (lf 1008905279020367888) (lf 105565532897460) (lf 105565532897460)) (node (lf 8117540287063797563540) (lf 9371900862525073948744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16040730801) (lf 1107993269600436292) (lf 16040730801) (lf 16040730801))) (node (node (lf 127005338427527) (lf 123156241842192) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953559217) (lf 7379562407478526738462) (lf 12953559217) (lf 12953559217)) (node (lf 679963) (lf 1130531059214909452) (lf 679963) (lf 679963)) (node (lf 16577896681) (lf 7674584203072756809742) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3375385) (lf 6494001601647080685604) (lf 1543626759)) (node (lf 131403384971431) (lf 864791194952532022) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443769540) (lf 9371765740242601426990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925315) (lf 1130537660177088582) (lf 1925315) (lf 1925315))) (node (node (lf 1225023080250851340) (lf 3227975) (lf 9076861025044543668262) (lf 1225023080250851340)) (node (lf 9002839869819446395028) (lf 1144031964036055126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 7527172402059630149686) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 1098960781578240022) (lf 1941613) (lf 1941613))) (node (node (lf 14832279693) (lf 3482023) (lf 14832279693) (lf 14832279693)) (node (lf 2056371) (lf 1144019866924613648) (lf 2056371) (lf 2056371)) (node (lf 119311441748167) (lf 9372081008709192351820) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 1071975467697684568) (lf 16577880275) (lf 16577880275))) (node (node (lf 7046897713) (lf 819741998096760862) (lf 7046897713) (lf 7046897713)) (node (lf 97926681115941660810297348) (lf 9371864810638310735902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321741) (lf 1130531059751780372) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 7674728318260832927758) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9195012228) (lf 3162407) (lf 9002803831672416895012) (lf 9195012228)) (node (lf 35737416622097) (lf 1144021519950659638) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551710789) (lf 8265060175009817395246) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906709733) (lf 1130538761970434152) (lf 15906709733) (lf 15906709733))) (node (node (lf 5704687637) (lf 3244369) (lf 8707746009480191049784) (lf 5704687637)) (node (lf 101717107957927) (lf 819741997224149008) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 9371909859828724056118) (lf 14027432137) (lf 14027432137)) (node (lf 16980484269) (lf 972868788104658982) (lf 16980484269) (lf 16980484269))) (node (node (lf 15101075615) (lf 3391869) (lf 15101075615) (lf 15101075615)) (node (lf 1548461) (lf 1144031961552699408) (lf 1548461) (lf 1548461)) (node (lf 9076798002144061472918) (lf 137999716253732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 7231862344203410636812) (lf 16980549845) (lf 16980549845))) (node (node (lf 26941055082509) (lf 1008913529518686238) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703804) (lf 8707601874500905631764) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1597573) (lf 211114689265760) (lf 8560027923010472411158) (lf 1597573)) (node (lf 6936768500368374268044) (lf 819750800632234030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874311) (lf 7896107278036934131756) (lf 57729796874311) (lf 57729796874311)) (node (lf 15101321433) (lf 1130531061630828592) (lf 15101321433) (lf 15101321433))) (node (node (lf 13758472331) (lf 3391797) (lf 8560181053094384680996) (lf 13758472331)) (node (lf 12282388627) (lf 1008916274136809539) (lf 12282388627) (lf 12282388627)) (node (lf 121509793800333) (lf 7527136372163099492404) (lf 121509793800333) (lf 121509793800333)) (node (lf 6912794663) (lf 792711608869978126) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 3539291) (lf 9076843033735778336848) (lf 118208171532435)) (node (lf 3825655861) (lf 900815587817930768) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 9298122889031309770816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718383) (lf 1044936277747367992) (lf 17114718383) (lf 17114718383))) (node (node (lf 810742502000967812) (lf 105564055535632) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 7896017198347805163550) (lf 17114325175) (lf 17114325175)) (node (lf 15101272277) (lf 138004682309742) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 5534689832924518449166) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630683653) (lf 3162383) (lf 7231952421693516349462) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 1144021519413788718) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 9298167914032467279916) (lf 119310502125705) (lf 119310502125705)) (node (lf 876611) (lf 1130522266879852612) (lf 876611) (lf 876611))) (node (node (lf 10671480971) (lf 3440961) (lf 9076843009546522525732) (lf 10671480971)) (node (lf 99517816152213) (lf 963886881576763476) (lf 99517816152213) (lf 99517816152213)) (node (lf 13624729743) (lf 9371900851529957670964) (lf 13624729743) (lf 13624729743)) (node (lf 15638257865) (lf 1098959682066612244) (lf 15638257865) (lf 15638257865))) (node (node (lf 153935386165268) (lf 3309929) (lf 153935386165268) (lf 153935386165268)) (node (lf 516139) (lf 918834384642424848) (lf 516139) (lf 516139)) (node (lf 9003002018649834291348) (lf 9298167929425630068808) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 15638077617) (lf 1062958372838277190) (lf 15638077617) (lf 15638077617))) (node (node (lf 1035923583015338118) (lf 138546787147792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 581699) (lf 8265006123018195828766) (lf 581699) (lf 581699)) (node (lf 1810643) (lf 1130517865209397262) (lf 1810643) (lf 1810643)) (node (lf 16577798329) (lf 8781388847497343172622) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3490073) (lf 7674593222366639472676) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 954863182198366262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 7896071250339426730030) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8929278100447367282850) (lf 1130533262801600592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1204243) (lf 3375433) (lf 8707691961886615994416) (lf 1204243)) (node (lf 31339772796967) (lf 1135030262339436640) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513262256791060552) (lf 9298059833138968330294) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13429788191944845590572) (lf 828752500516913188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10551960965571011592206) (lf 3277173) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 1144024264971190288) (lf 4362575917) (lf 4362575917)) (node (lf 122610110881943) (lf 9298167936022699835476) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 1071984263790706792) (lf 2007157) (lf 2007157))) (node (node (lf 1333122668064800804) (lf 878307491057238046) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 125908377215173) (lf 9371900839435329765406) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369933) (lf 1130504671606538262) (lf 8389369933) (lf 8389369933)) (node (lf 2089211) (lf 7305586274501646270484) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13422895238) (lf 3326247) (lf 7674674287159932289060) (lf 13422895238)) (node (lf 4362477585) (lf 954868685058244672) (lf 4362477585) (lf 4362477585)) (node (lf 59929625468997) (lf 8265096203806836424750) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906676933) (lf 666609719791747084) (lf 15906676933) (lf 15906676933))) (node (node (lf 12147925125) (lf 3473749) (lf 7969885260326791331908) (lf 12147925125)) (node (lf 135802102669479) (lf 954849988058529808) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 7527172407557188288576) (lf 5839167571) (lf 5839167571)) (node (lf 139104127393965) (lf 1098969577671262246) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 319523) (lf 3539325) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 6641602572536254922782) (lf 4362592311) (lf 4362592311)) (node (lf 48934106603593) (lf 101164197019675) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443416757) (lf 8707601870102859120652) (lf 16443416757) (lf 16443416757))) (node (node (lf 90671650296583557193433100) (lf 1144003926154002462) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821732469624815622) (lf 8264952087519248678956) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6376054815) (lf 1130511269750145062) (lf 6376054815) (lf 6376054815)) (node (lf 2089087) (lf 7674638249566820237332) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 9076536757075279380502) (lf 1597575)) (node (lf 8707709974640019669132) (lf 954858789453594670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745221) (lf 7822338316140471222316) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101272273) (lf 1130511270958104632) (lf 15101272273) (lf 15101272273))) (node (node (lf 918828891447050372) (lf 3522869) (lf 7969930278730879074340) (lf 918828891447050372)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 9298023803242437673012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257831) (lf 972855593965125646) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 3440993) (lf 9076861061328427384936) (lf 118209782210711)) (node (lf 4362543157) (lf 1135002771930857488) (lf 4362543157) (lf 4362543157)) (node (lf 119311307530437) (lf 9372081002112122585152) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 1107986672530669624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8412526040113556504708) (lf 112155286593552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 7084369466302363254814) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778333) (lf 1130484879725854732) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221568645) (lf 3326223) (lf 7674728322658879438870) (lf 13221568645)) (node (lf 97318524510375) (lf 918833285130903604) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 7527082325669036064814) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990885) (lf 1130537660042870852) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3547567) (lf 7231916401692590342182) (lf 11745222791)) (node (lf 101716973625493) (lf 1135023667417153620) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040648847) (lf 9298167918430513791028) (lf 16040648847) (lf 16040648847)) (node (lf 1908937) (lf 792716006916489238) (lf 1908937) (lf 1908937))) (node (node (lf 153937533927444) (lf 3309933) (lf 153937533927444) (lf 153937533927444)) (node (lf 1564861) (lf 1135007169977434128) (lf 1564861) (lf 1564861)) (node (lf 65426915254295) (lf 8265096220299510841420) (lf 65426915254295) (lf 65426915254295)) (node (lf 130857723101360) (lf 972891877848842320) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 3825524773) (lf 139651063988240) (lf 3825524773) (lf 3825524773)) (node (lf 1630403) (lf 7896107270340352737310) (lf 1630403) (lf 1630403)) (node (lf 1827019) (lf 675621316220600340) (lf 1827019) (lf 1827019)) (node (lf 16443449529) (lf 6789149494732342476814) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 6789194542823244169252) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 1008906383028650038) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679563) (lf 7527172397661583638574) (lf 1679563) (lf 1679563)) (node (lf 7047258181) (lf 1130531064315183192) (lf 7047258181) (lf 7047258181))) (node (node (lf 10134659219) (lf 3375437) (lf 7969885249331675054128) (lf 10134659219)) (node (lf 30239992635415) (lf 1144037461594194016) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513262256791027728) (lf 8265060179407863906358) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906726093) (lf 972867688593031204) (lf 15906726093) (lf 15906726093))) (node (node (lf 12819095703) (lf 3228023) (lf 12819095703) (lf 12819095703)) (node (lf 8389107757) (lf 1135019264605519888) (lf 8389107757) (lf 8389107757)) (node (lf 135804116164807) (lf 9371954913417183887446) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781667380) (lf 6051171644292049518604) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 11745468587) (lf 918821190502998046) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 9298167906335885885470) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 1130522263792844822) (lf 1843421) (lf 1843421)) (node (lf 8389566573) (lf 6125057704176870785044) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 9597722763) (lf 3375405) (lf 8781478931584518651940) (lf 9597722763)) (node (lf 12953460909) (lf 1008911880586788928) (lf 12953460909) (lf 12953460909)) (node (lf 100344827885064449117683724) (lf 9298122879135705120814) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 792710509358350348) (lf 15369543845) (lf 15369543845))) (node (node (lf 954862087049461892) (lf 3408215) (lf 8781623064364780814404) (lf 954862087049461892)) (node (lf 105015642742935) (lf 1144001175226662928) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 9298059838636526469184) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 891809492369981488) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1368227) (lf 3506559) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 8264916051025648255006) (lf 4228309039) (lf 4228309039)) (node (lf 5973401673) (lf 138001863737412) (lf 5973401673) (lf 5973401673)) (node (lf 9298262528114529304756) (lf 6494001588452941152268) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 90673421238059478307602444) (lf 878297596391964716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512007) (lf 7527091331768779194412) (lf 13490512007) (lf 13490512007)) (node (lf 17114603743) (lf 1130531060959739942) (lf 17114603743) (lf 17114603743)) (node (lf 69826975227999) (lf 7969876226739257507860) (lf 69826975227999) (lf 69826975227999)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443547838) (lf 6125057705276382412822) (lf 286725)) (node (lf 130303739125901) (lf 1008900880973979692) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430036103) (lf 7379562415175108132908) (lf 14430036103) (lf 14430036103)) (node (lf 1826975) (lf 828759092217905179) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3359023) (lf 7969876235535350530084) (lf 1155085)) (node (lf 7717953587) (lf 1135014321366990912) (lf 7717953587) (lf 7717953587)) (node (lf 130305886871749) (lf 7084369478396991160372) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 972854494453497868) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691241495) (lf 3178841) (lf 8560226107782356140102) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 918828887084204048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 9298077853035035983936) (lf 1744981) (lf 1744981)) (node (lf 17114718443) (lf 1071953477465129008) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020201989) (lf 89620801110032) (lf 3020201989) (lf 3020201989)) (node (lf 8523341855) (lf 7822203200455068467230) (lf 8523341855) (lf 8523341855)) (node (lf 12691792317210438565960) (lf 138002669043792) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13798732086116386390102) (lf 8560081960708442816524) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7969741119849947774998) (lf 1597587)) (node (lf 26941189316623) (lf 1008901980485607470) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 7896161321232462676012) (lf 114912455614661) (lf 114912455614661)) (node (lf 827459) (lf 1130534360702631992) (lf 827459) (lf 827459))) (node (node (lf 25840603750411) (lf 3522871) (lf 8560262117887677497380) (lf 25840603750411)) (node (lf 64325255864341) (lf 1008918473160097827) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730827) (lf 9371846808334429126708) (lf 16040730827) (lf 16040730827)) (node (lf 16577781927) (lf 828743704423890964) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870385950048390) (lf 3195235) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 918833285130780688) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 7896161336625625464904) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040960177) (lf 1062957273326649412) (lf 16040960177) (lf 16040960177))) (node (node (lf 88859811120685952352403462) (lf 117658683621392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 8264961087021922041886) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 140204310192311) (lf 6789140487533087719438) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 3490065) (lf 8781695096670051434518) (lf 13221666949)) (node (lf 105015240155279) (lf 1135014320561684532) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013001) (lf 7527091332868290822190) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398543) (lf 3293509) (lf 8560118003799113007142) (lf 44533509398543)) (node (lf 6936804533563976614036) (lf 1135024764781297750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065127054) (lf 8265006136212335362102) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906726059) (lf 972859992011636758) (lf 15906726059) (lf 15906726059))) (node (node (lf 1810581) (lf 3285391) (lf 1810581) (lf 1810581)) (node (lf 1564843) (lf 963875879145439248) (lf 1564843) (lf 1564843)) (node (lf 103366625961301253300994070) (lf 9371909871923351961676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896691) (lf 1107999866670202960) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825606693) (lf 810737553727979550) (lf 3825606693) (lf 3825606693)) (node (lf 97926681115943860034904130) (lf 7896125284738862252062) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1126021967398977738) (lf 1130512368053829652) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1108019664322756792) (lf 9076590795872761413646) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 8560081973902582349860) (lf 11208417415)) (node (lf 26941189365777) (lf 1135014320695902262) (lf 26941189365777) (lf 26941189365777)) (node (lf 15772246155) (lf 9371846805035894243374) (lf 15772246155) (lf 15772246155)) (node (lf 7852564549) (lf 1130533264412213352) (lf 7852564549) (lf 7852564549))) (node (node (lf 945853788350218387) (lf 3539277) (lf 9076770958549554233392) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 1144052856904466556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 9371900852629469298742) (lf 15101206729) (lf 15101206729)) (node (lf 15906676941) (lf 882796795557085222) (lf 15906676941) (lf 15906676941))) (node (node (lf 999903581552427150) (lf 3187075) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12685058221) (lf 1144030862041055248) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 137998239858702) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662517) (lf 6125057699778824273932) (lf 16443662517) (lf 16443662517))) (node (node (lf 8633859947400709554314) (lf 963877533244899358) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810637) (lf 1130511269615927332) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 7674584206371291693076) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 8523849793) (lf 7305649325995941199894) (lf 1138821)) (node (lf 130304007577741) (lf 1144008874291871788) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933166964805) (lf 8265006130714777223212) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510321745) (lf 1130512369932877872) (lf 6510321745) (lf 6510321745))) (node (node (lf 9887797105876965343236) (lf 3162419) (lf 9076680879959936892964) (lf 9887797105876965343236)) (node (lf 12282405043) (lf 918844288233209928) (lf 12282405043) (lf 12282405043)) (node (lf 130306960662733) (lf 9297978767246163886132) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449927719) (lf 675618018558132238) (lf 7449927719) (lf 7449927719))) (node (node (lf 5838921751) (lf 3391835) (lf 9076843028238220197958) (lf 5838921751)) (node (lf 1515577) (lf 1135001672419213328) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958119) (lf 891813890416492600) (lf 1958119) (lf 1958119))) (node (node (lf 125906229502117) (lf 98966985670672) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 9371729702649489375262) (lf 17114341567) (lf 17114341567)) (node (lf 15101272279) (lf 127552476635240) (lf 15101272279) (lf 15101272279)) (node (lf 13798732086115580952630) (lf 8707800028486463782924) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 7674638250666331865110) (lf 2483134469)) (node (lf 61027123585063) (lf 1135014320159031342) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013063) (lf 8265105209906579554348) (lf 119311039013063) (lf 119311039013063)) (node (lf 843843) (lf 1130512371275055172) (lf 843843) (lf 843843))) (node (node (lf 9961448981879765196810) (lf 3350935) (lf 8707908128071660404772) (lf 9961448981879765196810)) (node (lf 93091568025198314593337364) (lf 1144026463994478659) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027382927) (lf 9371864822732938641460) (lf 14027382927) (lf 14027382927)) (node (lf 7047274569) (lf 972858892500008980) (lf 7047274569) (lf 7047274569))) (node (node (lf 5972877333) (lf 3178857) (lf 5972877333) (lf 5972877333)) (node (lf 499763) (lf 1135006070465789968) (lf 499763) (lf 499763)) (node (lf 9003002018649834406036) (lf 8265105225299742343240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 15906709713) (lf 936857583271673926) (lf 15906709713) (lf 15906709713))) (node (node (lf 127005875298439) (lf 123151745310736) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 7527136360068471586846) (lf 12953526449) (lf 12953526449)) (node (lf 614427) (lf 1130533258238197772) (lf 614427) (lf 614427)) (node (lf 16577896665) (lf 7969732108252646506510) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 2617368583) (lf 3408153) (lf 6789149506826970382372) (lf 2617368583)) (node (lf 131403384971407) (lf 864791188510081078) (lf 131403384971407) (lf 131403384971407)) (node (lf 7969930299079227113608) (lf 7379562416274619760686) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750796) (lf 3260743) (lf 7674674293757002055728) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 1144031961552699459) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 44535388905489) (lf 7822320307239519846454) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792478797) (lf 1107967980832997398) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 120958896734348) (lf 3178869) (lf 120958896734348) (lf 120958896734348)) (node (lf 2056363) (lf 963880277192015888) (lf 2056363) (lf 2056363)) (node (lf 135804250415315) (lf 8265105231896812109908) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880243) (lf 1098997065461956696) (lf 16577880243) (lf 16577880243))) (node (node (lf 1333096279248781348) (lf 878301993499017246) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 117111747322053) (lf 7896161313535881281566) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389402717) (lf 1130533258775068692) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 9076861011850404134926) (lf 1024123) (lf 1024123)))) (node (node (node (lf 109960357789828) (lf 3227943) (lf 9076590807967389319204) (lf 109960357789828)) (node (lf 4362477613) (lf 900825483422752832) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 9298077843139431333934) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241477) (lf 1130534364192292972) (lf 15638241477) (lf 15638241477))) (node (node (lf 12147925139) (lf 3375445) (lf 9076680890955053170744) (lf 12147925139)) (node (lf 101717107957911) (lf 864777994168942608) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206733) (lf 9298167919530025418806) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 1044926382142717990) (lf 15906480301) (lf 15906480301))) (node (node (lf 1843393) (lf 3416479) (lf 1843393) (lf 1843393)) (node (lf 16980091053) (lf 1135030259721961488) (lf 16980091053) (lf 16980091053)) (node (lf 9076798001593970114710) (lf 137999850471462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 7305649320498383061004) (lf 16980549813) (lf 16980549813))) (node (node (lf 59926672416805) (lf 1134996726899245086) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027736550504451858498) (lf 7084360466799689891884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8523620447) (lf 1130538757407031332) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054572732) (lf 9002749779680795328532) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138823) (lf 211114689036352) (lf 8707601875600417259542) (lf 1138823)) (node (lf 8707709976289488486564) (lf 864786796906020910) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745223) (lf 8265042159511796252716) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321425) (lf 1130533260654116912) (lf 15101321425) (lf 15101321425))) (node (node (lf 11610988677) (lf 3424565) (lf 8707755005684329529380) (lf 11610988677)) (node (lf 16308953267) (lf 1008916280780783688) (lf 16308953267) (lf 16308953267)) (node (lf 130305886822541) (lf 7822284277342989189172) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927463) (lf 828740405889007630) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 3318163) (lf 9076861048134287851600) (lf 118209782145171)) (node (lf 4362543159) (lf 918829986595848208) (lf 4362543159) (lf 4362543159)) (node (lf 102762974708232082422267924) (lf 9371909865326282195008) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1958063) (lf 1062950676256882744) (lf 1958063) (lf 1958063))) (node (node (lf 1026919682631049378) (lf 105557613084688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819226783) (lf 8264952079822667284510) (lf 12819226783) (lf 12819226783)) (node (lf 14564368585) (lf 138005084962932) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 6051198666989325418510) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 7674674279463350894614) (lf 9463472261)) (node (lf 91277957880799342247591950) (lf 819754099167117364) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147913) (lf 9371954890327439704108) (lf 128106595147913) (lf 128106595147913)) (node (lf 942147) (lf 1130531062973005892) (lf 942147) (lf 942147))) (node (node (lf 11745222795) (lf 3473729) (lf 9076861023945032040484) (lf 11745222795)) (node (lf 134702322573461) (lf 1008922871206674499) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040681615) (lf 8265105214304626065460) (lf 16040681615) (lf 16040681615)) (node (lf 15638257865) (lf 1107966881321369620) (lf 15638257865) (lf 15638257865))) (node (node (lf 153937533648916) (lf 3195245) (lf 153937533648916) (lf 153937533648916)) (node (lf 1007679) (lf 954863182198259728) (lf 1007679) (lf 1007679)) (node (lf 1761367) (lf 9371954905720602493000) (lf 1761367) (lf 1761367)) (node (lf 130857723298000) (lf 1071965572093034566) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1035927981061849222) (lf 138551552344080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 614467) (lf 9298023791147809767454) (lf 614467) (lf 614467)) (node (lf 1810635) (lf 1130522263255973902) (lf 1810635) (lf 1810635)) (node (lf 16577667257) (lf 9002749776382260445198) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4765048839) (lf 3522841) (lf 7969741127546529169444) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 963870386754863158) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 8265006131814288850990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1876069) (lf 1130534362313244752) (lf 1876069) (lf 1876069))) (node (node (lf 1543675923) (lf 3424585) (lf 9002839867066505691184) (lf 1543675923)) (node (lf 31339772698647) (lf 1135030259721961539) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632368042000) (lf 9371846809433940754486) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13429720636300764741676) (lf 882795696045457444) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10551960982613777399830) (lf 3309941) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389140541) (lf 954875276826345488) (lf 8389140541) (lf 8389140541)) (node (lf 135804250415303) (lf 9371954912317672259668) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 1099005861554978920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400875) (lf 900809546275553310) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 8265105202209998159902) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 7674521155976508391444) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13422895236) (lf 3375401) (lf 7969822192339821985828) (lf 13422895236)) (node (lf 106114751783085) (lf 954868679756505152) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 675616919046504460) (lf 15906676901) (lf 15906676901))) (node (node (lf 14295408773) (lf 3490133) (lf 8560181070686570725444) (lf 14295408773)) (node (lf 135802102669463) (lf 963857187447488528) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718215763) (lf 7822320312737077985344) (lf 7718215763) (lf 7718215763)) (node (lf 9298226494919463764140) (lf 1107976776926019622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 352291) (lf 3359103) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 7527046288075924013086) (lf 4362592303) (lf 4362592303)) (node (lf 5973401685) (lf 138001058431032) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 8781388846397831544844) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 90673421238059478307651620) (lf 1144001175226966046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12027736550504384708614) (lf 9297969755648862617644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523603999) (lf 1130512369261789222) (lf 8523603999) (lf 8523603999)) (node (lf 8523800687) (lf 7969786154746709934100) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 6494001593950499291158) (lf 1204363)) (node (lf 8707709976289488437388) (lf 954870335063883822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 7896125292435443646508) (lf 57730333810761) (lf 57730333810761)) (node (lf 1013431976714764496) (lf 1130512370469748792) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1171471) (lf 3359031) (lf 8560226089090658467876) (lf 1171471)) (node (lf 29140480991253) (lf 1144024264971190339) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132620) (lf 9371810779537410097204) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577847527) (lf 1044913188003184654) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 3473761) (lf 9076870070726705397868) (lf 118209782145159)) (node (lf 4362543157) (lf 1144009971319816208) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 7822338331533634011208) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040911023) (lf 891820487486259268) (lf 16040911023) (lf 16040911023))) (node (node (lf 1368103) (lf 112155286855696) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 7379517371482252951582) (lf 1581121) (lf 1581121)) (node (lf 761939) (lf 1130493675819008012) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 6493929531958414721038) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3375377) (lf 8560172038198548529174) (lf 10000375941)) (node (lf 97318524510351) (lf 1008905283517022260) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906181) (lf 8264952088618760306734) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 1130538759554515012) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3178821) (lf 7674638259462424887334) (lf 11745353871)) (node (lf 134702591025317) (lf 1144030862041055299) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065159878) (lf 9371954894725486215220) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449976939) (lf 828744803935518742) (lf 7449976939) (lf 7449976939))) (node (node (lf 253979) (lf 3162479) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 1144014369366392848) (lf 1548467) (lf 1548467)) (node (lf 65426781003799) (lf 9298113888429124780108) (lf 65426781003799) (lf 65426781003799)) (node (lf 130857454665904) (lf 1044949471886901328) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 7046750245) (lf 774708756708950046) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 8265042151815214858270) (lf 1663171) (lf 1663171)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 15638143161) (lf 6789194530728616263694) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 7231916400593078714404) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1008906378532118582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 7822320302841473335342) (lf 15772262603) (lf 15772262603)) (node (lf 7047258149) (lf 1130533263338471512) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013707411) (lf 3391821) (lf 7969930285327948841008) (lf 12013707411)) (node (lf 65424633258007) (lf 1144037459110920259) (lf 65424633258007) (lf 65424633258007)) (node (lf 12396644407632368042000) (lf 9298077847537477845046) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906726061) (lf 1044925282631090212) (lf 15906726061) (lf 15906726061))) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (node (lf 12953559221) (lf 1144026463994478608) (lf 12953559221) (lf 12953559221)) (node (lf 118211661586583) (lf 9372081014206750490710) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724904574675183108148) (lf 6789041407241773760524) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11611234443) (lf 954852741804097566) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311429) (lf 9371954882630858309662) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 8389566557) (lf 6493992585651732906004) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11476770955) (lf 3391789) (lf 9002839860469435924516) (lf 11476770955)) (node (lf 105564995961004) (lf 1008911876090257472) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344827939109294114947084) (lf 9371909855430677545006) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003074085041038983332) (lf 828739306377379852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1237015) (lf 3424599) (lf 9076770969544670511172) (lf 1237015)) (node (lf 135802505322663) (lf 783720896249823248) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 1648386740300103782) (lf 936845488643768368) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1400995) (lf 3178881) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 9297933719155262193694) (lf 4228309023) (lf 4228309023)) (node (lf 53332287332425) (lf 108860778528795) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 6789149493632830849036) (lf 2023543) (lf 2023543))) (node (node (lf 97318390292645) (lf 819749701120606252) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023060679) (lf 7896026213243641315372) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827031) (lf 1130533259983028262) (lf 1827031) (lf 1827031)) (node (lf 69826975227967) (lf 9076680871163843870740) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 6493992586751244533782) (lf 90119)) (node (lf 97318390243469) (lf 1008913530458210348) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587295) (lf 828759096714264624) (lf 17114587295) (lf 17114587295))) (node (node (lf 24740152582155) (lf 3440943) (lf 8560172045895129923620) (lf 24740152582155)) (node (lf 3691405331) (lf 1144019869408149568) (lf 3691405331) (lf 3691405331)) (node (lf 112713566560397) (lf 7379517383576880857140) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 1044912088491556876) (lf 7047274535) (lf 7047274535))) (node (node (lf 5838725143) (lf 3211609) (lf 9076734941847163109446) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 954857684640038928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327403610181) (lf 9371864829330008408128) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958123) (lf 1098975075229401136) (lf 1958123) (lf 1958123))) (node (node (lf 6778363941) (lf 86865915133968) (lf 6778363941) (lf 6778363941)) (node (lf 12953575607) (lf 7895990176750040891422) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509781) (lf 118756383326235) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386390070) (lf 7231952416195958210572) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8560036930209727168534) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 1008913530592428078) (lf 61026184060967) (lf 61026184060967)) (node (lf 119310502125765) (lf 8265096202707324796972) (lf 119310502125765) (lf 119310502125765)) (node (lf 827427) (lf 1130537659237564472) (lf 827427) (lf 827427))) (node (node (lf 81604190059559036492267526) (lf 3359035) (lf 8707836070477622345764) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 1008918473160097859) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027415695) (lf 7822338320538517733428) (lf 14027415695) (lf 14027415695)) (node (lf 15503777959) (lf 882786899952435220) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386419851398) (lf 3228003) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526455) (lf 954862082686615568) (lf 12953526455) (lf 12953526455)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040927441) (lf 1071964472581406788) (lf 16040927441) (lf 16040927441))) (node (node (lf 100617059360903) (lf 117653516083216) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575609) (lf 9297978755151535980574) (lf 12953575609) (lf 12953575609)) (node (lf 778315) (lf 1130517865075179532) (lf 778315) (lf 778315)) (node (lf 135805189939383) (lf 7231862345302922264590) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221798021) (lf 3522833) (lf 9076843001849941131286) (lf 13221798021)) (node (lf 131403519221903) (lf 1144013272338382900) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 8264961095818015064110) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892515) (lf 1130533262130511942) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398541) (lf 3162439) (lf 8781478932684030279718) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 1135024762163740739) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978770662473870) (lf 9298023804341949300790) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943787) (lf 1044917586049695766) (lf 16040943787) (lf 16040943787))) (node (node (lf 1548429) (lf 3309935) (lf 1548429) (lf 1548429)) (node (lf 2056383) (lf 1008911876090232848) (lf 2056383) (lf 2056383)) (node (lf 103367511432038939215151126) (lf 9298167931624653324364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662547) (lf 1044953869933412440) (lf 16443662547) (lf 16443662547))) (node (node (lf 7046832165) (lf 810734798842003486) (lf 7046832165) (lf 7046832165)) (node (lf 97926090784102505085681668) (lf 8265060166213724373022) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1810525) (lf 1130517865612050452) (lf 1810525) (lf 1810525)) (node (lf 135255501242552) (lf 7231952417295469838350) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 8707655926492527198244) (lf 13355901063)) (node (lf 4362477615) (lf 1144014371850010678) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 7822338317239982850094) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220629) (lf 3178833) (lf 9076861030542101807152) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 774706000279355408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1712329) (lf 8265105215404137693238) (lf 1712329) (lf 1712329)) (node (lf 15906676909) (lf 891803994811842598) (lf 15906676909) (lf 15906676909))) (node (node (lf 1581215) (lf 3219847) (lf 1581215) (lf 1581215)) (node (lf 1548469) (lf 1008923970718318608) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571222) (lf 137998642511892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576213) (lf 6493992581253686394892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1417261) (lf 1008895937332641822) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 8264925065921484406828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2072797) (lf 1130531060825522212) (lf 2072797) (lf 2072797)) (node (lf 139104664527069) (lf 7969732111551181389844) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 8523620417) (lf 7674584207470803320854) (lf 1204357)) (node (lf 130304812884133) (lf 1144021519279570988) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 9298023798844391161900) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510288977) (lf 1130517867491098672) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887797121270128132100) (lf 3227955) (lf 7674737337554715590692) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 954873077803057219) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323533) (lf 9371765743541136310324) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798663) (lf 738668413341433870) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 3440987) (lf 9076861042636729712710) (lf 47832447049751)) (node (lf 35737953558581) (lf 1144008871808172048) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 9371900858127027437632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911023) (lf 936849886690279480) (lf 16040911023) (lf 16040911023))) (node (node (lf 125905692565637) (lf 100066497314832) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 7084360459103108497438) (lf 12819292335) (lf 12819292335)) (node (lf 14564384969) (lf 138004279656552) (lf 14564384969) (lf 14564384969)) (node (lf 17114783987) (lf 8707908114877520871436) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 7969786155846221561878) (lf 4630618117)) (node (lf 61026049777679) (lf 1144009973803499566) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 9298122878036193493036) (lf 114912455614601) (lf 114912455614601)) (node (lf 843811) (lf 1130517868833275972) (lf 843811) (lf 843811))) (node (node (lf 9961448981879765196806) (lf 3375425) (lf 8781695104366632828964) (lf 9961448981879765196806)) (node (lf 93091568025198314593222676) (lf 1144026468625399884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730767) (lf 8265096207105371308084) (lf 16040730767) (lf 16040730767)) (node (lf 1621353597059760200) (lf 1044916486538067988) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 5973155863) (lf 3211625) (lf 5973155863) (lf 5973155863)) (node (lf 499755) (lf 1144013269854748688) (lf 499755) (lf 499755)) (node (lf 9002984002601856041108) (lf 9298122893429356281928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 15906709681) (lf 972886380290703430) (lf 15906709681) (lf 15906709681))) (node (node (lf 819750800901554310) (lf 123158389325840) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 7822284265248361283614) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 104576584825608356753915930) (lf 1130493675953225742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577896633) (lf 8560027918612425900046) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4764852231) (lf 3424537) (lf 7231871364596804927524) (lf 4764852231)) (node (lf 131404458746023) (lf 900827140072210486) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 7527136368864564609070) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990851) (lf 1130522267685158992) (lf 1990851) (lf 1990851))) (node (node (lf 1225023082331250702) (lf 3293511) (lf 7969822198936891752496) (lf 1225023082331250702)) (node (lf 9002857885867424645268) (lf 1144031966183538774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395921) (lf 7896107283534492270646) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792233005) (lf 747687707224096804) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302559) (lf 3195253) (lf 1302559) (lf 1302559)) (node (lf 1126004373065187498) (lf 1008916274136809488) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 119311441748119) (lf 9298122900026426048596) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 1108004264716714072) (lf 16309182643) (lf 16309182643))) (node (node (lf 10920940896786848202788) (lf 864780749256523806) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 125907840344261) (lf 8265096195010743402526) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 1130534358286712852) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 6051207677487115059220) (lf 1040507) (lf 1040507)))) (node (node (node (lf 109960357789828) (lf 3260711) (lf 7231952429390097743908) (lf 109960357789828)) (node (lf 3288702993) (lf 900827140743299136) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 9371864819434403758126) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241445) (lf 1130538762238869612) (lf 15638241445) (lf 15638241445))) (node (node (lf 14295408787) (lf 3391829) (lf 9076861034940148318264) (lf 14295408787)) (node (lf 105015777091751) (lf 900806791724777488) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206729) (lf 9371954895824997842998) (lf 15101206729) (lf 15101206729)) (node (lf 139104127590605) (lf 1062940780652232742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15033958558) (lf 3441021) (lf 15033958558) (lf 15033958558)) (node (lf 2072765) (lf 1144037459110920208) (lf 2072765) (lf 2072765)) (node (lf 1777753) (lf 96766150443035) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 7969732107153134878732) (lf 16443547861) (lf 16443547861))) (node (node (lf 59926672416781) (lf 1134993975838007326) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027664485213765386246) (lf 7527082324569524437036) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510338079) (lf 1130500274633703462) (lf 6510338079) (lf 6510338079)) (node (lf 1139548160517701820) (lf 9076536755975767752724) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 8781388851895389683734) (lf 1204359)) (node (lf 8707655931444491223180) (lf 864786790463569966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933703852101) (lf 9298059827641410191404) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305049) (lf 1130534360165761072) (lf 15101305049) (lf 15101305049))) (node (node (lf 13758472325) (lf 3473717) (lf 9002902910864219226148) (lf 13758472325)) (node (lf 16308920467) (lf 1135017068199903304) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132676) (lf 7896071253637961613364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577798375) (lf 891790800672309262) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 3375457) (lf 9076843038133824847960) (lf 100615985488007)) (node (lf 4362543159) (lf 963865983540641808) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726246480931749908) (lf 9298167925027583557696) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718443) (lf 1071957875511640120) (lf 17114718443) (lf 17114718443))) (node (node (lf 1026915284114751620) (lf 109962102112272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325167) (lf 9297969747952281223198) (lf 17114325167) (lf 17114325167)) (node (lf 15101272265) (lf 138005219180662) (lf 15101272265) (lf 15101272265)) (node (lf 17114783959) (lf 6493920524759159963662) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 8560117995003019984918) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 864790095440904244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311039013061) (lf 9372080991117006307372) (lf 119311039013061) (lf 119311039013061)) (node (lf 106994141370981130044981282) (lf 1130533261996294212) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 96217938911367) (lf 3506497) (lf 9076870031144286797860) (lf 96217938911367)) (node (lf 103916265447573) (lf 1008922877850550356) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040845511) (lf 9298122882434240004148) (lf 16040845511) (lf 16040845511)) (node (lf 1908965) (lf 738672811387944982) (lf 1908965) (lf 1908965))) (node (node (lf 1261056277933637652) (lf 3244397) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 417835) (lf 963870381587218448) (lf 417835) (lf 417835)) (node (lf 65426915254343) (lf 9372081006510169096264) (lf 65426915254343) (lf 65426915254343)) (node (lf 130857723297968) (lf 1098987169857306694) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 8486322024707295297670) (lf 139648916504592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 9371810767442782191646) (lf 680003) (lf 680003)) (node (lf 2056413) (lf 1130531059349127182) (lf 2056413) (lf 2056413)) (node (lf 16443580633) (lf 9076536752677232869390) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 8560036937906308562980) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 963870381587324982) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 9298023799943902789678) (lf 1663051) (lf 1663051)) (node (lf 7315726437) (lf 1130537660848177232) (lf 7315726437) (lf 7315726437))) (node (node (lf 3422740499) (lf 3457353) (lf 9076626843361478115376) (lf 3422740499)) (node (lf 65424767508519) (lf 1135030264486920288) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513254010118275088) (lf 7822338321638029361206) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13429788191944442740780) (lf 891802895300214820) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10551960982613777399822) (lf 3162487) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 963882476215304208) (lf 4094074925) (lf 4094074925)) (node (lf 119311441649815) (lf 9372081013107238862932) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936101522781798484) (lf 1108013060809736296) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154485291) (lf 900806791725080606) (lf 3154485291) (lf 3154485291)) (node (lf 125907571875973) (lf 9298122870339612098590) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305037) (lf 1130512368188047382) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 7969669061156398088212) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1138699) (lf 3424553) (lf 8560118002699601379364) (lf 1138699)) (node (lf 11879702701) (lf 963875879145463872) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 9371900848231422787630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 738667313829806092) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295670933) (lf 3539285) (lf 9076689904751377694788) (lf 14295670933)) (node (lf 100617327796375) (lf 1008893184392282128) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 7896107289032050409536) (lf 14430150867) (lf 14430150867)) (node (lf 1957999) (lf 828759097586679856) (lf 1957999) (lf 1957999))) (node (node (lf 417827) (lf 3383707) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 7822194193255813709854) (lf 4362592287) (lf 4362592287)) (node (lf 53332287348809) (lf 107761266884635) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664330421) (lf 9002749775282748817420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 90673421184014633310388236) (lf 1144021518340046878) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 9371756731943835041836) (lf 14430052551) (lf 14430052551)) (node (lf 15101321431) (lf 1130517866820010022) (lf 15101321431) (lf 15101321431)) (node (lf 8523800639) (lf 7231952420594004721684) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 6789149499130388987926) (lf 1335435)) (node (lf 1433647) (lf 963865988708352046) (lf 1433647) (lf 1433647)) (node (lf 12101460473106039095364) (lf 8265060173910305767468) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 843877) (lf 1130517868027969592) (lf 843877) (lf 843877))) (node (node (lf 25839664226315) (lf 3408183) (lf 8781587017975575740452) (lf 25839664226315)) (node (lf 64324987412517) (lf 1144024269602144328) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854107422429315212) (lf 7896107282434980642868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911047) (lf 1062927586512699406) (lf 16040911047) (lf 16040911047))) (node (node (lf 819742003734659206) (lf 3514795) (lf 9076897092324469669996) (lf 819742003734659206)) (node (lf 466997) (lf 819754091852234768) (lf 466997) (lf 466997)) (node (lf 134704738771141) (lf 8265060189303468556360) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114718383) (lf 936856483760046148) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691372583) (lf 112163272884240) (lf 3691372583) (lf 3691372583)) (node (lf 4362592313) (lf 7527091324072197799966) (lf 4362592313) (lf 4362592313)) (node (lf 761931) (lf 1130494775330652172) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 7674521152677973508110) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074117765) (lf 3408145) (lf 7674737329858134196246) (lf 11074117765)) (node (lf 105015240155303) (lf 1008905279020490804) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 9297969756748374245422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876131) (lf 1130517868967493702) (lf 1876131) (lf 1876131))) (node (node (lf 783713206178758790) (lf 3195205) (lf 7969786164642314584102) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1008923975214694486) (lf 134702591025301) (lf 134702591025301)) (node (lf 999913480043151502) (lf 9372080995515052818484) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449960523) (lf 882787999464062998) (lf 7449960523) (lf 7449960523))) (node (node (lf 221203) (lf 3211631) (lf 221203) (lf 221203)) (node (lf 1548459) (lf 900825483422728208) (lf 1548459) (lf 1548459)) (node (lf 65427317907479) (lf 9371900864724097204300) (lf 65427317907479) (lf 65427317907479)) (node (lf 129757943038128) (lf 1062963870396416080) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3825606695) (lf 774706001822973982) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 9298059819944828796958) (lf 1728707) (lf 1728707)) (node (lf 1728715) (lf 1130494775867523092) (lf 1728715) (lf 1728715)) (node (lf 135256306680024) (lf 7231916388498450808846) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 7305703376888051138596) (lf 10134610055)) (node (lf 1450033) (lf 1008913531129298998) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 7896107279136445759534) (lf 13758980235) (lf 13758980235)) (node (lf 7852630117) (lf 1130534362850115672) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3440973) (lf 8560226095687728234544) (lf 14161191059)) (node (lf 65424633159703) (lf 1144037463741677664) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 9371864823832450269238) (lf 14027432137) (lf 14027432137)) (node (lf 139104127639757) (lf 1062939681140604964) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12819095695) (lf 3277175) (lf 12819095695) (lf 12819095695)) (node (lf 12953559213) (lf 963886874261880848) (lf 12953559213) (lf 12953559213)) (node (lf 135804653068487) (lf 9372081019704308629600) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101521842143284) (lf 6051198665889813790732) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 15772000427) (lf 954849988058832926) (lf 15772000427) (lf 15772000427)) (node (lf 125908377182341) (lf 9372080983420424912926) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353237) (lf 1130494776941264932) (lf 16980353237) (lf 16980353237)) (node (lf 8389566525) (lf 6789140490831622602772) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11476787339) (lf 3440941) (lf 9076626836764408348708) (lf 11476787339)) (node (lf 1466419) (lf 1008913531800387648) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 9298167915131978907694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1892455) (lf 882782501905924108) (lf 1892455) (lf 1892455))) (node (node (lf 2080563219) (lf 3473751) (lf 8707908145663846449220) (lf 2080563219)) (node (lf 135801968320663) (lf 810742494416699408) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 7822338327135587500096) (lf 14430134419) (lf 14430134419)) (node (lf 1648378493627318318) (lf 972874285662797872) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1466531) (lf 3211649) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9371720695450234617886) (lf 8523341879) (lf 8523341879)) (node (lf 6510288981) (lf 138001997955142) (lf 6510288981) (lf 6510288981)) (node (lf 69826975260727) (lf 8707610877302113878028) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 130304007577771) (lf 864785697394393132) (lf 130304007577771) (lf 130304007577771)) (node (lf 118210990497927) (lf 8264961094718503436332) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114587351) (lf 1130534359494672422) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 8781623037976501747732) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))))
set_option maxRecDepth 524288 in
private def p38324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec43db90a321421d040388029007600dc8418fe50cca0a9428683cb10421d72944c12f2135488e1af8212906f1e7c2b440a79196257441b80a690371a4c02a8173076601e411292231046207c40d88ad122a259c4688871106a0fcc0d2810f014d4a1e1dc83e6a50b4a04926528387e24a06055927fa43a232a93ec5bf0b76158a92ec8bf12ce015492e527b806a01aa93cc03500d949de2df8562a4df0ee4020926ea4c3233c930878aa4eb116c261525985ae0b5492c90a2a4e71af436a51258d7a449290cc699077610c490c52718482463a937c49507c9124e24984870b8949b62ad85c4a4d7056409152698bfa17128c8c3bb0d2e10c48c852678d161bfa932d09f24c71a2c1f8423d847a07fc03f81e485fb1e3c32942f985f20bf41a7492592ce249431b5261922a2582410c8211189255e4b28956a4bf01148f746fd8d7a1bf292ec8c923b5496e17981b4a49f0ee492752598ac2403a3c6c1e3069d1e263c6862b0f11493e022924ea4af1a6c8ca525592da246430852538d3649460bd81b4a49f10f41f3524d87661a3c29b83f2a497090c8c75249a0c2090c0d952478e821e2a91bd2370d5d4916005801b0cee147c1f35243a29a2322920c00b002e148c91fc2bf01f548f691d88cea3e347c445e523b922a24cc3575239841a125404d454f8aa6153c2e2523787e248d68e0892ca3930ec4332850707950fbe1d983ee8ad70eec21591c88ad315a42dc856aa46713dc2b352318e8a19dc329522f8a120f2a916c05b00d948ae33b851f2395248e1dc8922a4531a3c2a083f2a44f05748fa43098d4601742034307860e0d0c1845225806a47a2911c04b00f20022910c039243f0174038521d92ba20da90dc64f0c8648662ab8406a42f003c005811ea42b002c09052138ca2190c120806103650b3e224807485970b3c19e82caa42317f41fb8562a29701a48a5520f8c6e1e14492896712b1483630187111001454e1cb9152a41716dc2d883931009049e01a806b002a026a091c127002e048a8c9c7992325482634186590e821abc496896512ae1e1a903c179007e064a902c45b097d480e0fc920192e222064a58880a3ff131425e8081017d47f60eb8236a3f719ec0cd51f98a3a17128fbc38f060147d606d8120a3e7211c23d88bb11c947c64b288c707e147be06d80faa3db03dc16451eb80f602fa8f4c07b0135479e0bd81b78d4a06da240c3890901479617289791143258c45051e389f21d428f0c8c923bf259c4a741dd82fa077401351dd8032194a8edc69307e30ecc1f84953928a254a8ecc17b0d42194a071c0e30a9e140a8ebc5f9097d4756350805b0365474e02b91baa3a3470447351cf83b6094a8e6c96f11e3258c47851cb877210fc8e4c03b07cd471e32987d50e9617128e2c171005a19740c451c38012218c4b2881687930ec41e443ed87660fb28e0c965118d46fe02c806c8e8f1f543a351bd8762196c20c83c88e8f1d1c2e251bb83b601fc05f47778eee1fb2403c6070732201a8dcc4cf019946de2ee83cd09311e963e985ff0f4a20128dac13d06fa04140aa51b38d7613ac39f51b18eea1d9c32947ef8fa60e342fd88050d3a0d8c2ec87ef0d8246922cfc5fb235d12060ed827504b111ee23d859f090146be3e9838d100d46b62a391ab904a216a8d4c5e30fdd469e23087d70c061c5c40383450d9146963e887ed0fde1d143388652a34709e439b51a182f200e433c82bd033101d603a800b00e5467e02c8072a33b01141f1481d8012207440d519b8fa61e3c40285b90ea1466648d884f92c6213a404c3971011465e33683e0a32b05ec17881b4a3270e4c40151918aaa101a8c7c17b0d3606ca8c6c07f049202fa8c5c5db02dd462614a834ea30f1dcc3e25185851a0c0a8c0c159230202fa8c1c04501f5460600e8120a2ff10c439e517d81b60492404c7d3101145ee1dc83e909be0f9a8bcc5dd0b8924f64b2893c904320844aa44a9894612a42ae85c4a2ef219449751758cf6011c1f25173922a23128b8c159023e007405f486592ce21928b7c0dd069d08fe11f823b069d24264a28908a2db17141a0814ca2d3175c22d84e109314576256916890af457442b516b8fa6201a8b4c4ab04b1459e35281b4a2ab1c7c8aa516582f606da8b1c0e1023d458606d811ea2ab116c8aa515f817a09628aec977122d456e07a80ef004d45660ed8258a2af1774295515589be130a8a9c7d30c061c7c403515182f61a9c0db49378d9607d2418c95d1061226e4ae8936905720ac44d498192ba26028a7c7d10fdd45364b388bea2971a9c0da4901926e257446048f992ee23e243ec96d10f923f648f8900904b209447e51499202247c4515147917e259c48351258c6e449445e48038fa6200a8a2c8bf12ce24ba8a1c379070631328a0c89512c625ba89fc1db04a944f60be817f069d44ee0ed8218a2730cfc12a512d8fa20db437987f0908b0dcc8964827904e210c06648299052211289bc2ad1162224e4b68892a26b0ef41df85c4a26713cc2a35131851a44be0ed8365069d310e1ba8373188544b614082e4924719dc1f3486b92ca21aa45cc82b1171206640c89230c6d22264a58888910b25dc442512b89ee14b24b5c96d12d544a6457912792ee215a42fc91f10bd25d64bb8974a24b2594491512388ba125a890c4610979) (ReplayFast.packedGroup 6 0xe4c3d248078fa6201a84dc06922a1423e1dc91749fcb178c8964ed9809e01547d048bf89160f92039c349068a0c0a028c8bf1fca3b64028805900e61aac8cf806b0076163c2254fab804e19140d948bf9fca423c45f804f1f563b64028905380b20564829806aa0e713dc2b15053801e04827f2ced900a201641dd9053101241cc91f8433213604c47f280db02f600dc01386a707ee118c8fa922702b24924261523f9db2014440490730d4e0eec02c84070aae4a3a841c8331179414e8298ed924b610ac84184332136102491f8fe500e6196c34392c3918a4b12960c14f015d4abe31086fea49305ec76c805100b201cc0e59248a47f3b6491f8050a52b0164957421d80b605ec12081b2842f085c19f821ca01f1c5439c40519db2014484d92c31db2014484d900f00a64b0484740519db2014402d9295201d014680790532592426c0968fe500a222fc76c8037213f017403549118b5e0ce484f8910a45f106c91752c99db201449615295825a4a52963c07901554b16019922ea58722fc960c43300e94ac601b922ca53b10cc1dd8555061142860a7816e917f3b6403986ab117e4284807805900ea49be035803b089548fe01b9260a14301cc84788bf2136105434283b31db21aac29c812d025e0fcc7f29073119e00dc48a807500d624cc22580170d5e19648508527247d22fe76c88bf2477102403a50a38ce649ba45fced9117e403c85192b321064a747f2908f00e61eec91d90a0a53b3b6401b88bf201e498602c806a917f428c8479261117d44c61c79130a4b701d476c50a380e622fc0e19072917f01cc8478ed920a6016c45f8409081e4a7284fc91f115522fe82988bf213d06d602d817b23aa1a84125824f0369427e76c8fe520c300dc4b0c05b00d522fe76c905300b605ec039908f0d0a418495e90a32562233c48a893312c2496c84d8537117e427a92dc07324b61aba958ced9257a428c02d8073211e1a141d983f3245214d480782f125614afe0ac80bea4b73b6403986590cb642849159082a0c341cc098909b0256403c8478ed9257e4184959925b21054afe83981cb00e54af602d82ce90e722b443952bb872a05ba0dac1b525730bac1a752b788b6127295ac05700d94986039868507661ed43dd90a321421d042a0926124514ace01d843f237d48ee32c868507970ecc019850d0796231691d88c4917f0bc445f509f836a1a8484f87f50d5e188c3c252b19db24abe092800f00d54ab63be87c0a2cf05ec17f9166a4b73b6402c80730cb61a1491e817b24b6498c0d986a1213d4aae2df856ca553196435752a782f60bcc35281b0a54b03fc054528d8c0a49b622d84bc859f05ec16748ef92da23ba917c3b10cb648ba90cc3b3243147e629291f8a4cb0ec41e5423d8d8a08f20dbc06502f60bfc0db525b8486499292cc68507e120260bd8808a4ab02d401352198a720fca8a5c17b05e6452a84ec17b05fe452a404c2f12295131692a88ee859f1a9492d42a58e3e2022039c2cf08121314152900f00ce01cc76c42a5854a42743de909b098a0b3c204812d1fca3b6402e92908abf157c936494f80ce486225cc4b90b89231e1dd80670ac2101a152ced9054a3f9401b84c5059e102490f8ed8854b0a9484d813120e50a9683988c720a6131484e8699059e10241dd8ed900ba101c92c85352322428c34887b721421d043c5895912ce253c927929121063f9415292a287cf01141f383e50a4a4a82463d073098a0b3c20488c721363b6494680692521231e262909d059e102403490732432231c807529b8fea1c0a262d09d211e0ecc26280491db2016402d900f20a61a4c95290730f7a1ecc3dc909b2146428429c82df25354a9676c92a7254a426a953c4c51db2016c8298059201e0b54847869300920ecc84e87b10f6e428c850854125371d043c5929b12bd4a962628059025e403a49ac96712694a8622d85c4898b4a8476c44c1898216ec26252a38cca14343ae52a1859e1024039529f829e048294ed24f21054a6e4a288cd07e94a5e055883392ca20ca4a0c95d12814a2e0f7866108ea49ca453c66d114d01de03b80aaa5130564090524f807601b2463c8c71db1229e290924e8a6725dc4538338859f14cc167805d1db10b3e2998049213a423c1678ed900b2016c80790530d261ef43d987b92136428c8508539249a1d04930c2df24c1494e8c5816f12ab17e430e42cfa0e63b6402c900f059e4a22483c61f07e122fe096900e8a673b6484e853307761a6421a84070a6a494c3de87b30f72426c85190a10e824a6c92b807120a600ec01b928b0d22420c7f288c5117e1424332891512ce25544b089070eae4a5c3c2529ba136403c0388037025a3f92929c43520e6494c90c928ea53305ec8a55253a0e610d4463900e920b1e7c18348c780e200dc0958fe48a673b6484e908f0a661ef43d987b92136428c850868f0a6e1d04929900f24ae414c02a924d1192233c4638967122a259445f894f12c224143c2928b00e2110484186650a0e1d5c94bc80b0b094a2e014803b2392420a929c68f0766014c91488cf122a25843c582d105be494c8294533a0e64a2c2249297213514be29785b30a654a5e09892959fca4a4e01b806aa50b01e4942528ba11e41cc945928fa51e426a948c03700d94a3e0388037251b04c47f2528b8766)) (q (ReplayFast.packedGroup 6 0x4b499a91db0a7223348e08909125a161428293231fd6460c0a082bf25523dda99acf6d266705047f15327a01a4c9c8ed865724794cc630780509fd73fac91c8f5e89b7102402884db265f476c995c8cb11d64a92993cf612472405226dc56f08120144806860f025a3f8c26d81411ed9136e028807909b64c9c5b344db809a041c054883311ce136a993c92712a94b9e28283e8a0f320b403a856f089600ec83c907700d6016498f507980ea20b42b7844b007601ac00a92fb081201440e1907123b6232c8e088eb125a4b9c0618f69247241e4991c6570d5d4b9e2048051254b183c26d482d80ea1024028843300ba10ac4168fa120ae415493d8f650186183c8278f65251e4b9a416c075085601742048051105a3ebc7d386870cb649ec7ad88c524ad0bb61768124905b05cc03a842b00ba10cc028804d105a429484283b124f63dbc061807924ae00bc94f88bd202220cc9528008905b01d402e840900a24c8c416929300ba49ec02681732656404c7f493271ee14cae343932aa65b04b47af532ba5864c7632d88c4a58722ec98e482d80ba4a4c02e927b009a05cc41686870cb64cac06192c2a657196c93d929f25874b0c7af482d905a3dc294fc3b100f2495c017929f11794c8e03a842b00ba10cc2048051210e4c8c02e927b1ed6030c02e927b1ed601e4343804d00d6003c0908125029e0b440548833243a24b443681a5045e422c39286af0cae4222416c46f005e01e406183b1253e20b404653258762030c03c846f253e4c92994c92f0d5d4c9e019807908de0ec406a850900124c9645e83c6a6474a4c990d31320154a7e41980090152034c94f531f825e404a98ed2571ebd4c6e0988f94a63310fc840531788ce11b404d820d214d4c0e0a780a8a59b01e401792cca10702ac84183c69fbf4c0c7ef812d20e94c56806900b1ec2013c03c846f25a74b4c05553139fc204b484252efa0ca41749778f6681e303c40725257805e495a923c7b31f6e0b7c92353118cca4992987c60f09a94c369868bbb020a333a986c10d020e2e72985c521250d4c26831812d1fb94c1e831853b20d94c16302839102c94c0e095812f1fcd4c0601d92ff8cda0f9297ec7150981197e32f87db0ebd4bee343869321254be601d921ea013402480281bf200d4bde80290130382401a97ac28f01c941360bd86a124a2009c14980e492c7258c83b904d0382416a966d2cd24ad4bce92183f2a5e3116c24c52ef805e495c976c68523e14bae02d895ea5d33d84809900d20161a14027802f23e2495a973c02f24ae1354972c8eb11814b8e43085aea5c33d8429c8f6ea5bf19cc95b52dd8a4e248a96dc05d12514b6602792c925aa459c34d81b3043e02bc41a921d229a232c1f8861f0d1e42347bc92d788de0f2296ac04f1eca413c947807901524b4e41a921d229a232c483c90707914b463db8530a59f03140618f66a59b002445e496592ca41c2965d08301514b2602791db1196487405480af00f208947b352c5a12641440e0905ea51f3d94237904ea4e341bc2378f68a4c71a7c203525b8d0a0fc48e884daa4af11bc8de5249a3be1d72918c02b0a1211bc1e352298ce60f928c0c02b103945c60988fe8930704c47ee4977a12204c47f1496d8b7216fc25f4967a2ce3eda4b2d05f0396424a4b1c96320ca06fc82b49638386072c825495f8486257635081b2924f16c4493494b8bf248124a2c2d1024524ae353840692531a6420349278b6a12fa1f3c3b907cd206e060881a923f017c8b8491580be4602489c7d70b8922fe1dc88be921f015c03548f5877248c23f7c3b324511dde3e887768b3f1fbc2cf4151827a05420abc13d02ad1f963e687e4831305c40c443c587620f121e3c3b1078d2116187884482ab04f40aa4153827a054a0d2c17303490fce1d983f28fff1f3c3ff43f587660fd245dc41b2589229645d88a490c322ec430485591762152423c8bb108d238e48f88f4915b247c4714853923e214a411c8ad104520ee456883a903f245440f48cf922a233a41cc915107123864a588e091af252c46b4879929621e2421c94b108523564b188d4912b258c44a487792c621da446c96d111921264b6884881b325b406c48dd92da2372447c977111d22764bb889c921b25144c1490b928a257a22cc95d08b123ae4ae88ea905f259c417481792ca205a004c965001118de495863691b324a431b48ab924e18da2d7c9130b5d22a648785ae911f242c2d7488d921a16ba22cc8d908b10ce64558338909322a419c428b911e0a2a40bc88d0515036642480d88013205c004481f903e0022411c823001148fe0279262a437019c90d522780b249ea184c3bb061147ee0bc91faa3ab05ec8ea51e38faa478a071c3bf01c548363e9920ca3b701548ed51a98fa246a28cec3b92339465e1dc9196a32b01948ca518d80c246323a8c7d50ea107960be81e490031f4c40048058fa620120d9c17b036506c60bd81b0833705e40cd419982f206620cac1790329065e0bc8196835f05ec0d743e387720f8a1f4c3b907d11b263eb86c88fdb1f443f647eb8fa21faa3f4c7d10fd1101e1dd8406853305fc14c4503877e140a0c9c17903251fc63e887f087cb0ee41f243e187720f828b3c06522cd45d630182a4918f1a8c463515180ca495a11ec17d047944b603092708f4b) (q (ReplayFast.packedGroup 6 0x21ac7f692cea02b05047ee486b9ee60294028807508123f9c803882f0892418c29c83eb255120be03a84091ee601448ed88d110e6232c90e8693009e029441780c5044a02bc0d28945020a4bda417c07508123dcc02891db238224b434980a520ca3f9c97b882f259e21ac7f6c56f02824c22417c0a500ea10247b991db20ca47044968693105e21ae831843f10d64172417c0a500ea10247b9805120ca0fac7f392f70ade112c01d85390812476c8e0892d119a2424349932320ce19cc307882f0b0a119c9734fe7a3b623240b9804f0766016491392cf25923d9c0a7807923ea04847ee80d3230125164a280ae9ee7029403a840900a23dcc8259051018a10d402e842b20ae49ec827928f1eca135c97292569ee7014403a80a51fce4b1422090810892424482f84091fda3dcc7b64fed844a03140268fec9fcf102421a805d085649ec9678fe70382089402690871ee23fb603c846f1fd302ac41988e709ad3f9e832905d1ece1a1c8328fe3a63a495a4a2c14f128a06927f0c20d0e693f7e8a6804f07663f847b580d500f24b2c40e4fb7a5ca135a26dc4db08664c6226dd09108564212052c075081201440528449086a110426d8fa11f5a3ea47d38ed90d263edc7cc853907e62334485812f1f6b3e9492387b91f693ede91392611eb600a401b846f1f2a142492e83c6905f476c8e884d489b701d40528441086a1124204805109b6414482a904f009e3edc802853907de2324417808d1eca04b40a08fda9f6f016491392611eca003c01480c30242053c96a44db80ea0294224840900a2136c8ed88c9229a20bc7db8fdf011a3dbc01a927b002a4c5c0a08fe700661cbc1e48661214d0236061808c9fbf014403a840908923edc8ed88cd12122324417914d088241e47f180c31fbe00dc035801702823d84970812f1ed2183c2c285050a0e03ec15f8f769fbf014403a840923b623248a6882f119a24247db8449088241e47f180c31fd2405429c812d1fbe183c2c285070f723fb27f1c05100ea10d4224808d1fc6050402892e125513f8e03a8435081201447f48fe3202b3f3c0198509078e119c2368127041a40527f4d32d1fd141e6464882f229a489c9308029006e472484480c320f142268e4808d20f33d7c7bb8509078e1ee409892709fd33d849188fce9f6f01d4204805123b6232c90e804d088211247db80c31ed6489c805814126253ede03a84410892421402884351f6e402c7f1c53925513ede02c922724c23dac00780792606048226dc075014a10d4224909109b63dce913900d025a4cca416c5d70c391b5e22d849689b701d40528435088242041d88449212201340b9840900a23db40618079005e11bc26d900d00a24aa430784d511d2040c40e44db805e01340b9805924c200dc7f185092649029603a840900a220b426d80a51f423ebc7d68fa925f610fc76c8fa70cb6497492b8f5b244e1abc7cc892d2382070c3f78fa50f6a3eda052c4db105a01d420480512472112c36b83b3009e02a40b992fb23b6029446488d1018645344398f73210e3dc4913901320f242b4106812708ce05047f4803301aa0f2440e8665013e42c40d282d50f7641da83cc46d0cc20f2401993269ee7013c05491db238224b4465894125f64c8c83c81c31ee60eb44359089041a09f4392821f0d5e422c3109266a0f3013c05491db238224b406192fb1f6321ac7b540a9a0ae413c342865b246d029636b804f08124bec8ed88cb11a248744758873014a02a484390131f624166057810503493ec611790af0e4a42b423684d6811b01e4017846f011902a620486d7014a476c8e0892d11964874464914d25f6013c99181c31ee60eb40548fb1015e08bc43593309f63416480592cd028200cc7e740a988124ba482c80a89ee741bc435c65b0d5d02968ed91c1125a234443988cb243a232497d8173009e0ecc02c92272306029499180a9815202bc03c822f1ee61c947ba46d78812424c82890810d0e01340e1865b20e20eb47d880c31eda489c93d86af201a24bc4969079126a453443581a5043e09f40f3820d0dad3ec62049051212642040e19071075a4a7c80690591f611b5e84a846d0dae46f43ed8033212e49047f1507985be1ed484c4fb18cb601343438fb11eda1abc497892d229a20cc05780a9043e000c13e91bd041a11b484a5059829e05bc304810720b13ec60268fb101fe41e294fd08120a201340b9909300b2489c94f8f6ca473102401d843f20aa429484892fb009a476c46591c100d6487449680152646429c91c8f6f018601e4055822f0e4a42a2998d0890e4a422a966d00b202a46f41068467024d02968a6804d02e6053c090812323ea034c16881a5014a20749658f6b00663d7a965d25700563f8283cc3b1009a05cc96650598b2e2d9a7d8c0792596495a26dc82d00ea10242b7844b0076136c7d08faf1f524bec76c92611f3214e41f991c1125a4c8c83c8fb089b720b426d905720a2013c828807508121a141f891c1125a4c8c82c90798e4a130226dc075105a15bc225803b00a24bec83c84db212601ac02c90130a724aa40618f71025a4c9e0a08fe8a55315bc493860f12aa2d9a8c1c05924f63dc403c80a9029e04848fa80d31fd200ac41144db807601d40358015002e016426d4feb8bb21fa226dc40900a2136c0619331264e) (ReplayFast.packedGroup 6 0x1e4237802f25a5000e02d869b0366087c93d8621009e21ac9708f6107de2324465914d243a02ac00191c91eee04bc3dc8f6890d7013c03c802f01564c5490e853911960fba310c04f0c4221ac93f83ee8c4f20e40278051014a023402d927b0d3606cc10f807508821124204915122ce189c92589471ede42ac03c868f2505251e027894712ee47d40a7800725b2487401788cb249a3de24bbc9771ed204c47af4977809e01e401780ab1306487428488cb249a3fba4a3c04f1ed64a148464839814a023403a8441086a420402d927b1eda014423780790d3606cc10f8409107240340258fe89073016c21a844922a241c4949897680ef013c1f789a9119625b490e80772099189e03a808d086a1302310d0850a72402a046c0a500b601d42048051011a0fac0278947257a49ec31090b31ee21a3c061807907e2232c90e80ab043e47542604621814a016c93d808d009e014403a84090d0a0fc48e0892d0c42030c035803b1f611886028808d009e01d4204868507e2470449688cb128248744648947014a016c93d83eb20323dd421f92e910724bbc357868500b649ec31086270cb640246f28fdf2116050c0da4f7580b60fac9374f73807601aa102c2051ecb1b1403e498380f211bc841494780a220e403a8409014a016c0468947087e260c83280c5210e013c483927b1ee13b661c383ae920f00bc23788e789ae23a4473914d2382241a4c1c04f0d0a0fc48e0892d13061abc32d81cb20dd260e93d92ee92cb013c91f82292501251e04683eb00ea112c05289458076258241cc08d07d6029402d895f0981187e14682c489b71a940d9408d814a016c03a840900a202342b7843309b6187c4a2483382820b2a30fd27b1eda030c317408d80a20234052883300b649ec967807508124a4c03580290076112c35388090366087c30f84db128a3dbc808807924ae012c94b88bc8c3f087c967932110721c544a38f7108de187a4a3c65b258645147b94839a59e20e48324833811a259404680751066251483a81cb20c5187e85784d711d2239c8a6893d0792188430f86fe90d7402c7b5804b258d20e682e8f6724ae11bc46088eb261d20ce052805b0d4e01d4215808d252620cc827483583c6194a419c0a500b606cc052805b2526087c03a840900a249ec96788350e2a016c035800f1066001c0a78121107241ec9388ed909ad20e609781311f9d20ce4198839125a251c7b248359306416a057c5b90b7e130a056c39d2141001e057800701590236052805b00ea02341d6806b0076112c404929905de3e84929408d814a016c028808d018620d493d8f6e906b014404680c3106a029402880c300b649ec7b0812f1ed120d6052805b2526097c03a8409244e3f9c7b68f711ebe1a047ed882fa63a22ea046c0a51f6e02340258835105e424241ac08d0096001c7db80a500b6257c03a840900a220d480d9013202e1a947da81b2811b029403a8051011a136c4a2886b2121023682a9057014a016c4af84c1014a016c4af825f00ea102402886a71fb606cc93d8961006e4b0c4608831011a3ed47ba4fb7814a016c4af825f00ea102402890051f6e001c02588350982404c80b86a71fb606cc10f8ed909ae11bc93d8f60906b029402d8075081201449139261001e00ec01b81210896053c35381b3043e02b441a914d20a1401612f805b0812136c4a29091200a196c34186a703661abc10f892d127a4a6a7dbd055014a016c4af84c11f6e415e98f90769f6f02944b0803700b649ec35381b300ea10ac12f840900a21a0c7ed931d1f6d4156052805b00ea102402892610076112c35381b320aa136c4358944a0ab016c930800f0242053c10f80af106a453401b803b244e41467db904fa2e241da7dbd2c31f6d406617881af0246087c960500984521bfa802d06312be42a27f6c52707d13f9e02d895f24f63dd27edc0a500b61a9c03a842b0812014482e81b31f6e030c93d8f6a9f6f016c4af908b1f6b087c76c92a49f4318140b24ed98d02239c475893d12623b6203ec07d03c93d967b2865b1ee71abc0e586810d0641ec95e90b69ecb422c3408ed98dfe18843574945928a424c2249090928b10cc21a90a490d7016c204843324f618bc7b7482fa1564274808462fa4ae02a62378fb6814b01d405280a91f423e8c31780a9014a3e8c028886b018e3d6c9138f991f4201d44178fa90d263b64204853907e6233448589451f5e06fc7da494581523e8405281c11f4521ae0548fa100ea02947d1886b0c5f3eb4224862e90d702a47d0805100ea02944178fa908124cba417cfa3086a18be0e08fae815301d42048f73009e20bc3179055089210fc054462f80ea10247b98051009e20bc052904b0c5e401429c83ef119623ac06292a48c5f03142048059244e18bc220886b20ad18be7b2804f209e4a3c01792d5029e47d47ed8509264a0f1c31791f090d70314027868526560fc2417cf73009e014403a84090d26476c46588d1243a21cc417844910d6031411280af034a25147f3810520213f9e7b9804f00ea102402891db11a221cc349886b044a069406288cb243a02bc0828f73009e01d4204805123b62344439869310d6089406288cb243a02ac0018945105e1104464914d014a402480591c90f724062435c075105e11242048f7300a202947f39063200e)))) (q (q (ReplayFast.packedGroup 6 0x7043de911a8c5f00ac8738f91018e18bc8249103005e11bc03a8077081210cc887805311cd18be7c880770056439c959910300ea10242228449222a446c063862e935300d44b0499b80b649e241cc02b21ce20e40df90ca907300ac87388390396446a4bbc8f11151259e33c8198907300ac8738e6f1072071485a495d80b609424a3c28d071e0c124a2c5b10acd234631c819691970d9489d48398072016c41c48c98cde065a313c4f724d1029e2ee92b680ef029c03b44a18a124992053c02b21ce029c85a80ff80724982053c1c70372071488d90cb22a243ba03bc077221e017405384a080ef03fc0538f91006a44641f5856900ea00ac87380772236189c0e090ca8c4f102482485391f9a012c03b911b0d0a0fcc464914d00b6189c88a843b220622ec94990028c4f01dc01584c90e721c548ea40778812412429c83eb1f9a012c01590e7088e445406283ef11962344260921d10e61a5431390cb00b60fac26081b32526087c03b4627809600ac87382250d26416207fc0a70c423e42055c53908220fca053d0492232029c7e680ab00ae189a055c0a71f9a015c01590e70156443c21a842f22361ce40e0808d219502ae88c9049014e3f3402b80ab08120fac02985390ad2251488d868501fe48d41f94945810a11042239103222a093c2378b5681ff00ac87381cb038e259c87740ab881200ac87380c7222a10bc4ae84472526443c881911b2006014c29c802f0d0a4bcc91740a7a092446401590e700f2030403a840901fe053c0559293009600ac873805d00b6443c86585390d26089405383f2815702ac82448398d3619bc40dd25103660664898819681ff01d4204802b21ce030403c90490096446441c910f0ad214e40978af521de04b407f9003128a206c83090ca928b00dc016802f216a440c15d88bd8cf6066241cc085085610d421791032236445412783b1005e11bc92b899b15e222f407f80088c4f01b401b80ab825a400a054c345043100ae91d862721964bac88e805b10723f34054910f009e48fc46488cb229a48744a38f9100f200ac88a80c30156087c8c7911b24ae2514881402b8056446415bc44500e900ae31390cb00b6257488182b72006251c7c8802b10723f34975911d0152443c91f88c9229a48bc399911a92bb00ec21d806e928f20e47e6862721964bac88e80a9221e48fc464914d00b60adc801803500de251c22384450876446c88c88bb2205251e31390cb10724bac05484c08cab19ec0cb40a98c4e432c975911d00b60adc80180a91f2200d4037842b086610d4881911922361a0441740a9815210bc03a40a9856e400c41c8fcd222a030c03a842b086610d48819119223602a445d4627928e446491d82b72006257488d897700b2189c88180330a1201d42238435222a443c8ed88c9229a49941e386550cd211bc85a8f910072260e103819692ef412415b9003128e04b488c495d928e446415b9003037a42d401c9261025a41224a3d23b056e400c03a843f086611142249103221e445488d803323b623248a691bd24ae119c7c88127040e06f485a43f18072064a15bc3f1221e017415b911908664a421f8c03712c2432c03a82b7223210fc88184492236111488a88391f9a013c342840907e223248a692571f2200dc0e190ef037a42d410382bb03250ade01b82b724c2412224dc5fd0ac50ade01b896121960adc887805d00da10d424d911a856f00dc4b090cb10723f3402580fd0ade0fac29c86930ad2251c1d680750812092c46688d1119e2424439893312ee0b444ae832b02de0adc15d8fa102820d141ca821b04f925de41c8fcd034a08bc88e8729223606f44b3d0b50d5e468432c911e92bb182403a840905a20cac15f8585223e04142839103028205a421d8f9115ea030c88a4947825e43ba41cc05710723dcc881483980ae01ac41c90cb00ea10240148039006e42d48018669037a446c22484352232443c284925d24c920e641c90ef00ea102402b912d043a090488d867f0d4e06bc310910f05e23e44824805307e223248a6925709ce445241cc839216a21ae02b8250907307240dd911b225a432a313c03b088201ba310c035121d128693d8f90893706f485a8251807201aa127c49b0b6a1282052c6ed0e710236128895c800701d40528003011a3ea402d824f1f3210cc7d6806b006e04b47ca424f886620247d2805b049e3eb2046c08d0006029402d8075081201440358029007600d401b8fa71eb63e5423780c71f46257c7d9868b0c423ebc2248fad0a120f1c45e91c107da092c29b89671f3118863458fe28497014c90c41b58ec2194a046c003014a189c1258f99011a3eb431084c11b5e06d409688388c43000c1258f99011a3eb40978fa4811b000c03a843f1f4e11247d78051014a1024046424fa5264c6a125c003014a189c02880750c42016c2608fad1b5e1a840d99251049e092c17b82f1069e3e94098883982863e52310c409089210fc31046278006029403a840900a210d421586219f5e3e9c046c05b24f618bc7ad4003814a016c03a840900a2023422484350d3611040d9821f24f6000c06192cf252601ac7b68f6b1ede3f9c7af80290d1648fc28488c9119645344a092af24c9000e052808d00b649ec34d81b3043e01d42208435089210240288839009e189c31080031ede) (q (ReplayFast.packedGroup 6 0x384176428b82ee0a2a09fc177102d036609f80d888b30ed422c53518bf24d429adc5f926814cc61b49330a62f180c98b532d8bae4cb27acc0331eb142261ad90889eeb01147ba47ef80a61fba9a5c6052695124633a8490a6070ad49814fed8cee3fb232ac0470ca941be1b1906ea293179c8a4530188824c02495c069125547ee02391faa11b42340f95359a11e428c1095357a5ba19d40cc935581ea0532954c28d01ee4aa29a9c7930f3a49ba7b7c5fb1edd4d4622d84e109854d3e1a9827107494d361f091f18bca47c29a5c395017a05929a4c0f70ee614b296fd2df09314d1e2db814ca68b1c4c4034da99b5217129a1c11b26094d062eb84e10c3946b68d68154a67f055c7d980cea67b13a499dc4c30b6a187299cc5f3020e055289cc27922720eba99bc0a1019d4cd62b89132a667181c1cc8804a6631db43f5532f8e22201a98bc7190f2a20022a3c38d262e151a996c45b09c21272995c58d26494c5e1c693170bb633e2993c10502a14c96274861c8a8f151c388931719f217ec990c7971001151e1c6931719f217ec1cb8c4d07322eac59f80a3072633041b88cf70be6043c0ab885b104a4c84906861d0efa15bc2a384f30b2633d28f3c06123cd4c861c6931709d233e298fc58d0c394c76388930fa61e130a98dc04523f2415298cc6f323514c5e1cc838d26254c5638b8652a62718240b7531189c64ada987d1eb00c612f217ec79505f94c2e1cc8607100e201438582fc85a70cdc1b982d307494c261b9826303ae0e9419c82d385a608c2248c03f0422066a174c48509221712173c2e906620b9a981c0dd1f4d3fb60228feca5433ec42fe84350cda15ac98085dd09ee4a8297ec5dd08b6189a97dc05922f94bde7488e9303823a72979ce9103723a3a977c269070608da94fd14d253d4ba626f9204a5cf015c25f52e58fea312a8eec01b23b94a7e32d83c8884b109494f4489884a122484752dd807e4b72970c04325b54a8e02392da9043208495152dd8cea08440cb52db841242b27b5c6791ed54b663de82c8a5af027425f52d58bea055a969c6a3080d18be034862ea59b220445a525b8826496a965c329075d4b263cb8562a51f19cc01d843b251d4b1e1dd84bca30303ac8c052c58e2a0952961c7610ea14b0635d8928a55f1e7c18252ab8ec21fb2954c32505910b0e02182c292cb01e40608964a54b0ee41dd8450a53f19cc947529b8316084a94bc673086e4a3e24483e4a50b01ac22752838ed61fb2940c7f51a4521c632086f487eb21c446783f4927724ec8b983c8a4ff0eec2635271820e054a3bbc5df06d21dda937c6db0dca194a934c6730ce214a2933c36f0bce45248a787612471494e27383f7017a4bf2925c8a11165491e0be817b04a503e607c87730a5d45060898119004d0b0e1619140a483078412c52398dc61b6432952378bd617b468a523588b647c424b5231908e2482917c26f01a148660a68e6f049d47de35983fd089547c633b8e6f250e476e04b814c83f716fc2dd856683ef07ec19781f6a3ab027426351cd8bfa4aac26351c989c649d28dec40b1e1946e62f0876b2291460e20284c0a30317443aa87e5239a45128b8c551097d45261b787eca28b13cc2ba8512a10f179c843511586a6098c88a51418cf2066a896c5fd080a131a12dc7970bfe201212bc25b068a095a88fc797241944763cb9174a237018c203511984c244560eb81f8a21f1ba424b50ef8e2643ba881c8b90b5d43be1cb916aa0df17648a74187830e41ba873c6a50361432e27f80e4a16f0d8c8a750b580c206ba859d299098142c6463892b060542be2318082a15b19d40cb50a78e9a3eba852c76d058d427603281aea13319d40ca50978f32201284ac7cf0f9a34da849c849113e0b82848c85f1115423619b82aaa1170a0418985ab855a224444c853311c616ac28950898d9e174c3f2508786de453a83cc87d112641e20f4c33703d20aaa842c7132325420e19882aca1030f040738510a0f307e419b82aca0ef1db43f645a58b4a144a838c1a723ed41be40f88d8a0b31b9c36e8652a09b0db48265057851a0b2282ac673250d41468a482e4a09f228442d504d8bb24022824c6a10361406e14984fb01c9406633a8198a02f13dc2b250138806194a806c19f05c5402e07382caa0131bac8a75005a2820ab2801c34504293fbe2d3847c9fd323c42874fe7850214ca47ec8fd12f53f7e33c81949fb701149144fcf8086064a7e6c66f03293ede0ca81930c72002c0d94fb58116028c132815723723ece421885c9f6310d496d491189e624427d7c0dd05313eb62fd88049eb3143498848bf8cf610dc45f408d80c20232015c02b1eb13ea601f81969ec319ec7b04de5808637927d3c74905313e6630188049f2b06cc89892509f23010c33c82c303313de647d85429eef01041f14f75884e4c2a7b9c67b008e0fa27b8c1e5069d1b1e36381e49edf0e4c4024f6d81b60aec07d4f6b857a06627b0c047250d3d7e8a283c88aa315442a585c49cdf011496e48bf808222fa25cc4b309713796337870385760662380c7010c521c0a6d7c66925ad239e22e86c890730a34182462f8d4e06ca03bc1fd069d00ae03b80750c5e00ac8738449223607044d490ca8c5f01dc31782b7222918be01590e700ee20e4877862f007610fc038805b2196) (ReplayFast.packedGroup 6 0x4d7613983210749480e6af839f1a320ae42f283671a92480c61a86cf01164d749b6831719de0a340a282c8a6db05247c4535d8d760d543b8876526ca4dcc4b88c8111024452901c2730d7616dc1aa870906420e9445a88b310f2213c9ae87710eca4dcc6409203028a33bc1b3819f039a06049b782c4a6bb1aec3e4856f0b1e4df46ad5203851a0d9c2da8145058a06040e6819d24061f1c183856f01fa04e2901c77115be2b6c9c781df0e0e1b22384c37506e632048988cee857334641aa830d064a33bc139837326ba22c445a88b310fa25ac421884f05721b2c2da85b106aa17842f28d551a921c2461a808b222a03440648c810992027438a84c28e131aec3848139021a356c2c792028e1315bc2ba92031ab50ae668c8355064a33bc1b9935d116a21e442188b112d622bc4428273061a0ae468c82730d7617946a48709186a4db4045827d01a2132438a87348e130d9c3848c81033e07340c0936f028a0b329b7c3490292086a15cc32519de1aec3b88765057a0ae49b293731902067c2f28d490d9e30d40a4821b03aa4dba4c1c03f13054e2608785f302a94dee2df8496a6ef0d9407b80990299403e04292b6919707340c082cb058e039c13f813b05c615bc3be87c48e1309dc465808501a2132480743d58ca64e3c0d4830287430d2410d439f9abe34641aa8adf15b61aec1ea870926f61b2c9bb938906660dc41d0839f06e633bc14693930f821e4c3ce93531a92416461a808b03f221fc427813b01ce0d9c1645393851a1b2c3d69365060a25bc07e9391909e04e29c4c5951aaa163c6ad84f30d961aec9c48c3504e24e443e0938386421df41388355074a22bc45888b3113a21f44278367272633bc086813727060b929c9c6cb15be2b6c1469353058e35240c0808b03ed4e462e883550ea64d944b7897112e623c444088b90a260e94073831706ce33bc0a6828d010a0b140c081f6a7130d5456f8adb0dba1b9c9c487c1271a3204135938f19de0c5c9c5c3a51166213c9c5538f8f261e74329538d84ee09cc19083a51c1222cc898884f19de4e2e0868138a7130d9427985d10d960d543a9936512de25cc47888b90a26039c0a68211058a0a346779387862e4d5a9bbc6cb0d760d5456f8adb0f921f1c9b2897111024ddc199837507420e7c1b98c81219e33bc13b9353186a35249c2c08b03f14dde1aa86cb0d761f249b28973117225c4421896f11e21dcc6aa85d10eca1dc43a987c726ee30d49c0c321269d4dde35d8adf15b60d9436e86530d461e6c6ad84f326ee144c2878c8101ce0f04135814d0896021426480d0a6f71aec68c937b06ea4e14640537b9a320d5435d83d50e124dec3e4858f1ab64df49c093858e2a4da29c1c0e704fe0b229c0cd19186a09c413e83210e7e111477b537d86ca09cc19083a51166213c09d813901ce0434164828d19dd4dee384937d0d762b7c56d87710eca139c9bd8734a6ff0504162537d8d761f043b8876515be2b6c273873526eb1c1c3868652a6e72b7c56d936126d11c2635d8d1906aa2b7c56d830d064a33bc139837326ba22c445a88b310fa25ac421884f027204346ad858f0e121b2c9018c3526ca1efc3c8879b24de35249ba808b26e6445464053658ea61dcc3f285d11aa9480e3658adf15b61b7437386ed1a92174c3f287530f7e1e443cd86528e13163c68c8355064a33bc1b9935d116a210c457889d110a09cc18686bb24061efc3be87910f361c22901c58f1a320d541928cef06e64d7445a884326c90f5635d8d1906aa2b7c56d856f07aa0ccc1ba83a106e6320467783250f921f1c3a987730ee21d943ce8d5526c2194c2e893690dba1b6c3658c351a921f940459202a6f71a743838652a6f30214064537795b62b7c9b0827726bf139c39e43d58ade1aec68c835515be2b6c9af87c90f7e0c34192935d0efa33bc45788b1116a22cc1399127110a227443e8843109e0f546ad87910f361c24365926f1a924dd432993730dba320461a9119811644629bac6730dce30d404580d109920fdc225537395be2b6c9378d4926c2194c36e86c3186a022c06480d1013a13249b8c5fd09851c2635d87091902067c171833726df08cc37b93688e131aec56f8adb0e12194c9b78c3526d70d949b5536f8d761c5439a84c909d648bc0458d48a6db1aec8d9873f1a9213249b3536b84ee06340ed821487ab15bc99c810d0aea2f7417282e70266355413f819f01ce14b4640852f0b820e541ea83d3225e065c1b382cca6bf15bc35d8d1906aa2b7c56d87530ee61dc43b28d550aea17446ad935f116222d44b588430fca1b2c9b287c70f36194c383936989ce1cd2384c70903c61cdc39a88e704ee13246a48c3526cf022c917536586ce1d943b886bb15be2b6c68c82bf0f5e0534139808502de0344264873f0e6a4d8413e8091012a45049b1c3f70ad14d86384870f0ca54d7e56f8adb26ba1f1c3cd879f0ca633bc18b83a5269e097c1358c3519021b743848736a6bb0c349abc273074948662f292189f6b0e047da49078816241a9a6c5e126ad4cf62fc933ca2730e2489c533784d24cda92dc0c524b507a61ab81e8a5531dcc95453498cee4d3299ac5e126914b7e22d92dea51317ac99a52718d024c8a8c0c359230136be2f992708157014c055481780be4a22250c02d1b5d0bb601984a081c3))) (q (ReplayFast.packedGroup 6 0x2b440f3829b01b2221c450944305c235640808109288a34cc411809f10c6034426484cd1a8e026427a4863a38a00b48e148238192033c04284c9099a351c27ac5e50dda4ada06cc2e310ea07340e8865d109620f456a8ad106ca079c14d81d9046208cc04e80a1013e1bdc3fa86fb0c0a47248068d47113e1dfc6ac94451a6613340688085238a00b41d088631aa6206400484f5020203a406c477f8cba04340998139006215ec0c491770d5d0b8e442889d04661fd417146ad99da50441908c7f06ea09ac56a8ad1115e22d44599127110a22744218879109e50e40ec944303a207346ac865d0c02511469986ad10ca0274050809f12fe08cc19b82e105c604043bf88190c6e218c41191c50062034420e813a92ff1ab432e8ad515a21bdc3fa91c9201a351c14484cd103250f40684865910a0dd49f0413f95ae079c14d8d5f102625fc432919b051a0e4c192879923264fe409f519b98fe4dfca08919b107a21d406481d1238a07329bfc0a328454dce3cf811b0609466e893932f287135ce08282e495b31c449af4631899a033a06bc80d01ad0e862f0937283fb015c7d040d795b20a34139829b276201d419293f901ae289c0fe8c8081af0c8406b41fd87261e648c9813fa3360c0c38291d881af0d941ba828d064a4aa416883550f9a079c14d83a5116222cc4278d751dee35cc0b78391069e4dfc0ea93db03fa07fc1d08e7d10924d247698f1501ce00b478586630266062423a80d710c6219c09f889b0c621b5256cc80d15b150b6824942ca89b17d48da41d983b21be4119544ba54e412484d81af216a512603291cca66b13dc99a54478132179495b48cb833e232aa22c6010d76163c27383f708a6112c01d806b00b202e49f9c96d0ac94cde873909b035e01942b44ad982de0a6c9d893a304e60d5419083a51166213c45a8879108622bc44e836503ce4cbc56c8add190233bc69a93f3033e0744a229337019e034404f802d238a218c004828702020b82a22c41d099a04ec6a480e70f4550b684d90b5098144c614693f922621f54a165443821a1e0c1735441846250fe19b82e0a87b218c8e2543b806e0b12a1ccc7f17b61c246765437851e036c1625411a82233b2a1ac88110b950ce5bd939d17cd4dfe9bf834ea2bf1c548af543186d2504a9fbc883099a4fdaa17c6eb2661403e271900ea85b0a34898838f0fae0f52a15c32f07494f969f281f2a7c308e43fa93e087430d941d082c4a8531aec22954278eda4522a12c085011605342f28d46a8474cbc5ed530b900e1c149855421899a48ba966d34f259a4452a0fc6eb210d507689a91a4a8370604163541998e6067c6705417868a086aa0ac6032391504e37491a8a823067c63f531d8c064c72a07c3f7098150362f285e11a923554367808b281713341e1847aa813181438a80bd2391501e0bf93baa80b09dc0ed83970e2645d49d786a5227d500e07e8304a803203464053ff8992033a9fed38f27f71f5c0ef834ea7f30d940c68771058d0b6e09e9127110a0b6c29953f7878622b423d53f58bfa47229cec5f527394ece9d980cea7e709ac6778315033e07323d1c0990f45209e413885ca7e303349f7c82911054f2e05c93caa7c32274442819f062a4f82894d129074949561c08156816f02ec92a40b1816e02c29f6c08b0bca340a8edc0f323b54fae18c819f27d33ef485a90b8a7cf062c03553e583020b12993c0a307024c9a9f1c4eb0dda1cd29f0d00d066e08c29efd1eb001647a29eec74110414f069e0865303ae289a9edc365058e09cc0fe820321ab434c3ed90d4a6ff0d94100937ea7b30d94373818d04354f5e1c993d58c061c448b553d380ca06ca480c9010da94f4607680f3004d4f3e1c9828d0d76466c8c9879927721e94382870b26660c0c18291dd23b200940905129a25205429e6c02701e6064416251ed86ce47b29e5c0b3004d4d8e2c79362a7930d2419f8834816302c4013527f877a49fa9e3cce7020e2e929e2c2910ea120864108f58a7870b1c1648043032d4f065018a070ca54efe42988b6a3370a443b2919a84230d9407b85e1029a084416553bd88c21b229ddc28f004d4ee63b887c085b708c416d8150a76f17444b587e4a76b449c0ab47a38bca05323d0c7a30f414ece41488b6a7634dbc15c53af84aa4e9c12c445d88ba117c0f24835a27a20d41a753ad83c2026a9d5c26b04e22f9a9d4c03f11914e8e1ba93a2a74f018492853a58d761cf29d1c373188d4e86148834ea73f0ee41dd844aa73b028c0ab539b87420b32963c3bd258d4e061b29380a73344d40ee5397925a470491f42b1a2520e9203bc365056201da9cac04107d14e4e00e8124a71b180c400538b80b606ba9c2c3cd092d4e0e03f81e4a7030854158834ea6fb137c807537381ee05323d0c7a10ca54dbe997816ea6cb1b3c9c253278be6055a901c4df256d25ce1b5809904311c260519326873f22bc1d242b9997a0e7c2db8d5f1a321aec15c92030e1230d44b987c90f8215bc2c78d5b26ca4e0a9b6c391069d4d961b98cef051a0d9c856c2c9058e03cc85649739abe16dc3848c3504e21b2c1aa936512e225cc44088b90bca352404581f906664e02384c6bb06aa2b7c56d86dd0dce1c249b687c90f8215bc2c7938f1ab633bc9c68317190209ac9c5536d8d960d549b289731172) (q (ReplayFast.packedGroup 6 0x49840fe806aa7cf3b440de8ee0a7b30fa47b98041042547160ac84c6a053180c8b588050e2e1e82176c6eb0e6d035e17680d707124aea812c09101053bce0df8ee491471aec9af477fa722216a06bc2ed01ae0e341cc816e81af0bb406b877f11463bcc1778869a136331468c92a7209242d40d7938b00ca21a2779c8a301ae1dfc68c82ed0c5e0d0c0b794550722057c0ad8cc52092439c434c869239a3442451c77f01ae0bb49ec816f072233140ad93e704be346462a91c5033e228c67c80751de63ae4812943c91470bb41c880d7198a067c1a1836528464ff41868783021a510c81488a30f5e214c16680e70265508e0cf830d0302073443a889d28864ff29ecc0d70efe315417693d90722056c662819f27d201d418c9422a87b0434688543b87f213029f3c0d70efe0bb49ec839102b633149edcc5504d2067c80e810d28a23444a228074a7b31dfc0b750bb8d621f1a3bfc2ed074e0bb41c3877f213642ec82490e7216a06bc9c58065070e0e2c9ec8c47174a457e051915ea7b34f648af80a3239a2f744348bd4a7b351dc5c4515f84d23a4a3bfd0bb05da0e2c1c383710686457c6238ba519de09a405185f5273a2174421943d06e20d141b2933f0192021410c93d907421bb41f48cdb08de3be47df80570efd4cd6271873aa2bf42ec176838b0686457c99a8b890632041480f943b1dc54ef627e87910eca4f128b9d059277a194a8afc2ed07160d0c1b2819f19022e249fc943d06320414a26885b109e04e409980e70f460b243b98c7307d21424785943b206542ee1d482ec90d31e0c0868ecc85db21a4176816e8ff313cc8d642eda1761fe417650bb84ee0bb27f8d12702a13bd6032934a90d30ca44344979881e3cb2434c2ed04ea51f23bfc36522bd19a6146830085db3bd4176832912f10bb6176866902dd0bb606b866918aa3bd43bf81e705360c9466284a128a24f9c176466986523bd2250d3db28a10bb6134819f28a2412c949807524f601ac7f884091ef600a401d90bb0cd20624434917305da128485f844521795146134819f1dc1513e78387db1e053bd63bf80d728fe515c77a948302de51441468a7b14fe06cc352944f0609520e62a8269035e42d40328e9301463e845d9545781ae51fca418cc502de0a341808a7b14fe515aa41c0d728fe31543bf819f266b09a499a5481a7963e82a3fc77f28fb0d941d7547b9ae235d40e58d8ea8f316c42da84c6a8ef0c640828ebca8a30184a2854759d2639ec0618efca8e7116c2634ef580b63bd2a38ce93045e3c12a37d1bb23d60862a36c27f109151ae1fb94698bfa12f29edc05903f94d1e0cf9335863242e277ac365252649ec035818b058a25fe1a482128eff4f6c3bf83ad12f30c940d78065216a3e840b7477fa7b60c9406b93db075a3154662819f06f60c348e281e7053605bc03b897f1d9e4cd468893d51a3217c43c194431dea228c45087b310a625e477687ff0df61dfa99ac25b1a323bcc812944519f13bce3dd87b51de63bd43ed87f51dde1c9477850259dd64cd42c08d0a92ff4f6c1d6816f01ae3154662819f053601d49d8897f00ea511494a8fa080ef0d9403b820705764d1a4bfc075075a05bc1b2816102b225fc1d08d0b288a344408687830aea40a43da9024a6ef17849bb53db84f64f6aa33c0cf10a3210c4285465869e170c04154638d4a01840d9545f80ae517c035546180ae01bca2fc00d017d517628185c4a62b180c98b931522d5516e414888a85670acc1a74ea19d421f6c74f53dba7b605baa1dc36500b250ec0355459851e03942e0834ea7b7035c53d8a7f27b6514c1469459060a1a940d980611f4151661469457822e513e088944ea8ab0d944b0943b831650eaa29c1af216a51460328fa0a7b7035c53d8a7f06ca4f6c146830327f64fe49c7544f86ca50f40ee8027069e02442e18159010550f61b2818b01e60b129edc0d718aa0d9466293e9287a4f6c0c592611f4150f603a831918aa067c0ac9423a03e04349fed4451a214f6e66293e900ea51149ed8fa0a7d3067c18c8ee2a7c31bdc8b553dba86e4a6e02c8124a38b035c68b83292389457e8af806aa38b035c68b836525360e1c8e2536b8efa1ffa94dd29b17b6035c68b836519da4dac1d7838918fe5044051826926ff0c649f4536b81ae09ec68b529b81ae345c1b2838b238b09ec1d751c391de21328cdd295203d45de0078124a2bf49ec94d40d7873a035a899c89d109544be3cc933292ff0254913890f02c9221e2c0813a90c7485c930482384ee1fe60ed80d883a30e54897413f8dce4daa06bc0d704ee076c084c16f01b30e548af40d781ae31fc1ba826b06ca0c8409f80d9051a4aa41928d530212212c43a81d1033a05bc356c391060203f408d81390aea35620e8c325051a07440e686ab03020b14073813b0ade15d43e3879f1ab104261b292a91aa60c9414693f906ea2b5c5699127273a2f6c1c88109033a4ff4181410986ea449c9ce8bdb072223e4442828d064209ac56b8ad30c0a04241d2832f046208cc04e87f90fea4d0c0b28d5901fa13d62ba91328213181445a88b310f2213c0e68181058a039c07980ed02664f2c07e816481b331fc1358375064204fc0f3829b282233b435683a5065e0cb406c943917b6040642e80a3111208c206cc2e310ea07340e8883d15aa) (ReplayFast.packedGroup 6 0x4c445e34f7f81161b3c7c78f891d12070c4b08f7e9efb2e9418c8b89174a067c1ad81d71efa09fc171887510f607349b28181178e0b2c2f2814126213df65c48ba5033e0d9c16493c30282051431c931103622f1c0458f7c9d4343fc051836702ce52144b481d7056a035ca3b92af1d42216442e885b1086222445082370dee4bbc14682c7278619bca1c52ef90fa028c0eb813d06ce035c08087cd06b64d9442493eb04fe0b1c164865502824ffc1274ea181464e740a8937f1abe03f41468669290e0c1435281b300b63a82957d0ff01460d9c0b3948512d2075c15a80d728ee0d0c1c382c727864dfc337885d111208dc37b83a90e6d43fe15a896901ae51dc63f8c810bea0d9c87f921910b2217442d887d10f2213c957828d058e0b240c08141028a4b849888c6aa5c3022c36781f6a55f311c0828319026604e4073856f05961f240c086ab03a548661c285f5289a055499c8c4701fa31e48f8c28d255d43fe1a183870592311c0738105236a0c64875c85b109e04ca4b4d48301ae0ad45f3836702ce2dec1c080a3186a50cc42e885b111222844b494ab07024f045ff828d070e0b1c16492e1075d25a606b8167056a51dc06b8be716f60e0461a943310b6228442e88890bea028c1b393b7010a4f0499f8bff09920a3416393c30caa19bc1278735183e1bdc238846f047243ac0e190fe856b520c90c86cb056a1d4c1b3816725de09940eb896917b6279c4f5835b29262f1c2f2937112de25c4478888103f20214271845b074205349788bcf01ce47c42e8914517aa5254a3553718ea61f942e88773179d25a61b381670ea60ad490c86cb25de25a404283a10116028c0eb8265290a19c4a01828d070e0ebc392873126e2217442d8889104a08c40ce83030cd21df43a280fd0f3e1e74a0c85e50db605348ee91f4a833352469d8d410bea13d29b8c0a3273a4c9c0a88d491ab603f422d948726e1500e05181d704ca52149bf810110b221741ad896b11121f9411885d1283125a605181d704ca52144b4835b03f221ec440912712e2055c2cd87e4a5df0ad41b38167290a486436580d70ea630cc5bd8c35014650cc2fa885910ba216c4b58889104a4bbc04283a1184e17443f2832f28ee08c411b819d0fea500c0cf8bfea8070a341c383030cd21e7c07e84f518594da62c083c30a1e16a423b52ef856a059c06b94ab276d4866a41921888bb11741a75219a6d202140b392ef01164864a578bc6a4334da4977808b056a075ca55808501460d9c0b3948524320a341c3940310ba210c4448231046e067437b83030f5650e69ff8734a8074e746a485e528054866051937f10ba216c4218889114208dc37b93eb24321aec2758734a7d74f0466d537fa73a1c246775219a7fe4862977d4ab056a059ca42936901ae30cc61a80d706ce059ca19885b11422174444884310b225ac04283a1184e17445bd80a30ea64dfc06784c907524f045ff828d27d608c4977819d0dee0c0c3d58734a7d7132404281d5065e0d3c3f285b70b8611c424e8c1ea78304140cf831928814dfe1d7838727d62ffa9b4d36904be035c15a875302ce520ca1c85e527824edc9bf8968a8731d4c06b9485276e075c4b49493278250e44f389eb246950e605194ad28074e7456d8adf246925a6a428bdb12d2357a9e0d4851a9225a45e3410197b650e4a088100a76f52145bd8c35014652b4a195369856a0d9c0b39489075e0d0c1c39368a6ff075ca4953698ea6035c3b894ab26d24dfc8d9836700ea39ec0a0809729194dfe0eb93b729262f6c676941101464dfa9dbccdb178e028c9f55369a90a2dec61a8969814652b49ce42b58ea60d9c0b380d718fe2f9c5c4835b26d21b2c9db93c1010a022c1d08c6b18e617942e8814d07521f9407382b512d225bc89388f1228a31e45138a230eca096c9378c810f3617d41c2944d02aa500c62353c198fe4da433886cb01ae2f9c1ad836702ce4edc12f87250e62035c5f3835b1712288c3a987650ee631cc2e887e512d225c48938843110203240fc809d0666130499c8c7926e2100c23093c0a76f2e243a99489075e32041c38c470ee6513463993b710b14da606b8be726d202140458c6b295f17949885369a95e17949b48c6aa95f289c5119369246a31aaa56cfb3019148d63b98367292a138c39a86bb24694da606b8be7144e288c3a9908912e2210ca108c610d7652549b454ab81ae51daa54c26b04ca3032a53c3f9097952960ce8302814f138c05354a380be047aa50c1d703e5506e13f941b03e544ae2c5912aa93f0c64099540198aa500463f549d84fa1ceaa4dd3cb292d52662ee8496a92f18148e494958ee21d949ba549386b642249009364a92318148e4548fa6ea4722a46c1970589522e1bd838319dd4f861c09127110a055c11b85e927c143060e490c0a9130e341d75487851a19a4a318304a90b0e041c18bdca9070e349ea542989ce50a2a3fcee31d9e0724776547d8b8216dc2954f5f88ea3d7aa3bc26904de2f9a06bc0d722921db406b545b8d96421aa2bc6a50f81475646e884308fa033422b91d48a2711f42d48512a8ab13cc8d6c5f323594f9ea2d8236a7334f9c780415d82ba045c0889398a87b015c02d8252a83b1f4499988070c0e1a74a0e5347a68e3312a11c27304d231529fec389075d400e80183ae83fb))))) (q (q (q (ReplayFast.packedGroup 6 0x402a977c09f04f20362247c3f70bfa4fca084c0bd21650366084848f02de035c04f940901b202f49a5871503c6095c8a891950e6e18e437a52478fb607e2920c10d020a2f528abc0e7029942ce38a82569f6703247d9815094f742cc12b46c7909e216a247c329021112361e691568213027c06b83670d8e0424146838f0f1a12345698ad702de2b4453d448d8d8e042404f80d7091a05bc53d9153091d29ee53d828d20e20e3c1b382c901e603b40a08ef50c7a4f0a77ac02701620784a32448f94f6123c1468367071e1e345684a7b871e05ec92381590cd112363638109091a027c0b7828d20e229ec53f8367071e1e3456882c901e603b4058802703c23bd2838c11720e13bd61c7834f04a6069c0358d70891b035c139826f1819042624683490d8e042404f419181e606441654e098d62515a246d37f0d8e0d9c04f80d7091a2b4c56b8c3319da345c1b9835304e205bc18b8e09269e0d3c45888b303aa21f442792ef07423e046a994250116039c07980ed1a8e02c47de80c3219a04ec27585811a6512362469153013d12369bf86c7013e05bc246871527160d9c1638179059203b4079809f0162490412b8ef5004d1236363809f0ee21d9424693a127164d829d0ca7b101a2b6a246c6c702de027c1b3937f0f1a035c246938b94fe123e4068ade891b0b743b2877106ce194c35887370e7a1bd4247848d0142053407680b12482095c0d58026a6ff1b1c95d809e85bb05f40bd8254816f02dc16e537389fe047a9b6c4610c4d434e869905b03e23e028edc367074203dc7be4df1858a368c0cb4d6f8f061ffa568c28d0ee21d941ea478d8fae1e32432c4f70b1217741e685288df7045c08880268d8f027c1ae93fc85bb095c92081a7004d0a263ea93a0850f1a8492841d986d241da0c3c07f0d8d040689e8100830b034406484cd013a503c67c41018bce421ca0e86c1100d027ea138101064a027a050c5e506ce476a04fd36d265e4db40b394012916035c0808f7f061a37c40eb82dd15a22b546af8d17282233b41a983a5115e22d4442886505c621e411981d90142027c1438289039a1bec0c2818685bb4db40b382dd10d333144068cee89434a4c93d814c85bb035c9b68167280237c41ad81d704fa3dfc1b3829b05ba514c0cf816728a2128403a929324f64ec47bd814d101a4fb216ec7cd26da059ca00948b01ae040413e8f7f061a056c9b98869254e4e2c1d28d6f1e123aec45782dd0a654dce06b827d05364f6ca28880d057201d29b8cc35101a30329b6c101065205ba9a3c4f70a6214b42c490a2a55f13fc2e25235833a0c0290cc4df125547ce0738134a1ab216c4278136a027130c26084612025425e1c893729f53138c9024f8f8ee647b243ac7730bc221d27becda31f520b12750c393212d368e1628679059124de04586cf0b5313341e191f301a10406080936f284e16a2419c391060516a606b81011efe0a6c7be92190b52368c6af8d190572035c61a81d706ea0c843028d3506aa1f3406b8c3506ce0e94458887d11ba20cc9b2940d010a35240a684e308b624dc98892f106964c6a6d1cf7d243216a486a80d702023dfc750835303ae0e0c3e783670c0a20345698ad706420e94458887d1066021404594251a8e03cc076814509c624dc9e592df0522523a419c87d06ce3e3c0f98da3030220ca49bc5e506ce0b1c9778181126e4c4286ad2191efa16a40808d1701ae3dfc7508367246a09f486a90ad1dee0a349c59346a46b0d9c06b92351a0617942718319198a0a3416493c302824b7a91ad235051a4ab618c8cc4a46b075c1ad936510fe213c53d8a7f06ce47b416382c91a16010c07380ed27960c6466283912686520468880fd0aea04d27b2c06702493a86606880d186516a63a980d702023dfc7be92191be2075c2d48ea10bca2b7c56d8367255e16a4080921901ae3dfc7be8df10ea6075c7508adf15b63d922d4c101255a2b5c569921901ae3df46f883670b52179495781010b522b5c56980d71ecb025c0a085e506ce525c91a949b02be05647b294588b531dcc6a987711a2e2b5c569875301ae3dfc6a3808b0c0a52542d4949d0d961bd488a84611106130c414809d019116a62e784c909ce34cc2c083c301a220fc46e88ef08f216a428752ef86ce02140a093e4a55b035c0808f7f1efa48646f8875303ae524c956880d06ce29fc53d8d030bca4abe0a680f301da526a956c085029220343b9875303ae524c53f8a7b1a16340c2e892010d9648d2900c35b03f248043f2521998fe3204080880d18a943fe146936c9f1f21f4a0d8848856b0ad49ce4f898ea64ab27bfd3ab295231527bec10102dd3a866af94931a9137c660689699866203461a4101a84e0402465d1271b5d1fe62f985750ff121d607b912a8203520c08042b590be0ce2080c969056a059c750810117122f6c5ee826503ae52141ad8874913f1bdc39e48758f9a0d9c0b38b8901ae42b413f8343051a0ebc5d2872f033e0c64171884b10ea1f0446590e7113e37c4424410186ce059c15a89691d4252ac09e80d7215a09fc1a1828d075e1cbc7be81d7290a4dfc08088590f9a0d6c4244f7d9902311c90c810506321f2442d856f27213a864b482b502ce035ca3b8ea117122f6c5ee948506ce059c06b8f7d051a0b1c16493c3008605040a2866f1efe) (ReplayFast.packedGroup 6 0x546677581b91db5545e2f28496aa2b54544c5826313115456138826b13f1232e465891681e30a3c07848718c7221c2a89c5cd0b962d6aa88c00d001602faa87c4cf19e52c4e589827304d23132589cb3f04ce2c4aa86c67307c14e563399394aa17215c0aa550780724ad2a3fd5072a123b4c0de947eaa13541c0e1947eaa0f3b7478981bb28fd4e6e1b28041008a4e6aa82cee11e02070c77b5503880e190c281455b8ab612e2a80cb1504c62c1290cc5cd0b962f2257ecafd243153fe2e685cb1a0953f62688d20a7770d9c89e93bb069d53ee0628f3aa43348645f0826f16212bf61398afca9f31bb427194468c9316d425e428986ce19249c18288a9ef13442678c5aa01b0dec80654f58b9a172c2e48d3ca7ff053401385b301c94e4e2df84c695fb099c1368afca55b160c268841e8a8717ac2a14015802a4e4a90cc26904c22c0a115c381027a08aa8d3c763255941fe2ef93fe836b4c5c30181b50dbe469a83dd07b0fea41fa0dac1b524320cec40254f3833e4072a78c381267153b613094eca9df21f40fa54ed83ae08ca127c6552132481c127422ba24e2274299815104560b82a75c28128e5522e0c18c98a78f060c8035241a4824f1aa20c37d29153e661c68f989f9351047e48652a9d347ec0cd8675092d528ea7194a2a84b509465d54e78bc214aa080c3990fa60dbc08054e584b60492422c3731089538e00e8017017d3f268ee8021017d3eee7dd8fa5037a3f22a70c17f00460064090830a8de31bc43b487eaa9bf32bc2ba8cb48e9b1d3414c54dd8502413e1be904ea9b7177c29454d98b6648423d1c6710ef51b1e1b587a284a70414129413382661b1c0a854d7a4c2401a9aac5e106d602549aa54d5837a3cf26b7c37f1add534e93d9398a9a3028c99f54cf907a033a9cec383273953367ef90990fd5532e94980372993005c07d54c786fe17d408290eba1d60552a62c31f1da5530e9038193007239f2a60c36328370e1ca0d54bf86c64a0aa5ec351055952ee0218212a9730d441a98bf2a96f046c9a5549f86a20a041d2949f11614016802946aa96b0d342e254b38f2213f42b154b19dfe3c0420a8efaa9571d4c3df54a98f221e6c82c54a58bc2189aa4fc893293703ac15654979dea49e2a4ac22105c1524e27f80e5069617128e3c6a3238d523e26680d0a91b03ac8a2548b90b622846b9548786fa0e1467754778e2a1cdaa39c1d706ae21224b9c6ed12e535ce14083131ae551ae1ac87e4a8cb003400e80faa8b302540a6429f90fa212414f81f4a8af1e7c2c587c2a8a7216442e8849111209fca528230a5570db49554845861e21129bfc76f26fd510600f8019017d48d619b827f246a08c27f3c31305c93f961bd8fe68e9f1d3c27f82988de70db437991db1fc950e62808750a3cb0dfc6b78783021a4792a1bc59500d935be2f88d6ea8671cfc2578736a84b0c3c676531986da4c629d0d3a115a550768c787c6a8370c9c1d752838bbe4a0aa0cc37306f233baa01c107026d4ff689393fca4330bf42f194028487116c12194732432130aa06c3630fd9500e37791a98ed21fa20dac5e323521fb436f86ef0369500634c8652a7ff1dac3f453fd915e4d3a129c37d113a449c1708151033a027412953f3861e33ba126c373269d061e1268186a7db067417053eb8b2a1f229f2c213047319d411c53db85ee094a9e6c1db22764f0e10a93c1807e4ede3378198a7630a549d5c76323c508e601c8198846b08e41998234a7171df43e35389891a16fc8db537f87b219f2422d24b10894cd638a9334a6e31a6c9d3524ba4960e92977c37d27114b6e4068cbc917b011c45e504f821e17cc172904f02a90c5613c93fc86230c44645831b19890c46188831519314b56007801700d54ab63b78652a3b7086410a875f807e259a3adc79b08061aa2311c75f0c461d6a8bbc35303e9455e77a91770135027ea13809ea0e305047be4ef5802a002c04d48698bea0e140aa46ad813a50ea11dc38525a9061627386b307f2113a06cc3212559035e38a91c8813f0614192809f030a0a341c788691dea0d9c3c68ad715a6036483880d70fa608fc1a786690606078408893cd0f41035e9778ef51a2e357c1bc809f030a0a34434907125de3bd468b836701ae30cc1a98ad715a6036412f91db0642354c1d288b3109e1ab411f823b1aea4a4c6d14ef5a5de21a40c2912f27424e2c1b3809f051a0c94838838f01ae1e3456893c303220b2407681411de93d966ca87db1b2121a6977816e84770a341c7878d035208ec1448652830b061406c92ef02de097c68b80d718660d4c676831706e60e9445a8843013e502406b8c33013e351c0459421019234cc04e934b0e2a21a20c2d2ef02de036412f8185061a027c9a280d7017a4d2ca04871501fa21a406b937106b63d944068d491a6a022ca10884319de22d4805c37307493d966818cf90116508449b88411a16213c3b985e101ee04e4895857b1a2121a63028367288a139c26184c10b6a118c7b2800f01da026c0a642b9810a455a0c2c09f25de05bc06c934506ce02f49a5940910d2035c9b880fd04be0a6c0c2880d0572352469a808b201650820c2c0fd013e1c5412f8d030116402c0689421099233e426081850d763d9439a800f25b650da805c83f108221f44b5884f25c24224a4f81810ea6)) (q (ReplayFast.packedGroup 6 0x24fe91d84891afd24e6439893f028224e249fc87324761224204893f1ec256e41a087bd0cde1edc1a582c90d8e06524a6c5c30b6e126496e8496927f24fc4398043276e0d2c6f28f9123d924e62e185b71272195424c872d093d24fe439923b091216dc2e0893f117a4b44adc493f868216dc1a585c10ee64b642964939869a170c1a085b70dda1274399821890e721cc91d8d8e90e7122491d88ab081221cc84748ab9afe103c6bd4873891248ec2048d7f081e35ec32a88bd26ee3d82244c4092442122240cc34d0682064c0cc867504311bfe2e185b725464a2c24e451f8e62382a244c6ff2ba210246c78d7b117a3d8424486590ee63652244c6ff1af605e433d95611ada10247b08505211e119c45e829b0caa079cae88d8f091218cc31a88191b0a10746c4851f1b2a1d744a8889b0daa24fa40cc4890c6a1bfc6bd81790cf655846b684091ec2141445e829b2ba2363c439893912a6070c3ae8d75057a3652244c1790dfe35ec33d95611ada05ccad9869f1b2616f41dd85b70fae170c8e38d970cfe10247b080472ba2363c40c8d85091221cc6c8889b0d7a22ac3a08d951f223dac6ba851f1ace04c46c4481982e610247b085052b6619fc45e829b083a362428f8d950e821d744a688190d7a24fe6c881c1254635c2439d5b30d3e364c84784670caa079c24492731b211bfe0bc87d50fae0eec43986530d3e19fc2de85b70b86471cab095d30832106c32d83b1081248846c48d851ada365c6c984ad1aca08bc7be81730e62364435e86ff127e24943a08d9503861eec6ba53ff9ada3df60e08d7090e7574c20c841b081218dc9108d848c6f19e433a865b07620d1c1a584ad1efa0124033806900ba35a46b68d891b2236546b286870956364c35e822f0c6e365c3da8301860256f231bc1730e820b7c31b887303493df61a085b71efa010c01f814c9efb18e4256867507760d342e183410b7a0d1c0bc80711b12560c0b28f7d010613a40b793ff032609ec10c4f7d8c7212b4ac183470b7a05941dd84e906820d2c2e0817902de050407280270122064c1948f7caba757446c78409244157460bc866f280156f63ea87d30d4656f2ab0c7d70faa0eecab055cd8a6e0fb22acc5592b99573e02992588d9b1b340028924aae73d842909572ab9b1f543e986a505fe1ea2ae5c0431ed957262078f58917f011c1a68341117e4a5c10c54018fae1f541dd9400ab8f00fc10391e8ab8b0eec8e355c3aae63d82ae0c475079156fe2558d92ab7b15543d455bb901a3352adccd891af610346bf55b78a461f02adacdf700aa38faad9c7d70faa05e41dc867b0ca556c634286871be938ee32d86591c7556be00583e2ab5b0ca418a55ab8a6e1a3c3c555a98576481aad3c37706a20a041d2822b115d4f6e1a493daa0ef0da42ec9076ab4b04148da831321a945e622d91788ebf0af43af528b840e195249dc475005e24ec94555a39a6e4cc465255a1ab421e7c3cc8d30ab43333c3cb8cd4ab3f3be42068efaab3b3c2c2068f0cab373b9c2068ee4ab33060c18f905aab2f3b542068ed6ab2b3ba40dd8f0eab2716fc2da8528ab231754294958f8b721872ac6c5dd0a51400e1af9002ab173d243ed8f4c898b17242f584c5228950e62ed814c91cf1ba483f480386c6504a3bac39710051bce0ed82770de51b7e36f88e68ddf1bbc3ba87f085db09ec17653cf864a4f3a92dc04f24b51bc61b686f0a5530d9c9545309852e50e2445c88b261142361ab908ca2e317f48b8507986ae41e2858c0672161501e1b393d1280e0b32ac4c5830afe33d2864c1c703724322ac3c37d070a312aac2c79f0ac5560e2ab9562ab030de41ba8373189555fe79084191e8d55f61638e6f058955ee19d8304956715dc2be8ab29f5705ec7d555438cda550a779cef31e1555e62f685ef0bd62f62abbd559250d55d633b83e8aae7147c16455718bda17bc57d556f86ee4ce2ab6c06523e949560519254aad751d406080c51d0555a62de85c30985559e2fe8564aacb031c73853938b724e4aab1c067080d558635386529d37160c60c4e859dfe3a1474d5395892a4e52aafd1670ac553eea7d8e9aa7373c2c2078f0ca72f4e5c938418d8ee2063233ed39b07c506360c6867ca2e7194c0ef9172aa7f3c84a9f8f46aabb3d1c0e08eeaaab73c0477c840f1df5556631c84069d0b030474255578b7e16d42964f8d8d9e3e32aaac2651821554e1a1833b058d554682481b30722045c7d05277a4ee131aaa7c01d001e026aaa6c1b91dd155060bc9540aa97165422955498776551a26dc06109b5551e2de85c309790e861b383a0aa8b546477f40f189f603c2a82c3f90d51267e4cf84cb13315176a2e9504aa870104943554182fa0852a9fc40f1e5d54f62e585c919fd54ee2e585c918cd54e633a86f4aa6f2d742658b52aa6b15fc5a153ff86ce4f44a0393fe97c709ac5f144dba16a136c41c4b558b9617245aa55339ec2545aa98d08f07c2467433b82caaa5f031c742552d8cda4a1aa95c5cd0b923432a94c57f0af23422a93c57f0af2353a471c8e3116d54965878b1d04c62d2a9cdc0472735548e302816eaa4339f477b80c71e1d547e1c08c4aaa3b3a0c79f84751e3d19262d88648a8bb51740e081cb1dc5517677681bf1e250a3e147834b05225172a8dc367280e0b24163817927a1) (q (ReplayFast.packedGroup 6 0x170c2de84bf120f0234483886b1ad9241e0e08db08ab30f24019894d0e7e13742ac95c710d6358a2accd990886359226ec3eb0b8616f496b43c992a6094401983eb0912170c2de83c910e613747328dfb0cc2497412544dd84a212246da43c984a2241c01789530066253424486751a3a36d470980c7079236dc0468dfa87930944019894d091216dc3e887d30b8206fc6c78e2323421c0c2ac8e690a62372c1e4850d118234fc69e88eb101613726dac6851fc536c64358d70920f013c06189069b371aec546495d85364f72128c25112a70fac019954684a3254c71a866f0faa1f5c34a91dd04a235ea4a9c033129a122434289531b6224fc467893312ba382c68e93231c6d34763eb87d10cea082437a495d8912072c70d8d7b234238ec357495390d635ea49fc04f24b121ce04684be905f1a54aa347578f6e1ee472781311c3d1b363eb87d502f219bc35986528ab3196c3328e688887081c093424b805e570210ed27b1b5903fe35d939e8067110c07f8d8f01fe35ec10e80330ade03fc3ea87d11aea092c33c8f910a3f0af4a3e877a849703fc342821d1aea196c244824b0cea3df2125c0ff006615bc2e085b70a52110c1f5845109121f446ca85071eca34a210ec443006615bc1f580ff08a212242e185b7061a070c0e5947b1af635b46d48731043a19e47c8898328fa359c24f8d630a1211d468e421d861a15bc0978d6922ce1f1207fc0330886122401c80ff0cf23e448d081970a3e087432d85591b86070c0e58dbf1b821cc497582071b9a373c6cd9271005e3d7a10ec489088600cc01c80ff2342147c3428e1b043a070c0e58df31c164bac71c9271125a47041258dd522ce573471e45598912110c019803901fe468428f8685105d147e7119261025e377207fc0330ade110c2db85c10a52147c2ac86cd01fe3772366c12f1c45156637e8dcb01fe04b46ee451f9c761a1401984890a3e48f4125451f92ba00cc2b785c10b6e14a401c851f24c237440e18dd28a3f00e401984890a3e03fc6e880550dfa36f497688ba8a3f49846ea421d9c3638dc0e5851e80671224366875710e600cc7108e630386072c6c48df91c221a9439892eb043a397472f93971b6900ce49f8445006621cc32c86850ea61d5c22184890f821abc49691c11aea070c6b685592b9e35a249fc0750c3621cc01987570d9a110c6ba86590d0a12243e887d30386072c03a947b1ada36a46cb87db1a6e34cc357872b101e24b46c98cfb238248fc13c94631ac921ce2218e5b056e363a019c6cd088600cc72d8e690f5a39aa019c6cd0066196c71d8e330f5a38f2019c75712a624bc8a6893f091238cc7108e610cf23e446e48033079221cc0e58e1090e7170c2de85b70b821cc443949538d0a48b249fc93f0eae1b344a987ad1c51254e0e18953056e35b24a9c9390f5a365a49fce270386365449c8e008eaf1d5c366893f056e365a49fc7b50ead24f671d868524791d5e22183eb1cb61a1472d893d1b1238cc24485b70b8200e48d085291cc21d5c6e49291057653223abc65b0ead24f67198e5b0cb612242db85c108a246842948e610dfa1d5c6e446fd80720aec96a80fa8d9b110c1f586fd127a1b3472d8ddb08a11b3649e86fd0d1e110c1d984890f76111449f8d8f1b2a196c357892f125a45348e095c90fde359c6b487032b961414366493f888a35ea49ec6fd0d1e110c244893d0f7624fc71a8e3b0d5e24b48e087ef1baa254c6bd493f8f76110c7b68953127e1414ae591ed1b2948b624486aea3db14346b3493f927e196c2218f6d12a61eec34783b309121b347bec7031b2a359c3abc8c51eb11b3624486751b2a0f1632d87410d5e24bc8a691df24ca0f143ab86cd1b2124fe221893f1edb1df41f584890b7a1f443e985c10ada3db46ee85410c3634bc698880b1a593db6244868f0cb61abc49691c10fde01d46b44e25a47a1fba49ec4431cb61bf46ed8d8890e739744c188728dfb110c9c586fd08863894395893d1ccd38967118e1328f606fc49c8dfa927b110c3fa893d127f254c6c7493d9c461df41f585bd068e1f4c1a585c11bba15b4182854105b233aa37ecf7d0d1e110c244865b127e1bf4357892d23821fbc6e989531ae91bf634784430912070c0e586af125a470449e87ef1eda51ec6d4872b0dfa364a49fc65b0d1e122471281c30d5e24b48e087ef1eda51ec395893e9c4b196c34784890fea1abc712892d0e564704a3d87ef12a6374a7b6c9531ed93df62218e351c66386c0e18d7b127237ca7b6c9391ba1376e01c8e330cb61a3c24485b70b8246842948e610d5e24bc496914d238257243f78dc91eda376a6d4cd910e6235c24a9c039088a46fa381c0430e0524e601c8445245921ce23a8da888871cb443984431b2121ce1f585c30b7a111c3939507098d110e6bd866110e636546bd866f0fae1f542db87d10b8205e42218d970d2e1ec432985291b123d942838aba888736546bd84890e8224e46b380431bca4edc14d877d0fa61f0c7b284432b461c9c49fc7f51b2524e66ca8f590a1a230c4a98f650ead21ce7c887b71ace36243dc81311ae9122691d84091272423c49f88731ed61ac42444f6b9b0a102c6bd4489a476102449c908f091256e4439866f0f7a1edc0bc87d50fae194c1a083470fa21ccc39683af1ae235d47b283a31509) (ReplayFast.packedGroup 6 0x81e2448681000a196c357892f229a495c02e84c9129a05e410e92dd0cea3474ab08da10382367a0c7c06907760014264894d09121f5c1a687d5068e16dc2e081791cca38d46c792dd0cea34746d595610ca6384c2378dfb0d3e399c12a822718b610cc1fe81bf1cb631a47118575079214a4633406982ee01a2047c7150c5d01a604783bb000a12243eb87d502f2363c6c98d7b0d3e11b432986791b2a063c6b18251264624bc498914d11d63d646b380691ada07046b88207240e0aec0e18d7480d301a44af808d1ae2359406284d684a3363c34386831ada365c034895f059e51ea0c7c46d0cae495c460914d113624bc35786290d0e1b546b681ef00d2257c6b8408f800a12240bb8d8f1af61a040c78d7104a2358c047925684a3001437b84c9129a571cab4418f800a1bdc36584c904be1ce20bbc039213d023e8a6892f264500160198005011e05dc1288e4482ef57446bf84470e4e0f14724408f82ee0014019808f031e392470e81cb0795023e047818f831e56fa047c08f0cae00cc2448d7f0746453449786af0d0656c495e8e4c87971cac7064177800a1aac0bb83cb08e651ec002817708861a041e5808f0cae12249948d7b011e195c3658489229a477c1258d63040e260c9038679085a0a6c6ca85071eca188a239c3cb0d02023c32b848908e624bc8a68d71079235ec6ca824b1eb2358c6b382072b510f263ea87d10cf23e441e44473811e195c9164443879600cc6bf43cb811e195c0198489031e38b470683c5088a390c938892f229a477c12588bb1b4a37141038f91240e392c14d85070cbd0f1601c86f70b8616f495a84c682ef00140bb818f1af600140bb8681011e195c365848912760f2c6b1875f1b2a23141d8868109123d646b38703085a141c1e28d970382452c6b6442d9b1210b431b43cb84be1aaca3d43a3806638b424485b70b8246847258f591b8a1bf415b852882ef00cc04784890cae38b449d8da5038237d44d48d7e811f00cc24481771c5a391c33a87311c1a1cb47228d7f0072066414d81cb1c3a468415d8e4b011e37120bbd5d102ee09460c78d8e82ef05dc398818f1b2105de1a6834702ee09440c78da884a307046b6818f885e48820bbd15d0c5d00160198179129a38fcae88e51000a394c33a8d1d2ac205d670781c11bed00161288e2f006638fcae88e510cb612240028e1f02ea3954938892f229a092c6d382070396383a0bac0051c3e00cc71f95d108863942002c0331c7e574472883a31cae09440f38e2f0cb6358424487cb031e37dc94c806910120b441798dd91cb21d0434180051caa1abc49689570f1614d429d92630796393a002c6830e82196c1d886bd24e24824497892d0ffa1fec49a914d124a255c93986d302ea00140bb878b08d611cc3f1891124c9063e0198e3f0746395c1288e2f09ba063c84f8d8489bb5744728868702e6196c1d883bb09121f5c2e187d50b7a16dc0bc91c70e06194c72c8dc70d3e1d047ac91251ca90e8e0198e3f2ba239443ea87d102f219e47c8956107460f263dd851e874737dc0e18e1e84a300cc71f894d091209446d383c91ca60e8c3668e56874738bc23a87db0745110e0e581c31c1e36149758df687471f4469083a3079710cc6c243c98fae1f44a9c43a38ea638bc2db87d10b82393c29485071a7909460198e3f2ba239447178489007e481c0cb829b0cf2395c12882bb011e371a128c0331c7e5744728894d0885023e32d8f59104245343159328806712241f58033129a09441e483a31ca21a1432d84dd1cae156404787571b4e481c22182bb0796371a221ce1f039636142218e0e8eaf00cc4a6825107920e8c72883eb09ba395c2ac8e530d0a122432d88c50495156624492dd0cea347470781cb0382361470f8df700724af438188191cb225746e3408f83ce094401983c90746394432d84891ca6023c72a86bd0ab2369c23a8901049515661e480330746394401f82071c1e07046c289611bed023e1e4803304a20e8c728865b0d0a12240478da7040e383c0e581c11b0a387c6fb92bd0d4239648ca8e251bb1023e1e480331ca6079c12883a31ca2196c244802f08ea092c46088311b0a21ac6d98079011d137632d84890b8616f433c85591c1e34744c18e531b4e11d412588c111361b340f392731caa21cc6fb81c309b91b3633c8197007236122acc1cb09bb36148d08e1e87470f2401983a31f221d5c6e343a380660f24244894d0cde13743908e551a3a383c96e8da712ca36cc3eb87d502f2156434d806124a2194c0098199064a383c1a08347074515661e480331cae253426e87211caa3474707825109120d341a385b70b8237dc12a8227037e387c6f28dc70a62143462e8a1d0d99137601983eb2a8e0f240198e530cde12243eb834d0faa0d041a381790d2a194c00988c90e52383c10c84dd0747387c1d783a30d7629ba26ec3c904a200cc2db87d10b8237943af8dc70a62395c28687db15750f261288033129a12243eb87d502f2254c1e4866f0d2a4774329801311921c841a683410e52086426e846d1b35137693d8d90879309441e4846d08de137473292dd1b55137626e8251079211b42378033129a122468e8e651b5a260cae386791b7224f449f44dd806636c44a943c992a600cc4a683c90ab24b7468e8dab09ba241c6cc4db187d6)))) (q (q (ReplayFast.packedGroup 6 0x1562315c0e70c561564311462b8c46039c012801b077a0ee41df85e10b1614c43dd87b71b1e3c4c2e2812b1d8e1814090462980260084401941f0135188e55b80eb044d15661dc83bf29cd147e1b7814c8a1b0c8c76c44dd86ba1372285c7d10bce44d226ec28d06460b2226bc2691459126e35d873e89131cac40344738bca026424f40cb813a032a221c3bd0772443a10ec5db043910e627485f90bb6187221bc9f7014628ca216c80b15090f1640589b485df0e248e740778026102400d806d00ed092e082810d13c901de03b82ef049612243969086849701dc1dd83b905de18f400983c50e5a1ccc125933103321ee4acb959d085a10340e28ef8885b071477d43c587760ee421682f3881a1054791424b85e601dc125843905de191431e83bb0036004c1dc83bf0e5a4cc43f481990b62565c2b183c50f664944ace81bb2b35092e3b5847280ef0bbc179807715ae10dc56f824b08861c4456183bb004a006c1dc8807232627ac52f8129021e3b042068ebe886f0bcc03b8ad707720bbc24d8437081a1054791872d0e4e3c9479387db0fea3ca43d58f2a89370bcc03b8ad705de122439687272b163d2c3d587f51e9d10de1dd83b91e3a106c798872d0e4e3ccc79a87db0fea3cdc3d58f3880ef0bbc03b880b0936135c21b8acf0aee122439687332b163bfc3dc89bb04de09a450783c9146510de177858309121cb4ac587ab086d135ea41849b901620441778a8b049629e42bb844389121cb4ac587ab241901de177864b0c8a18f4327858309121ccc77f844300ee26d41378a0a888712241dc8f21077e110c24d87b90bc214a224dcf1106320c7c53292a914890f261af831485df0bbc1e4448987760ee4a9f447387720efca6d444395760f0c555443995662b0c2b98ab6886f0eec1df849a8497180c125442d9e3a0f2e20d8f3085e70f2c17783b9077656e417943cb87720eecadc83c905e70ef41df82f287930eec1dc8f211e5e102c79d43c587760efcac243a38bf24b1a179c6190c2a1712177c3bb07720bbc78e84111e3d0bbe20b840d1e590aee00d801300d909461ae95ac84970eec1df92c8844f26bc04f8a40843b1f4c2fd9134840f3bcc77c4077802647743768d891dfe081c76d8077276e3baca17821d037e3c4210ec3b91e420af46f28f4d0a5e3ab4ac5850d1575081e1dd8f2f1b121bb40c081c52a323c440d98f9524a20bcc8ca87b90de63d3c76285692b16150456441cb8d7601ba0bbc5fb268105d692b84191189029617792b880ef05ec32991dd0026206a034cf471db6071c77f4047a72a3fb40a640398cc2092a019c5d9281900160028033008e029470f80690a0a3dcc37f8e0f0072072c7284069808e00cc0528e1f00ee393c00295b30b7a0d1c1a585c100d23944ae886970d36158c181812f026237646e392fb1b0901a60238033014a387c03b8e4f00d23e440988dc680d3011c01980a51c3e01dc72780052b6622f414d84891cae19640348e5502ee49c40e581751ca505de0198047000a56cc45e829b1cae19640528e1f125e477c3ae87411cb21a940e18df6814b01dc01980471c9e001445e829b2b6619ec32a84890b6e170415e87031cae14b46e38f730a161bfc01c8e510cb20294034c69f0d421a7471f95b500d2396201cc04700720012023c005117a05dc33d80470ee645ea0c7c79b0ac505de002807702ee19ec38185b70b8214b4023917a82ef00140bb80470cf645ea0bbc00502ee10ec6ba800502ee10e421d95b3031e1a946c781c31ad9063e0028177087222f403b918682ef01dc3e4800500ea01dcad984892ba235d41a583470d2e1a6c18185bd0b82158c6b68d971afe362416b8537199d01de00288bd06820d2c03b8177086e55ca0bbc18f006605dc728418f80ee001445e8341069610f445395c282ef00cc0c781771cad063e0198005245636120bbc6ab00ee001445e867b06820d2c3a982c90a423dcc8e586ff28f505d69518e0e80ef00cc00288bd057a05dc72b80772b6605d43528e590cb21d0433d867f05361224357892f23be1d7428291cb1b0905de2448005117a0af43eb83b90faa19ec0ba91d92b661a940239297086e24e43e887d31b2e364c7b287f51a6d01de00295b302ea1a6c019865500ee22fc72841758066001432a8077117e05d43de8e5082eb00cc002865500ee22fc0ba4077800a22f41a380770ca901a63a0924d23c21d72019c4c9000a56cc33d85c30b7a05e4019806902ee363c6b8818f097a1a8410e418f9ae2363cab0821c82ef13240bb8005008e170c2de890f097d01a600284c9007356ccae8882e8067001445e928b09921bfc1d08f72800b0014264894d006612240bc80390cde574471680691c8e11b4aa387d70faa1a546cd865280d300ccae88e2d0cde0014264894d09121f5c3ea87d302f24b743908da51c9211bc6cd86530d2e1acc9408e4c807300cc0348d7f007201ac00284c90b8616f49734069800a13244a6817900d2063c1038d910cea3474ab093fe843b07046b6420780ba081c128821d040e089c1288e6d0cb6001492b914d125e12243578687011e37f2128c3bb000a13244a687d70faa05e433a8d1d2ac2194c34f8e17038237fa113c3bb0fae1f540bc8e371c7219d434f8652840f0014264894d02f2081c71b86751a3a558470581c11be5) (q (ReplayFast.packedGroup 6 0x1ff61c293388fc70e8c22646ff89c601ba221c26f267d0aee4b182bb038a071c0dc90c485771ff40dd90c0856b1aec3e34197827a1f3c1c282b480df03fc1dd806f09824a340cb801b004202fc13c88bc832f065c1d182270e0601bc40183bd07720d84a8b82bb08860f161e289ba88870e8c11384d100ee1f8c39787bd1dfa0c5437f41978746089c381806f100610b2037c3a3044e110c46084430036004c0cb88c500de3cfa462c3a30c9618f422686f4832f03fc36587350d9603fc39d83a3089a004c31e819700a2006c012802104f23eac221806f0746089c381842d00ee1ef4aca48bd8d7603fc39e485781fe0eecaa384e710ae01dc3e887d3074610b4113485790ae231442b88bd09d60aec1dc87d10fa60e8c11383bb105e10b245ec8bd10ae1f44325863d0776004c1dc86f51202231427392b5105e2a3450086cf153523161a08347118924061a083471202231639988c492030ee471b83bb1c8e1f443e983a3044e399420784e7085922f62de80ff24fd215e07f954890630d34418450b88263c721d1c0ff117a0e8a10ec0512a9a3bf207fc0ff044e05b407f82270bb610e4012801b0026215c89a821d0b2e16340b4806d024229e44e981071ad1087607f822702d203fc11385db10ae44d410e84390776009400d83b90a1627dc2cb858d153e04845678901020e37646ea840b1bad142e406850a90af03fc11386130871142e07f82270872142c07f8227087216342cb861315922a6c07f82270bb60eec012801b00260ee489a890102d227c4090806d020e215a480c3bb0036004c1dc872700da20ba285c6130a1523163de83ae917b186c21c48738372071c77647fda17206f486840ff8ffa03fc43946d5804a004c01086d490e71c0c0128013004221ac36ac36f0bce509ca0f86d48ffb059c45e880b118a21cc30483bb004a006c1de8021089a26d44f88715017e28b425f80a30bfa1ff2462c87301fe110c460c99f099e134454644438776006c00983b9088522fe158956e917b1c0c07f8aaf0b9621cc4dd84cf117e1c9439088c1073a1c0c1dd802500360ee445e836102ce17bca0d8a6b023e04148da903f20764104893840f122e2a7c308856f089523063818aaf1376133c009802110d62a2c3758a0f013609c40458f82917f1c0c45f908710d522fe07f88730e062abc4dd84cf0c12004c010844d15ca22fc13d8a0f0136022c7c648bf8e060d841ce802500361cfc0b388bd28361aec535811f00ea0414761450d86ba143245eca8b02ce27da439c70310e621ac391908690e7182422684e710e522ae13781831ecd21ce381842d0e561c9c1dd801b00260ee403787152ab6135e3e5880b09ae26d23e5c9bb04d228ca07fc4e301fd110e35d9284885b2a6c4058a9e81ff1c0c221886b01fe0ef41dc84730f961794a8b84990e4a0d84a0d842d003619148b283bb00260ee403587e3089e26645279451143110b61b083bb00360ee4ad692dd24f601443f1844f1472060c50040ff8772132407f83bd2a2d03fe43987250dda1324221802500360ef41dc80210bca126404280ff085a202c1b08a0b13e226d4a0d8715023e299405f8a2d020a10de05182651f3903fe2648703141e27dc4dd84d1153e03fc2c78715159e10dc5198107070209947d948738992110c381816710d710b45728811151510b6407842c90af3dac6eb4831800a0852417c8ab1b1d20862f685ef13ed206e413815685df09d4177424b8496296408389cc90330d7496547fd82422b240838f9e8ff7043ca2a47e387721f8c79e840f1e3d1f8e1dd83b921e225e488247cb877a0ee439387212a2d1d7e308875d91c224723abc5790cea55ba12dc39904b51c0e1dd801b077a00843018711098e4cbc8a980be8dff09bc13489fa8dfb17342e58aaa8de703acad2467590ae1842314c38129a111368a490870dd60dbc2f38629029a059c401801b0cea0c5437986fd2526113237ed14906de179c314814d004a004c37e46f38a1617a4113802500261bcc03b86fd8a46509c07d46f39332280454689d91f6a286233ad14906de179c314814d004a004c15f8674889b0eec1dc844d0e5a4a922acc6e9210d089e113829b0ab2009400980210bce0dbc84394130dd61b5604d867502991b4e83c88b08d9b0db437587ea8d2f0db48044675a50603ea31bc18304da416a221c5e3088515664d7801b002601ac31b8a7f04e6089c18d8ad706aa156433a83a51166213c09d856f00ee2a5435d92a48cf74e6c7894679aade041c86a467586ea0de41bb8a2715be4d144f54473877a0ee437684728cdf22c49a746378c7a004c113829b0c6e281c0cd89af0036004c0358183063e09bc330ced30cbf0eb47684637844e0a6c31e8013033209ec0b389eb135e0d842ac801b002601ac18f86370bc2197c0a0821303b646ec8af8a268cbf0ee41df85310a561eec752463785362b5c2ac863d004a004c3278ab70ef603ec3aa8eb28c571bac85b4623871a096a2acc5590bc2188a2acc0e707720efc11380eb156e1564298863714fe0c7431583bb0036004c1dc85950f762a54036939a8c6f039c1dc822701d62adc2ac862b0776009400d816713d618dc2ca858b152a2b0c09081071d82103c75f463781ce03ac55b85590036004ca1b462b844e03ac55b8013003618ac03680e70b2a) (ReplayFast.packedGroup 6 0x37b40dc8e0283df05ec0bc81ef1c2637840de8dee83df05ec0bc863d03de379a51bc17b02f20aea50fc6bb00e3004400c8070943705ec0bc95449403070476e49e186c244f24eec17d02fe0d7c1a749d5a0021fd47ff483382f60064011817f024220cc09249bb895249da4d2c783209d08860b6816923162a5c1104985891a05048db422182d22a7c5378221131a29fc51b42218bb626ec1108a730b262aaa277c78314c9088654f816914de0d643e689bb151a17ec4e9822113a617ec18e80230032048427789e114aa43bc0828a01143d13be4e985fb0bb6004400c898513ba27242c9810d0c3a13bc4ea806d0af63b124c2c31d06ee4ce489388af074a09ac8a9825f13a617ec2ed8a1b2a2a284c2c9836b14be1874aa0877d0e462002110c31d06b21f344d28985131e04f41bb9339020e0a0442c885b224e212445088af21de0b841d2822113152a3654f816914de2a34559c80d136d2a360b48a9f14de20345464aab8bf24c92546caab063a0d644f98a8d15952aae1bb837913e529be5218a6f150227b44d88ac506a20ddc546d56f224e22bc9ab49bb95560044011850501f618fc3288a9f0ef600642ed8169151a26ec5408755156526ee00c8023063a2adc4f689b113762b844e9811f14c204146dd8a0122a628a2500c26b2b4d26ee18e85f5298e29844dd8a01020e2b1454bc5f7265526ee2c08575152e2b143cf89ba956f1d540088019156701ac7594a8d82d22a7c5464aab953e03ac0b48a8d931a28dc5218a7f955628dc54f8a4306aa27142fd89d3146a041454690ef138a0ddc5088a7f04d644a2557c5d50b261872555c80d148d2a7e8dc836f0bb2004401180fb029a004400f904d2826026a54dc76b22552a560cf901e951b0c4c18b8a36951705fc0bc90a514692a163e8836f227929fe4e280a3142129e62fd90ee94df290c18e8a8094d709bc0bd817d04e609a44ff89f907124b12532c2811fcd297e18794dc94b31b6452c916b0b6216ec8a7833f0d91296619d8345229e16d43644a4fa8ea55acab28e9894933b0c755812b1e1d291604f8b4e94830bcc78e4a398bfa0fdc9744a338f9a174444646df83c61b7a516c7d125f91c6e3ca871b0ee9289e2e793688dab1b544024a1d89fe044c2b34013803a005c0094a19a536003c8df429f853e51aa507c5ef24a91c668a2871926711bd6267808b0de925561fb95668e2f1e5c3b0871712a9282e0ed8091016a42ba503c4f7242125562ff880089cb13944aa4a0186ee27ee86a815493ef17ec2ec88050daa45aa3fcc1070ff11c66478885a8e2f1c6438b8652841f080c107834e85ab0b6416a90c293e340c416b901c93d7004400c806a93cb1fb42d88805227a0bf24ecc41309a6474492c43d58c820c9414686430c720f52370c36d25561bc48a786e10ca51b5634e914f0d821b524e9c7991edd2736360869f0ca526ee2cb86bb0f7d26d61e88097093126be27985eb0a8926a61a587d106820014162877a933f17dc83949998bde542c30847f180824e541f486770fe1004e009951a92cb004ca034963802645ca4aec0132775254e00993d0836b004c0da494d8026469a37dc0130df524fe00994a8816f004c05b493d80262b4249dc013202524e60099374926b004c98a493180265202488c0132051241e00993ca8163004c0584835802620d2480c0132791237e009930a918b004c89847a180261e8217ec01305f923060099352917b004c82c43d580260f52435c01326c1215e009938e9043004c8a047e38026499a3e5c01324711c0e009926e8dff004c8ad41dd8026077237ec0132361167e009859e8dab004c8d246538026194a013c013004d196e2ff93208c9f4bf41f2464b8a42497a322c03b07c507ae00281eb1bc236840f88e148c7b00140e381c11bbd14c600281c71ad5135e6c284191af507be0e381b91bf507b60028d6b03da36420f5c00503d607bc6f441eb83da07ac6d64473800a0d341a08213214620c20f7c1ef1b3911360dc8d6c885b0534295852d008219dc24383e4878b1f441a743bf880647321ddc18303ed0ee67868f1308263c3a1d1c00f24290bb62bf8c2a8497245c04e93b4844f23c446f40138746089c3818013049621aa13ac77d2511092e1b794130da905d62fd880081ff196c0ba40778a464522037c39322d500961c3806e80430c8c8c2401b871209d489f4013802618f401283290332006c035864500420d7c13d941b0dfe45941d182270e0603fc03b86bb05da135c9cc40778036004c0358025004209ec37f83a3044e1c0c22683bb07720f1421680770f7a556c13487cb101628b2012c01b002601ac010827b0c8a0d7ca0d86ff22ca0e8c11387030c9618f4012864f07720efc239941f02ce1bf4410811f1f92517435d88c1085a01dc2c187b70f62184448d884f0fc617842c58531049647ca3f1c227085a01dc07f83bb239a166237fc02106be506c07f86450712076c9d746fd80420e8c11384730df91bd691783bda4621842037c323107100863f1806f09c601bc27386ff0042192c31e86f502ce0e8c113870306c203fc1dd801b077a10b403b85990bfa131c05f91a30f7a0c5237fc6ff0fc60e8c11386fd10ae178489a85e906c201bc26480130042026c0a683a101ce1c0c273842d0b06184448d884f02760c7c522880b1491))) (q (ReplayFast.packedGroup 6 0x5e413e83ad07520eac0b3913d1f9216f42e1806b28fe1ca439984c2944728a4517880b02da288a564c16915a5290e301871109d24cf48ff920d23221cd24e0c711282926f62fc952291eb449c50748d1902226aa3e2c4f70b0e159a1e2ca0906de05f40bf83c506de1f4489e816f072a507c13e46c1937a2704543452f94863bda16ec94d11a103e63cf8875065501ce039827901f2162c2b2816e816f1954021852e80e71c542af85fd016e01cc27b858b04ae0b7494c86c1202d0b7612b858b0f3e0e3c9198259232a2b2419f834d05b9157e27b858b0bfa100c0c742dd83c64eac41a894d0d6e1f12039c0b709ee162c2fe82dd0f3e48cc2b1840300e60bc42af87d7129a515a039c58b09ee0b743cf85fd0ac612cc1c780f90e2a09541a680730b8a0c9c8c542dd8e2a17f416e855f068e0d3412a45658baa2aaa2afc0b7016a02ec27b858b0bfa178446886ff0c4e12e429584610ac6063c47a42dd89ee162c94c818f274d02de07c871509ee162c2fe8023003200440bd82dd016e095c1a38389023e48cc2b284b32316157a468c5e10dfe44aa1efc80f16e103e69a581130232494ca5b80bd072a1c5427b858b0bfa1b04084825d04f20d240be81e103c6009c07c88c70f221e6c2638653129a0f7cac940f989ee162c2fe8563080625343a886530d6e0f7c3e280f906551b0694c955e85f74124873880085ef1cf4360873e81ab0bec17b834e809705e401381e103ba23440d9400981aa012c00442bd857a124256fc29321951e4e3c9829506092b6e2ef876b20fe1b8c36c87ed0f7e0cf435891e30ca52b5e27c917895a3462c5554acf84ee44ea3f5c36f0fd50496007800b02491fbe3f792431eb12b2e1fb8836816f0e3c05b493d864a24f20f6c5dd03d926a63ea89a8935f15c44d7420f800a083a4dac5e5136925e620c897895930d0c9ed4a8d811a2a324e4c5d513912a6e2ef8a9a933f161c4cf4a1d8c022872009c00f002500861c380209587112495846ef8bc61bba480c345120120c61a08830957700146b54ab7800a378a45bc0051bc10b6e1bd82da85c70dfc171488b916e222a54fc33124690b4e19682d2952f0d9c83840b785ba02da00ac01522ad24f61c7893c837f06fca38493b8bfa24ea33ed50d0cf92a36350955092c724e44b1484586a22112121c24104852a2e1ad9364950b022ca1048c5864a2312540c30d2a1129fe1be8d7292230e4c4884901869a24022ffc5ff14e70d8c1c686d48f430a543a8458989ee16244aa46d58daa46ba38fc5fd01ad1b7e8ba871f0dbe1e82537c1db12e529ae3be8f9894ab05eca704a1b86da286a523c17d02fe1f4c1c6834e838b0714008801900d6290a0e2c17b002200640bc81bf038a01ac7674a4382f605e476981b91dc527764ee81e8946f1df452f4a35861e0a04a5e4a1b8dd65502508d41f1421209e1358826817f006400f815f017d28463e88a1114360d8c1d4913c9437284413e8a0925762a121e2c3a90789284e2f78fb49423004400c806b03d227fc0bd817927323b8476881bb1dee1ee48a449ff84e609bc4ff4a0d8e461cc412b4a09a0ee0882413ca0f0146209a503cee7037a3cc2166c2cd0f760b12419c17b064a20cc1834a03837a35b24fec797140d27e62f791b493e3098c1d249c98bee161c30e49c59fae410c15390109383202c54049bd9022203c57049a18bb22aaa4c7c367287126363e98399227918f63fa82368a3f0e5c1c5c17b02fa4b120f5c5e70a3d07a60f4832903d60cec1c5817f02f20b1c3b98011003205b4035863d0f6e29ac50d89a10afe26aa31ec1e9065228da1c5c1eb07160e1c0f4833b02fe05e419482c7058a263431e817b05aa1eac15d498d8032458216ac98d05aa27c481542d585be0b5485c498da1ae0b54818463d83d607a41c3838d14ce0a6c19d832915162984405816d14b507a650181e8886f299c4058a5a83d307ac1c581e9071227044de89c5070e18f44e441e983d210da31ec17b02f209840cf8183209510de0f5838d071228341c38a6707160064011811f020a28bc00c801f017e10dc4db41e98c7a07ac1c481e903d600641c58389003e02fc008898f00d627e40bd817904c2067c749904b0146060c4c649f980220064035817b28a226224c7c1eb0712006400f838b017e0e1c008802302f227f45308a35131e075c13294bf06ae028c0cb8fa301f60a747cb41e993f20e1c1c48a1314221f3c09e838b0032008c08f810503d2216443441e9870e0e24509831305020d5c1b88893109207a41d3902a8c7b07ac1c48387071a0e2c1b889e1140628245708a4313da298431e8a289407280c0f58389070e0e341b887cd14aa04f42f78a6f148e28345338a2f06b2075c140884910b246d2537c80b1405295650181eb071a0e2c40589f2940708840f58389070e0e341c5837114062b6c4f38a5b144618f451e49e18ea6452231ec281027a1f3ca398859289907b6275938483d729544f087d10fa608840f58a09141a202c50141eb93c2006431e86cb03d649ec0f68d708c7b278452a8a6f03de1ecc31e87d10fa605e453f8ae114861fd45394a7f93c229541108a6f03de1ecc31e87d302f229fc52381831bc209bc4db4a7f82f2202c3fa8a3d14e7060c6f487211bd529be4f08341075d29564f08341259518f60bd81791c32) (q (ReplayFast.packedGroup 6 0x3a840b488d506ee26dc5488a2114ae269c266841f014604147f888d291ab17ec87787ab13ae261c4e184cd04d60dd41aa88d5074a0c5c0b489ca91ab1eac45a88d711aa107e1d883b3083d26fe56389b713dd26ae2fa888e93170f8c1f0800b2ab124f64bb8510908324f44c5893d101a15bc4e68841135641340b489be939b1eac26688d49083022c13887ab108223560b489d690830ec41d980d1083e2354420493d8f9e17d4406893d0b2615bc4db858d156124f609e856f076e0ed42e7888f11da16344db893d158d26de2f98935235655ba4d8c77d108b043442249ab82d227ba4cbc8b91056420c1d24993851a425a4c6c80d13e9262e0b4898691f721ac47d8544931305a44e8496588c6112c229803b02f91bee1b786fa929b17cc09e83b7076a15d4519894c92c70edc1d987830a91257609e83b7076a16bc430815492a721a40aa83771511253647d89349297165c272493f926a240c43087fc927b15bc1d883b71277278428749399fd222a249ac3b70766041c2a249318c02405a28cc31f0275145628a859d0a3124460a094bb01f502c60588164920f027c5b648518272214406848df83b60cf41498215159e00fc01148c5a9fa351a460c1db04ee476a45ec37b033e09a4118486b876a0edc446485789c2252a22ac6bb09d61152419c063125120865f5880f17c10e7e2f685ef17a50b6e1aa87cd06ee0c5c16d839e8dab022c0eb826527e22a2a2f1c38d06c6178c36a47ef89c248123f1ca4519411f2e02193b68d8717e4270926c85bb19c436180268023004416e471780222b6a36ac0110da91c0e0088a728bff00442ff46df80221b7a37fc01113991b8600886e08dfb004438b46fb802227da1eac01107a919a600894008ca700444b246518022258a326c01112a506d600881b48c8f00444a6463f802257122cfc0110df514be008893e8a3f004449e4439802224ea21bc01112710e2e008893485fb004449842bb80222442114c011120d02c600880b08443004446f41ef802223120f4c01105f9074600888c0838b004445e41bf802221aa0bfc01110ad05f6008882082f700443f1417980221f2a094c0110e0502fe00886fe80e3004437e406b8022167a013c0110ca5008e0088026803f060c8464019820205ba008c9eb017e004450d81e9142205ec0bc899300320c849cc852f14121aec3de89ab132e160c05f8efe803302fc0f4899304da2622008c01113da006493d80bf00221934323863f0ca2007c0b38fc907120e2a00fc01f02f205ec9798011017e07a4177835f2a82291c0b3802313ba0e9c15d8a230a5e1c840df82291de1008e05f81e906be55044f685bd0b8607bc3968721261d007e008816d003e02fc00889ed003249ec29781e906be0ebc1c38a47063210dc530401f817e00444f6817b003205e4a6980bf0022287c6b883a713b9004603881c5025210e400f812900e200640118221064a292c00889cf023e04140be401182f6004400c817f00d6264c4ff81d1089a2aea0bec17b002200640bc806b1d7206e475b401f825201c413984390442007c4db880d1361007e008817d0032007c3e9839712b910e605f851f15c104a6038812904e6099c4c54129942a01c4134899280e301c40948ae10397163421c4129a23e01c609480bf02f6004400c817900e20aec33481cb0a5d19a61908319149501c603880bf02f600640bc86690f564a449cc87bd08711eae2cb85db09c919a603880bf02f600640bc8ae1241a1ecc9cc8ad9252104a64c68019004604a409087ef017e05ec0bc832510660aec33487ab2aa526360b4932f15c11fbe1108ae080e3006401180710fde2b84094898d067653924c6c1290032008c4c6811e8fdf01c400c802304421fbc1928169023d1fbe110817f02f20d9c162407182f205ec05f807113d64e62038c0bf02f605e403887bd0f6e1ec4165830705aa08845258a2f14c101c605f817b02f228a47fa9063217e40bc0dd8eff219e01c43dc8409088210d487190d921b61fbc3d990e4945302fc00880191452072c7514a2f9022296a514c0bf143e27ce0968eba82530e4c09449ed817e05f40bc922303d1279e0c18fa4878b3b7c7a881bd1ddd0916397908682531e943cc912f14a902fe05f8715025209e41e286470c7e0064328817f15c2176c2748aab0442165c2c68367080e551c26082451069234619093fc8d83039c2964129a2a602fe36093d70d820f1405f89f3265e04a446889b0825327cc1e280bf0d821934323863f02f6006401186511f92483488f877d0252279c4088a2913da298456280a3033e043c7cd49e7813e279c52d8abf14be28f24f9c011003201ac328863f0c9a191c0b48fc90d8205ec0bc871114864cf4906872f0f6a51fa05fcad304f62854525819f13261b040bd8011003227cc05f8399139e028c0358e9093e74f54360cad304f60f1436089b11566264a360cae10d8227cc5178221142a1934323863f02f6004400c865102f205a40358fc9139e028c7488e8f033e06ec52583251d2928be32686470c7e05ec00880190ca220345648a2913da08847e480a300d60c847488e95033e0c9453049f395c21934323863f02f6004400c8651150e28bc0b482211f9227cc051806b06423a4474a819f064a299a570c6c127412b4e32686470c7e05ec00880190ca2) (ReplayFast.packedGroup 6 0x12e42b646d183d6179c9a387ea8b5f054c36885af0fe2447ca418a768fe31fc4420d11f158d1fc620f911f10222b022d7c1530da22b8c4dc841f15ba16bc377c811151116be1b086ef083e2b742e687cd076e0ed409e85ef0b5e218450787aba36a28c4534832706291d7e27f811301da4bd2377c16713e91b4636890870dde1ba455646ef8da21bbc3acc55915451bbe8a490870ce21bf2368c467083e0ec41db83b5210e46e48a4817b0d9615ac21487530eb2143c47988e108ee1bbc56086d115b91d6655886d115791bbe26484cb0dde4c5c56646ef8da22a7436fc58f23ed1b46385865a8c6b4c5c0bd45e3901a2b722e3c41f0b9a174c5534429883e10a455a85cf154d10a62e485cb15410cd61d883b7076a172449e4153885218d40a985c7021a178c19a8a4d0da22a0c405912f15111b468dc8a74866b041c08683350dbe204437791b9225e1b42377ca510ab2298a36fcaa11022156455c43358b9617ac1d883b707660ed419a84cf0c22245c48c88f911ba150c23b877d0d964ccc84386d1138e202c54446d19022203c57145e3885218d40a985c7083e05ba2e3c1070b8d0b9655c880b1579054e31a842902a60b942e3c16713be52fc4f7880b290627d2172c4290c6a107c0b785c71022203c172836f02024a0c55e42e5a65e2b8a169c2d305c9171e53a91b91506202c9978a88866b0cd41b78995101e171c94189de8b8f04044dc4335936620444ca42bb93b6200c4e8415387660edc2f585451206218447f88d7027a26dc0aa92ef066a23ec2e385cb0b9a21a40a98a75157a2a8455c86030bc5054e0aa838110d2054c15d8953297e2b8a15dc09d07620ecc36882bb255a1b7c5158aa91532180c8aa46df8c061c0a368ca83149a285c538836f0dde1b7a15dc361133a26444d986ef057518d6214841f156a18d456e841f0da24cbc4f446d1883e17cc49a890310c226b49939153144918d620f85f10c6a24fc4f44635883e46e431a462d8be20dfc3c1810d12c60c4c1409050887b075c45e4429883e2104454842913d210f4316863595aa107c0b3880d14f918b6282856b083e0ec40b3894d14fa26b451f8379063a03ac31688b111de18ce4f085148c5b107c9a79319140915ae1b785e70fe207ac0228fed07d219cc3f5443d883e10a445485050a6a10f42b585cf0ba22a9c2ac8ad48c4b1eec3f6456b883e0ec41db87ab11da144426ec0eb131110f620f83b1076610f2218c09f147d10a645485050a6a107c1d883b309ba10a4218843d9c6238ac2cc84331aed10c645484dd0852141429a841f076610c42cc8e410ad6361a218c8a909ba10a41d984311c8210fc6be4431884e10ac6c344298b9217c43e785050a6a18d41d883b70c5a189431983b30f56235447d88ed0a22143c075812b10161fd43ac895123be226c49786d108621d7c20486af087a109c21584291e8d10f64f58f2f087a3cc24f5c43f088244223afc41f076616643af910b1e5e00ec82a475f8ad63d2c7a49263001641522b5c05d2ab215aa218c41f07620ecc218859921f643cc790805d24c510c61d8862d0c4a0ecc20486af086243cc790843521f110c61d883b3086243a43de90f4886310cc2188f2289bb172445485f107620ed426e89eb0ebe11da4f5c4cf115221044c3880f1329137626e88a8930f059c4c344dd89ba133c365880b210e26ca4e3d08713de059c54144dd8b9217c41d883b509ba02143af847889bb13742e485f107620edc308891911de144407381eb101624ee4078a8289bb059c2e485f110820ec41db83b30c22245c48c88f911de150c288850f0f06039c075875309b922a6420841f115224ec4f58add13ea20444e349eba65e107c4f48811290627424e5c16714f9262651f894d883e027c4d6493b95c627bc20f8ad5076e0ecc999877d0a86240c452816715064d148978a2b14c6043418b82e7833e0b9a454c3b1076e22a42f585c9129a24ec47789190c2226242ac8aac938f059c5444989899e26e24a6c5c90bd60ec41db83b32292421c08087530ce2143c47688f90a8a043415d89ca9153107c56e810113d1210620f83b7076a04f44db85f3020e24d44a68903104a21840aa8335115217242e78a7d15aa200c55344dd939613744e347ab876e0ed43e785f1111d107e420841f1312072c420841f14ee17cc4f58a890f5629b42bd89351206218499c838122a6285a20fc9eb03961eac1db83b329062b3454e816b13ea26e42f981070af6151447f890311ae218420f8153264e133404e8a31155a17e406b48d5876e0ecc46a49eb839621043d583b7076605b45368a770be205a44e88385020e15ec4c6933893bb49e494881ea91f70edc1d988fa91c7238c28a47c58bee1f124e1c45b09c2175c8a989c1263a54448b492df250d26fe8a4836f269126368d58544908321044e1856f131a163455189b702d2276a4c6c169138616344e1856f0ab226fc4e1856f0f56273c4c689b7101a2b324e7c71113824c5c88d86c2939b010449149c382d20e7456847efa6a2498c3f748d3a33a3ddca1c46a38bf61c4490684e92676187432486a322351dae2ea861d0b721dac83f95911fb614b2420c5db155615bc420858d11a62b340b489b713e923564358f7891a71634469856f02d226fc8a4817b0f5a1c2c0ba48d38bf643bc2c6856f0f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41dc594837906a617641318aab0ade165c5a6831d01d60f0c47183a48b8f20345a2856582da137a1c5c6030715137e2b28b6909be18d45b544df96ce203c5a284df0aca2da40bd870d16ce15945b4941f1612509c59490870db245243b4880f168a52fc5af85ed0afe03acad28b37064e05fc7ef85af863e060c83d456596ce202c4088b6b29062d122a4d4412369149e0078502871720143c7838a8a2f164c9a044df82ce2bd224ac8330e69123690687110f1e4c5c0e286510d6e1cd205bc1931fbe02da23fc0ef091910a613d941a883f164c2b243b78f821adc3d08026876b191c3e086b72762009a1d9c7991d4216e41d9920b23261c2c38281792352009a1d9c29525850ec63e881d926620da43b685b30b621b8c36c89e503d20d0c3a888010e1605e2172d07f0b161c5c37186d905bb1e6c3c8802685771e7c012422787ee116c26f946880ef107c15d807705ca2ad411385751581089e15d841f05ba2b5411389e905ca2ad44c485d1083e0ec41db80eb0eaa145c47683b509290b762ac82e508520aec20f8aa7044e27a455a83b3076a0b7456e43b5827a0edc1da87cf13550ece84386cb22921d4c1d883b7076a236c476847f0a2e021407381ea844f107c15d82e5156a059c4a68a7d135a28fc07583b315aa089c84386eb0dd228140458aa6844f107c15d8ab507620edc1da9149210e1d4c36586e9154e10a423f82270a2d0ece20f82bb07650b9615d841f23722b5417289e902ce29f41d9c3b3100e178a1d9c41f0e22178a172c2e50576107c8dc8ad50bc2149c53e8361135a027c2e383b3158244ac2af92fd0fae191a1d9c2bb083e149c53e89ad013e520c56e83850bea28fc03b856f076e0ecc2bd8107267218b4549885b14ba209419385490efa0ad2293c41f01590b960a082e48267041409942e5883e0aec1728a7d23722b5407b83610bc226b40b389e90b8e28fc1ac807708b616bca4194f909c6289456e8a0525e246dc0eb85271526065c2bd82811582297419394568b8f04f43e6841f076e0ed42e3860b144a520c56e85f525c64e72305c41f147e16be20f948300e609e456e8ac1283618b452e44dd8c0205f40b242e58576107c8dc8ad505ca2b044068495a23e2b72172c41f057603dc51f91b915aa203456e93d714ba4cbc9068a3713d10aee03b82e50576182c2c1857f151e13742f687cf0ade203c24a816713be0e144ae80fd020a2b2c52944dd8afe15e455844958afe29d215dc2e500ee0aec2bf8abc8917122c2b543358ab21aec273856b08950aee03b82bb05ca0b7419a44778126025c0114431880a559a16ec6030bce1f440da9149210e4c5c37087610ed20b7437e85c50a06007400780df013607aa19acae3157215c442042e5857601dc17291b915c615bc2c18579153227f456342e5857601dc8dc82e513de059c49d42e585ca15e456342e5870a17b43e7856f0b062a64305895d01fa04145658a628577202c03b856f0576160c2bf857905ca27d44eb89df13fa278a172c16710164cbc37742bb8bde1f342e6813d10d621640a782bb083e05bc4dc85790c46269a15dc5ef029e107c507816f06c2520c3d54153a966112c1e7843680ef16bc03b880b0b5e01dc0a982bb158e0b944f1875908ee203c53b42e582a60aec03b85af101e059c53b42bb8b5e01dc21882e502ce0cd415d94bf13bd0aee1ce85ed07620edc2e491490ea6143c47789190c220aec2678986866b200c23b813d0bda1f3ca5f9427154228ec075833488ef04f42f687cf07620edc1da85cb111e23b448b91490c221d4c267850f297e268a172c4310b5e01dc0b389ef08ee2aa44d9845b0bfa04f42f687f30f9e0ec41db83b3076a138c24a885910ba223446b85c9255a0b9454c84f70b16261224ac23b273a027406b8a2a88ef16bc09e80770bda1f3c1db83b50b96223c48b8611099e26ca218c5af00ee24ec2d78077101e01dc1d883b7076a156453885cb2292421c3a986cb237229d428788f311c211dc267899480ef16bc0a9841f158201dc20f89ad063e10c203bc41f00ee29f43f891b9083e01dc53e886113d217d409e87cf07620edc1da8ab5101a2b548a487530ab210a449c4077883e21844f48077156a1374319407780ee0d8420f886113d20e142fa87cf0bc213dc0a687e114ba04144ae8a9b0b162b5429584950b8d1f8620f8077135a21844f485f5027a1f3c3f0886b10b24e740398a248fc3178427b87e10b1614aa3f0c41f0bc20d840a684f70082162c2968677092a171c1f28ad50fa2189c23092110f4f1e9c0384495883e28b424a8ad525fa1f8472e4077883e21844f480e700ee04f43e785f5076a0edc447884b027501de20f80e710c227a42fa8633156a03dc51f95a514ba178444d85c715aa1f442fe862708c602fc08e840500ee405a44dc58b064e388497e46338bea04f43e7841f0762226c56a8633115323dc42a813a91370edc1da85d112ee226a430c41f1396218420f88a911aa26b447d841f0762421c8a486eb0dd23fb45028aa701163e2a47dc36f0bce107c1d8908722921bac3748fed0c4a2814553808b1f0d235620f87f091530504430489b87620edc2e8851090c3107c1d88861156a059c53e894d147e03ac4068ad50bce0dbc0f59087272a3fdc3128ffa90c3107c4e5841f15361fc64068ad48fd7) (ReplayFast.packedGroup 6 0xdac6a282fb09d2107c44788d31aa234c403a83c3099a3c7a2c8c37906ee2f62293c82305b708dc06582db0a4e16440b4839d101a31f444789ce8b2316440b482fb04d60dd4276839d0bf2116c4068bd91862107c44780a303ae0f243f78085261e032437b93e68b23175c99781778b2205da293d4f905b501de2939286801301dc004481f80ee236240ec07712491eae03b881e8e1301dc40e462d80ee483a16dc0cb046e18b417d839d02d2223c3848c69183a2f1413581d7101a028c16d8d4513a63362384c8e5083e1c245f28c5f18e209c449b47098ba609ac4068709108230c45ec8d310d9e022c26687aa9083274c420920c8e1309ac1aa8317074a22bc458912710fa21ac3848b7890832e8c5fe95a10146133436a462d908220343168d44908305a41ce880d05f613a420f862d111e354463e8bd91a620f0c051836b11a6133442048e586ee0dd45c348e384f2235646a84ed0e2a4d6c8bf86c291ab13b42fc88d491c3146c8bc47efa65a41548b443c98bf2002ca8887ee814b19ac1af83c903b6120400d86dd0d364e9c01387d50149237e39e86b1275d10a61af842891b717443aa946a91ab1c5406b873d10661b0a44dc1d704ca07e2435c26503ae2a2a423c7650ee210da11bc0cb02da16e40658847046e29e468a82fb176217e406b809d0476216442e896b108621ac447c59715a121ae2fc80d7013a1c54361834d18160d6c27688330e6a1cf4365825f083e032468480850ba245a43f290550eaa028464b42378196211c2dc82368e970f0428a423798a6176c17d85f929f2302c13281d72682165c2fc8bb118a60e0417d80a302ee34549ce885d1086222428b80c9046e021437b931122d24724a88905482ef116c2fc87d30b8a116c276817713864c7428d91688b23116c2fc87d302ee48344e085c50b221d2ca718502908f16e406582fb1a0213a420f8ad11a12165c67b84cd0786218460586cf011611ec472884726cd21861b588d300ea3c7a420cfcb28c23c7a403c6b3035a1aa2402c4c1098650ec1fd84610c8e02fcaab47ab8146033441e883f224e23747f792548b7305a4065459f87f6481222ac3cd0b2a1152065c7ab1ab216e40658d11101a4cbc6ad434d84ee29ba0aec3911f4205742cf85c3069a40923d5c7ab0b72032c99782548fe30c7c15447ab819616e43d5415d8b3e05743f0c46320491eae689880f265e35723d0d42b046d1c5e44e900c8b73059c065443d84f62062065c0cb02dd095640588111a29032e12a80cb2906356a12ac361019610f438b85b92906095219cc105133109562f7813d0f9a0e2413c87a119d60df408291b50632216c42f884f114204e42b7857f0b06354469882510d7632e41ac828114fe0ce4170877d03aa06743df82550ede1d8c0df47a184f21bf61b0941a8b7309e417d8bd92912506ca0286fd280a2de487785b10b7245d4389838904f209443ca878f0f6a1ecc5c993af12021cdc0c1909924d2418c2bf8bcc887b032c3d087ab0fc20eb41d487f10fc209ec17d880505f6283c42e8889014610f2402ca0f10ba210c1c080a304f6097c2f7813d0f9a0b44a418c3106b6284c0eb84431a8a514c26880c90bca07449be95a08fc31fc417d87e10bde520ca7c8d45099e18ca3f0c3610fc21fc6a418c7c8fc30bec507885d1112028ca0d843da90630c421e8cea8f57520c5ec47a181961c5ea418d5c8c67028c1c08269267d032e17d863301960d8438b8c7904f62f541c2809f196a0f24186941b19ce4904a26828110b62284170819d0e2a006a38bc27b013e32d45ea838506c24e7442d88a12836339c920831305021b860cf82e0819718cc17d86e110162f5c13d8a6f1a86172c26783850712076c1b083c904a2506c1868cb719d20a04082944d298e094c4cc885b01ce20f4a9388a10bc20b840a6819d010a032c17746e18c66202c5eb82fb18f64e7442d88a110ba22241c2827b06c2506c674831917ae0d8413d941b19d2041417d8c7b0146067ca1f88bc8c6718cc6ac82fb013e32d461683610e2e09e4a0d812324821b8238bcc2d06b60bec04f8cb517aa31e4132939d0146075c0cb885910ba0a0443e888919ce2a2c1c383271a822a7c2f284e308b624541d194e9063e279a319c2fb0c66097c1d683a904f21c5c2f6880b17ae30bc63d8385273a028c50981d7063e0c64221885d1a8632dc67484d1111217941468a971a5e08c4901819d0eb30744181471784f2097c1b082fb0bda202c5eb8c2f18f60e149ce80a31426110c42e885b1a86183c421884f0bca032415c813a8c670d8431982fa8dfb09bc5bc46ef84d209bc5f246338bda202c5eb8c2f283633a409191b5020a2174444863318f6094465b86e1830609bc80383f11d7518ce051843c8bc71cc484345c7804a55b40104565838a237a26fc5e70c550bee2e384df0c5a0bec2f1856504f918b6274848c8c17216442d8849114252522f1c4df14f2171a17dc565168a137c2e385fb21de2c5c13384df0b8e274c59b816915ea041409185fb21de2c5c17d94f28b8f137c5b585c716d241345b585c716d22c242b28b45229246e40bd875316be178c58b870f0d62137c30584e90e79182e2e38b6909be41dc594837916120d4c12f831b0c07060c1d288b1112603ac15745e38b8e2da42ac8b5709be46e45af91490ea6)) (q (ReplayFast.packedGroup 6 0x15a2159c0050565119623282dc91b33cf44bc8f1e823303cc08c41dd8122236208cc1190226077249bc22909fe12e4ab3493589a2133c69149258d6a1ae4013490388061e6c2b448ff8b0615fc69548fb8dce14bc2b384fd038a1dec35887be81630e5405848ed89fa159a472c317063a323a471c3d92b19236604a817c91ab1344a8748d38f3e1d32468c861004d230601b81ea90c313f43a844fb812213ea315c5c90c551f869de818d077f1e6c38683be831b071432886b703191e860ed827704251bbe2e485cb178518ae2e58d3e8b532edc4058bb487bf1fcca0f82bc858708a408c81dd82fa07743f042bd857a20441ef42bd9696202c5a4406980c6008a006c0d702f61ac40068177284e52fc2f390b70c56200c0b6836305f60af40f584910dde049c03442bd81ae05ec358800d02ee509ca5f91490bce18ac0b6836305f60b0c44786ef252601a618a862500d209bc616406984be09bc3d08068801b035c0bb8363057a132400682790b230c5423dd14902f61ee4387873c801b0af426480d702ee179c31588030b22003477a954f024e04842f390b7040a1b64371914902da0d8c3e894bf284e05ec9ca86b108f60eb41d4834f10c23e9a23dc70d0e790af606b81770bce18ac401816d0b2223040a08ef52a9e04842d481272292179c85b8363062a0af413c862b297e509c0bd847b298218943dc87af272a1c3c4688cb5185a49049e348d1a7324a64aad84511a4a34c464f857f01d627522d4c59102ee230406b88030bce18acaa78ef50242050485b942702f61244358812711a253042d448d1875a1cc452448c181ae05dc8a481eb06c6003418a82bf061a09e41c485e70c560b0c4018fed01ce05b42c887d1297e11eca6086250f72532c981834f1182356c5ea94c719cd230617d939925324634aad84511d0a15fc692400d81ae07ac00680d702ee45242f3862b058652fca13817b2982532c35885a9111f005c00580fa801b035c3e8817706c6179c85b86d90c560ea400e88030e5e1cc41d691491fda1b8c0b68591297e509c07d94cb001a0e8c0f2834f260621860bf87c7060e1664317844e8f57283c05194ac8f4315fc612401d803a03747b84795a33214622d4c1af273116460b3817781ae15640bb4195811603ac83c417785f6035c0bb904d0b5241dc8dc85d9129605a431a859102f61ac4274870d0e7a097c3ca87a10f560dbc5558625210e1b8c0ca832100ea4d3c457912704760274260892b28fd1e566128bf10f2a304a2d4c2fb01ae05dc680904d1816022c84386cb0bb205ec8dc8d090d6213a44a5870d0e7a33dc12f85a8903f03ac51a481b8a2a470c44347ab97262f343ca8bba8f4332e46a88d310f2b0d4418e80eb074a1d769df88868b73005c20341778b7205da356c36d0dd62304366417782ee34440b78d4105f6027c65a80d70202356c1bc86ad104602f438a8c2d04e2022c18e934f116a210ca478d2d09ce50ec0bd46ad81ae04046ad83791a820bec04f8cb518f21ab4616808b063a4d3c458887d28b64452356d41f01ad05de0bb85b98ab2035a23dc71314b243bc2d891750f2a1e3c0f48179235105de06b82fb0bce421c8a486970d961d4c289880f0d5a421c36585e70d2e05dc38a91531a8a30c4abc859117b2133c138808b237205ec6a8881b08f616e4698447b8b9615f41e186110eba11ea0bbc5e70d2e05ec98b81768d5b035c17d81011a8a133c8dc94271aa232e406b81011a8a0bec618808b04e20c740759079107e0342289c0d70bce1a5c17d8d011816133c04586ad176217bc8a48753210e1b2c28946ad9a020bec06b85e70d2e302c04584cf22921d4c84386cb020248dc289d1b9284e325c68485cb2a5203ac308891911ba23bc28941e983d21dd2318c5c90b9634e22dcc4e70d5913ee04a802285330a64aa781ea88ff13ec23f452781d604da24ac31f027111e63a0862c87931c549d242378f56207a0bbcbd918fa35145098c3081af0bec065823708f2035c1348c7b04be235206bc2fb019608dc23c81770792344c24a8bd714f235742fa83790bf2035c46a809d04ee055c4688c2e892b05dca0484788793032c0bb88e308f105de11b85b917ae31ec17d81771aba4e7442e8843092a028c1ce84790196107c44783c926f21fba0bbc5b9019611e42eb8176892b08dc065816d1a2511e611b82fb092a344c1398237092a344c17d80cb1a8616e45eb83770a4e31ec8a98d5d0bea17e438a841f09d2223c6a78d2f0b9e0f0c2668861267e30bc04e808b0986523c22b883f11ba11e2293c2370b722f5c17d84951a26350c06580a30a4e35749ce885d1086223c3188d2e8a4f028c1bb8527072633a418b810505a70b4c0a8877d10ba449c0ba8889115e1bdc3d0452781463eb43be82d313a633a2169c377062e04140a8885d10b6449c44488a1115e0b4a24ac16d01950b6e03a947e846f08dc06582db0a4e234c406940922a630c417d82710b220d541ce85f901ae107c4478495013a354469886cb0ba20c849a788b1116a22cc4b58843109e1f9406488870eaa0214073898f1971125627085f901ae1c5444784950d85234e29382db046e0bec1ce80cb101a454c6a28c3104e21b3c045816905f6107c4478d510b5234c2293c2db069a149a420c7d52311149e16d82370196149c8a9880d073a) (q (ReplayFast.packedGroup 6 0x6c04184df138609ec1af941b023355c408c89cb10162be45968b630de62cea4e5cafb16ca2cbc3798b3c8233046440581fa938f059c04149c3a906020a4e0c62f254e0bc42b449b98c5e162c99b88370f3e0c9c032941c8acb159402846b587fa1ad44d349b7909a213c477891b0b4a18424d9c7d726d926b65aa94bf2a2526ae27d81412195269e3cd86a89347423c9ac82148d3706c4824869b0e6d264601c9587133115968648564906320c41af9381075d24e67d18fc3037a3ee22b2d0bd037a437a14ac57f1331069e0d3834f052a06a42b2492f8fa2177c31349118b3654ec31986ee91f713f4174487384d21eaa3d0c167132207aa3bdc3f7124d19f608a8ade8ceb09a404a453189ee1cf4298869f031d08669e182188a631cfc17b852f0c8e1efa248c44b073e114a240d59500a10e7e01d9574843b3bfc77b81311d45006ea0f801a840315fc2c18d2b101634a200dc083085209eca7c8149003609449de88750cfa06343cd86b10e1a100c0d786a8829317f42c786bb09ce0fdc39e873f29661c340e2401ba9f217f4041827b0852059c1af801b062a0ebc1a18345068e052403a81af28ba1adc35886510f2213f43a891db0f6e23ec39694a3040208720d7d09b216a41240d790e72891052627b858b0bc2157c3138461085a191c0a08529211e084a04acb8d10162e2a01cc5ef0cea283a00dd4f9010609ec214862300ea006c2c585e100e64d5499b8201007209a402685830ef500e62af858b0bfa3bf46b8862709461294a59927d038a1ecc39b401b810609ec03a830d0bfa10a40b3835f0072076c1c487150e9e120400d93af01760b3c94c869b031e15b439e91a30ade03f490b9163099240641a787a1010a21442988d8e8073020c13d80750852059ca2580950f7a00e4a8894332032034e9cc8873092100e6041827b00ea10a4a2580950f7a188c0b394f904020e9c3da87bb06be4bdc10e803901a621cc0608abb073e0524248ca011d9d0e7e74381c11cf1080e63a880b18ed034e9cc8ee11e123dccaad855709563aec78282df045e4b9201cc03904d20136632880b18c500e6a7c8d7127323b847808f071ee605240b9804d0d0e196477c8e7b0d5e00bc03c892f229a1c2401c8f5901a63c0c7518203122102560418429289609ec03a94f902ce188c1af849104020e7c74280951dfe1deeaae93b72a3112462fe8938843b1dec527821d2782406439f439f8afe160c1cf8c5d0c662ee2100c4cf09a253dca288cca829317f40a4820109221d3c39b84a50b8924e6a5188fb28de50cc2028938933b415497849959dfa3ba40e08f3c932747ac02f84050ad1263ea71951101f525dea1e927a928b069c08e89048e9f17043a7834e8fc313f43a793fb004d1d3616e874d27f51dee04a9511149d03e63a785630ace10148b14083810603e438bd11f05790db645c83a48107020c07cd42f0fa225741b64083a9f2020c98940f3993a202c64d4083a23e03cc04180f90e2e133c14bcd051016341a07cd35501f225dc3c893ab052e0d0c4a240f98b161adc3b787bf01f21f2238bc60129ea1f844c78d0f1a0e346c64e87550afe1c5c67e84e707ee163ca59877b22211c5e3aa87168fc353d43f0898f9016343464d88558bda1e56075857f0f2a18423f0cd0f1a0e346c64e87550d6e15fc38b8cfd09ce0fdc2c791110cee112a38bc57f01d60f0c19cc515049723dc42a8518827f106c78f40f3a83e53e488f8811101e03cc5ef824b197e0ddc43a83650bde352c2e584cf1aae15fc4cc861101fa245c8938157141e027464187e103b604fc13b93d88497203c88f881101e62f7c1bb8811101e352c2e584cf0bfa0ce41258d5709ee162c919921101fa34dc1ebc58313310ce61a8879f0a5e1e6c3c88cf10ca20c3c35b82c3190609dca3b424b86ee17bc408880f067233c41eb8c8303b609dc38a838f0afe0964125861087af0ddc135899286730ddc2bf833885870ddc4c740f39022447c40782c3197e020e9de88750ebe020c3cd818d07ae19f4114894509ce163c0ad848e81071d7c43a80f3045225140ad80830cfa1f82079c875277a0d94300809501e605342d9871707ae100c2b6815928f10f5e0c683d70ca11c5e3868437031a0f5e1eb867c85870d44408880f1046320c1ba826b05861df43cf8cf1061e0a041d28717115d0b0e4118c8306ea09ac30089931aae13dc2c593550ace2874161499386a20c741d288b3109e04ee2bf80eb0275263e135898e9323223c8b0498f8562283a4a8c95119f92626225803b08a5261e39e873b0d6207124c2c5b326f5238e21b84030de11dc63b886b70f9119f61f086770cf91de63bc88e292ef157c32849638d621c9c9d742179ec2085a378c45b09c612f21b6c5fd0d5a1a5c1b686f10d9a16cc3b084370ca21e6c35884030d5251e42b68065231a538c06a811e82a7163c0a9495d904617f434b86f10d9a16cc3b08651086e1e6c35884030d5215b4032811b035d054e27185fd07ee1aec0a9822692a7202c6864951901633ea4a6c96d0ad9252e12d816e928b0b0c17e43ff864a264a0fdc57f16c904662bf8b628107163c04181dd06d60464a6c814c81072874300836b02ca15a40fd893f068a0ffc27d814d0106193249fc5b3128924f62e685c916c524c62c589309277117c05f49398f66) (ReplayFast.packedGroup 6 0x41ea4a9c8c5007e053c0d6d087035a05ea462c083101600fc4a9880b01062d6c2f6803f0c124e7489389170caa348446285830c21254e0b38bc8929b0e1c0eb826507061f3c09e939d01462174a29888906ae08c4655819d0041208609e8c1b19ae329ca2687e910b10f5e26583d68107020c3f9c17b210e00fc0b381ad8e1a06b233ac5571209020e01f80830cab163c2c494451041020e00d83830bda202c3f9803f10c601d4041832910ea54c40b386550cea2be45a883e716c6266413083c301fa041477c8b3b075247c2041c03f02ce020a49acbf50f2a30a2041c80b10c6006c1c185ed0fe61f3c32a81d70cea2be459683e7027a26641ab861101fa041448b8b3b0a660e1c3cf8327010519d62f6880b0fe6284c0458675077a2efa32acb0d0c662df2295c6551f9e14aa445c19d29d90ef62c183bd291d12463b693bd26620ca424881790e5e1e6c3e048638996133c5a8482187ee163c273942910c6517c247480786320b9a3f4c3830f9e53aa0c3c18722424e0a030c43700c117fe2f385fe8b131e7c2c446b38dde52fc90c467d8b0615fc691836d1a7d19360b38afa8b130c9c15a449186c61db4998942f10320ca41a190ac835b1ac42fe8403134e06bca6081ad0e6247fa21cc11b0cfa0bf21f4c62f0c99020627383e880c31acc39e403f8922162401f880f1022447c6a5403f8bfa00fc264914902f61d843b4879b08061c343588439097a1aa404085bf00c24afc2b643ff89ce0ffa3bdc9352a6d10062008806885b16fc216449188ce12421b6c58b06d90b064e0933685670b0415947578faa2b5a277c37f09dd1ab6a1786ac8e9b006c006471788564be21eac38f07a91b462fe89ba8b6b0d4c445442d8b6a10b2262c579098913be08684ee8ce317cc3ab4491807e133c2c4880f0922447ca9b4491807e133c264871707d3163c1fb86bb08960db44c483e90ce61244a1487e9121e1dea2c4c5890ce2447c14b4671807e19c42c484cb19f6447c4058cfc8ce318240b7803f0992163c1fb86bb28520ffc4c4890e8b4b0e142d2464d8bfa25322d2c3f70bfa449c4ba815702aa027407e940f12da1bdc9b5856c8b1300fc2d282e51682162446a45a5807e132c26782e5167e16261fb858f06690ffe30083f70b1e1aec25f8965091d0db627b85fd07ee139c35d92112966112c1e982dd086e4482171c9531a1d07ee664880b198d00fe01f931283371e7c3a6408384fe0c1201fc03f0036096c15e82e305a24d0c04e8083101e20444728c83186e0c741ba826b27664d3a041c03f04b6207c01f825b052e0af41719343013a006c041880b0daa3042041cd1b181e17b41328588807f020c12d803f101e31bc4ae8821163a0b8c045827102361e7c9b1908718ca1b2c369403f84b6020c3e8860106ea203c00d81fb0722046c9a183ff0f3e066c9b185e706de46e48439149137e1fac33887610b7e00fc21b817908061ac448194690c4a1cc4133955b1832566465241fb80360b8c59e8b0f2a4a2d7418b83530b960b941d281fb16ca22c4a13914911de2cbc1b6875301d61692041c083189e172c12d8c590bda0b944ae8c5117c215fc308891d10864d9c58840838fa2180404181010bce0dbc84391490ce21b644e3839102364d0c05980b903364e0c368864d108215ac01f8179030a100c35889030c4a09f457e955b180a566464849c7a2921d4c2f382e316622d045818b4b06f6172c0eb87cf237207645a1953516421e9e075835721151b462f387d109ee02fc4d987eb0f4e1b42326c36f0fa243fc3268205210d239665f83ff19e10db659781fb063a18441b68920903f315c4058c588da7160ca4785a78b9620fc42188dd123a11f42d3861085c7006c57e86d3103e23942f6880b05c6022c2c485cb0bfa05ec8dc90870e1a100c36589670c2215bc19a958892cf24648ea891c8b13022c2e585fd18ae284c5da80d110862474308856f0b0615fc67d8d0d07ee139c35d85892966112c4c4811307a608a421b940e85c71b4c40f88e5189e330c0eb911f052e17b40bd91b9284e1e6c38684030d621aa4a9e8cff192606742bf828106261844171891691cb447c62c8d0703ae022c068883f10fa21ac68d9427210e3274365835703f1207e88f801b17f2301c60885cb1016303c0bd91b9284e45243cd8c0917da1d4c2bf80eb062626dc09b888701fa4d8c60246d38036447cac0880f1022259c369827104d62082369d581103e271c04595812372509c8439149139e31dc47286cb0ea631049a780eb0da5273ea13908711ca1b2c96649c7ab02300c4e1c3172372509c8a48c2b17ee1d4ca4f481f9846337c1a98317074a22c444991b9284e452469f8cad0ea6207a4b3d11f1a9630dc678827106a6022c18b83a5116a210c06848c1aaaa3162326c64d03d5066e2f3836f0bfa14c4912822903d64abc230801c807f066c021803f03d514c601a88c0831b1d843b484388037020c2148083031a208c26f801b223a0944296c0730231069e0ed81a68a53259c801447396a6202c5a843e79386202c2c18b50831b020c13d818d0292157c2fe858b09ee17849aa94f91366191c294852d08e648a41f3866d23f214c425287369387160c5a9418d9386020c13d850d06be10f49de832906860d149fc897327b210dc9de81af031a1ac43ad49c3938e)))) (q (q (ReplayFast.packedGroup 6 0x4f4a01fc05f007e4474041880f1022352c2f3836f0d5a452494181d918461d4c3158d3f195a0c7407581e10322337c51a889311624d3c5ae41e18afe05ec38781a90d6a1dec69189b7110d020e01f805f07ae447414b8d0705ca4524a1387d106de1ab43e7953d19fe1d4c3b08c93180e15fc1ab80eb03c2330c1bf831301060a045d685ab072a075414c834e83c30f5c02f803f223a0a5ca138c9302f61c3c1728cff2a7a341c2f681a916821ad446a879483230de41b98cde822b1e7c1c78367064a0f5414693bd0b1225143c68027022a147c6d1819100460b1c0f082b284bb4fb412e452d863204e21ebc16707ae0d8401f911d04f2017c5e58251283614b465643d782ce0f5a296ccdf010601cc69f43d7901600fc128827900be0d8400d86fd062a0f5c3e894bf0a590f5e1288bc919ba32ac04180731a79017e36883d7099e132c02f803f223a169c407864c87af00fc02f92530e2a52dc05e934b0036447436883d700e623fc2c887d12292421c2f3942702f615ac0c686cb09521ac403a832b0e4606b46088c0306e609cc4e1472396960c8433d8b528b234d2c07e94b70036447415e8655011616422b0c5610aae1efa2c8c26f10a20c8418c8cc887af017c01f86d124a61c54a5b85cb101e17b403995890c22246448e88430e4616448a49087284e05ec3a986cb07ad1c8e00d911d057a4d9c32a46d182ce017a2c8c03f223a0b942e5880f284e164232ac6551822204461b4655901e202c60745278626149a326d2530ef5169ea228b3e87af172c44988dd07ae022c23e84570c0202f420184c687af2cc45a183d71641164600d8c11181221545f645638abe191a296d1490bce05ec23d87af0f761c3c48187a1242e47a436843e7a42e24fa1dec26f0775017e01f911d0c12017c0b740f98b962b9c267864c80bf00fc1c4805f003609e412886fd07ce0ef43e894bf06c60c542f3817b0c4a1e6c2fe80f912060d3c3d0921727590ef629584cf077a2f7c2968b98877b17b44058ba7172e0dfc1ab82810626022c26785cb04de4d9c3ca8183077a20f441f884317a22efc44e8893123a162c35d86b3055204b4308452b95f6202c57c43e78b962b9c5bf84cf10162df4a5f864c85db07542d5405f807e454c304805f02dd06b604584cf26ce0bb42d3857f1965017e01f82790dfa06b41b183150bce421c0bd847b0c4a1c8c3cd85fd0806240c2b1927d098e017c9b941ad807e09e437e838910320f9c26785ef0036172c1b083150b2214ac0d68cf10a5a323a295c30d0bde04f461b8bf718061f343ca8359050246d4082837d1856216442d899921d613dc2c585e11092228474d80e70a56075417086bb029a25dc0ce80d28b23133c2f785cb101616440398655035b46d40d6885c8cab32343ca8ce28b23202c26785ef0036172c03989348a5b1b3c17643e78c120f9c0b742999f5e0a621f3c03f071209e41f384c910321bf429683630b2114b6296803e87cf09e41c485ef0036172c40c86550dfa0f9c1728363062a53342f3908702f64524186847b0c4a1ee4391879b0f4e46d4082837d10b2216c4cc8893114215fc3598b268f4f2cf458f8b35030615fc85587f521510f9e13c85cb0dfa0e2440c86550bde04642c5867d236a04141be885910b6266444988a107ce1aec1b08315061a1acc369cb2f10162cb2359c35714ca0a040c1877d29560aaa33ecb3d10162cea32ac01b161e2bfc4058b0d05ca53045838083160119365bf8b7310aa2dda0d5c1ab04ad0f5e18983d6834f00140d345a98b52203c4088bde8b37039c82b4589864a251a1ebc28106ae526a041c5ef12b900fe01f8623010600fc1eb8c6f101617b463694bf0922319ca9d8c3b0afe2c540b3817b17061ac43cd86f3188a0c9c3e3858f29ee1e521ebc7f3010600fc326803f0b12020c1b08b1d00362fac04587a70b9617bc2cd8c4b06fa0f5a2c4c083007e1624326c1670129162640580830c9a31241bf85cb007e0f5e08283d70b11193601f808306c2202c58d801b17d2022c26785ed0b37172ca0d825f077a162632a804c85db022c137936727de0eea041c0830c1a00fc17694bf02ce24444d642ed810618342cd803f02ce1acc3199512810700fc3118082835b210c9b34083807e020c0b381ac8107020c01f82ed0f4e16240b38bca8b132d7433e803885db00fc04182ed0b121934369816717bd1b4e045826501061e9c01f86cf0da6059c32a8bc08c9b193401f45898036059c5bf42ed8106006c3d3803f0bde0e042c48821236a041442c89990afe231443a8b6514260bb2462c01b007e231432a8e9a918b0e0409e8a1316e22cbc3e694ea90432cf45098c028f4f00fc32a877a8b130c9c3cf838700361e9c410856f0b1223fa410c3810bde04f401c89990c222c3c5b880fd1232075c1ad87cd28da0c123d3c36128360c9c3cf801b09ee162c95485e1137216243e3852b00ea1ccc240475b8b1e1622041c08307061f3c01f88c5297e12444a9875b1042075c0b3914917862e445cf87530afe1e9a410c01b02ce2dd23adc01b070617b44b281d7104215fc0bd86b112ea09949ce80a310ba222411891fd033a1bdc3ad4975964a1bcc599496597f6306c5f7895d8afe1bca4a9c03f118a12441b1801b01061e7c19394c1299a254c0b38b751722421c18f81830e4a) (q (ReplayFast.packedGroup 6 0x2d9459784c501d622a2130c5790bd61c3436585cb0c22246448e887d11ba23bc4218469098a09c404580cd12ce11f488a809d0d4e115c1308a0d098513165b2948d165d11a65fb948d18550f2618e8b2e8097012c997839381f20e74989435386a60dd44f8404b81f20e741e480f9101e204401f8d5d07262f7c2bc85eb073a172c308891d1086012c32a839d26ce0af2025c80f102235742bc85cb0bd6184448d884f1046320c02582e519e1012e1ba880f10220c8449088b91236213c2bc839d057a09ac1d28351009632fa1c9c39d0b960f24338433581fa04340b2839119e10b9e18c885b11420b9a14cc8ef291909d6075871884c331dca468c4084ab1e0ca2a40f981f24cbc304816f290603e2108c2810589061677a814c82bb04340838b9a82330a341c9879923264f3c19291750e0a1c2c1da859900bd044613094a081f3172c01f821101f2059c91b8111284e195412a85790231044601f821101f2059c91b85cb053205dc2bc8275229246e40c286111236213c0ae81770af2172c308891711f204446428c95055304343c184f4830b179c8dc836f210e4524023817b0d62132c2678185167e0fe43d68334822304440bb42758af209d214cc03f042203e40b392370b9600342bc82a90bce0dbc0bd9087229246e4358879d0d961d4c0238299030a18440888919192a2c8446e88ef144e022c648847d08ae181438684e7294d061626584cf167e1c340c283f90d521006298896082231d4c2bc85cb0c22246448e88ef108652340888b4285332c0c5f68c09099e0a62154c03f042203e40b3800d0af248dc13ac5cb0caa046637a82bc81f30844989803f001a15e41b0957901f2509c12883290232048c15485ab0c9a09d4267877b0a5619f42ef86bb0a3e041c1be885916ca25aca2a8f8921110aa608c832904a2509c40585910992133c295867d055250b40f0c107035b0c6454a411984a2509c1b092a92836097c08c84c5099e2bec5b88b0f16ca177c58e813d06b61b3c279885903ae28cc43e846903f104662bc880b0b22133c57c8b0d16c60aa408383850ffa515442e877d0fea2224445802081f300fc00685792af2182408c94bf210e15ac36583df01f216ac0d689ca81f30464304803f297e15ac1ef800d0bce45240bd875306c255e42e580f90992132c26781e115de1c340c2943b00ae12820f0c3850ffa216442d88ef114207843c184ef0ff22c9a0f0cb35291a2c7a07cd1490ea615e42e58611122e246448e912711de210c3fe81e126ce03e21efc17b0d62421c2f394bf06c2530419383870f3a1c9439887c70b3210042508303889e1a9c18383030526048208cc03f001a0d84abc83df0d5a16ac13a84cf0ef62bec33e8119165e1aec083837d06264bbc2ca885910b6224c45086b284eb15e42e58611098a09d418683148b5715e42e58b7f161e16ac60146ad86c20c9ca0d831504be13142678b2f163a2dc458785df06ae060c0eb86cf29de2162262c5790b96184448b891d224e210c26293670bbf2beca788b1c898b2dfc587932717d50f7e00685792af2172c40585df098a245c30884cf15f22cb41ef8b3a8bbf202c2bc83270b22133c4318af9165a2c3435d8107070a060c18f89fb0bbe03ac2ca8b628bbf41d47ef87c88b23202c2bc85cb0c22245c48e912710861ff45be93670a550da61b4876d26620c9414690ac8a4f44cc29343df8f061522030c3630bbe42dc3f686e30db21d9c03080708423507c10885cb007e059c91b82550af20f7c3568c9d057a133c308891b109e012c2c846ad9a3615e42e582bd099e184448c891b11de213c27c82e3016616461728cc889f31d54a4643df807e08440b382550af248dc2e5880b0b22326c1ef84cf0c22246c42784f90af2012a2c8c3df101615e42e584cf0c22245c44e84ef198e02cc3ca82e289f30b94663425584aa344a108d41f007e55e42e586090422032c2bc85910b52346c083838509f1164621485910c9b15e42e58bdf19e22dc42d5c10706fa133c4cc4591885209ec2bc85cb0b222e9c29584cf0c22246c2d3c84f05c916462bc85cb020e0e143fe899910be1324267886312f619f435d889f1add1316893889d0ffa2e9c2778b9684b3217c4bd8d6e842300fcabc85cb0c12202c0658579042216a42c88371070231640ed82770e2a2d2c26282588b23041c2bc85cb09f326641e4c4cf057908462bc836b007e55e42e5827b0852084418a830d04ea184426483c90ef509d62bc891b109e164448d884f07ad084601f842904f615e4abc85cb0b4e1324267877b0cfa2bec35d810d25de0bdc39e873f10b61c3437388250ca213e4194876504221f0413a8b6489f32bec59789cb2b4a17842ca864709f21b022d3c4290af2184448b891b224e213c2c4859185ca2ea22c4d1b52a3e4ce228fc77327d5131604e84cf119618421b2c71323265012182c10d020e2baa162c37b06090aa6a138b1a83170d44136818322ee0cdc154415d993a33240868313027104469b38c0881674d542f0815d02b202e40598229017e406a025c391064a0a349fc836527f605fc41c8111022e03f48c2813501ce415c16287731352062c02590fe87af041c09c430586321b82172c10d0a590a6607584c483c3509c8dc8ae9291a2bca0c8c5792805020e392908680bf1f1c18283030d62) (ReplayFast.packedGroup 6 0xa5463d81070ffa216c427824b284e15e4194835d01420aec624828d085247cc6f842bb8af214b214ac2bb19060e1458d860b10ea31d41728294857703f408282bb1891182e268815300990256a1394830129167e00993128a031db440f4369a85e0da208cc7a502310b962e685c918e90acea418c4081970b946254013a65e059c00980cb1872316402594311016315a009d32f002503b6401804a8027004c065816701d90a3e652880b19450816302862f151a1bc2078cbf510162fda076c04b0ab203ca009d32f002502e62b8857719e9004e0b3804b2862012c06582bd0142004c68d85cd0dfe035c30294f909c619540eb835b01e2012ca7c88c109c6116c3028579246e02842f28d0f040a13cc3868847017218442688cfd01da0a3c09487d50b8a1404114859f08ed0a3ea7c811784fa46ca076c4e30c0a02842f28367029a4c4497880ed0e4a08a49028717149d02e627185e506ce246405c887d11de1b2c0fc8085029a420497840138096028415e880b0dfe1814a7c84e30caa099400980f187b25244305815901e1004e27194f908b6181406b8579014217941b38d0d040a0a3c37b87070e1a211c3598cc707220c9482b8013058e0bf411482b301fa045c902807d0eca498c21392f08ca71f044649552840b179405083670c0a116c271860b29221bc4147801701da4b040a6815f02b203942e0834f040a1cd2305c229292112fe300860a8173247446b891910fa1794050860508b6138c36b93110782021404981f30302194c05c84bf07d60fec9568cfc88bb170c22e478d89a2184239cc4d101a107b6271845b07b207b48e486f110661ce23bdc01919551db6407881119050f66386845b0eae10dc09483d929311d963e487290d76558c817475f8202012a1fcc55900950cd64078811197d0a2607386c681971d7c065839d225e0f2440782bd28622cba065c75f10220f242ac912f05a2203c4728cbf079244bc407839d0c12032c144892111720cd46414289a25e203c64183c9073a0a2419ad4f90caa0c841a942898c0a15e42f58325225e203c641826b06ea0e441ce88af1166221442792a91aae172430884d106ce53e469b86550d760a2437b884723fa415c04e80e7066a04d2144d4f908b6138c30284bd29221cd41fc828902511d7e408875f101e1d943b38c3e8ecb0f24a18932f19051d7e407875f0eca1d9e2ac83c88ebf0f243af932f2862203c678857928620e743b394f90ca91d9e086831706a64e44459475f873a05dc37fd3bd0c021d7c050860b89c608a430591c9240a1b9437f4765a65e32fa3a3c1531a6d182e2f2860108b608a498884bf080a11da111c13d020a182c0a882250446424a391d0392092407a326d0991f9a1cda14fd2070c9908ce1ac87cd12d60a7a0e7c377117d068e0d182330d02073a38ecf351ea6103c793470b9e1e3c4c20c8f0a8ddf1c2c67c413f827e1bba385cd35101a34ca382cf151ea2070c777413f8e0a04fc79e4705882e107479146f59e7a3cec20a8f2c8ddf55fc79d46e18b0215ec6a646d1808a0f92366c18316f51b0603381208d6b2dec0c18b948d670aa447e8d6e8d5b3bfc4f98ea28d3b1a7401344cbaa1a132a293c2810c610aa62f882a889df13bc08685750a4d19c6640819f19dd19be3a388608c9b47ec84c849e8c9342448fe4631863a44dc1c9462b86de53322efd3f31979172e41984c284b3096497745a58bea16922d5c3bb063621f433745918502269228fc1db071209ec1af86eb0d9a20c48ed44f5a73a50d443544cb9ee6086a262c71d0d4e12b412b43df948254fa1e4c04b265e092c9894299862e099c9258806852f32ac4088c9284eb04340838b9e8497520c025c0190096092c2e68d4b237218aa025c04b049609d48dc8167101e54f213ac04b049617242ce8019007e18248dc86310ad61bbc2bc8107070a46b43c18cd7101e0f7ca9e424b8496006414b85e70d2e308c1b7914f0d961fb43a9803f1a8a09d40b381d92372341c6568d3f063a03aca4688f311ee2204415818a84eb0a5c2f3836f0fda1d4c01f8019049635145e582751a0e55bc0ec91b910b232b414c8d3e84eb092c00c803f04ea351214bc0190496352c4088d07007e35140b3827596ba0d842bc85eb1796041c13a8cad04a20ca463780390702283c264877b10b61aec412851f1a7e51544d7877d07d61f043a988470e32192439e84c101ce053413d93de84eb2d7413a8cdf283609e424a8c6f11ea212a13ad1b510b60956427852c8497012ca13804b06de179c3f68753101e006401f8255001a15e48dc8167192633fc075824b2919095602585e706de1fb43a9880f003200fc30482970af246e42b5825507be324c5d68cff070a09d212ac25517222f0c5cf948d09de229447b4255820e1ff41c283c9194e095464443c990b6228442c88ef291a13bc66b4297807e0032025c80b101e006401f82971a8615e41e4816704a20ca45e4804b18da2d6c083838508524aa46108d3d129a1df4a2a43c982ce0f22234d1330a590f2600c8cab007e350c2bc8bc9020e1ff4130c85b109e1252025c1070ffa202c42d8c6d19ba22843c18806803303e41ce8609009600641304393863a0d441d24261809603e4407839d0b9600fc1c985e7210e452434b875302f6509c8dc860502ee15e413084cf0792))) (q (ReplayFast.packedGroup 6 0x54c60b45c996fe17bc31984d102a630622bbc0f904ca060c18f83e98aee0fa432f45779da60fa60a9807484c30a6c1b085e508e6200c07c8261101615dc1f48b7c8a5715e4295426181f20a6c1b085e508e616242bc857704c22dfa2bbc0f90af214d4132852b830614ac32f807528be13ac001452b83060c7c83a8ed3056e1256a2f800288e7481c7e7814c87d315e4130c10704c24c9a15dc5eb09a215dc30840f98b12012c2ac8589057a059c2c485c9057a55c42958381009603e42f284e3092a24f430586f301d619f4239801b070e0c9c07e80d70f2624143cf82bb011a0fa224ac5890096179424a80d70bfa1d5c30644958b1217242958381020e4ce442d884f0b1203e424a43b58db6074485d83b48c1b0f6415d40f9809615fc07c85dd0c1511ce18f89fa81f315bc2c1857f0af211cc30580d709d621941e691f70ec603e4323460b96c6202c5b245c9963a202c58d459f941e028c1c08648821f0df408791ad0b3a26622c4d4830b1111a623482c485870d441614589a65e4c4a2bec26b10890b0e18e82c28aa709dc89f431b86a20c6c9ab429589c60a522a7c4e709190b8e1a8900a83d31c6c17181e88a5b14b44058c8d13f22e5a296cc8f13f22e62289c35703060c7c157450d867a55ea0c8c107021a064219acb9910162e5a079c33501e513e664287fb192901362e4804c87b3138c1ec44cb9eee132a040c15301010f2e47383ca8233274c08c4205a812081226dc5830dc1127e2e884f888730e4421c40a58e420292179c37705e511761b1831488b3008461e44438b2a201221ec5c90f290f7e2fe87ea8797164c3b543b1996e15c4658418b8636062a1d0c1a92a090bce1c2838118b10b9618d86368027502400942e392021b22165d27d0d4251a2145d299051649420f0cef503d506b617188110359006614d80190c120784128816e856712ac12b428b8d4a15a2125c3a31be1091e51c8247044d08064a88811101e34da0f0c3c90536502400c41ad901e355a0d5d53f07be0bcc1e54157a9f63bfa07bc60525d103a638781aa8143172401c40958c7618e43d440198b3e0064009809506ba18241468387079214d40ab845d02ae02842f292a90a1a0d741468329152e37c42e381d1093a127c27587330b324d243e440958b3e509c1e480130042006427181ad07024ce442e88890a6a048c04a9483065203dca1681e10cfa028c074880b19c630043fc87f5036903a60518381267221744448859027a0f2423385eb180633c467281d706b606d43e685cd09e61fe400d80e910e6212444680870e860a2c35f8458835b509c1e494830a6a048c1948191021a138c0c8942d035906465d4880b174d055e146832927f20e1c1ae86c727f605fc2e340f78ee60ca41ae83a101ee3e3c165834305220ebc4c193a90c721ea43e0409584f610f41a2897280374ce442d884f10b223bc3fc877d0a6a18240c89145061a1d4c3e087c30d76166200cc019284e035a00cc095003200fc0108013049600fc22d84e32906006c1c085ef027a0d741008329277a054c159809d02ae216417287cd10162c3c0eb835b1092179413f82bb0e1a211c0949533058d0aee22d84e30bfa0aea172c32905ca0ace9de84e30bfa4fd490282b3086d0b96a41880316e22c349de845b09c617f41c0809d2a22055c42e885f111225ec2f282e50dee0aea172c32909c647f43ff825f0efa206406888470ca5080601f94831006006c1c085ef014608042e6860d0b92110c61442018bde495442e8889014600fc1c093bd02a60b94100820285cb00fc22d84e30bfa006c1d8880b05ca30621d8c45b09c617f460b82e5836a1bdc2f282bb8de24c3c2018129262106d613291fc812b006401080130129034639d873d0d6204a204ac0951016188c00d8b7f15f6099401f83290bca21d45e9857f09c6054c22d8bc109a2034403a8f3b1e1e36142a7917106320ea426d89051751034686e8e0f1dfa51848b84095803600fca18862315f22f7c5be85ed04ca02542f280a110ea2f442718153177e0134268891d10860344042899d2621025643a809481f304a4891401981f2006407c81b50a260aec4088d4285770ec44078d44836b00fc07cc17701f206d401042b38d6e4ee42aa87708497116c2fe93bd09ee162c2ee855f0ef2244c01341b5a86221d41258811101e447c0da87471aae172410182bc852b04a439a424b90ea50c42f7952b223e054c17182bd24aa449c48b804d12a1080e2688038836b1d1c2be8d5681f3004ca1880f9176220445eb40f9a862447c2d440cb89c61b5a04ac5cd0b922f4202fc3d125e101362be878c8013002481640218042013402f8c3f10160aca02fc05f1006013202fc04d073a008407c8c3a809b008461c880f1022310461f81b5079100862cf8013052a02544059483004231f408385790b9a092c2f7942706520d7458e804d051a506c214825f17d60d6c05092a91be2080c073813510962134427912710fa23bc48d93391b5e451430883330186491a026c5790bde162442d884f019500869de80952906092ca13832906ba006c15d8387051a1d6c3cf804d00ea0084012805f137218bc07180650aa64f4c05085e508ba463c31c9287105e171215dc80b163a1734625810510ea080c2bf860b13210a562cf8013012a092ca1394831906) (q (ReplayFast.packedGroup 6 0xf6600984d287af004c5b643c9802631aa1ddc01318f10ec60098c54871f004c5ed438b802634ca1b2c0131a310cd60098bdc861f004c6a442e58026357a171c01316dd0b4e0098c808587004c61a42bd802634d215dc0131a3d0ae60098b4e8563004c65042a38026318214fc0131829085610a912a852f0c5c082837704d6028c16942618efa098214ad19d008a1fba147c7d50fae009a144c59709ca1ae41c5838d0732462a131c32106322cc2130c3971f59091e009880d265e2dba054c33b015108ce2598550844f004c96d42159366158a101c013197a357c6a48d550eaa4222100c01312d103c600980f1101a177a0fdc453091611420f4c01329163032087c10f035b004c7bf41a780261ad200fc013112621f4595801f1615064600994b882a7004c606826f168d04d60098cf9182a0b9465041179e1e031474a410f80262d1c5858263163103e60098cf9169e09ac63040f380261bba078c013284903b62fc85c48173004c483409f8026027a025c01300950286135837505624c9a025c18317fd00e61ab91188043060c769401b86d6282c38a827703b60e3c42085530352069c0e282148033529400640138032162401080390ebe006c2c4801300430084076801b1732203c5c74039803603b42c48038804300840258559004203b400d8039803203ca010c0190c6a04d4076801b0072035c3a6911d0cb6008437b811717ea20445f64039826a006c01c84cf0172028407840b981da006c14b40a1826a00e4268860f003602e440880a08173328c388920d262e1aec3c7829481430e04076801b035a4f5c906877d09f100e600d80f10072006c05088110ef5028609a80390142283c893891701da006ca7f82bb0a9e3242050c01b014220444138bf5011632aa050c0ed0036324c5098bec807314d409a801b00720d9401080b901f2204465883b1014103e6076801b2a5603e464a40b9826a006c01c83650042283c89389170dda177405c900f104d02e6076801b1936173415d8190807314d400d8039004245d438990ef210a1c6c3be878f0b6216ec09481e90d6e0a7c39a84eb26fe02e440883b1021e323205cc0ed003602e40878c84807304d4076801b02a600e42b881fb1962204464a41fb826a283c893891702a60aec00d81ad10220bcc65141ad81da006c0c8c2f31921054e09a8a0f10be028c09e80ed003616842e68c9b17ea045c2da86f72326323209ac01901da006c59088110c6a2cb208bc2650b3d03c68a9802081db520c07680192906006c02580f1002607ea078d4830036012c0a7811701e210a43a6852d0af2041c42d884f051204d208bc14f2906006c0258117004209e437e852d10b6213c1b085e5062a0c340a9819101ad054e2bc83d6822f17bca41801b009606b413283610bca18cc08b84d101ae054c1474117820e15e4507885b109e045a0fdc01b066906b600d86d282770c744cb41178f560ae409a40b59472000a00dc767003500fe04588aa803700fc2c4801b009650242d485ef09c61c5405a81ad0afe03ac15e843d0a321344425884d0402449c43e86bb022e091c9f1873504be05dc32a86cb0776030c6d7403f803609e409d80d7007e17940c8c71509c607ec27e80d08277006c13c816706c2506c09d8535024602d42c486090af2166403a81911d8902d605a85890c12012c00d940902dd02d600d8589016a0d3402540b5803609e42f080b501ae13dc0fd803e83fb09bc0c1865e816b16240258589003609e40b3836128360a6c2f08473032215e429a812307120ebc38a84e314f61cf405d80b50f721ef405f89c483f71c7c38a933509c6116c39e86e528d219a425c413b8d76045e38a935e8037006c2c494f9009503e62b88038809b0c3c171401b8b12098400d83f90a01006e130858900360fe432a401b8b12006c1fc837501f20994130858907920c741c982c3116a22cc2d48843109e013409d81ac809b0bcc10084d1019e02744de83d92921006e2c483f903ae03e413282610b120a6c02585e5046617b41c183e9035a54ac07584e308b6006c2d481170d96013410086bb288a26d40bb94e909de07ec1c8827d040a07f4069404d81d615fc1ab804d0406246448d808510fa23bc42792f103ea221c1e082a30a29045e2c482610096138c2f685e501f24adc0428203022e0802101c04d24621ce200dc1ad0afe012c132859f0406006c37b8201044e035a1f4c3830bda012c13282f3040213442c186290b52138c30283d90eae527493a928d025202741f5855f019e05dc41e8843110a23e448e91fd0c221fd42ce854284671624130804b0bca075c07c82651a36173411985a907d206b42bf80eb0eaa138c22a86cb11b648044b7808511e21d2c97844558b12012c22d84e301d615fca8b83c106710fa668d85cd00960bcc10084d109c618141ec875723925274094809d0abe033c0bb8843123a0aea179c6bb09d611541e6859508fe112c02e8477236e24ec9c442338b9a162402581d704ca04f42f782f3141e167c42c91270dee08cc48b86cb293a132427586110b060802130c5890096162440194f904c214ac0b383e88a572fac4058be887d353e414d83610bca11cc07c826f03060c7c1f4826f100614ac06b426182ce0a6c1b085e508e6200c07c858904c2035c2bb85c9101617b45be863309a2) (ReplayFast.packedGroup 6 0x2fc44781670c02061c35887bd0f621adc3bc81b30ada241427e874f01b21f84013827d0d8a0b54869848a830f4cbc0a180bd013a163c0778043008a00dc05f80e702ce044c0748601030e16fc2a683ab09c612bc253941f210e18940d68731096b556c09a44a781e61c7425383650b76153c1e187f51e55129e26484a7101a13442d4830f063a1d541e1867b0f763ca2253c65f09a616c4135831d28ce221a1d5c045006e12f4285870d0a860af40bd8770830f050c0ac80e90c0217141ef84b5094e1e7c853873d07561cd2077c0e9017e519444781670c0247bc07d853109ba4d2c0a08145028603bc2c792910a2a17148b784b907be12d425381870f361ec43c881c50e6914562c780050862135c2b6879f0f6a1ec48f3947e89af100c256828f25be1adc8ce84d71b1d10c63e887d301e503be0748531017e03ec8f7888f02ce240c50e956712aa24dc3cb84ad00da1f4414792df0d6e467409f80f2817f180427b85e10b1603d40778141045202fc26e8463296a42ba05fc0f501de08a40a084f7068a056c8578431017d0ffe37288e30251044e0b3865502260bb612383d6822703a4280816702264d2c8dc85df01d619541a885e72292156434b817b01021d4c324810f12060ae409d856f078623dc28a411381d214048dc85df01d6059c32a810105c60de43e78351063a0dbc3e8811b02261ad40ad8159050245242ac83ff0ea63e9c32482b9069e173c2c082ec8ef71f3c3e682e481d3059c04f8655048e03a21eec3dd13091de6377865504ce1aca3b9c20108791dc6406838a8edf203415e476b81d61daa3b6c08b0d9e4fdc4354763813e1362382c5f70bb24c7a381c6d708263d1a379c05129aa3ba236bc6f5083a104479846619dae072479845a58676505a285c5a511b225e428544278aaa109c96945ff8aa2540a2f4c275020a2f122e3c3210632330a2d2c8d91e46102c79843fd924a0ff441b8451023a12822a9c373270d14c627b84ff01f5112eacf8efe842f543410b43378aea0cda1d5c23d069d0d762fa83850efe055219bc31d01d619e2125c387064e0d7414685c7049620e20f3c27903cd09760ea833704b9079e13d86a103ce520c16941f79f6e42647e683f10e09079e0fb86cb075a0ea41d5825f0d66079c042808b295e0f220f3c44b10f621fc441912710ee20a435981670cfa08ec04e809f08b2060c0f386cb210e197c18f87fd245e1b3c0e981cd077613241e486ab033a28e412782da88971acc04f845906ae060c0f386cb03e60754843865f063e1b3c55b83c9069e17942398ed31ed21f6c03a92d50c42489c250907d09d6016c7d38905000507de0b3827b0d421acc04f845906ae060c1d683ab04be19f422583c903ee216443e8893077a07d404283370bca053407387f083ef1acc350844b0792200c32f809f08b2060c11d84e3049e014406181f7110225c446d85b505e6148e03a94c48897027c22c8183011607dc43d8883224e20a454282a309ce16943fe83ba8803175c36b42a59d923c540958eb081d3509c1eb4071863e140201fc531013e4b5409381eb01f618ac1b085e70942243c152914f0fda1b6403880e90d42116401f83c8854b14c404f85e706c21a5c8a787ed10060914398812725aa128403a81eb00ba03ec7f68523089506fe04f85e702ce0cd426882a5063e06fc298890f08021a5c31582c303060aac05182d308ba0eb485942ab9f4a0eb47d142a584d209bc169851f058506fe268831f0bce1a5c268862b0586060c33041b9820a0df418980eb21d5007e0b385710d6a140400f83d7062652fc2ef80eb0372531c17141b98bce1c0c2ff85e9001a15d4379401fa9060d840b385710d6a140415285df0bc20c4c08283590fb20a041be82e310d2269442c885b01ae224c45082e10eda039c0a6912b010a1d4c3b1876f055606742808313042206e4359801f071206fc2a9476d8626531a152c31306b21f3414080eb0eaa0ab4448889d14fe1df40829127236a21a411585e905c60a94359476b86260a043aa90048ecf182c2c085c88ecb0ec40cf86088ebf14bc47681c48eaf12ec39e474d867a25fa3a5c65b0e8f2034187474380e616c2338c5e525e1004e00986708d9b004c366473980261f8a38fc01313b11c6e00992408e2f004ca6f431180260c42389c013290d1bfe009941881b3004c06c46ef8026508a370c01329091b4e00994108d93004c9d146b98026496a35ac01316711ace0098b188d43004c5f3467d80262e2232fc01318fd135600984d48cb7004c6a3465580262d1a329c013154919260098b588c8f004c4094637802620522c2c0130b0918460098c468c1f004c645460d8026336a305c01319a118260098cc48bdf004c67645ed802633ba2f5c0131a4d177e0098b608bbb004c69d45cd80262f3a2e4c01319c116ee0098d0a8b6b004c63945b18026354a2d4c0131aa916860098d2c8b3f004c688459d802635622c4c0131779160e0098bc68aff004c5d2457980262e522bbc013176515c60098af68ac7004c68b454f8026340a2a1c01319f114b60098bf28a57004c654450180262caa27cc013195d13960098cb489b3004c64c44d3802632ea268c0131979133e0098b0a8917004c5ff447f802630ca23bc01316f511560098c1e887b004c60643f98026309a1f4c01309b1))))) (q (q (q (ReplayFast.packedGroup 6 0x175c22d80ec808703ac2ba8518807b175431340139db63b4c0978eb6802303a40b38013288a00443e8836f237205ec2ac81eb283e45244df864108061ac438689a7292e18acaa7803d00fa043c021834f1f4e0bac13e84b4808700440bd870d0f36100c0ad815f239900f600880e9283e18aca228559002607aca4b817b08061c3435891b9137e45248438167017a52dc0c6832b07561cc409a4011a65e51140098167022603a40088395269602f4a5b80732812208c38a80fd01e601d419580d91d4a00f426c80eb0b7500f60c886ff04e60e9445788b11166227443e884f02721d9c2c0825d0b62177454583f880234cbca228167022603a401e8011009a1784079804306d6024425d84ab2686024c7d083450996025c03a832b01b21c2a04bc7210e520862049c011288a0134074811302ce00f499785e101e6010c04884bb09561c34ac18093232e01d40c340938e1a560c2558075027e0f8433b8560812300f42f085b3288a059c07486010122046c0ee8159124e1cac393821701dd024607895670ada1ed43cf807501b2042439583b8809b004401e932f288a004c0b3811301d2180410a80f300860dac04b814d08720f8c0ee8091009a024c95785c5004613f420284370d6e03ba049c5bf0962129407880750a150136009836b029a0d1c2e18092802300f499794450026059c08980e90c02013400885c1068e170c218916d0126085402140938026180404b81dd29260bf2026c0e9265e00f42f08093009a026e11384d2809b00f42f0811302ce4cbca2280f30126013418e809b0cbe16c413580eb0eba0e4a04dc03d0bc24cbc0498747007a17840b3932f288a03cc049831d013602fe40685a8813703ac1e185810eaa206a049c0e902ce4cbca2280f309b2158c2dd854f01d60f0c2c087550671013602683b107060d92021c2d5008601361bc837505a5004601e932f288a004c0b3811301d2180404985c5028a004408d821501e60b5436480438086134c22c84f90a561db4296404385aa043c1c9831d116202fc43e80eb0085004601e86010b8a118c04d800b001e11840f281670226043c997944501d2063c04294970082051c0cd839102be00442b3858b01e60b5409b948f0e95004623084630f360b7400886b701e601342518555027d066e0748fa1069e234c1ef418f82ce044c087803d265e511400980e9029a0cec7d0809d097224c407982d5026e033c266874a8137004c04d817d029a0cf419d90cb05f90516231801306d6025c0a6817d028a101425989ab068613720a2c01308724cbca22816701d2180449880f101e60f8c077c0750755024e00985bf09fe024c077836b012e0534114912d09f503be2648113007a03a40b3932f288a13dc079810f05aa04dc067809d2726152c2ae80ee826f20fc421896b116a08041018379101a0e4c26940ef82ce51140878013080a12b47d0833b029a49e413e86ac812703a40b3944509ee13fc27e85bf0026180405794690452100c2ad854b0aba024ca4e809786d65162049c75f0f46043c3df872f00ea1ab201ec1670c02116c2f284e329f2024c2e2803d09fa0ffca4e40938bca116c00986010b821f548b68093012e05f4a4984be807b1c3438384e30bca116c30092af0b8a13f4094802707ba12fa009c03d0722059c074832b002502fe16a8191074a22c4459887d109e221c021c5b10b6a177443583f8802703bc01e83950722010c20180e9017e223ca22929107320d1419d80e702ce04240bd8012821303643bc8ef68027036484d827d29f2132c0d9870b1dc612ac25686d300263c5c74a880d045e0ec2077c0e9017e223ca229291007a0e441ca816706561de406c87cb02823bdc39785a504f9010e02180e9017e223ca229291007a0e441ca816706561de406c80ee81e3559c3d8856c81df057c77b87290e661302021c0e9017e223ca229291007a0e441ca80e702ce1804021815f1f5246741d581b2809b142c0d582d5021e556c39591cd01e21ed433d4043807a056c01e817b02be0efa01ed445007a01340b38601265e03cc0bd8403031e240c38685bf238900f602680ef008a00dc0b38601007a52cc0d586b10d6e009c21b8461098e448405e87330ef2112a01ec11301de00dc022804d02124cbc0b380e9080605ec09b813f030e02f43bc803d1dfe3cec397827d099a511c32d87470a9d00f60b380ef006e01340228109026e04fc074803d030e02f43bc84b3080602fc02184171dfa3a0c397827d288e3cfc23a85810bb9010e0b387790d6e03bc01e8043008a00dc00780e90c023be4397827d06d6066c10d8651028a0d243374187a6860cac06c8f111e1e105c7854137895a3e840a284a8821303046c48d7b0836363a026c0ef007a011401b80bf02ce163c02685b708620304417840309ae560c7d040c18d621adc147404d8b1e15bc07780e702ce03a40c393431f4203f42ab80c10562150c0d6860b026e0a041b9884b109e227445982e1009a067412f810901f103060899343007a010c022803701d202fc447816701820eae19580d90cf50b562b183b10b76153c3b6843c81831ef4358925101b23a5473e80c1018612043998ef6830f05140c341b38562150c2f580f90c16310c1c583510eaa149a0c3c233030d06b6158831d0a85061e0a18159017a03bc01e804301d2) (q (ReplayFast.packedGroup 6 0x1f64023816d0071043e3ec8047134200e2023c0470bb22aac84386e90dd604d437186d902fe011c1b4817b0d62054c0f5954f021e45240b6813b0b1a1eec30d812102b5054e1b490870dd61b8c36c804702f61ac4087816d027605fc09a81530f8e163430d91f502b71cf418381a904f9054e02391490bb2051e3dd8aaa827705a4023c13b02ce421c09d83270dc61b640bf94c10e5e1f043b081790fce1f1c1b486eb21321cc41d494bf06c61ba41d98135008e043c25081470eb6054c353850b057a0a7c2d782b082a719d435441478606166209dc16f22921d4c8dc90870dd60da41d9813b028a0b8c26785010bbe19541bc835704da180a09dd0870dd20da41b786eb021e179c25091490ec21d4c8dc804702f61b8c36c817f0d96056c0c8814702a614b422a83f9063a03ac2e78113027623dc7958f1b291a0f0c3dd817707fa0a7a0a9d0870dd60da436586e902f646e48a4875302b6064437186d902fe0ecc09a827102a60c3c29585dd06f2057a0a9c2710116054c199833106f207e426885a910fe0c7407588952979056e26c843d0b76153c045815b10fe0ef20adc0eb112a144a0a3d0870dd20da48a4875323721bac1d982d10fb206440a390870dd60da40c886e922921d4c8dc817b0dc61b640bf86cb026a1fdc0ad827102a614ac2ee815f872603ac458887d1126062a0a9c2710d62022c0a984f902be22c40a283a482bf022c43e88dd1136502c22c83a10561056e0c8852d08aa0fe407585cf00220034a4688f704e604ea0a9c2710b55051e268864705860c3c2d4897d04e203ac2e7895702761e2447b948c828b0c8418f84d8826b04d48a4413f9fa23f547ec8fd30d723e4a09bc4e9007104d63b08769086d047e2c68ad0823717ec877858d001a274c0b4930d0ade0d5405c8317073a046c58981ce82370d5405c831706e62bbc5c0826b074a0954459410193a602e41b98b51177e34a414b87f904c2318a076c54727a902e605c8cc102da182a05cc0b919a656ec076932f173903b630595bb14f2310c88f920d083e333c3be87f9199902e6080863519aa03b405c410182d2182a076c4e90c1502e630580ed190e41dc05c40ed973a182c4068cd307961c146668337199d02e64068cd280cb465403286a70d4a0b2a032c80905e202e4032828722ce1dd484e40b9a2a2040422980ed05e2019408d803901720a1c1d6873c82370bc40b4812282030bc494a40eda2a20bc42048a1901d903be1b8837306f619540f3881881b320341eb40cda0ce1f6c83540b98ede150a041c09f0caa091c0b7404b8096183a01fd40904f900e601c803f0172020c2b8810105c61ad4a1391b9002214042ef84ef02ed020e05c803f0072020c06c85e70d2e03343b1857702020d9430491b901de16ea066c0cd02de040437f839311620c742ac9087229246e436587530236122c30681950b91046e8a48753210e1b2c8dc86ff072622c44498a3501ce03ac0f583f9010a16aa066c09f0af214b43078101062e134412688af116a23e4421817b0ab246e429584f90ad6022ca4782a9019a1ce40bb84c90dbd036605c803f283e044a041c0b9283e02e401f811b048a45240b78101013e178c041817b0ab246e4087832b01b215ac3a9825f013a50ec04f811f13ba1c2a08fc5eb0a861ce430586ff03220a0407586308237044c06c836f0bce027c1958ef7021e1282089c27302a5043e1b792830ab2223c0f040b9807e00e42f78563071e0f5c05c84d3021e044c1729333268a1df42be865e82271e0c1398844807f00e401f8167071d043e008859c807f00e401f809f02ce15c201fc4df0072020401f81670afd02060b38476807f00e403e801f1006018401f407d82ce15e2030c08b02ce160a01fc03902ce0d5c189801f10060d8c3e8908722921b2c36c80812a9e3e9c01f867d00fa075c132889b069e21ec1d383a91c0a381c7f2403fa2921d4c84386cb1006160c1ab831305020d8c3e8838904f2520c1a7833503aa1f3c1bf803f10f621fc4418533112a22b42d685a3055a11f407584c9099a17340308588807f00fc8434081a2921d4c84386cb06ae0c4c14081eb01ce0ab444b8881077900fe36583bc8073428408781130bea200c09e803f023600e48da885909be020426786b30fd21402040c4df0bea46d442d882510ba210ca5f8803023e14ac22c84f90a5a0aa4132808b09ca523c0408738823f17d408f94bf037216d208fc5f5236a216c4508105042100e635a860d0c22183c9ce885910fa507c843848b0d9600e208dc1130bea1ddc04f85df0d6a46d442d88250552124417d403f8bce07640a791490bce117418682790712147c10f811310060d8c3e8801f297e05ec23d86250f5e1ee42b5803f0e1e04d40f5954f1dea047c7d3834f0236095c94c828b03f606ac006860b0b221ce209ac01f07120d8c3e881412606223c3d0834f0236095c74292990516136c228800d0e2e1644305411b849213143544113a90606fc171410f821e17bc1eb809f09a60c4c082837d0bea16442ce811321d603ac3a141138bde04141be83d7013e134c1408313289a216c45086d305c1043ea4182e482130df409e853303aa094a078c27722b103be27780110b3d03b637a86d70e063cba074c5e904ea336204bc28f1069024e18f8578812321849848120809b) (ReplayFast.packedGroup 6 0x56e207800482ab10340024153881600120a8c41d00090006209800081070a3404140ed81da5402094c6930251051e7bb8216827701141f292870a3a45e4290828f0e1a1bc43348e6f08b61f5c292863f0f7d04de1bd8222826b0dec14c412980aa0fd40d241218cda1b4208fc177297e035a035c17700d6035a08ec0050896465ca58411b882e001208cc5810009045e0bb90b701ad04563c888ec8213076c1af8389069d040608b8ef681f3031474640f3843a548407c813101e503e675580c71ce503cea978f3a81df1d5c03840b99e1e02e474a40ed84e22f8a06ccea31d56031474540d189ee49f42e240a181420012000c3d90e3e23a4000929e818323ec09440b9818639f2050cf0f237a3c2a041c3252af901c6227850b0009009604f8012803f0f0c00240138026007c08c80250caa0b8c02380d8804b059c2b88071001a020c17183850026007c191838706ce1e7c08a92a9230a0094359819d01fa0474434885d111210a43ad84cf00ea4f4c8c7862f000a53b470487f51eae3ce49a4840f1e55020e3d2801e80e3059c2b885350026007c95485df27ae0b8c1c287f90efa10a4125401f80e2007c3be933302de01c4535801f80e21ad400980ef01420bec086801f02ce0e342b888190be6055417381e6803f004c00f808307ad0286311894a80e3007c1eb82e3101a19540b385710d6a004ca26885b11422174444810504a21acc194837f0632067c40382c528861fd413f800d29da1c8c9de84cf213a4fe421b90c6803f509c009c01302de004c32a804705d9004e1b0801f00e2004ca0d40718bbe1404075801f02ce15c41b08429008e506c26783d703ce01c41ad87550ba20e040c182af0e32226400688530eb6221c002401383ce087c00f832702ce0d8428085e10852133c2398071030600841b684e70b2a1aec15a8495002606dca3f402180ea3b4a00dc51b13090016002816700360d842f280a10b120ae439c809f00ea0c7c05c82a301e609ec1d6829f08e6008205cc01b000a028415c8075013e1ce41b085e5062a0d3414f847303f902860b68005814200140768cfc800b02842a1801b26b605a45d584e10bf22cfc2f28385000a3134051939d10ba222405c86f7036a301404c86c7155e0a5497840b982d2116c27085f90bca130c98780b92a224bc48b685210fdd0016050854300364d6c2b78169175613842fc80f9009a1f54002858d001a1c5406880c1020e01d41218a8106b903e6050854300364d6c0b48bab0e2a02e62e084f10bea15bc22d84e10bf2179436184c307d6154404e800d0476041c4c6401b820203e40508b3f0036313467985db0bf213a40768cfd0f9e450c023841f1556163467d816919ea15bc00685d3175613cc2f8813d273a041c3fc885910b61df43c188ef111a209405c849f08ae151464883eb064a12f48eb808d29c6205c18340ed814203b200dc0f902d203e408080a119e6011c050801b180a176c67d85d30d9e028467d8a7919fa2eac1c285f5027a1c5427485f90f9e107c555811f19ea15bc06b81070ffa1fe48c084f306ba21643be87831922223418680b908ae251c1ea95630979006e0508a7919fa4134411801b175602e4a26885b104a107c08f8cf50552035a080c16d01f302842a180f905460e240f381670b120d8415d82b90e72027c09a8101053e076c8a989a3057a506c18a80b9061a0a0408289a50b42531c1ae874f01ce04dc2b794e682031ce41ac87cd057202842a1838901161b3ca0d831501720c3414083bd021221ea07cc0a10a86059c2c482bb05721ce405180f904be09ec14f818301160d5c0eb810103e600e443d8387224e4f8411d82bc820302842a184f529060af207cc0a10a86059c2c4836101e70ae40518739070202842a1941b017204140a8885b11420842050c0a101e6176c1ce8169223e18d4555841f02ee046c08040a1814204840e580f28143011c40680a101f22efa050c14f101a011c5df80f3073a047c05040f982d203ce1ce80f3027602e41ce8739015a162412d9345266605dc07c89b082771ce41a8813a81e7011c079413b873a1e948979085023216842c482a3035a099c0e74137856203ac2f540a1901a028409ac04707150286190839d070a05dc99c80a1224e2034457831b008e2d42050c80d026a0e1499c9127115e20340238ca3014202e44d2832d0aa502861c29339224e22bc406934f026e2174444810703de4aa46318d2904d6028c050857528aa0cbc31e4137808e305a09acb5120ee2c8a090c2bd026a04dc8dc8d370276048467e41379a620af4695813b19fa04dc6528337026904de6988d2b026e34dc09d8cfd06aa174484a84f30aea0af42ed8367028e0a341928169178204f42f9956f10b223bc4b5888d08ae054c073861f05923d843a987e50a1e1b2c2358d2309da125a0a9c575064219e20a3c575057a04d405c956f0b4e216a09dc16d057904de15e816920ee2f04652833702da33f209ac169178104861bb83550fb2035c99c9127115e4d744068b52821f16ccac740478fb2011c01c85d9021e04840a380328243043c3ec8047007241dc195410f821e1f640238136821f011c3ec8039021e165c8269077026a1f44090855906de452431587b70e7a09f40a993030275054e13e862b06de1f440f5954f1f4e04ee11f82da8243))) (q (ReplayFast.packedGroup 6 0x23c06688cd121206cc2849014819b00dc0d58034811f000401a8181005e3d9c03d905f244e0334247800280f7017493d402fa0ba00dc0c08051006a0004831802f08de023c7d1805700f614249498fdc80f701ec0d9408f830201442378085006e00d404e92cf011e000c1fb905e811f013c09381a880f7451c0da4037826600040c0803720b601ec8038065209614d400181970296417c346808e826701ec8038035006e416c0c08535000610ac82f813324d5052e0c08051006a41740a58f67032e417c21a80ff20c9052e0c085350c42000a03dc0350002418c29c905f086a4194215905d006e416c98392bd20961a1c0c0853500a2000c02b80ff24f63d9a01bc1810a6a000c02b8051006a000483188b7032e417c21a842b0976419482e906902621a0407f8fdd1ece00dc03d802301be052c25c41978002418c29c9007030214d48298002830300048318035088e41940c0905b0386412c09890611fb906060cb8fdd006a10bc82f81a1033a00d4217905f032e06047ee419d8002418c29a85390339065e01a844720ca10bc82f843b20ba000483185091176230c48481970365068601a843b20ba10bc82f844720ca0004831813303423f7428488bb118624240d941a1806a10bc82f81330303111c8328685087641740009063006e25848258055035a233448481b30a0a141c0c0419da5f6401a0cbc00120c614d429c81970267000483185370a7204cc8364197a52a401a0c0d06b057e532a01ac00120c600d482f817b20ca055482e930102be138c028403583020144274818100a212ac02e819d080e12b49fa88b7032e4194950905d030201440ce84a300ba101c0009063243e1cb401a803720ce3d9c7ee84750a1252942ee419780ba00040cb9062833b017400090630d3241940cbc195249e41720c0c00120c622dc08d815120ba4a84832413385ea401a000c13300021114768408f897641a2000c1330002417c2198ed08003060482e8051011e0fac0388197000600043108f668003023c832846f0001065e2c78132830304cc21f8ed0827b24ac18341339da2023c83282b700a206340bc905d25f2417a047ced10892023c82f87bd20b604cc028815320ba229c9598fdd0256401a099c2b71da1049e8e881b6819b1a2c3499069011a412a047ced1011e16347d8408f929e401c3de87b10f6e416c836906b05b21d0409390690e42033401c808f060d049e34487f50f0e256c4c083210c6d03d62c9859720a9021e0438088816b01d405a80f51e3e11c479240f588de11d479f40b580ea02d4741846d1cfd02d603a8e88814f3d4479e84711d0d02260b68012810f05b4010c08903ce018413d825f02ce17941b08087029a021401086cd0146060c064883d224e08eca4182c2804309ec044816700c217941b083ad053611cc13c831f1da60084a2f84eb0169021e044829b00c217940b3808704f2029ca65898f02660eb418f81270e6203d2099c16701120a6c13c80a7131e532c03084eb02660eb40934133863e0222093c1410171029e03082f3014e1cbc03a80e704f60d84044829b00c21794239816703ce0eb4093813d06f60c4c76986cd014604ca09ec29b0096148a093c6e50db605fcadb83b4814f01840a080a681eb3c543ed8f191cde032a044c025010e079c030827b04be14b40eb835b00fa0e0405185e5290613449ce819710ba09fc421888909c6116c0648231117a02141d683a9033a183c3ac849c810f09ec030880304f211fc0f3825f02ce17941b0838f0146009423984d3063e060c1ab8087010a05341d682ab131e03d44878ed2810f03249f7811080c3021c13d825f02ce05b40f3802500c2069c0518089024e2174421831f0192022c2964127870200949ce9339001a447c18f84d0811305b4012827b02ce01840d3818104f2021c1b081e7075a022409393df28be39f2093c0a31eba049c74a408983ce028c13d827904be022ca4182c30bea18a4264818f08de11c40448fc71d2a110401d89611f750226a2f8d751e2a1c94397823d1e2e51fc3fa942d05f23c6a030c25f04f209ec043816702da079c1d6802500c2028c044852d29060c7c16185f5273a18a442e884310f203240e981cd08e21aac0ce81f71f76517c769408982da079c13d8167004a0eb403080a3010e09e40458089240e064c1f895111ce10226043808b02da079c13d8167004a0eb403080a304f202247ad945f1ced02269ef81271d1d018604080610126530c7b481271da5021e0b681dd04f6097c22a865303ae520c18787cf0706059c2c1813d01464e74012885910ba14ac43e9473108621e4444831f03060d5c0fa8283050a03240d181d3039a47f432b8089010e06840ea41dd82da079a0e5c7c90f8e072c39e41358afe4fa433e406f80de07940f5406f83ba2ebc0238bd103c207742e68baf008e2f441aa85fb14f220040378b850efa2e8409a810d223e01aa0f5c71117a507960238bd103ba20345d741e1901a2f4a0eec16d0b99076634f956283ab1be411b41cb8e8a1a720dfc34527ca02a20dcc4090d5d06de20484d4836b10241e341b3881216120d6c40907e506ae20483ec835310241f74005884200120cdc4230009065620d8004831f1334002418d883200120c5c57b0009061e2b9800482f710540024179882600120afc4110009) (q (ReplayFast.packedGroup 6 0x8c7c281bd040a3dea011c05f00d205a4017801502ce004c06a80430116093c000814501321aec0618fc306564d0c00680230bca4adc372822103a206d47e28781127203fc4b083d11f7d02667c090cd01863ef2034c0150116059c01f405f802a1794021802f00be056400a85e5003a053419e802f0086243c04c84990b7e0394059845f00d102ce35d8070813300540b4890f02b2059c2f28043005e022c00e814d067a0cec95b801301aa0f3c04c80bd028a548419586bb0d5a1ed439e8a8d06150266127827d0e5e1b6c12080b7065651fa00ec01502d200bc04c81430116010c2f28167256e0f341e880fb01be0374a6591ef079e004c36d86bb016616f40b08163003a008c11f80b706220cac05c40b782fe0c2a059c01301aa0ba41a381651ae209f4120809b9b1e280c55d4099808619c400a408ba9f20052027c7d30c0e1712017c043002a179401780990d8e181497892df027500be00a8167007e0054021824f02d2004c03a816701aa08147708001273206ec77b87bd005e3bfa021c4e3002b013c0db8169002a059c02184d9008e44bc04d404382d2059c00a80430a9e011c32d912f0e8d010e006801502ce05a400980d5028a011c8978193008602fc05b818b01661dcc0c1808b26ce214441f80fd10fa4d2c97081110cbd02de27380b6817f004c264818f016f059c0a2801301aa011c89780430b2a02cc05b80bf04fa00040f48183040102fe30281670e2a02f405f4043835a010c40680db0b5106b62b180db0b7502fe35d80470e6a130c3658463088602fc2b191810b7502fe0219181017d010e17285b106f2010c9df810e83270d441ac8562802b05a4008816902ce00340098039065603540a281ad10464d2c00a9295024a3bdc0c984891da607a440681b4835b004c0d681cd0366139c26c86090762062c1408468835b00e40868609265e06b200ac823269602f494a801501710736009832b028a50b40d9876523363b8a0d9c0390fb203540a286c9021e22bc44e932f101a06cc268821105a506de0b48010835306a479f4045890601148fc952c836b0b0c0c184d0836718240d6c80d0bd906ae254956283533ccc0a98f2483473abc0bc8ea883433c3c785818d1e2506760c68f42832f063479f41879ea23ccc0bd8f4883033d2479281951ea105567998f4902aa3c920bec18b0271056e0c1814b8226000209ec10d23ca11a437b88a3031504ce40b9204825f2aec2268d70824f165c9a04113a1323f7c1f8944e821f0e4c1d2835509a50206137808081f309bc29640d582d2035206dc0432386127a06ac113104605a437740d1a2ce0a2a066c2331065030675e87bd1d8902ae3a88026811f03e4761407f9eae0654795407b9e4e06547a94065895a4a64159405584d209bc35040539e56054c79c403da53a04f201bc03702f605548804037a22e056c87e40359e723d3c0aa8f2a805f00bc34c8035006e12b401e89291256558c00584ab04ae3a4c7828ee11d7608bc029805507761ecc29d8f0880ab17540c5811680a73a4c7828ee1045e095ca9680531df2061c00f83bb26a231a201ec02f006e12b401a8001080a128c255803d00aa3be42719196807b3c147498d710bfa24bc01e806504ae3b84117865f0f72513a032d151059e48ca02acf031e0a1af4331853502e21ee4783850700a60b3c78487f50d1211e2029cf051d26095c770822f0b6a1ee47f5944f18e900de01a802f006e19b4334806500a60152032c0370cda00d4017892900164a1c1f2873b096e07b202ac03700aa27242fb882d232d015601184bb0e75014e020864f250d00de77e811b1df100d6000802f0e5a1a643d987b91dfa3c24783811b1df200d485187410cce19ac3348699006e014c011872109663c142fe86890fea030498d8785232e3a8c4ac8505054e4922029c9c9021e17dc174950c806f20cc52782fa806b14d429d95631d7500be01a872d005d00d677d802f000205c478186630f661ee47848f070a6e1a3c3a087271e0a1af43fa862c805f3bf40af8efa8047293c00940019da200048318035030200dc01784410856419482f8685004601fc168805300f6401c03282f5209641b402a81ad119a242448581b32b5614143a0839f20d501ee0298035005e10ac82f844120ca1a140c080510002418c055812d119e3f744998fed20d619640dc405380f600d401784670856417c22090650302014480380530e3d01fe017803b0002418c03f8fdd025a535a03fc02f007600d42158001116e01fc047805925f645848f7860102fa17841e991f908ca0342047c07f006a00bc215905f088241943428037030201440009063200e02ac466890903661414a65407f804600d4017842b20be11048328685030201440009063057e41ac32c807b200e02ac4678933037101ee017803b24c1008e01a802f0856417c22090650d0a00ec01b800120c6416c0978131200e3f740668059119a24240d9850523de008c8b0804f82d20092011d05b0046000483181311fba04bc803802f006a110483280370856417c34280cd119a24240d98505028600ec8f7818100a20a341638fed08ce1c7a011c00120c604c47ee812f200e036c01780350856417c0a1803b00b2008c45b8055009e412c7d1815900fe03548b0402fa0ba00dc01a800120c600bc7b3807b20be) (ReplayFast.packedGroup 6 0x116c27085d7001e0f6c7a28f571b2e054402685ff1e9d008e00085f9024e145c2eb87210196550c996402182f23d1200ec59700010066083815d174e20345d440158c360002009d169000100460b68000800723ac1f440018026008c001809f0042011c00e8011002a000402a83890e2a0d8402f831511be1cf439d87b30f720d2433586b110c2025a000c01d0bfa00440118003013e008401c802d0002069c00c803f07121c5453d80bb11be1cf439d937106920cfc0f1866b0d6244e404b82dd0f7a1ee40488114807f008c04f8003003a00440108039005a00040d380190096011c021873d0d7601d401f81051d76028c48f8e9280871bdc0119483013e000c00e8011004200e40168001034e06d40258047007e5134051885d1112067c11a401d8046059c02380d70046520c001809f0042005401c801d0dee1c5402a802d0002069c0258259036900b60118003013e0084089401d8046000c04f80210c9a007400c8477034e00b200ec0230042000c04f864d002a011c06b873d0d761c6c091807503163adc75d80c100960c4c07c40158046008437e4003800610a401140038046008400181490006005429786ed0d96008c0b3809f004201d400e80430f7e162c0a38061003203bc0388a4f25324b7406940618072027c011857f00fa160c03783590ba61daa021c09f0006005437386dd00721f6402180270abe1e8a021c0430f76008c1d38021013e000c00a801d00ea1f543a48109041e0b0406940438046008404f8003002a007403a852f00721f641af83150f8e1f042c587a30c8606c4a2e401d80ea14bc0b3835f0d621cb40528721038a00741d78343068a21843db804304261f2c07940438282264c0ab80d90262040200ec4fd0f7a1ee4030875126121d3427d899323050056001802302ce0d7c04f8021002a01d400e80430d621adc3d987b904320d240ef88d080c337949e093b707ce0532021c02300421cfc39b80190e2a008c0b3857f00421a6ca28867c803b008c03a835f013e008418a83af20061a6c05493c1026a006439f40038046059c01c809f0042003438d81230006005403a818b1d923b143ed85991d964d543dd8528802b139c24d40038046059c091871b001a027c010806509ce1aec39e86f7000615fc03e809305024794a4183348007008c0b3871b02460194273809f0042010c11c835f00d6000c35d873d0dee1bb437386cb001a01cc93d814100ba016c09f82ef002a165400e830d29061c4c99c885912d6018426882590c1d0186011803900420d6414e82a70fca174c18783c9027a183200ac039013e005403082590c1e46042e44073801a17cc011802102ce1c6c091806500861b2c01c835f013e06fc1d7830d29061c4c99c90eb10b6039c427814d027217842ba871700c216442e4406ba3a61884109404389ce1aec39e8ebb00863b0c07784bb018e552c9ca8e7480cb1bb4373800d00460d7c04f802100ea062c762859926aa4d341f28eb71d7e019400c804301de3b0c419806982a63b02032c02300423aec0b3809f0126071c0608ec680c313448c085a880bf00641c781a70102052a021c08f1d750096021801300be2d744e98b33004a05b45a0405f901a02245a04043808e2d6a012c013004a05a45784025802600945ad8355223e01ac18b81cf14f2010c24680ec804b004c37d8397162a009488f82fa804b0c5c009956f224e22bc1a9904d1609007617b81ca803313a400984e3003a0064012806104f9009602384e90026138c00e801900aa009402184c9007e028c31485f5061e0b9436a82c2807f015422c865f02b61a8200cc4e700ea00742748013004a010c0a78065007e0b4c02f845900420d7c18f941b0c2204142c894c706ba003407380eb0ade06bc2da842d025e0062032c4e909be05ba01fc4e90026028c0a780430dc2139c03a802509921dec03284d105ca0d6418f8269007e033c2f68843116a01a4087827b06c901a677b832702dd01962748013099217d4319403f81460414140803f0456533a01fc281062604da00ec08504f20d84a0d801d010a0d8418a84e900861c4c0a784e7061a01cc08f871b00d24ce200ec4e909c602141b0838904f21c5401284e7008601d403283af003a00fc05d888f01e251e40c2401d80ca1c542748013004a139c27180430ade1d9c08c811d0b5213e42fa826f0a920fe43fa8147003a01ea01fc30d0072087c04587bd0f76468ca86803f06ba041430685c90c1e007c04c403f89a200fc2d480998eaa3ca2045c14f011603f490b835d07c600fc790408b9e5e053c76281070e360414094856901a23baa042c4e92141010e274804280d3216c427817c80bf02b41d84043a906428200ec1db0e5a00744b1403f8b52007c187402f8e2205d488f82890f621a8a016c26f0001008e004816e803b0cec9e64015a9064dba004c169004a00540458167007e4cbc0b3801502d2022c021824f0026035400081e9028a06440048085005e06d435d8379074a22d442180c9013a081407b80d307f649ea004c06902ce05a400980d50086008c7c1805f1f8201e400a808b049e0004017814501321aec86f865d005a00747f9832b268600340b885e5256e1b9411081d1036a43843c0856503720bc4004892c8047059c00a81690026035402180690116093c000802f0d76)))) (q (q (ReplayFast.packedGroup 6 0x43b40958ffc80a713cc355856f060e1434034851111e6235c0028ac300b649ec04e400580a61504002406981ce04ac04e899b0141019602f87b10f6e1aac01d8011003a0224045856f001245240bb810702ba01bc5d68bb50a1a13cc00f85cf00ca23cc24f85110b362e3a032c8d715da063c0cd405f802a00ac025c04b00e101060748bc927ae20345e5403b8056005401d80710f6e1ec404480090246010434a87150e0e24544b683b6808302240158009024600ec00a80710f6e1ec401f86b1224212f42df83b68077022400483a3003a46fa019c5c7031e098a015c01d0116017c00a803b0c8a465c8ce802b001200ca016c02d1d8100ee02f801d008200ec05e40418082019402f8015003a022c0158141016d019602f803302b20292020c08b003a017ca96804101521c84a57405f80be022c00e806500be0224045801d1316010c494840724c6190c31c809900ee3dd425c89a90f81019600592452a5a1f0202fc089011600744c5892b118e109c0059055006a0d2c1a3830080a32924753818d1d5d00de01b8ec2809f007c103404b803a01d2019c08907460074045952d002a000a018c541005b3b1c0bc8ec2805700b40198a4902563b1c0bc8ec08007022402292b30116013c02581d91ec2000c79e80510de60724178803280070114959808b009e012c0ec8f6100063cc476b8661037a00cc1788ee68007011495980690036012c0ec808b009e01940168f6102f23b740188663005600cc150805f139a248c74380a7001e07c440b81891d3a219c061800280bf1f0417f82da80570114959808b1ec23b740308069022e006c027806500960764016805f01fa15bc18687bb064a04e48438f5510961f6c1539127197e1ff40154069808a022c02581d9007e543405c800f026501967b0864b06ce020a025c08b008a012c03280a907c50196022808b0096003c40b84c08097012cab1405fa7ae013e022808b009e0224092805e80b31214a86404f808a02240458141007e0104943863b01c63ddc24389cd01963d84091804f00fa124c04a834b068201643e0405f81660f8a025c98b0c720264943800f102d01168cf80710aae0764022804b02b20262025c0710aae0764022892b00ce558c025804d008e1cf439a808710e207fc104820b28fe03841a7839122fa0166166832a809701c42ab892b1e7a3ba402581c30341012e038855712563ba40ec8f41118e0114ab1867f007215bc18687bb017e1d043fa814f01fa056409c8e99109e08bc459870112862524485890d10761e1c31b8647000e0d542a94045811601c490d80e30aae558c495806703b201148fa87bb2292012a026cd8f031a35ea025c04b01360132025c73d0e6a21c4106820b0139011604580712436038c2ab95630c72231c03381d902461b048fa87c1052626a4858804d06760274aa78fe1130d00de0348ebe80673c3c78681791e2500ae0048b96803700ac79f8045006606a401b8f3302be3d246c8804b008254b400d803f0925012ea578045806600ac0d480371e663cfc0af8f490116465a01bc02b00663ccc79f81791ea100ae0398037006600540c381551e923ccc8cb87b3010200ac04f8537022d00de78a80151e9200cc0c381551b2204c4758805f008a0482019c033078200340c08015001a00cc0cb8f50801b01ec0198d91001a3cfc08d80611e91003601b892b0192033474f894f1d923cfc02582a50f6205041838e8900120034061830480971ef4064403781120322000c0730002116c042804311c2154401a4033806e3c947a88d910cda012c1f083e50102002c49480910c4e023c019404b8cda3644a57804d00824a1c28d8096806f3c9401b8f4902a201ec79f40378112364435580371256423c1e24037806a146c0264035a95e013402092870c7618e42dc8502805b068c755402180ea00d40168f4f002a008479c403580ea3d5a016c56f031600d4016806500b244340af80370096444a02cc56f02f606540a890f7220e012e01d928f00da01642b480d70096045a032cf3902f63d5a019c4a300d500b601a818b00ea02ec03f802d01ae05dc019807d012639bc2128eb5074604b4766402d80ea00b401a80bb1b2e019404084a90159019601a807f1b2e02ec1f0919d0c723ad409680651d9900b601a8075005902ee7a281511ead00b60398405005900d62b78035017615bc02180c8817715bc039803580ea00d47a78f2b023601ec7a2406580ca06aa01ac03525fe465c090800b1252020410a40358176062c03a8035232e027c08f405380a63d12065c08100863dda055c7b70d6e02aa064c08500d5031e7618ebf031a3b1a05fcf55033a3ca205ed2b5014902ee03a8f4e80031004000402f805e000205cc0f5000101360268000816f0a5400040b38fde0002056c7c5000102a63618000814b215c00040a39556000204fc99f000100ce0198000813b50e40004099a6a2000204bd35b0001024e8378000812317dc000408f8b0e0002045c593000102262c68000810b17e400040818baa000203ec16b000101ee274800080e71384000406b8c3a0002032c6190001018630b800080bf185400040558bb60002025c5d90001010e2eb8000807f184c000402d805a00e67958f45031a3d5a016c001005a13847a28f571b2e05440268f4f0a361634abb402d8002) (q (ReplayFast.packedGroup 5 0x1fd411793050162312a000c0050f7a007400a800d00ea1eec00180bf009a031c023801b00021f6c236801f260a3372007c0050f7a005400e80751e79001e00e8003000a1ed400a87bd0112003403a803912561eec39e80ef24c6076402480c71e7a02fc7768f011d3a1d0434882df044a03140d2886d10de48744858007020e1e2a006c0050f7a000c00a804a8007022c00e80050f7a005403a80470f761ed404480031256262c04d803f001d000e7b08003004200b4008800d00263d8479b8d7f1dae3cc401f874102e21a0c0e38efb01ae0434081810b0f0e25644ad89810c8e1f6c00d939520aa19cca8682e91d0200a403b8709242601e474b400d9ec2000c00887f500263b5c7988f35038e3bec4af800d2b5d004600880138062035a008ca071dad003e021803505d2415402c800f001617fa006c08d0149002600a80050f7a00740014005802a00240028089003a008c22d80850b9602a2004c0050056007400481a10006031c09580510282004a004c0050012017402b80a48013007493c802b0ce2001600a8009008e009c012800d003a0224002802b0022006418481a102ee041c012800d003a0224002892b0056004400f8f2303863b9200fc08b00de011c00e8089003e01045d6401992560c1c9068177021a00640bb4027804a003400e8089000a24ac008808b0f623ec4419869912520c1c042802f0b9602bc23086b70156009c1a182911f42223c0748a49031e0c140bb402f8066001400e8089125600943d88307002200bc38a8009073500ce00e8089000a24ac01287b1060e20cc7d8800d005600440458fa101d21ca40bb8107009e01ba012c01d000a00544a78002801b0014044803b1f6201846b4803b002a0074044800512561ec41838fb1002215bc0068a4900660302006c089007600740028085002a24a400b869910663ec43d887b7006e022c0a0888f001a140c2e284610d6e009a006d3c5015e1ca43908a4f001a009423684751ec500ee015801d0076005400e800501120174931803d253a00dc4958053206a063481b4053a71a00740458053031a409c823904505ae1fd4672801f19bd014e82081c3204500de00e8089000a24ac0159033204200dc0e1903c80770054063403781123ec475f4005803a00ac01d8015000a01d401b400580ca017c3db8011003a02240458009229205dc083806f000a007c020400580be0054004808b011200440bb810700de1edc8a487b1007600ac00e800501d22f242e88052800b00ac3d88089002205dc02d80e70012022c083806f09e61aac00e856f0b9e144447988d700ea001202dc05b0a8243a40958ff880b7) (ReplayFast.packedGroup 3 0x1eec004806101361714281863b017e011c06b87252a2e043400d800b0de61f6c0cc8983064a547466e40118cb202fa004c007038226540c68ef8800f3ba40c68ee4800300143de80030002007403a8f228003007400180050f6a00543de8089001a01d401c892b008e1eec186800704be035c0009263080e19fc00480c7017e3bb46c68d8b1ea61994007c7f502e61d0429f853d05be1e1c4ac895b103a25044c086bf0e0218dc323822d0fbe1f7488183a48003011c044800701ae000c00287bd002a0074006807500ce031c00781070f6a00e44958eed05be018c74e800b002e021c01f920d00021c9404c8f53003e))) (q (ReplayFast.packedGroup 2 0x3c0634009803a00143de87bb002a000c044800d00ea0004030803f1256011c04592630962076400b800b018e002439280d70036545c08680bf000e026c0de85c50a0618ec009818d1daa1f6c0cc8983064a02d466e40138112022c00e800d24c6005c2588003002a00143de8075007e24ac00081d9018e) (q (ReplayFast.packedGroup 1 0x1ed43de830d003a02240238003001a24ac03a80390002002439e825f01ae004405f8007001e360c6c0800b1e81003e0c68d791aee3c9c005c683008a) (ReplayFast.packedGroup 0 0x80550145000600a80050f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38324 : (runProg 6 (evenMask 217) (s38324,get4 s38324 0) p38324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h64 h72 h76 h78 h80 h84 h103 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u128 128),Z7276,(R u1 Z3 1)⟩,⟨Z1127,Z4332,Z1127,Z1127⟩,⟨Z1801,Z5452,Z1801,Z1801⟩,⟨(R u109 Z2421 109),Z6440,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3531,Z7522,(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z4546,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z5580,Z1950,Z1950⟩,⟨(R u49 Z2576 49),(R Z6722 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z515 12),Z3722,Z7757,(R u12 Z515 12)⟩,⟨Z1407,(R Z4801 u72 72),Z1407,Z1407⟩,⟨(R u109 Z2128 109),Z5719,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6823 u4 4),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z883,Z3889,Z883,Z883⟩,⟨(R u29 Z1567 29),Z5225,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u12 Z2257 12),(R Z5997 u4 4),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3016,Z6971,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,Z7322,(R u65 Z30 65)⟩,⟨Z1149,Z4399,Z1149,Z1149⟩,⟨(R Z1842 u4 4),Z5479,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R u49 Z2491 49),Z6508,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z306,Z3575,Z7543,Z306⟩,⟨Z1321,Z4595,Z1321,Z1321⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨(R u113 Z2614 113),(R Z6745 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3764,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R Z4827 u72 72),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2177,Z5759,Z2177,Z2177⟩,⟨(R u120 Z2867 120),(R Z6841 u4 4),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u20 Z942 20),(R Z4022 u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u64 Z1615 64),Z5251,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u45 Z2300 45),Z6056,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3038,Z7082,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3394,Z7371,(R u65 Z68 65)⟩,⟨Z1180,Z4452,Z1180,Z1180⟩,⟨Z1860,Z5520,Z1860,Z1860⟩,⟨(R u113 Z2511 113),Z6573,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z356,Z3635,Z7572,Z356⟩,⟨Z1350,Z4675,Z1350,Z1350⟩,⟨(R u103 Z2026 103),Z5653,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2708 113),(R Z6770 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3821,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1488 93),(R Z4850 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2209,Z5802,Z2209,Z2209⟩,⟨(R u49 Z2895 49),(R Z6859 u4 4),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u20 Z996 20),Z4198,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1712,Z5276,Z1712,Z1712⟩,⟨(R u109 Z2323 109),Z6188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7110,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7504,(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z4506,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5546,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2528 49),Z6644,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3675,Z7665,(R u65 Z446 65)⟩,⟨Z1381,Z4730,Z1381,Z1381⟩,⟨(R u103 Z2058 103),Z5688,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2769,(R Z6806 u4 4),Z2769,Z2769⟩⟩,⟨⟨(R u80 Z759 80),Z3856,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z4884 u72 72),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨Z2235,Z5922,Z2235,Z2235⟩,⟨(R u124 Z2973 124),Z6918,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u93 Z1082 93),Z4230,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5420,Z1759,Z1759⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6356,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3172 64),Z7205,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z7309,(R u1 Z18 1)⟩,⟨Z1134,Z4362,Z1134,Z1134⟩,⟨Z1818,Z5457,Z1818,Z1818⟩,⟨Z2435,Z6452,Z2435,Z2435⟩⟩,⟨⟨Z259,Z3540,Z7526,Z259⟩,⟨(R u29 Z1267 29),Z4551,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1962,Z5589,Z1962,Z1962⟩,⟨(R u49 Z2586 49),(R Z6726 u4 4),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u12 Z520 12),Z3729,Z7776,(R u12 Z520 12)⟩,⟨Z1411,(R Z4807 u72 72),Z1411,Z1411⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨(R u120 Z2817 120),(R Z6827 u4 4),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z908,(R Z3990 u72 72),Z908,Z908⟩,⟨(R u93 Z1581 93),Z5230,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2270,(R Z6004 u4 4),Z2270,Z2270⟩,⟨(R Z3022 u60 60),Z6987,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7330,Z35⟩,⟨Z1158,Z4414,Z1158,Z1158⟩,⟨Z1847,Z5492,Z1847,Z1847⟩,⟨(R u49 Z2495 49),Z6528,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3591,Z7548,(R Z322 u39 39)⟩,⟨Z1328,Z4615,Z1328,Z1328⟩,⟨(R u103 Z2008 103),Z5620,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2626,(R Z6755 u4 4),Z2626,Z2626⟩⟩,⟨⟨Z564,Z3773,Z564,Z564⟩,⟨(R u124 Z1452 124),(R Z4832 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2183,Z5772,Z2183,Z2183⟩,⟨(R u120 Z2873 120),(R Z6845 u4 4),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z980,(R Z4028 u72 72),Z980,Z980⟩,⟨(R u80 Z1640 80),Z5257,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2306 45),Z6076,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z7086,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3403,Z7390,Z88⟩,⟨Z1186,Z4468,Z1186,Z1186⟩,⟨Z1864,Z5530,Z1864,Z1864⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3644,Z7606,(R (R Z374 u4 4) u16 16)⟩,⟨Z1356,Z4688,Z1356,Z1356⟩,⟨Z2030,Z5662,Z2030,Z2030⟩,⟨Z2731,(R Z6774 u4 4),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3825,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1493 93),(R Z4857 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2215,Z5810,Z2215,Z2215⟩,⟨(R u113 Z2928 113),(R Z6864 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z1004 20),Z4206,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1735,Z5283,Z1735,Z1735⟩,⟨(R u45 Z2330 45),Z6208,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7122,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7508,(R u65 Z130 65)⟩,⟨(R u20 Z1207 20),Z4511,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1928,Z5553,Z1928,Z1928⟩,⟨(R u49 Z2532 49),Z6664,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3690,Z7688,(R u12 Z463 12)⟩,⟨Z1385,(R Z4771 u72 72),Z1385,Z1385⟩,⟨(R u120 (R u103 Z2064 103) 120),Z5696,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 Z2774 120),(R Z6810 u4 4),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3873,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 Z1533 93),(R Z4892 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2239,(R Z5968 u4 4),Z2239,Z2239⟩,⟨(R u124 Z2983 124),Z6948,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z1096,Z4235,Z1096,Z1096⟩,⟨Z1763,Z5429,Z1763,Z1763⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨(R Z3205 u128 128),Z7209,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3280 64),Z7313,(R u65 Z22 65)⟩,⟨Z1140,Z4370,Z1140,Z1140⟩,⟨Z1823,Z5463,Z1823,Z1823⟩,⟨(R Z2457 u16 16),Z6468,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 Z281 78),Z3563,Z7532,(R u78 Z281 78)⟩,⟨(R u93 Z1287 93),Z4567,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1967,Z5598,Z1967,Z1967⟩,⟨(R u49 Z2590 49),(R Z6735 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,Z3739,Z7800,Z550⟩,⟨(R u20 Z1415 20),(R Z4815 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6832 u4 4),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z929,(R Z4003 u72 72),Z929,Z929⟩,⟨(R u93 Z1591 93),Z5238,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2279,(R Z6012 u4 4),Z2279,Z2279⟩,⟨(R u124 Z3028 124),Z7029,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z7341,(R u1 Z43 1)⟩,⟨Z1169,Z4419,Z1169,Z1169⟩,⟨Z1852,Z5498,Z1852,Z1852⟩,⟨(R u49 Z2499 49),Z6541,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z340,Z3615,Z7554,Z340⟩,⟨Z1335,Z4651,Z1335,Z1335⟩,⟨(R u103 Z2015 103),Z5636,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6759 u4 4),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u12 Z581 12),Z3795,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1473 29),(R Z4838 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2187,Z5778,Z2187,Z2187⟩,⟨(R u120 Z2882 120),(R Z6850 u4 4),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4042 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3086 124),Z7090,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3436,Z7492,(R u1 Z102 1)⟩,⟨Z1193,Z4479,Z1193,Z1193⟩,⟨Z1868,Z5535,Z1868,Z1868⟩,⟨(R u113 Z2519 113),Z6608,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3651,Z7637,(R (R Z379 u4 4) u16 16)⟩,⟨Z1360,Z4701,Z1360,Z1360⟩,⟨Z2048,Z5667,Z2048,Z2048⟩,⟨(R Z2755 u56 56),(R Z6794 u4 4),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z745 u16 16),Z3845,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R Z4866 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2220,Z5842,Z2220,Z2220⟩,⟨Z2942,(R Z6869 u4 4),Z2942,Z2942⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4211,(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1751,Z5296,Z1751,Z1751⟩,⟨(R u45 Z2335 45),Z6244,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7176,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3505,Z7513,(R (R Z191 u76 76) u84 84)⟩,⟨Z1215,Z4519,Z1215,Z1215⟩,⟨Z1940,Z5566,Z1940,Z1940⟩,⟨(R u113 Z2553 113),(R Z6713 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z495,Z3710,Z7733,Z495⟩,⟨Z1394,(R Z4775 u72 72),Z1394,Z1394⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨Z2778,(R Z6814 u4 4),Z2778,Z2778⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3877,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,(R Z4903 u72 72),Z1553,Z1553⟩,⟨Z2243,(R Z5984 u4 4),Z2243,Z2243⟩,⟨(R u124 Z2987 124),Z6953,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z1114,Z4248,Z1114,Z1114⟩,⟨(R Z1788 u39 39),Z5437,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2394 45),Z6405,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z7215,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7317,(R u65 Z26 65)⟩,⟨Z1145,Z4384,Z1145,Z1145⟩,⟨Z1830,Z5472,Z1830,Z1830⟩,⟨(R u80 Z2476 80),Z6488,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u78 Z293 78),Z3569,Z7537,(R u78 Z293 78)⟩,⟨Z1304,Z4583,Z1304,Z1304⟩,⟨Z1972,Z5603,Z1972,Z1972⟩,⟨(R u113 Z2604 113),(R Z6740 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,Z3759,Z7825,Z556⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z4821 u72 72),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2162,Z5746,Z2162,Z2162⟩,⟨(R u103 Z2830 103),(R Z6836 u4 4),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4012 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1595 93),Z5246,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2290 u76 76),Z6032,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3032 124),Z7054,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,Z7349,(R u65 Z64 65)⟩,⟨Z1173,Z4432,Z1173,Z1173⟩,⟨Z1856,Z5510,Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3619,Z7567,(R u103 Z344 103)⟩,⟨Z1346,Z4667,Z1346,Z1346⟩,⟨(R u103 Z2021 103),Z5642,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2668 124),(R Z6766 u4 4),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z3814,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u29 Z1483 29),(R Z4844 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u120 Z2889 120),(R Z6854 u4 4),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4047 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2318 109),Z6152,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z7095,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7496,(R u65 Z116 65)⟩,⟨Z1198,Z4492,Z1198,Z1198⟩,⟨(R Z1894 u39 39),Z5541,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z429,Z3665,Z7645,Z429⟩,⟨Z1370,Z4705,Z1370,Z1370⟩,⟨(R (R Z2054 u39 39) u56 56),Z5674,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2762 120),(R Z6798 u4 4),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u80 Z755 80),Z3852,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1507 29),(R Z4871 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2225,Z5855,Z2225,Z2225⟩,⟨(R Z2968 u60 60),(R Z6876 u4 4),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u29 Z1057 29),Z4216,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,Z5302,Z1755,Z1755⟩,⟨(R u109 Z2358 109),Z6264,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z7182,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3512,Z7517,(R u1 Z195 1)⟩,⟨(R u120 Z1236 120),Z4532,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1946,Z5572,Z1946,Z1946⟩,⟨(R u113 Z2557 113),(R Z6718 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z505,Z3716,Z7748,Z505⟩,⟨Z1401,(R Z4782 u72 72),Z1401,Z1401⟩,⟨(R u109 Z2115 109),Z5712,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,(R Z6819 u4 4),Z2802,Z2802⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3883,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5216,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u12 Z2249 12),(R Z5991 u4 4),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2992,Z6957,Z2992,Z2992⟩⟩,⟨⟨Z1119,Z4314,Z1119,Z1119⟩,⟨(R u103 Z1797 103),Z5443,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6424,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3219 64),Z7248,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3259 u128 128),Z7285,(R u1 Z4 1)⟩,⟨Z1128,Z4350,Z1128,Z1128⟩,⟨(R u103 Z1808 103),Z5453,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3533,Z7523,(R Z244 u77 77)⟩,⟨(R u29 Z1260 29),Z4547,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1951,Z5586,Z1951,Z1951⟩,⟨(R u49 Z2577 49),(R Z6723 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z516 12),Z3724,Z7761,(R u12 Z516 12)⟩,⟨Z1408,(R Z4802 u72 72),Z1408,Z1408⟩,⟨Z2133,Z5720,Z2133,Z2133⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6824 u4 4),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R u20 Z894 20),Z3890,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),Z5226,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u12 Z2260 12),(R Z5999 u4 4),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3018,Z6974,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7324,(R u65 Z31 65)⟩,⟨Z1151,Z4402,Z1151,Z1151⟩,⟨(R Z1844 u4 4),Z5480,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z308,Z3578,Z7544,Z308⟩,⟨Z1322,Z4599,Z1322,Z1322⟩,⟨(R u103 Z2004 103),Z5615,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2615 113),(R Z6752 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3765,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1440,(R Z4828 u72 72),Z1440,Z1440⟩,⟨Z2178,Z5760,Z2178,Z2178⟩,⟨(R u120 Z2869 120),(R Z6842 u4 4),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u20 Z943 20),(R Z4023 u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u64 Z1624 64),Z5252,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2301 45),Z6057,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3043,Z7083,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7380,(R u65 Z69 65)⟩,⟨Z1181,Z4462,Z1181,Z1181⟩,⟨Z1861,Z5522,Z1861,Z1861⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3637,Z7576,Z357⟩,⟨Z1353,Z4676,Z1353,Z1353⟩,⟨(R u103 Z2027 103),Z5654,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2713 113),(R Z6771 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z3822,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1489 93),(R Z4852 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2210,Z5805,Z2210,Z2210⟩,⟨(R u49 Z2908 49),(R Z6860 u4 4),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u20 Z998 20),Z4199,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1723,Z5278,Z1723,Z1723⟩,⟨(R u109 Z2325 109),Z6192,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7112,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7505,(R u65 Z127 65)⟩,⟨Z1203,Z4507,Z1203,Z1203⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5549,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2529 49),Z6648,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3677,Z7670,(R u65 Z447 65)⟩,⟨Z1382,Z4731,Z1382,Z1382⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5691,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u120 Z2771 120),(R Z6807 u4 4),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 Z760 80),Z3861,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1530 93),(R Z4887 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2236,(R Z5956 u4 4),Z2236,Z2236⟩,⟨(R u124 Z2975 124),Z6924,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u93 Z1083 93),Z4231,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,Z5422,Z1760,Z1760⟩,⟨(R u109 Z2363 109),Z6360,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3176,Z7206,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3267 64),Z7310,(R u65 Z19 65)⟩,⟨Z1136,Z4364,Z1136,Z1136⟩,⟨Z1819,Z5458,Z1819,Z1819⟩,⟨(R u64 Z2447 64),Z6456,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨Z263,Z3542,Z7527,Z263⟩,⟨Z1278,Z4552,Z1278,Z1278⟩,⟨Z1963,Z5593,Z1963,Z1963⟩,⟨(R u49 Z2587 49),(R Z6731 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u12 Z521 12),Z3733,Z7777,(R u12 Z521 12)⟩,⟨Z1412,(R Z4808 u72 72),Z1412,Z1412⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨(R u120 Z2818 120),(R Z6829 u4 4),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z926,(R Z3994 u72 72),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5233,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u124 Z2271 124),(R Z6005 u4 4),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3023 u60 60),Z6994,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z7332,(R u1 Z40 1)⟩,⟨Z1160,Z4415,Z1160,Z1160⟩,⟨Z1848,Z5493,Z1848,Z1848⟩,⟨(R u49 Z2496 49),Z6533,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3595,Z7550,(R Z323 u39 39)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨(R u103 Z2009 103),Z5623,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2628,(R Z6756 u4 4),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z568 12),Z3774,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4833 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2184,Z5773,Z2184,Z2184⟩,⟨(R u120 Z2876 120),(R Z6846 u4 4),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z981,(R Z4030 u72 72),Z981,Z981⟩,⟨(R u80 Z1646 80),Z5258,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2308 45),Z6080,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3080 124),Z7087,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3432,Z7489,(R u1 Z99 1)⟩,⟨Z1187,Z4470,Z1187,Z1187⟩,⟨Z1865,Z5531,Z1865,Z1865⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3645,Z7625,(R (R Z375 u4 4) u16 16)⟩,⟨Z1357,Z4690,Z1357,Z1357⟩,⟨Z2041,Z5663,Z2041,Z2041⟩,⟨Z2734,(R Z6776 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z715 78),Z3830,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1495 93),(R Z4858 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2217,Z5816,Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z6865 u4 4),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u20 Z1007 20),Z4207,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1736,Z5284,Z1736,Z1736⟩,⟨(R u45 Z2331 45),Z6212,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z7129,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3498,Z7509,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1209,Z4512,Z1209,Z1209⟩,⟨Z1930,Z5554,Z1930,Z1930⟩,⟨(R u113 Z2549 113),Z6668,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3691,Z7692,(R u12 Z475 12)⟩,⟨Z1388,(R Z4772 u72 72),Z1388,Z1388⟩,⟨(R u120 Z2068 120),Z5697,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2775 120),(R Z6811 u4 4),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u80 Z813 80),Z3874,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z4893 u72 72),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2240,(R Z5976 u4 4),Z2240,Z2240⟩,⟨(R u124 Z2984 124),Z6949,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z1107,Z4236,Z1107,Z1107⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3206 u128 128),Z7210,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7314,(R u65 Z23 65)⟩,⟨Z1142,Z4374,Z1142,Z1142⟩,⟨Z1824,Z5467,Z1824,Z1824⟩,⟨(R u80 Z2468 80),Z6472,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u78 Z282 78),Z3564,Z7533,(R u78 Z282 78)⟩,⟨(R u93 Z1292 93),Z4571,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1968,Z5599,Z1968,Z1968⟩,⟨(R u49 Z2591 49),(R Z6736 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z3741,Z7806,Z551⟩,⟨(R u12 Z1416 12),(R Z4816 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2159,Z5741,Z2159,Z2159⟩,⟨(R u120 Z2822 120),(R Z6833 u4 4),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4006 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1592 93),Z5241,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2280 124),(R Z6016 u4 4),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3029 124),Z7037,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3382,Z7343,(R u1 Z44 1)⟩,⟨Z1170,Z4420,Z1170,Z1170⟩,⟨Z1853,Z5501,Z1853,Z1853⟩,⟨(R u49 Z2500 49),Z6544,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3616,Z7555,(R u103 Z341 103)⟩,⟨Z1341,Z4652,Z1341,Z1341⟩,⟨(R u103 Z2016 103),Z5637,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2660 120),(R Z6761 u4 4),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z3799,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z4840 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨(R u120 Z2885 120),(R Z6851 u4 4),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4043 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2314 109),Z6140,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3087 124),Z7091,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3437,Z7493,(R u1 Z103 1)⟩,⟨Z1195,Z4487,Z1195,Z1195⟩,⟨Z1869,Z5536,Z1869,Z1869⟩,⟨(R u113 Z2521 113),Z6612,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z406,Z3652,Z7638,Z406⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨(R (R Z2051 u39 39) u56 56),Z5670,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2756 u56 56),(R Z6795 u4 4),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z746 u16 16),Z3847,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),(R Z4867 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2222,Z5845,Z2222,Z2222⟩,⟨Z2946,(R Z6870 u4 4),Z2946,Z2946⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4212,(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1752,Z5297,Z1752,Z1752⟩,⟨(R u45 Z2337 45),Z6252,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7179,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3506,Z7514,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1218 20),Z4526,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1941,Z5567,Z1941,Z1941⟩,⟨(R u113 Z2554 113),(R Z6714 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z502 78),Z3712,Z7734,(R u78 Z502 78)⟩,⟨Z1395,(R Z4777 u72 72),Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z5708,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2780,(R Z6815 u4 4),Z2780,Z2780⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3879,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5209,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2244,(R Z5985 u4 4),Z2244,Z2244⟩,⟨(R u124 Z2988 124),Z6954,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z1116,Z4250,Z1116,Z1116⟩,⟨Z1789,Z5438,Z1789,Z1789⟩,⟨(R u45 Z2395 45),Z6412,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3211,Z7230,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7318,(R u65 Z27 65)⟩,⟨Z1146,Z4394,Z1146,Z1146⟩,⟨Z1832,Z5474,Z1832,Z1832⟩,⟨(R u80 Z2479 80),Z6496,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z296 u72 72),Z3570,Z7539,(R Z296 u72 72)⟩,⟨Z1307,Z4584,Z1307,Z1307⟩,⟨Z1973,Z5606,Z1973,Z1973⟩,⟨(R u113 Z2605 113),(R Z6741 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z3760,Z7835,Z557⟩,⟨(R u20 Z1424 20),(R Z4824 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2164,Z5752,Z2164,Z2164⟩,⟨Z2831,(R Z6837 u4 4),Z2831,Z2831⟩⟩,⟨⟨Z934,(R Z4013 u72 72),Z934,Z934⟩,⟨Z1604,Z5247,Z1604,Z1604⟩,⟨(R u45 Z2297 45),Z6036,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z7055,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3390,Z7354,(R u65 Z65 65)⟩,⟨Z1175,Z4435,Z1175,Z1175⟩,⟨Z1857,Z5512,Z1857,Z1857⟩,⟨(R u113 Z2508 113),Z6560,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3620,Z7568,(R u103 Z345 103)⟩,⟨Z1347,Z4668,Z1347,Z1347⟩,⟨(R u103 Z2022 103),Z5645,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6767 u4 4),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z3816,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1484 93),(R Z4847 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2199,Z5797,Z2199,Z2199⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6856 u4 4),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u20 Z991 20),(R Z4048 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5271,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2319 109),Z6171,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3094 124),Z7096,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7501,(R u65 Z117 65)⟩,⟨Z1199,Z4494,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5542,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2525 49),Z6632,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3671,Z7653,(R u65 Z434 65)⟩,⟨Z1374,Z4706,Z1374,Z1374⟩,⟨(R (R Z2055 u39 39) u56 56),Z5675,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 Z2763 120),(R Z6799 u4 4),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u80 Z756 80),Z3853,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R Z4874 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2229,Z5856,Z2229,Z2229⟩,⟨(R Z2969 u60 60),Z6887,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u93 Z1070 93),Z4219,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6268,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3169 64),Z7202,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3527,Z7518,(R u65 Z221 65)⟩,⟨(R u120 Z1242 120),Z4534,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1947,Z5575,Z1947,Z1947⟩,⟨(R u113 Z2558 113),(R Z6719 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3718,Z7750,(R Z509 u76 76)⟩,⟨Z1403,(R Z4783 u72 72),Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z5715,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2805,(R Z6820 u4 4),Z2805,Z2805⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3885,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5217,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u12 Z2251 12),(R Z5992 u4 4),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2997,Z6959,Z2997,Z2997⟩⟩,⟨⟨Z1121,Z4316,Z1121,Z1121⟩,⟨(R u103 Z1798 103),Z5445,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u109 Z2411 109),Z6428,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3228,Z7250,Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u128 128),Z7307,(R u1 Z6 1)⟩,⟨Z1131,Z4351,Z1131,Z1131⟩,⟨(R u103 Z1809 103),Z5454,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6449,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z247,Z3536,Z7524,Z247⟩,⟨(R u29 Z1261 29),Z4548,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1956,Z5587,Z1956,Z1956⟩,⟨(R u49 Z2578 49),(R Z6724 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u12 Z518 12),Z3725,Z7770,(R u12 Z518 12)⟩,⟨Z1409,(R Z4804 u72 72),Z1409,Z1409⟩,⟨Z2136,Z5723,Z2136,Z2136⟩,⟨(R u120 Z2815 120),(R Z6825 u4 4),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u20 Z895 20),(R Z3982 u72 72),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1569 29),Z5228,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2263 u60 60),(R Z6000 u4 4),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3020 u60 60),Z6976,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,Z7325,(R u65 Z32 65)⟩,⟨Z1154,Z4403,Z1154,Z1154⟩,⟨Z1845,Z5488,Z1845,Z1845⟩,⟨(R u49 Z2493 49),Z6520,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z314,Z3579,Z7546,Z314⟩,⟨Z1323,Z4601,Z1323,Z1323⟩,⟨(R u103 Z2006 103),Z5616,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2616 113),(R Z6753 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3767,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u124 Z1443 124),(R Z4829 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2180,Z5768,Z2180,Z2180⟩,⟨(R u120 Z2870 120),(R Z6843 u4 4),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z962,(R Z4026 u72 72),Z962,Z962⟩,⟨(R Z1627 u16 16),Z5253,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3044,Z7084,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3397,Z7384,(R u65 Z70 65)⟩,⟨Z1182,Z4464,Z1182,Z1182⟩,⟨Z1862,Z5523,Z1862,Z1862⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z363,Z3639,Z7582,Z363⟩,⟨Z1354,Z4686,Z1354,Z1354⟩,⟨(R u103 Z2028 103),Z5658,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2714 113),(R Z6772 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3823,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 Z1490 93),(R Z4853 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2211,Z5806,Z2211,Z2211⟩,⟨(R u113 Z2921 113),(R Z6861 u4 4),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u20 Z1000 20),Z4202,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1733,Z5279,Z1733,Z1733⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6200,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 Z3102 124),Z7116,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,Z7506,(R u65 Z128 65)⟩,⟨Z1204,Z4508,Z1204,Z1204⟩,⟨(R u109 Z1917 109),Z5550,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2530 49),Z6656,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z455 u77 77),Z3679,Z7671,(R Z455 u77 77)⟩,⟨Z1383,Z4732,Z1383,Z1383⟩,⟨(R u103 Z2061 103),Z5692,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2772 120),(R Z6808 u4 4),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z776 u77 77),Z3866,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1531 93),(R Z4888 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2237,(R Z5960 u4 4),Z2237,Z2237⟩,⟨(R u124 Z2976 124),Z6946,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z1091,Z4232,Z1091,Z1091⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6364,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3183,Z7207,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3268 64),Z7311,(R u65 Z20 65)⟩,⟨Z1137,Z4366,Z1137,Z1137⟩,⟨Z1820,Z5459,Z1820,Z1820⟩,⟨(R u64 Z2449 64),Z6460,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z269 u14 14),Z3553,Z7529,(R Z269 u14 14)⟩,⟨(R u93 Z1281 93),Z4556,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1964,Z5596,Z1964,Z1964⟩,⟨(R u49 Z2588 49),(R Z6732 u4 4),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3735,Z7785,(R u12 Z522 12)⟩,⟨Z1413,(R Z4811 u72 72),Z1413,Z1413⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6830 u4 4),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z927,(R Z3998 u72 72),Z927,Z927⟩,⟨(R u93 Z1583 93),Z5234,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u124 Z2274 124),(R Z6007 u4 4),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3024 u60 60),Z7011,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,Z7335,(R u1 Z41 1)⟩,⟨Z1166,Z4416,Z1166,Z1166⟩,⟨Z1849,Z5494,Z1849,Z1849⟩,⟨(R u49 Z2497 49),Z6536,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3613,Z7552,(R Z324 u39 39)⟩,⟨Z1330,Z4619,Z1330,Z1330⟩,⟨(R u103 Z2010 103),Z5624,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u20 Z2638 20),(R Z6757 u4 4),(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u12 Z569 12),Z3793,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1469 29),(R Z4836 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2185,Z5774,Z2185,Z2185⟩,⟨(R u120 Z2878 120),(R Z6848 u4 4),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z982,(R Z4031 u72 72),Z982,Z982⟩,⟨(R u80 Z1649 80),Z5259,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2310 45),Z6084,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3081 124),Z7088,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3433,Z7490,(R u1 Z100 1)⟩,⟨Z1190,Z4471,Z1190,Z1190⟩,⟨Z1866,Z5532,Z1866,Z1866⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3647,Z7635,(R Z377 u16 16)⟩,⟨Z1358,Z4691,Z1358,Z1358⟩,⟨Z2043,Z5665,Z2043,Z2043⟩,⟨Z2742,(R Z6777 u4 4),Z2742,Z2742⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z3842,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1497 93),(R Z4862 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2218,Z5838,Z2218,Z2218⟩,⟨(R u113 Z2934 113),(R Z6866 u4 4),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),Z4208,(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1749,Z5292,Z1749,Z1749⟩,⟨(R u45 Z2332 45),Z6216,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7165,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3501,Z7510,(R (R Z189 u72 72) u76 76)⟩,⟨(R u20 Z1212 20),Z4515,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1936,Z5557,Z1936,Z1936⟩,⟨(R u113 Z2551 113),Z6676,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z491 78),Z3707,Z7695,(R u78 Z491 78)⟩,⟨Z1389,(R Z4773 u72 72),Z1389,Z1389⟩,⟨(R u120 Z2070 120),Z5700,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2776 120),(R Z6812 u4 4),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3875,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1535 93),(R Z4896 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2241,(R Z5980 u4 4),Z2241,Z2241⟩,⟨(R u124 Z2985 124),Z6950,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z1108,Z4246,Z1108,Z1108⟩,⟨(R Z1786 u39 39),Z5432,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u45 Z2385 45),Z6396,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3207 u128 128),Z7212,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R (R Z3289 u56 56) u60 60) 64),Z7315,(R u65 Z24 65)⟩,⟨Z1143,Z4378,Z1143,Z1143⟩,⟨Z1826,Z5468,Z1826,Z1826⟩,⟨(R u80 Z2470 80),Z6476,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u78 Z290 78),Z3566,Z7534,(R u78 Z290 78)⟩,⟨(R u93 Z1293 93),Z4572,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨(R u113 Z2602 113),(R Z6737 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,Z3756,Z7810,Z554⟩,⟨(R u20 Z1418 20),(R Z4817 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2160,Z5742,Z2160,Z2160⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6834 u4 4),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4007 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),Z5242,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2282 124),(R Z6020 u4 4),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3030 124),Z7039,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,Z7345,(R u65 Z62 65)⟩,⟨Z1171,Z4422,Z1171,Z1171⟩,⟨Z1854,Z5502,Z1854,Z1854⟩,⟨(R u49 Z2502 49),Z6548,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3617,Z7559,(R u103 Z342 103)⟩,⟨Z1343,Z4655,Z1343,Z1343⟩,⟨(R u103 Z2019 103),Z5638,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2662 124),(R Z6762 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z3811,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z4842 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2189,Z5782,Z2189,Z2189⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6852 u4 4),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4044 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5266,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2315 109),Z6144,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3088 124),Z7092,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3439,Z7494,(R u1 Z104 1)⟩,⟨Z1196,Z4490,Z1196,Z1196⟩,⟨Z1870,Z5537,Z1870,Z1870⟩,⟨Z2522,Z6616,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z408 1),Z3654,Z7640,(R u1 Z408 1)⟩,⟨Z1368,Z4703,Z1368,Z1368⟩,⟨(R Z2052 u39 39),Z5671,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2757 u56 56),(R Z6796 u4 4),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z747 u16 16),Z3848,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1504 29),(R Z4869 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2223,Z5846,Z2223,Z2223⟩,⟨Z2965,(R Z6871 u4 4),Z2965,Z2965⟩⟩,⟨⟨Z1042,Z4214,Z1042,Z1042⟩,⟨Z1753,Z5298,Z1753,Z1753⟩,⟨(R u109 Z2356 109),Z6256,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7180,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3508,Z7515,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1229,Z4527,Z1229,Z1229⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R u113 Z2555 113),(R Z6715 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3713,Z7735,(R u78 Z503 78)⟩,⟨Z1396,(R Z4778 u72 72),Z1396,Z1396⟩,⟨(R u45 Z2089 45),Z5710,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2785,(R Z6816 u4 4),Z2785,Z2785⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3880,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5213,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u12 Z2246 12),(R Z5988 u4 4),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2989,Z6955,Z2989,Z2989⟩⟩,⟨⟨Z1117,Z4251,Z1117,Z1117⟩,⟨(R Z1791 u39 39),Z5441,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 Z2398 45),Z6416,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3216 64),Z7231,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3320,Z7320,(R u65 Z28 65)⟩,⟨Z1147,Z4396,Z1147,Z1147⟩,⟨Z1835,Z5475,Z1835,Z1835⟩,⟨(R Z2482 u128 128),Z6500,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z300,Z3572,Z7540,Z300⟩,⟨Z1315,Z4587,Z1315,Z1315⟩,⟨Z1974,Z5607,Z1974,Z1974⟩,⟨(R u113 Z2612 113),(R Z6742 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,Z3761,Z7844,Z558⟩,⟨(R u12 Z1425 12),(R Z4825 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2171,Z5754,Z2171,Z2171⟩,⟨(R u103 Z2832 103),(R Z6839 u4 4),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z936,(R Z4015 u72 72),Z936,Z936⟩,⟨Z1606,Z5248,Z1606,Z1606⟩,⟨(R u45 Z2298 45),Z6048,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3034 124),Z7056,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3392,Z7356,(R u65 Z66 65)⟩,⟨Z1177,Z4450,Z1177,Z1177⟩,⟨Z1858,Z5516,Z1858,Z1858⟩,⟨(R u113 Z2509 113),Z6564,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3632,Z7570,(R u103 Z346 103)⟩,⟨Z1348,Z4671,Z1348,Z1348⟩,⟨(R u103 Z2024 103),Z5646,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2682 49),(R Z6768 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3818,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z4848 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2205,Z5800,Z2205,Z2205⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6857 u4 4),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u20 Z993 20),Z4194,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3098 124),Z7107,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z7502,(R u65 Z118 65)⟩,⟨Z1200,Z4495,Z1200,Z1200⟩,⟨(R u109 Z1905 109),Z5544,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2526 49),Z6636,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3672,Z7660,(R u65 Z440 65)⟩,⟨Z1376,Z4707,Z1376,Z1376⟩,⟨(R Z2056 u56 56),Z5678,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2764 120),(R Z6800 u4 4),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 Z757 80),Z3854,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1527 93),(R Z4875 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2230,Z5862,Z2230,Z2230⟩,⟨(R Z2970 u60 60),Z6890,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u93 Z1076 93),Z4226,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1757,Z5306,Z1757,Z1757⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3170 64),Z7203,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3528,Z7519,(R u65 Z226 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4535,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1948,Z5576,Z1948,Z1948⟩,⟨Z2574,(R Z6720 u4 4),Z2574,Z2574⟩⟩,⟨⟨Z512,Z3719,Z7752,Z512⟩,⟨Z1404,(R Z4799 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2808 u39 39) u56 56),(R Z6821 u4 4),(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3887,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5220,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2253,(R Z5993 u4 4),Z2253,Z2253⟩,⟨Z2999,Z6960,Z2999,Z2999⟩⟩,⟨⟨Z1122,Z4322,Z1122,Z1122⟩,⟨Z1799,Z5448,Z1799,Z1799⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6432,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3229,Z7255,Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),Z7308,(R u1 Z8 1)⟩,⟨Z1133,Z4352,Z1133,Z1133⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u109 Z2424 109),Z6451,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z250,Z3539,Z7525,Z250⟩,⟨(R u29 Z1266 29),Z4550,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1957,Z5588,Z1957,Z1957⟩,⟨(R u49 Z2579 49),(R Z6725 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z519 12),Z3726,Z7774,(R u12 Z519 12)⟩,⟨Z1410,(R Z4806 u72 72),Z1410,Z1410⟩,⟨Z2150,Z5724,Z2150,Z2150⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6826 u4 4),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R u20 Z896 20),(R Z3983 u72 72),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1580 93),Z5229,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2269,(R Z6001 u4 4),Z2269,Z2269⟩,⟨(R Z3021 u60 60),Z6982,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z7326,(R u65 Z34 65)⟩,⟨Z1155,Z4404,Z1155,Z1155⟩,⟨Z1846,Z5489,Z1846,Z1846⟩,⟨(R u49 Z2494 49),Z6524,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z321,Z3589,Z7547,Z321⟩,⟨Z1327,Z4603,Z1327,Z1327⟩,⟨(R u103 Z2007 103),Z5618,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2617 113),(R Z6754 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3769,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u124 Z1446 124),(R Z4831 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2182,Z5769,Z2182,Z2182⟩,⟨(R u120 Z2872 120),(R Z6844 u4 4),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z979,(R Z4027 u72 72),Z979,Z979⟩,⟨(R u80 Z1638 80),Z5256,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2303 45),Z6072,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3045,Z7085,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3399,Z7386,(R u65 Z71 65)⟩,⟨Z1184,Z4466,Z1184,Z1184⟩,⟨Z1863,Z5527,Z1863,Z1863⟩,⟨(R u113 Z2514 113),Z6584,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z369,Z3642,Z7584,Z369⟩,⟨Z1355,Z4687,Z1355,Z1355⟩,⟨(R u103 Z2029 103),Z5661,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2720 113),(R Z6773 u4 4),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3824,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u93 Z1492 93),(R Z4854 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨(R u113 Z2927 113),(R Z6863 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u20 Z1002 20),Z4203,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1734,Z5280,Z1734,Z1734⟩,⟨Z2329,Z6204,Z2329,Z2329⟩,⟨(R (R u124 Z3103 124) u128 128),Z7118,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,Z7507,(R u65 Z129 65)⟩,⟨(R u20 Z1206 20),Z4510,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1924,Z5552,Z1924,Z1924⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z459,Z3689,Z7680,Z459⟩,⟨Z1384,(R Z4769 u72 72),Z1384,Z1384⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5693,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 Z2773 120),(R Z6809 u4 4),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3868,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z4889 u72 72),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2238,(R Z5964 u4 4),Z2238,Z2238⟩,⟨Z2978,Z6947,Z2978,Z2978⟩⟩,⟨⟨Z1095,Z4234,Z1095,Z1095⟩,⟨Z1762,Z5426,Z1762,Z1762⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6380,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3201,Z7208,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3274 64),Z7312,(R u65 Z21 65)⟩,⟨Z1139,Z4368,Z1139,Z1139⟩,⟨Z1821,Z5462,Z1821,Z1821⟩,⟨(R u64 Z2452 64),Z6464,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z272 u14 14),Z3557,Z7531,(R Z272 u14 14)⟩,⟨(R u93 Z1286 93),Z4563,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1966,Z5597,Z1966,Z1966⟩,⟨(R u49 Z2589 49),(R Z6734 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,Z3737,Z7789,Z531⟩,⟨Z1414,(R Z4812 u72 72),Z1414,Z1414⟩,⟨Z2157,Z5737,Z2157,Z2157⟩,⟨(R u120 Z2820 120),(R Z6831 u4 4),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z928,(R Z4002 u72 72),Z928,Z928⟩,⟨(R u93 Z1590 93),Z5236,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u124 Z2276 124),(R Z6008 u4 4),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3026 124),Z7022,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,Z7336,(R u1 Z42 1)⟩,⟨Z1167,Z4418,Z1167,Z1167⟩,⟨Z1851,Z5497,Z1851,Z1851⟩,⟨(R u49 Z2498 49),Z6540,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3614,Z7553,(R Z325 u39 39)⟩,⟨Z1333,Z4620,Z1333,Z1333⟩,⟨(R u103 Z2013 103),Z5633,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6758 u4 4),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u12 Z575 12),Z3794,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1470 29),(R Z4837 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2186,Z5777,Z2186,Z2186⟩,⟨(R u120 Z2879 120),(R Z6849 u4 4),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4032 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1654 u128 128),Z5261,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2312 45),Z6116,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3082 124),Z7089,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3434,Z7491,(R u1 Z101 1)⟩,⟨Z1192,Z4476,Z1192,Z1192⟩,⟨Z1867,Z5533,Z1867,Z1867⟩,⟨(R u113 Z2518 113),Z6604,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3649,Z7636,(R (R Z378 u4 4) u16 16)⟩,⟨Z1359,Z4692,Z1359,Z1359⟩,⟨Z2045,Z5666,Z2045,Z2045⟩,⟨Z2754,(R Z6793 u4 4),Z2754,Z2754⟩⟩,⟨⟨Z724,Z3843,Z724,Z724⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4863 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2219,Z5841,Z2219,Z2219⟩,⟨(R u113 Z2939 113),(R Z6867 u4 4),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u20 Z1011 20),Z4210,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨(R u45 Z2334 45),Z6220,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7174,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3503,Z7512,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1213 20),Z4516,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u113 Z2552 113),Z6684,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3708,Z7725,(R u78 Z492 78)⟩,⟨Z1391,(R Z4774 u72 72),Z1391,Z1391⟩,⟨(R u120 Z2073 120),Z5701,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2777,(R Z6813 u4 4),Z2777,Z2777⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3876,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z4897 u72 72),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2242,(R Z5981 u4 4),Z2242,Z2242⟩,⟨(R u124 Z2986 124),Z6952,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z1111,Z4247,Z1111,Z1111⟩,⟨(R Z1787 u39 39),Z5434,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u45 Z2386 45),Z6404,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3208 u128 128),Z7213,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7316,(R u65 Z25 65)⟩,⟨Z1144,Z4379,Z1144,Z1144⟩,⟨Z1829,Z5471,Z1829,Z1829⟩,⟨(R u80 Z2474 80),Z6480,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u78 Z291 78),Z3568,Z7536,(R u78 Z291 78)⟩,⟨(R u93 Z1299 93),Z4582,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1971,Z5602,Z1971,Z1971⟩,⟨(R u113 Z2603 113),(R Z6739 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,Z3758,Z7821,Z555⟩,⟨(R u12 Z1419 12),(R Z4820 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2161,Z5745,Z2161,Z2161⟩,⟨(R u103 Z2827 103),(R Z6835 u4 4),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4010 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1594 93),Z5245,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2285 124),(R Z6024 u4 4),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3031 124),Z7041,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,Z7347,(R u65 Z63 65)⟩,⟨Z1172,Z4426,Z1172,Z1172⟩,⟨Z1855,Z5508,Z1855,Z1855⟩,⟨(R u49 Z2505 49),Z6552,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z343,Z3618,Z7562,Z343⟩,⟨Z1345,Z4656,Z1345,Z1345⟩,⟨(R u103 Z2020 103),Z5641,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6765 u4 4),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3813,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1477 29),(R Z4843 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2197,Z5788,Z2197,Z2197⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6853 u4 4),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z988,(R Z4046 u72 72),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5267,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2316 109),Z6148,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3092 124),Z7093,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7495,(R u65 Z115 65)⟩,⟨Z1197,Z4491,Z1197,Z1197⟩,⟨Z1871,Z5540,Z1871,Z1871⟩,⟨(R u49 Z2523 49),Z6620,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3656,Z7641,(R u1 Z420 1)⟩,⟨Z1369,Z4704,Z1369,Z1369⟩,⟨(R (R Z2053 u39 39) u56 56),Z5673,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R Z2760 u56 56),(R Z6797 u4 4),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),Z3850,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4870 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2224,Z5852,Z2224,Z2224⟩,⟨(R Z2967 u60 60),(R Z6872 u4 4),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4215,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1754,Z5301,Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z6260,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7181,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z194,Z3510,Z7516,Z194⟩,⟨(R u120 Z1231 120),Z4531,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1945,Z5571,Z1945,Z1945⟩,⟨(R u113 Z2556 113),(R Z6717 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z504 78),Z3715,Z7739,(R u78 Z504 78)⟩,⟨Z1400,(R Z4779 u72 72),Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z5711,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2787,(R Z6818 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3881,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5215,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2247,(R Z5989 u4 4),Z2247,Z2247⟩,⟨Z2991,Z6956,Z2991,Z2991⟩⟩,⟨⟨Z1118,Z4252,Z1118,Z1118⟩,⟨(R u103 Z1796 103),Z5442,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u109 Z2409 109),Z6420,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3218 64),Z7238,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,Z7321,(R u65 Z29 65)⟩,⟨Z1148,Z4398,Z1148,Z1148⟩,⟨(R Z1840 u4 4),Z5476,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u49 Z2490 49),Z6504,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z303,Z3574,Z7542,Z303⟩,⟨Z1316,Z4588,Z1316,Z1316⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨(R u113 Z2613 113),(R Z6743 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3763,Z7846,(R Z559 u76 76)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z4826 u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2176,Z5756,Z2176,Z2176⟩,⟨(R u103 Z2833 103),(R Z6840 u4 4),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4016 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u64 Z1613 64),Z5249,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u45 Z2299 45),Z6052,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),Z7060,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3393,Z7362,(R u65 Z67 65)⟩,⟨Z1179,Z4451,Z1179,Z1179⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨(R u113 Z2510 113),Z6572,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3633,Z7571,(R Z347 u72 72)⟩,⟨Z1349,Z4674,Z1349,Z1349⟩,⟨(R u103 Z2025 103),Z5652,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2693 49),(R Z6769 u4 4),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3820,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1486 93),(R Z4849 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2208,Z5801,Z2208,Z2208⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6858 u4 4),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u20 Z994 20),Z4195,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5275,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7108,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7503,(R u65 Z125 65)⟩,⟨Z1201,Z4496,Z1201,Z1201⟩,⟨(R u109 Z1906 109),Z5545,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2527 49),Z6640,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3674,Z7661,(R u65 Z441 65)⟩,⟨Z1380,Z4708,Z1380,Z1380⟩,⟨(R u103 Z2057 103),Z5679,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2768,(R Z6801 u4 4),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z758 80),Z3855,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1528 93),(R Z4883 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2232,Z5868,Z2232,Z2232⟩,⟨(R Z2972 u60 60),Z6903,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u93 Z1077 93),Z4227,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1758,Z5312,Z1758,Z1758⟩,⟨(R u109 Z2361 109),Z6352,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3171 64),Z7204,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3530,Z7520,(R u65 Z232 65)⟩,⟨Z1254,Z4536,Z1254,Z1254⟩,⟨Z1949,Z5579,Z1949,Z1949⟩,⟨Z2575,(R Z6721 u4 4),Z2575,Z2575⟩⟩,⟨⟨(R u12 Z513 12),Z3721,Z7754,(R u12 Z513 12)⟩,⟨Z1406,(R Z4800 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5718,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6822 u4 4),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3888,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5221,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u12 Z2255 12),(R Z5996 u4 4),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3012,Z6966,Z3012,Z3012⟩⟩,⟨⟨Z1125,Z4326,Z1125,Z1125⟩,⟨Z1800,Z5449,Z1800,Z1800⟩,⟨(R u109 Z2420 109),Z6436,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,Z7274,Z3237,Z3237⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38324 ok38324)
