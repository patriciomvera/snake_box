import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 8781713156148537688168) (lf 57349)) (node (lf 6509797401) (lf 9298113859841822457880) (lf 6509797401) (lf 6509797401)) (node (lf 12953526449) (lf 8855256905078282829868) (lf 12953526449) (lf 12953526449)) (node (lf 15638257831) (lf 1130500274499485732) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 5756068777307456864272) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 139649654702126) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788374702) (lf 936856485035114564) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5436219409) (lf 6641611572038928285712) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 9297969747952281223198) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 117660629778496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 8707908112678497615880) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 8855139800492854706200) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564861) (lf 112162266251316) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 10402988040) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 114360350015526) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 7822131141761518780444) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878649892996) (lf 7896125292435443646508) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404873) (lf 792724804284579878) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11611021451) (lf 85771570872336) (lf 11611021451) (lf 11611021451)) (node (lf 8781442908838841073806) (lf 116558702215196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 9371810779537410097204) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 1071965573368102982) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161207443) (lf 9297969740255699828752) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 9298023791147809767454) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 8855355999663247949896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007225) (lf 8707601874500905631764) (lf 2007225) (lf 2007225))) (node (node (lf 1677893641) (lf 9371657641756916432920) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 112163071557696) (lf 1548349) (lf 1548349)) (node (lf 15101321425) (lf 1130504671069667342) (lf 15101321425) (lf 15101321425)) (node (lf 3277079) (lf 9002947953457562779696) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 138548935098396) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 9372026947921477763116) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 1098969578946330662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918820095555354756) (lf 6641539514444890226704) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 11216124835161333678096) (lf 94568603549726) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178579089) (lf 7896071254737473241142) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175145137) (lf 15973179502) (lf 16175145137) (lf 16175145137))) (node (node (lf 117108525703317) (lf 7527172381168909221904) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 7896161313535881281566) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 9371909871923351961676) (lf 1810587) (lf 1810587)) (node (lf 16980549869) (lf 101165136543766) (lf 16980549869) (lf 16980549869))) (node (node (lf 221203) (lf 7084333434206809341976) (lf 221203) (lf 221203)) (node (lf 16980091061) (lf 116561923440716) (lf 16980091061) (lf 16980091061)) (node (lf 7852597349) (lf 792718756500865044) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 130854232637496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 11068532859376786292772) (lf 9297942725255005323292) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 128106595131529) (lf 7822284274044454305838) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 1130534360165761072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96217938911367) (lf 116557896908816) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 1089988771796639890) (lf 9371900852629469298742) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13724904574675183108148) (lf 8707610875103090622472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832447000599) (lf 9298113855443775946768) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937314840) (lf 1409068) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6241820749) (lf 9372026969911710318676) (lf 6241820749) (lf 6241820749)) (node (lf 17114734817) (lf 107763145932836) (lf 17114734817) (lf 17114734817))) (node (node (lf 999886538786652302) (lf 8265006119719660945432) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 7379481350381815316524) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 1130493676490096662) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 130855172161606) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1161938600137375748) (lf 3260743) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362280977) (lf 8855446045267516456984) (lf 4362280977) (lf 4362280977)) (node (lf 55531042086981) (lf 7527136367765052981292) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781959) (lf 1130511269615927332) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 6420151563962208682000) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285802504266) (lf 8855401021365870575662) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856946281) (lf 1130531062973005892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316511015049) (lf 95667175669776) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702322573461) (lf 100066161770526) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996332616565440534) (lf 139650862661696) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 91268994875406) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 6346391613663047041048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 131953475846196) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130534357481406472) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 8707908129171172032550) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 1026919682631049348) (lf 9297870667660967264284) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468229558448218118) (lf 116559775957036) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1080992019110461640) (lf 1130511269750145062) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13758734475) (lf 6715317483540607893520) (lf 13758734475) (lf 13758734475)) (node (lf 1450033) (lf 138548935098396) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 9371864822732938641460) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194345) (lf 13959913552) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801155093) (lf 100065222246416) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 112160789856286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007709) (lf 9372026963314640552008) (lf 1007709) (lf 1007709)) (node (lf 1024123) (lf 101165002326036) (lf 1024123) (lf 1024123))) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 123158187999296) (lf 8389140541) (lf 8389140541)) (node (lf 876645) (lf 1130512367651176462) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 134152230699056) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 7084324429206577840156) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 8855247898978539700270) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016382146554406048989228) (lf 882802294390292528) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828892453732484) (lf 7822131135164449013776) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 132503030849709) (lf 105563719991326) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353681) (lf 109963377180726) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986913395) (lf 16846340214) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626117) (lf 112159850332176) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 8855401012569777553438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 131955623329876) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902529118) (lf 114359276273686) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269907) (lf 9371729699350954491928) (lf 1269907) (lf 1269907)) (node (lf 9298023808193998979228) (lf 1736788) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693605) (lf 1130511268542185492) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 108864805060676) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40133852209157) (lf 3416479) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 7527082315773431414812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044945627757707400) (lf 9371810776238875213870) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 1130511270958104632) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908618) (lf 138548129792016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262509879364) (lf 9372026953419035902006) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549845) (lf 8781478916191355863048) (lf 16980549845) (lf 16980549845))) (node (node (lf 84022336846697872777953286) (lf 9372080975723843518480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288719513) (lf 139649520484396) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369885) (lf 9372081028500401651824) (lf 8389369885) (lf 8389369885)) (node (lf 2072769) (lf 8781541981979301953572) (lf 2072769) (lf 2072769))) (node (node (lf 2080612377) (lf 109961363914776) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 8855220876281263800364) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1130500273559961622) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 129756331606096) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 10625612833327407104016) (lf 86871887822876) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 11953940565910847266820) (lf 8855301941074556616748) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 11007123492) (lf 1908841) (lf 1908841))) (node (node (lf 2885804043) (lf 7526956208386795044880) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 9371810766343270563868) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480331) (lf 9372026949020989390894) (lf 15906480331) (lf 15906480331)) (node (lf 62129856913457) (lf 1130537660042870852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940553) (lf 9297942718657935556624) (lf 14026940553) (lf 14026940553)) (node (lf 103915996881045) (lf 9371765731446508404766) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 9371900858127027437632) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 8781442890692871716878) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026205551489900678) (lf 7084261376612771282968) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 109963377180726) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 1130484879860072462) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 1324114369164140550) (lf 98966515908636) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 126458200129735) (lf 139649520484396) (lf 126458200129735) (lf 126458200129735)) (node (lf 15906726059) (lf 1130517866820010022) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119761) (lf 7822122127965194256400) (lf 11611119761) (lf 11611119761)) (node (lf 35737416622097) (lf 9298113862040845713436) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192721) (lf 138550545711156) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 1071971070926241872) (lf 16175194289) (lf 16175194289))) (node (node (lf 86321931657363) (lf 7379562399781945344016) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 9298077834343338311710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778267) (lf 138552156323916) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 129752305074196) (lf 2056435) (lf 2056435))) (node (node (lf 828746454143238280) (lf 6715389545532692463640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094009373) (lf 112163608428616) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 16845488142) (lf 1925349) (lf 1925349)) (node (lf 3211553) (lf 8781713125362212110384) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4765048839) (lf 3309935) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 8855211860285916020764) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 100067235512366) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507057823917) (lf 936845489918836784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961448974183116652550) (lf 9371657637358869921808) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 138549069316126) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898621072) (lf 9298077847537477845046) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577880243) (lf 1130537662727225452) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 9371864802941729341456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 9298239963929923944478) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 131955757547606) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 135249997512726) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684861589) (lf 7379517368183718068248) (lf 12684861589) (lf 12684861589)) (node (lf 4362592287) (lf 2064508) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 10403086356) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 127556503011396) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143287027277830) (lf 3539325) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130304007577765) (lf 9371756723147742019612) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 8855355985369596788782) (lf 5167996939) (lf 5167996939)) (node (lf 13503521126143666995246) (lf 16845832248) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973577) (lf 6715389541134645952528) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 9371846814931498893376) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 108860778528776) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421443301511) (lf 6420169582758764707864) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 112161863598126) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 1130485978969063432) (lf 15101304989) (lf 15101304989)) (node (lf 1974465) (lf 130852890460196) (lf 1974465) (lf 1974465))) (node (node (lf 2080579601) (lf 8855355973274968883224) (lf 2080579601) (lf 2080579601)) (node (lf 17114325167) (lf 7527082324569524437036) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 1130512368188047382) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 8707908152260916215888) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1315106069726666756) (lf 6715326497336932417564) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 125908377247941) (lf 109962706092076) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059760200) (lf 1071946881670430756) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1663115) (lf 8855121781696298680336) (lf 1663115) (lf 1663115)) (node (lf 131403384938639) (lf 7896125283639350624284) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738501) (lf 105565196386356) (lf 14832738501) (lf 14832738501)) (node (lf 62129722499121) (lf 13288824902) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 82814444134824463330082835) (lf 7527082309176361648144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 9298239982621621616704) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023657) (lf 127552879132686) (lf 2023657) (lf 2023657))) (node (node (lf 13745439023113) (lf 7895918115857467949080) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 123157516910646) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 747682759824424974) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 114361021104176) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 126456052433063) (lf 112160655638556) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200121478) (lf 8855401020266358947884) (lf 126458200121478) (lf 126458200121478)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 13758603397) (lf 9371648630159615164432) (lf 13758603397) (lf 13758603397)) (node (lf 62126769446957) (lf 9371909845535072895004) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 7379562420672666271798) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856689) (lf 16846225512) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108525670547) (lf 8265006115321614434320) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957911) (lf 123155906297886) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 9298113888429124780108) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675347516) (lf 90170020102166) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101165338624136) (lf 94568200896536) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 131954818023496) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1130534357884059662) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8781541992974418231352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 7527055294175667142684) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614601) (lf 9297978763947629002798) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307497500845) (lf 1044931880975925296) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 87420906365063) (lf 100065222246416) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080961229026328720) (lf 7084324430306089467934) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916691) (lf 131953610063926) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 8781316786604770230280) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957683957892) (lf 131951059927056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321749) (lf 139654083887216) (lf 6510321749) (lf 6510321749)) (node (lf 17114833137) (lf 7305703376888051138596) (lf 17114833137) (lf 17114833137))) (node (node (lf 2080563215) (lf 7527136356769936703512) (lf 2080563215) (lf 2080563215)) (node (lf 8523341879) (lf 138554572243056) (lf 8523341879) (lf 8523341879)) (node (lf 16443613413) (lf 1130537656821645332) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 114362497499206) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 7822239228152575868956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128656552321162) (lf 117659421818926) (lf 128656552321162) (lf 128656552321162)) (node (lf 140203773452463) (lf 1130537659237564472) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957263) (lf 7822194185559232315408) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 7527082316872943042590) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 8855355995265201438784) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 118207768879239) (lf 85772107743256) (lf 118207768879239) (lf 118207768879239)) (node (lf 499763) (lf 138550143057966) (lf 499763) (lf 499763)) (node (lf 16980353229) (lf 882790748243132424) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 96768163708966) (lf 3187075) (lf 3187075))) (node (node (lf 6509813777) (lf 117657945423896) (lf 6509813777) (lf 6509813777)) (node (lf 4362543153) (lf 9371756731943835041836) (lf 4362543153) (lf 4362543153)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 130857453863016) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 4362313745) (lf 9371900836136794882072) (lf 4362313745) (lf 4362313745)) (node (lf 869299194305118384) (lf 9297978762848117375020) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 828752501791981604) (lf 16577847527) (lf 16577847527))) (node (node (lf 684626317392527492) (lf 5829855753602429288464) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 25841409253391) (lf 7527136358968959959068) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 7896161322331974303790) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788341934) (lf 1130517868833275972) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9731956873) (lf 6715398548333900709904) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337380) (lf 9371756724247253647390) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 123158187999296) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 65427854778423) (lf 6125057700878335901710) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100615985488007) (lf 9297861658262689251352) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548467) (lf 1474612) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 16845438984) (lf 8523620447) (lf 8523620447)) (node (lf 3350935) (lf 127554489745446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 98967590576260) (lf 7895918118056491204636) (lf 98967590576260) (lf 98967590576260)) (node (lf 1026937276696404100) (lf 8855355984270085161004) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257865) (lf 1130500274633703462) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758505099) (lf 6346382602065745772560) (lf 13758505099) (lf 13758505099)) (node (lf 8781505959783715651726) (lf 117658213859356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62127843418185) (lf 112162266251316) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 1130534361642156102) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 9371756716550672252944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9371810767442782191646) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 123158724870216) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 9002758786880050085908) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825410069) (lf 94568200896536) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 1572928) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 882790748645785614) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 127555160834096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 139648446742556) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 9372080991117006307372) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 1130537658029604902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648376964) (lf 7084261372214724771856) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 11216124835161333661712) (lf 95668115193886) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353737) (lf 8855301946572114755638) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 16846274670) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 8855392005370522796062) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 9372026965513663807564) (lf 1827027) (lf 1827027)) (node (lf 16980484285) (lf 8707691947592964833302) (lf 16980484285) (lf 16980484285))) (node (node (lf 221195) (lf 7527055291976643887128) (lf 221195) (lf 221195)) (node (lf 12684992669) (lf 131955086458956) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1130500273425743892) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 135252279214136) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865974057410602) (lf 9371729701549977747484) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1044949476249747652) (lf 7896071250339426730030) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298240007368015970476) (lf 1130537658700693552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6420178585566483398790) (lf 117657408552976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 9297933719155262193694) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 9298122883533751631926) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 96766150443016) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832446984211) (lf 9371900831738748370960) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 117659287601196) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 9372081013107238862932) (lf 8389369941) (lf 8389369941)) (node (lf 17114603713) (lf 108862657576996) (lf 17114603713) (lf 17114603713))) (node (node (lf 999903581552459926) (lf 8855301930079440338968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7527055302971760164908) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 747682760361295894) (lf 15369543845) (lf 15369543845)) (node (lf 3211577) (lf 134153707094086) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 6509764625) (lf 9298239960631389061144) (lf 6509764625) (lf 6509764625)) (node (lf 46734412128261) (lf 105564659515436) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781927) (lf 891802896575283236) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609030) (lf 6641512492847125954576) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 91277957943850287122169870) (lf 8265006121918684200988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285802504260) (lf 9298122879135705120814) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856946257) (lf 1130533261996294212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697059465) (lf 7822203192758487072784) (lf 114908697059465) (lf 114908697059465)) (node (lf 101716973625493) (lf 7822239229252087496734) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 7896161332227578953792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783959) (lf 7674638246268285353998) (lf 17114783959) (lf 17114783959))) (node (node (lf 7895918115861830975622) (lf 6420178589958019465240) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 138550545711156) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 1130537656016338952) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 7674674293757002055728) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858438) (lf 117659287601196) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449976939) (lf 891803996086911014) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537279621) (lf 7084252365015470014480) (lf 10537279621) (lf 10537279621)) (node (lf 35737416622125) (lf 139648446742556) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 116560312827956) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074449) (lf 16846028880) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 7822239221555506102288) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 7822338308443889827870) (lf 65424633258023) (lf 65424633258023)) (node (lf 761883) (lf 116561923440716) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 8707691946493453205524) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 1245208) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 131954281152576) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 936833944174329870) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 135251742343216) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 7379472334386467536924) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 9371756733043346669614) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1130511270421233712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 8264852992934283558928) (lf 1171471) (lf 1171471)) (node (lf 106114751783057) (lf 112160789856286) (lf 106114751783057) (lf 106114751783057)) (node (lf 1080987069898653896) (lf 112162400469046) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 1130533264412213352) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 7822338300747308433424) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 9298122870339612098590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 138552693194836) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529086) (lf 127553416003606) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269899) (lf 7084360455804573614104) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1753174) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 891797948303196180) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 114362363281476) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879686315) (lf 98966515908636) (lf 11879686315) (lf 11879686315)) (node (lf 1044949476249747592) (lf 112161863598126) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574823) (lf 891813891691561016) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 783713206245908614) (lf 139647641436176) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282388627) (lf 7822203200455068467230) (lf 12282388627) (lf 12282388627)) (node (lf 12544200348022960848916) (lf 9372080996614564446262) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980549813) (lf 7674728314962298044424) (lf 16980549813) (lf 16980549813))) (node (node (lf 87421443301523) (lf 5829873772398985314328) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 100067235512366) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 107762542403652) (lf 15101305045) (lf 15101305045)) (node (lf 16980517057) (lf 114360215797796) (lf 16980517057) (lf 16980517057))) (node (node (lf 2080612369) (lf 9371846792941266337816) (lf 2080612369) (lf 2080612369)) (node (lf 12819292319) (lf 9297942734051098345516) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 882790749182656534) (lf 7986815079) (lf 7986815079)) (node (lf 3506491) (lf 130855843250256) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 9298023798844391161900) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282160193960349040712) (lf 11006861348) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033287691) (lf 83572547584016) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 109961632350236) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 9372080992216517935150) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 1130538759554515012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027202705) (lf 9371729694952907980816) (lf 14027202705) (lf 14027202705)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 8855401031261475225664) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 107761669537806) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551422750854) (lf 7526983234382605828120) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 112162400469046) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 698140415144149006) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 107763951239216) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 100617059360903) (lf 100066027552796) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661167575174) (lf 7896161321232462676012) (lf 117661167575174) (lf 117661167575174)) (node (lf 16040943819) (lf 11141341222) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758603409) (lf 8264843985735028801552) (lf 13758603409) (lf 13758603409)) (node (lf 62126769446959) (lf 9371900838335818137628) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396644407632368042000) (lf 139650057355316) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507191877809) (lf 1130534362313244752) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516071190675) (lf 7527136352371890192400) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104703966975552176150) (lf 9371864810638310735902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 139651667968076) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 130851816718356) (lf 2056427) (lf 2056427))) (node (node (lf 84122707067016) (lf 7084324427007554584600) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389107757) (lf 1638472) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130531059349127182) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 9003074054247129382960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 15771984011) (lf 9297933718055750565916) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147973) (lf 7822239238048180518958) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091597) (lf 1130517867491098672) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961448981879765196806) (lf 94567664025616) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 132503030833297) (lf 139648580960286) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 9371864823832450269238) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 1130538762373087342) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822122132367603810436) (lf 116557896908816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 9372026940224896368670) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 138552827412566) (lf 1663131) (lf 1663131)) (node (lf 17114783983) (lf 8707908120375079010326) (lf 17114783983) (lf 17114783983))) (node (node (lf 14832345237) (lf 100065759117336) (lf 14832345237) (lf 14832345237)) (node (lf 8523358271) (lf 2080894) (lf 8523358271) (lf 8523358271)) (node (lf 16443580645) (lf 16845537300) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 129755526299716) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143287027277828) (lf 3359103) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12685025453) (lf 7084369465202851627036) (lf 12685025453) (lf 12685025453)) (node (lf 15772262603) (lf 9298077843139431333934) (lf 15772262603) (lf 15772262603)) (node (lf 132507192090799) (lf 1130531062167699512) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 26939175854089) (lf 7084324422609508073488) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579237) (lf 9371729702649489375262) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 112163071557696) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 114358336749576) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 1425454) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 1130494775062216712) (lf 14832804045) (lf 14832804045)) (node (lf 1843393) (lf 134151425392676) (lf 1843393) (lf 1843393))) (node (node (lf 4362330137) (lf 9298077831044803428376) (lf 4362330137) (lf 4362330137)) (node (lf 17114325151) (lf 98967589650476) (lf 17114325151) (lf 17114325151)) (node (lf 7449927719) (lf 10403102742) (lf 7449927719) (lf 7449927719)) (node (lf 3408193) (lf 8781695128555888640080) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (node (lf 1315106070263537668) (lf 7084261378811794538524) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 117111747289221) (lf 8855337969871575646252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551800392) (lf 1130534359360454692) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11476787339) (lf 9297843639466133225488) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 8855355975473992138780) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480325) (lf 7896071253637961613364) (lf 15906480325) (lf 15906480325)) (node (lf 62129454063665) (lf 16845946950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 98965710602256) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 9372026958916594040896) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023609) (lf 130851414065166) (lf 2023609) (lf 2023609))) (node (node (lf 1677910025) (lf 8264852997332330070040) (lf 1677910025) (lf 1677910025)) (node (lf 2056363) (lf 131953610063926) (lf 2056363) (lf 2056363)) (node (lf 6510338129) (lf 1130494775464869902) (lf 6510338129) (lf 6510338129)) (node (lf 3244303) (lf 8560226095687728234544) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 126455515504774) (lf 1277980) (lf 126455515504774) (lf 126455515504774)) (node (lf 1646665) (lf 9298122878036193493036) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 1130533259983028262) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758734469) (lf 86871082516496) (lf 13758734469) (lf 13758734469)) (node (lf 62125695672337) (lf 9298239962830412316700) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579145) (lf 7527136373262611120182) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 15838961772) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 8855301925681393827856) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 131951999451166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 9371900864724097204300) (lf 1810643) (lf 1810643)) (node (lf 14020088513050675216444) (lf 91269531746326) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 8855211858086892765208) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 138551887888456) (lf 12953559197) (lf 12953559197)) (node (lf 133056612319460) (lf 1130538755930636302) (lf 133056612319460) (lf 133056612319460)) (node (lf 3326245) (lf 114361557975096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3309941) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 95667980976156) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127393965) (lf 1130531061630828592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96216999387271) (lf 105562780467216) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 7527046288075924013086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16309215443) (lf 138550679928886) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 82472499068936) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7822230220957885309060) (lf 138548129792016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937331252) (lf 100067101294636) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 139654889193596) (lf 6510321741) (lf 6510321741)) (node (lf 2089201) (lf 96768029491236) (lf 2089201) (lf 2089201))) (node (node (lf 4228112399) (lf 105563317338136) (lf 4228112399) (lf 4228112399)) (node (lf 4228243487) (lf 139654083887216) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 1107970730417373204) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 8560226107782356140102) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 1130538758749208632) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398543) (lf 8855211853688846254096) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 9298077853035035983936) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 129751499767816) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782161559) (lf 7822122132363240767512) (lf 118209782161559) (lf 118209782161559)) (node (lf 499755) (lf 100067638165556) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 1130511267736879112) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 101166210285606) (lf 3195139) (lf 3195139))) (node (node (lf 6510092319) (lf 131951596797976) (lf 6510092319) (lf 6510092319)) (node (lf 11806208975238779568176) (lf 7084369473998944649260) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040927463) (lf 1130538756467507222) (lf 16040927463) (lf 16040927463)) (node (lf 3178821) (lf 130857722298476) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 6509797393) (lf 8855401009271242670104) (lf 6509797393) (lf 6509797393)) (node (lf 1613893) (lf 9371765739143089799212) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1130504672546062372) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 83572547584016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637770711055) (lf 105563585773596) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249052440094493458500) (lf 8855392014166615818286) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1144045712696983726) (lf 13154607172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11879456911) (lf 7084333429808762830864) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 7084369466302363254814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 7305649321597894688782) (lf 17114783987) (lf 17114783987))) (node (node (lf 118208171532423) (lf 9371648634557661675544) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548459) (lf 116560312827956) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 1130531058946473992) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642884) (lf 8264852999531353325596) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276964839556) (lf 9298077842039919706156) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241481) (lf 1130504672680280102) (lf 15638241481) (lf 15638241481))) (node (node (lf 11611119755) (lf 6420169578360718196752) (lf 11611119755) (lf 11611119755)) (node (lf 8781505959783715618958) (lf 123155772080156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 8855355988668131672116) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194349) (lf 1130537660177088582) (lf 16175194349) (lf 16175194349))) (node (node (lf 1220629) (lf 7084369458605781860368) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 7527172388865490616350) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 131954818023496) (lf 761939) (lf 761939)) (node (lf 1908921) (lf 96766955749396) (lf 1908921) (lf 1908921))) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 116561118134336) (lf 4362575917) (lf 4362575917)) (node (lf 123709958095056) (lf 1130511268139532302) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 129754184122416) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 4764803079) (lf 4764803079)) (node (lf 3020251147) (lf 6420241642551826022428) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 7527082325669036064814) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792233005) (lf 1130538757541249062) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453732490) (lf 7526983229984559317008) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 106114751783085) (lf 98966650126366) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 9298023804341949300790) (lf 123709085524113) (lf 123709085524113)) (node (lf 16174948529) (lf 16375832692) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108257235077) (lf 8855337954478412857360) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 9298113863140357341214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 9372081008709192351820) (lf 1827019) (lf 1827019)) (node (lf 9335178535360133824700) (lf 8781478923887937257494) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1286299) (lf 95667712540696) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 138552156323916) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 1130504671472320532) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 9003074058645175894072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 7084360458003596869660) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 936859236700815496) (lf 8855301942174068244526) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9298226494919463764140) (lf 1107982275759226928) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 711647915559436422) (lf 123154966773776) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282405043) (lf 9371720695450234617886) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 9371909859828724056118) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 8707655911099364409352) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 9298239956233342550032) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974297) (lf 131952938975276) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820701) (lf 9298239994716249522262) (lf 6241820701) (lf 6241820701)) (node (lf 2072817) (lf 8560181053094384680996) (lf 2072817) (lf 2072817))) (node (node (lf 999903581552459918) (lf 9298023787849274884120) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 95669054717996) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 1130494776001740822) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277113) (lf 135253218738246) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 6510092313) (lf 9372026936926361485336) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565911115726917) (lf 7822284272944942678060) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 15503777959) (lf 1130512369127571492) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609028) (lf 6715299469142098378768) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318524510375) (lf 8855301932278463594524) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432139) (lf 9371909855430677545006) (lf 14027432139) (lf 14027432139)) (node (lf 62129856946225) (lf 1071964473856475204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114910844559503) (lf 8264925050528321617936) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 8855256897381701435422) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 8855392024062220468288) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783927) (lf 96766553096206) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900690) (lf 6641539518842936737816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 139650057355316) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1130538755527983112) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 101166881374256) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 94568469331996) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 131952938975276) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1130512369261789222) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611021445) (lf 7379400270195359711248) (lf 11611021445) (lf 11611021445)) (node (lf 26941189365777) (lf 7896161312436369653788) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750363153) (lf 117659824472116) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192074417) (lf 1130531063778312272) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801122309) (lf 9297978747454954586128) (lf 46732801122309) (lf 46732801122309)) (node (lf 65424633159703) (lf 7896125284738862252062) (lf 65424633159703) (lf 65424633159703)) (node (lf 778323) (lf 117661435084876) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 8781478922788425629716) (lf 2072827) (lf 2072827))) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 138551351017536) (lf 4094074909) (lf 4094074909)) (node (lf 1594336947366314084) (lf 1130517865209397262) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3359007) (lf 8707908134668730171440) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 7527046286976412385308) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 7084369475098456277038) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 891809493645049904) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 8855148803294062952464) (lf 25840603766799) (lf 25840603766799)) (node (lf 132504104607919) (lf 1294366) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823225868432) (lf 7896125297933001785398) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136348821) (lf 8855355968876922372112) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 9371909846634584522782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 139652204838996) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902398014) (lf 129752439291926) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 1835104) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 1130512368053829652) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 8560226106682844512324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 8855247889082935050268) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249731208) (lf 7822338317239982850094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826572574767) (lf 1130512370469748792) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 783713206178758790) (lf 6420241635954756255760) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 7895990176750040891422) (lf 16308920467) (lf 16308920467)) (node (lf 12544308438262509879316) (lf 109964048269376) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443547861) (lf 107761266884616) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834835) (lf 85772107743256) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 105564793733166) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 130852286586990) (lf 15101305037) (lf 15101305037)) (node (lf 16980385985) (lf 127554355527716) (lf 16980385985) (lf 16980385985))) (node (node (lf 4362330141) (lf 112160387203096) (lf 4362330141) (lf 4362330141)) (node (lf 17114325175) (lf 9371729710346070769708) (lf 17114325175) (lf 17114325175)) (node (lf 7047274567) (lf 1130511268676403222) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 134154378182736) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 6420178592157042720796) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377215173) (lf 9371810775139363586092) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621357445551800420) (lf 16845668388) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1171595) (lf 7822104113566684741648) (lf 1171595) (lf 1171595)) (node (lf 131403384971431) (lf 112160655638556) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432133) (lf 100067638165556) (lf 14027432133) (lf 14027432133)) (node (lf 62129722695761) (lf 936857584546742342) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114910844559497) (lf 6715425569931664982032) (lf 114910844559497) (lf 114910844559497)) (node (lf 6936804533563976614036) (lf 7527136360068471586846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 9298122889031309770816) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372058511608756486326) (lf 108861181181966) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1253401) (lf 86871619387416) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 1490998) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130485979371716622) (lf 14967038111) (lf 14967038111)) (node (lf 3293449) (lf 8707746005082144538672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3162467) (lf 1613957) (lf 1613957)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457260597382) (lf 8855392013067104190508) (lf 126457260597382) (lf 126457260597382)) (node (lf 16040943787) (lf 16845684774) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758734481) (lf 8855139796094808195088) (lf 13758734481) (lf 13758734481)) (node (lf 62125695688721) (lf 8855401011470265925660) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396716465226405969936) (lf 9298239976024551850036) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177961) (lf 1130537660848177232) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108257235091) (lf 105562780467216) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 116558836432926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007691) (lf 7896161338824648720460) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 9003074038853966594068) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640532) (lf 7379472332187444281368) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107741) (lf 116561655005256) (lf 8389107741) (lf 8389107741)) (node (lf 1925351) (lf 1130533258372415502) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 107764488110136) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981860438154) (lf 9371720694350722990108) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 11812429872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 87420906365067) (lf 95667175669776) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446912544912) (lf 6420241643651337650206) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 116560447045686) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 78074452492296) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309074) (lf 117657408552976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 9372080983420424912926) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 139652339056726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 7305658340891777351716) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990895282651873428) (lf 8855256894083166552088) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 131955623329876) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 1130533258775068692) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 130855037943876) (lf 3178801) (lf 3178801)))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906250925) (lf 7527091322972686172188) (lf 15906250925) (lf 15906250925)) (node (lf 13758980235) (lf 9371864819434403758126) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 1130533261190987832) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 7527046280379342618640) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 7822338327135587500096) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171548823) (lf 7084252369413516525592) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 116559910174766) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 1130500272620437512) (lf 16980353237) (lf 16980353237)) (node (lf 16175079617) (lf 135250937036836) (lf 16175079617) (lf 16175079617))) (node (node (lf 6509813785) (lf 9371864807339775852568) (lf 6509813785) (lf 6509813785)) (node (lf 9371810785588483047582) (lf 8855247897879028072492) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7986798663) (lf 16845553686) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 8781713142954398154832) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 7526983236581629083676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964864197) (lf 112161729380396) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1621357445551784008) (lf 1130537657895387172) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13624270987) (lf 9371630615761105649680) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 9298077833243826683932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 8855301945472603127860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 1130531063107223622) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013707411) (lf 7822230214356251344912) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 9372081002112122585152) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 82473304375316) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410071) (lf 8855148807692109463576) (lf 3825410071) (lf 3825410071)) (node (lf 2056347) (lf 138550679928886) (lf 2056347) (lf 2056347)) (node (lf 6510321745) (lf 792718756098211854) (lf 6510321745) (lf 6510321745)) (node (lf 3391763) (lf 8707800048277673082928) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 116558702215196) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535120453701) (lf 9371909854331165917228) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 1071947981182058534) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758734493) (lf 6346391609265000529936) (lf 13758734493) (lf 13758734493)) (node (lf 62126769446929) (lf 9372026939125384740892) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 105565330604086) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175177905) (lf 16846258284) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321931657349) (lf 9298023783451228373008) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 138549069316126) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 8855401037858544992332) (lf 1810635) (lf 1810635)) (node (lf 14020088513050138345532) (lf 96767089967126) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 237595) (lf 9371720692151699734552) (lf 237595) (lf 237595)) (node (lf 12685058221) (lf 139651399532616) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1130485979774369812) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 8781587028970692018232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 11068316686594672508964) (lf 7895990175650529263644) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 128107132035269) (lf 7527136368864564609070) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167116) (lf 1130533260654116912) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938927759) (lf 112159850332176) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080969475564880016) (lf 94568603549726) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14430134419) (lf 139650191573046) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 8707538817509052563464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1237015) (lf 139647641436176) (lf 1237015) (lf 1237015)) (node (lf 11511056563710617616408) (lf 105564659515436) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389402717) (lf 9298122900026426048596) (lf 8389402717) (lf 8389402717)) (node (lf 2089185) (lf 8707655926492527198244) (lf 2089185) (lf 2089185))) (node (node (lf 86441664369572064459407374) (lf 7822284261949826400280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 139654889193596) (lf 8523341871) (lf 8523341871)) (node (lf 15906676901) (lf 1130538756333289492) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 127556637229126) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189316623) (lf 9297978754052024352796) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 131953073193006) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372026984762366017710) (lf 891820488761327684) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473609) (lf 9297933711458680799248) (lf 3288473609) (lf 3288473609)) (node (lf 64325255864357) (lf 7896017198347805163550) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 9371864829330008408128) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 65428660084791) (lf 130851011411976) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488019) (lf 7895909108658213191704) (lf 100615985488019) (lf 100615985488019)) (node (lf 516147) (lf 105565196386356) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 1130512367248523272) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 107763280150566) (lf 3219847) (lf 3219847))) (node (node (lf 1946361873) (lf 138548666662936) (lf 1946361873) (lf 1946361873)) (node (lf 12953575609) (lf 100067101294636) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 747687708499165220) (lf 16577798375) (lf 16577798375)) (node (lf 3195205) (lf 134156257230956) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 6510092317) (lf 9371909843336049639448) (lf 6510092317) (lf 6510092317)) (node (lf 46734412161093) (lf 7379562415175108132908) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 882795697320525860) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 6346364587667236257808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049777679) (lf 7822284264148849655836) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 9371900848231422787630) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 16845930564) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 7527055287578597376016) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 7527091324072197799966) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 138551351017536) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 90169483231246) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 86871619387416) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548443) (lf 123157382692916) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055)) (node (lf 3457285) (lf 135251071254566) (lf 3457285) (lf 3457285)))) (node (node (node (lf 9592613182896179576837) (lf 3490139) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 125356406513796) (lf 8855148809891132719132) (lf 125356406513796) (lf 125356406513796)) (node (lf 1630279) (lf 9371864818334892130348) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 882796796832153638) (lf 16175145161) (lf 16175145161))) (node (node (lf 13758603403) (lf 6641530507245635469328) (lf 13758603403) (lf 13758603403)) (node (lf 8781505959233624260750) (lf 131951865233436) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 9298077846437966217268) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107217) (lf 1130538759688732742) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004497941) (lf 7527091316375616405520) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 109961766567966) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 139651399532616) (lf 761931) (lf 761931)) (node (lf 135256306679992) (lf 8707655917696434176020) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825410057) (lf 105563317338136) (lf 3825410057) (lf 3825410057)) (node (lf 4362575901) (lf 117660629778496) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 891797947900542990) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 130853695766576) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 1543626759) (lf 1543626759)) (node (lf 7181033515) (lf 6715389547731715719196) (lf 7181033515) (lf 7181033515)) (node (lf 57729259986953) (lf 98967723868206) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824881924623630630988) (lf 1130504673351368752) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828892453683332) (lf 86871082516496) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 97318524526737) (lf 100066161770526) (lf 97318524526737) (lf 97318524526737)) (node (lf 132505178546321) (lf 9371810780636921724982) (lf 132505178546321) (lf 132505178546321)) (node (lf 8892402629997261095088) (lf 16846323828) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117110136316053) (lf 9371846788543219826704) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 9371900839435329765406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 117661971955796) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 108861718052886) (lf 2089087) (lf 2089087))) (node (node (lf 1302683) (lf 8855220865286147522584) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 139651667968076) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 882790749048438804) (lf 7315693637) (lf 7315693637)) (node (lf 3326247) (lf 7674737355146901635140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410596) (lf 7379508363183486566428) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 8560226109437932765320) (lf 9298023799943902789678) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007367613317292) (lf 882806692436803640) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 783705509597364358) (lf 131951059927056) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 7527055295275178770462) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 9298239977124063477814) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 101164197019656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832446984199) (lf 9372026932528314974224) (lf 47832446984199) (lf 47832446984199)) (node (lf 12416639157) (lf 138550008840236) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 9372081014206750490710) (lf 8389369933) (lf 8389369933)) (node (lf 2072801) (lf 8707755005684329529380) (lf 2072801) (lf 2072801))) (node (node (lf 8191210140077751713934) (lf 9371810764144247308312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 7895990184446622285868) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 792718756635082774) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 127557308317776) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 6510092305) (lf 9372080980121890029592) (lf 6510092305) (lf 6510092305)) (node (lf 11953940561512800755716) (lf 7896071249239915102252) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9076870068535266164902) (lf 11006148635) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 7084234350616960499728) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 9298023790048298139676) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980293) (lf 9298239972726016966702) (lf 13758980293) (lf 13758980293)) (node (lf 62129856913489) (lf 1130534361507938372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456905) (lf 8855220860888101011472) (lf 11879456905) (lf 11879456905)) (node (lf 134702591025301) (lf 9297978755151535980574) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 9298113881832055013440) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 8707655914397899292686) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026202252887867526) (lf 6715326495137909162008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 105565330604086) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 698139315632504846) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 8707691961886615994416) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368627269638) (lf 95667980976156) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 118210990497927) (lf 138550008840236) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 936839992360697894) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758505093) (lf 85771570872336) (lf 13758505093) (lf 13758505093)) (node (lf 62125695688749) (lf 8855392004271011168284) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 131953475846196) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 1130533262801600592) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980732527781374738436) (lf 9371765723749927010320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855654) (lf 8855355976573503766558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 131955086458956) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 127553281785876) (lf 2089211) (lf 2089211))) (node (node (lf 101715094446217) (lf 131951596797976) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107765) (lf 139650862661696) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 10403037198) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 8781695110963702595632) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 7527091332868290822190) (lf 57729796874249) (lf 57729796874249)) (node (lf 130307900154029) (lf 1130512369932877872) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961376916589078724614) (lf 9297870661063897497616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132503030849681) (lf 131951999451166) (lf 132503030849681) (lf 132503030849681)) (node (lf 1080987069898653840) (lf 8855355989767643299894) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16577880275) (lf 1130534364192292972) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283269) (lf 9298077826646756917264) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8855446048566051340318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 123159664394326) (lf 1728667) (lf 1728667)) (node (lf 14093884496544365527102) (lf 130851950936086) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10478164998020038606868) (lf 7084369463003828371480) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 1966192) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 936833944576983060) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 8707800059272789360708) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879686309) (lf 9297969746852769595420) (lf 11879686309) (lf 11879686309)) (node (lf 7181279307) (lf 7896125293534955274286) (lf 7181279307) (lf 7181279307)) (node (lf 69826438324271) (lf 12349300792) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187857) (lf 6641602564839673528336) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 8855220868584682405918) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470319301) (lf 9298059838636526469184) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547829) (lf 7674737322161552801800) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879251) (lf 6346382606463792283672) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 109962840309806) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 1130481580922486792) (lf 16980386013) (lf 16980386013)) (node (lf 1974497) (lf 129753378816036) (lf 1974497) (lf 1974497))) (node (node (lf 6509813789) (lf 7822338305145354944536) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 891797948437413910) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 135253889826896) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 80273610948740) (lf 3391829) (lf 80273610948740) (lf 80273610948740)) (node (lf 1315106070263595045) (lf 6641539521041959993372) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 117111478853765) (lf 7527172396562072010796) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960349040712) (lf 1130531060825522212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1400971) (lf 8264825971336519286800) (lf 1400971) (lf 1400971)) (node (lf 131403384971407) (lf 7822338307344378200092) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906513101) (lf 7527136372163099492404) (lf 15906513101) (lf 15906513101)) (node (lf 62129722695729) (lf 1130517868967493702) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 936845489248256136) (lf 7084360451406527102992) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9002857885867424759972) (lf 105563719991326) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 9371909865326282195008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023669) (lf 114358739402766) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 7822131139562495524888) (lf 1677910037) (lf 1677910037)) (node (lf 2056371) (lf 117659958689846) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 738675560569667598) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 108863462883376) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 100067236438150) (lf 109961632350236) (lf 100067236438150) (lf 100067236438150)) (node (lf 1035945575462789254) (lf 9371900847131911159852) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11611119749) (lf 9297861653864642740240) (lf 11611119749) (lf 11611119749)) (node (lf 35737416605713) (lf 9298122869240100470812) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716473473078722576) (lf 9372080995515052818484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856721) (lf 15570526312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626131) (lf 7822284257551779889168) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 117658348077086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608356753915930) (lf 8855392030659290234956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347548) (lf 9076897043945958047764) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165338640520) (lf 7527046284777389129752) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 117661166649416) (lf 12953559221) (lf 12953559221)) (node (lf 1990887) (lf 1071941932995690510) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 108863999754296) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3457393) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 6715398554930970476572) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 8855256906177794457646) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127590605) (lf 16845766704) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387275) (lf 98965710602256) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080969475564880044) (lf 6715389548831227346974) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16309199059) (lf 117659958689846) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 123154966773776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 95669054717996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 138554572243056) (lf 1810525) (lf 1810525)) (node (lf 2089213) (lf 91270471270436) (lf 2089213) (lf 2089213))) (node (node (lf 1302559) (lf 9297978751853001097240) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 131955757547606) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 1071941933398343700) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 134153572876356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 110510650499207) (lf 3408255) (lf 110510650499207) (lf 110510650499207)) (node (lf 15906218149) (lf 100066027552796) (lf 15906218149) (lf 15906218149)) (node (lf 15772246155) (lf 116559910174766) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 1130534360702631992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473615) (lf 94567664025616) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864371) (lf 7379508364282998194206) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470204565) (lf 7896125303430559924288) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 8781587002582412951560) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100615582834823) (lf 7526974227183351070744) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 131953073193006) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832803997) (lf 1130504670667014152) (lf 14832803997) (lf 14832803997)) (node (lf 1144052859925168320) (lf 8707908128071660404772) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 4362330129) (lf 116558433779736) (lf 4362330129) (lf 4362330129)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 1130531059885998102) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 129757942218856) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 86871887822876) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284611965060) (lf 7822338316140471222316) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175145191) (lf 1130538757407031332) (lf 16175145191) (lf 16175145191))) (node (node (lf 10537279627) (lf 5829873768000938803216) (lf 10537279627) (lf 10537279627)) (node (lf 8781505959783715651750) (lf 9371864809538799108124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9298023803242437673012) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 1130533262130511942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161191059) (lf 8855247882485865283600) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 8855301933377975222302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 112163608428616) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007273) (lf 90169885884436) (lf 2007273) (lf 2007273))) (node (node (lf 31337759301641) (lf 9297870665461944008728) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 109964048269376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1130500273023090702) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 8781587024572645507120) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1006706695) (lf 3228009) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 131951865233436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259987013) (lf 9298239971626505338924) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1130534359494672422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774704907479498884) (lf 6420178585559972954128) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 11216124826914795126800) (lf 9372080982320913285148) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556881) (lf 7822284278442500816950) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 15972810779) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339658901) (lf 9371810759746200797200) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 139648580960286) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 9298122895628379537484) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 8707655918795945803798) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 253979) (lf 6641611576436974796824) (lf 253979) (lf 253979)) (node (lf 12685058205) (lf 1671244) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 1130493676355878932) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 129754720993336) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 90673421238059478307651620) (lf 8855220867485170778140) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455598217) (lf 105564793733166) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007368016167084) (lf 1071953478740197424) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911371) (lf 1179664) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475564863632) (lf 7822194193255813709854) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16309182611) (lf 7896161326730020814902) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 8781325793804024987656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 8855391997673941401616) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405154423445291032) (lf 109962706092076) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321693) (lf 9298239993616737894484) (lf 6510321693) (lf 6510321693)) (node (lf 2089153) (lf 101166076067876) (lf 2089153) (lf 2089153))) (node (node (lf 855771350710796430) (lf 7896071238244798824472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 6715398563727063498796) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 738675561106538518) (lf 16443547845) (lf 16443547845)) (node (lf 3424567) (lf 129755660517446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060967) (lf 9371765730346996776988) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162635) (lf 138550143057966) (lf 59928820162635) (lf 59928820162635)) (node (lf 1080995317913796782) (lf 1130512371275055172) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44533509398537) (lf 9371720687753653223440) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864341) (lf 8855247890182446678046) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 116561118134336) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162455) (lf 135249057988616) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532435) (lf 8264843990133075312664) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 109963242962996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 936833943771676680) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 108862791794726) (lf 3293443) (lf 3293443))) (node (node (lf 4362313753) (lf 139648178307096) (lf 4362313753) (lf 4362313753)) (node (lf 12953575601) (lf 7896026213243641315372) (lf 12953575601) (lf 12953575601)) (node (lf 15638257863) (lf 792723704772952100) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 135255768875116) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p30240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43543fe516d83a205628b5c5f9046145a63009086a2cf09f41175165901645741175163806203228b0c3f31087165c0f147c790861f1a139c27304d60e7a8afd0551009457641487c4a2ab202c8aa8612a2b7151424e515984ea126c06151578b7e18628a9d1530c3145564148840a2a742d441d515184fe08ba28fc455217d147628e85430a3d419e0329066a29f135428d484f865a213a421c7ef10861852215c5f50a0e10aa8a6d12b008a2104037879590521e528a5c05501110d363048059086d0d2e1a5838b0699452601481032211451e1928231219a186a8a2c67f0eb61a128a1c7c10f3721743cd5141801e002c0c4513f8016062a427c5ef009a08c23d0c84f0f410c7e02f843486370c7c1c1831aa27b15ac89dc58d0b49414e0329052a27305d42ca851aa26f05042bb84fc993f44d464f83b317dd44d61d483a3074a2fda0c8c02901060044061418d8322004c0c651338066088a898c11b02a1199e2b585a48cc7199c2d88662a25f1ca42b390a90c8a098c896c86d0f9b21643e6512b8bda1862894c71709f9449e2f18228a24b13c42aa5123812a02fa0f2c387070216440f2512183e2082458b511f87d20d1288ec11b0315446e2ed849b0ccd446610789daa22f07e44c55115841607e44ca51138e5e03aa80bc28b0e56405a87ec7ef10851f2e87e87caa22343e430e510f8236055a886c14d0631442e04a80e2a21302540615107841e441610589da8da31b441774f9b9f3a3e7c3448f9aa17b0b8c1bf90bd10c943f64348876a063071c8188554969f04e487e4a09969e28240fc899c969f07c41058b4e89170f8c2455103812a039a87fc56b0ada1092851d0a321fd1fb643f837f0ff21fb2880c33110bf21e43efc85f0fbd43fe87f897f03d6266a87fc1f103fa289287ec577200543ee87d90fd041e07e44c850fda1f6266c0fb89e0a1f707c41058209163943e641d90b50851056e0ad820f041608144ba50f78b22169287ad0f5041207dc101896aa1eb43d44ba81eb132143d60f881fd143543ce04a80c0a1e3072c0e280c0a1df025407250ed8ea619ea875c24b002d200e0228802a1d30c9411850e787c6100a872c5f90851438e028842aa1c30b941cf50df8072054a86ec6070b75436e0cd832d00d608c486cc6810f1d435e10c806d0f6b1ed486ac8630f21434e41f87d990ba1f62868c617219f08bc866c6811075432e43087d4900710a4036880310c21e3a864c8a103de22ea863c2490539431625888de9bb339e417d8dd8a18713a4860c86b1033217c40c500f8e52403a85fc02f08451b3e2dd87310d9e155285ec8750fcd42ee1e783faa173157439b50b78f6642d64308802a1670c945c847398e521ce2858c29d0cfd1cde3948736a15f1ca41d787388d971cc436550ad8b86112420746cb8d961552855c2fb0b8a008410d47e186be1ef443087e08193046c0a940c5818a0034064501b87d6406a854c3b30c8a1cf20f1c1c703c5122e12482c50545121e24385270915429e2ac859ea14b159c31f900ea147082c10281f912d5056e0ad897f040627820adc1fd04122a2a0aac155001e056a046c02d0bc20c34113408b811a002c04550a18072107a3bec60908691dee004877d0ef5427e3198478a13b026424680c2a12f018c84b509ba01220aa84cc2c52081425e28a9058a12b0fc43aa50938baa1072848c5d70c51423e34885e90c3542362e28218a11700f411d50898c1a08ea843c33b0479421635980ea89e713bc2798554a1071bc439350818bfe10da83fc2e5068d1f8e83a87e2a0fb046c0c747558e5e1d523f2c84f0fc941ee01d801690b713542aa479f90c61e7a425c86110951e063c0885a9b7336e46db8554a0f341d441e50778bc600ec210507590c61ed2839c4570f7717fc21a47838f061eea838d04b082141be302860d053d41b600a8192a0d7177433050698c5a19ea833c60d08694196305823ca0c712e42d250618786075282fc14b0272005a82ec135028a005a0eac57703a9416e2b984faa0b3182421c50578c1a10e2424c85d1091415643187fca0a7183411e481b90ea206a828c7a51059413e43487ca903f219c416481d9066207a3c2c785103941363ff88290f71412e3fe8863107941260e381cb01c9411e316865e90a7214c34f47dd8fba217c435504584920a7a439c5b70b7219ea42bc5af0b6219ea429c87310ea214a0a7c14f0836140a3c4c78910ad40ae1d8902aa087402443250418772100a81fc36f200d40f61a7903b87260a9a81cc7bd10c21fea81bc72d078a196c3a2501f8e52407a810c3cd20411e9643487a4a06b40941fd503381c20792818c12103c51f6e43487daa05f134c285500da01a1a82816c64104c540ae2b486410e7940a6172902784920ef41cf502590ce1fca811c3bf027e400a810c2e30661407e2b4873aa03b051c0dc501b838e05cc0f148358bbe108a341c7b30d0321843de40eb8d0216d434140e981d2004407547f790fe0fec3c6c78d0fed1de63bc88350b59405e80b874ea03305dc0db501790f61f4e42c87d28fa321d43e850158236005a809c1c703c9404626a84fca01f1a7c39e900d90aa219e43488668f5b21d43d6500b90fa1ebe41987aea01321d44395007876e100a802c5ad1076218441a478b8f161ea20eac1c502820752801c1c503a9) (ReplayFast.packedGroup 6 0x1643cc883113c2115402c843b035a3db47b08f39238241647ba47998092278422a805908763dac7b68f5f23923d842f783210646170c79c8619107a20ec82a87990052043c04181a901f23c7c01190ad240600540479201032547062e191c08c3b459434d861ca39347247b0520b907642d4872461d8d0218728a9c5ed0852170c8a9520987e6165c80952078b861862902c56d0939480e23d8483018609d47b7520183ae033a8ffc321031d47f678f81a31ebd47ee2e08618a3f31a6c30d51f78b9610424f0c9e1176545de01790db8baa10827b2c5ef0bf23d92781c27d22ed348e07d90da93c33c0c7b589e11a463c1a4f0c9e1005e46da691cd231ed64734392914c9a473dac4f08f03239a3d7c07c91f70932348a8fbc10f011547d60ef83eb07de08da8f9c3bb200547c61f281de9e073c0c5d951ef85ce048a781cf6b13c23c0c78351ed98f20594628518980ae021a781c0291ed64734781914d0baa108c210813523da01d48c451ed9ed603e446f51eb89422cba8f4c607047a005c8f2c2eb02453c0e8e680291e063dac8a68f3901f207642ea8423084206d48f28075118e077c8ee838107ca255c0ea893523cf081c45751e58ae6453401480870146005c26c872309f9478e38c8f74a3c315142d249e193c201648408f6108923db28efc421083e177c27e461d9076186e30e85a70c3547762c881e0a3b713dc41a51cd80b210ca8dcc059210146ce2cb81e69c1b382c7068554a07b0fa481e51ad8d4618a28c5cbb1094a2ee2838d1430b86008c8385165809246b28aec5ef045d450e2e18616a1b7012413e822f2286034a7b4cf571eea45748724f67a2ca43927acc5c10c393d562ed8420933717b434d899a9e0b17ec35486290eba215a781c05508662ecc7b5914d23162782691c9e1229a348c7818f5b1e0e3d5c86d8f6e9a4717547ac8f551e0a3d9c1fc827d00921a6416085e70be618a43548f6899db027c00b49e993d233b41068d22a32b0fac8c7c591202545de0689143045d45367b184431ed9451e02590e50bf209f48b250db8bf20fe413e8699058143361488607047527867b1843d1ec1266e21490b51076186a4bfc9e1133607b44bf50a99302081c4f144378c1a10da852c04121b540ce2f79146a05b111c8a6502b8e524292810c5ef237121d62df918e90d317bc86748618bde433242ec5f123652166021886090730ecc8974833876640b2418c029239920a601f91ac8d5b17ec356482580a245da411c0512329208639490a8829f15cc0a7473f8e521cfa0e7c1bd039d20561a9902083bb06fc0ee481387de40ca3a5c72b0e951d4639587508e9b1cac3a647498e561d223fcc72920551cee394873a8e7b1ca439e474f8e561d3a3d5c7f90f55204641988308fdf20cc40947978fde1e5a004c8290011202e414880a804f2164013480d90b220423bfc8690efd0dfe434837e823321a408c47e990d220323c3c8750f0d1e7642e88148b5b20e42d64537904a14da3c3c8210a6d1dfe411853686ff1fa41bf41198f3a0462013c787004d00263bf8008a3b318142185175809645d28ebc57121ed45ae028916aa1cb0144872509987c64262843c061210d475630090908247072409146d58e621b5231bc7330c6d07860e381e083cf071c0f341df838e077a3a2c72d0e89407e1da901e867b018419e45158c1214528b4c06122d140de2bc90369e07012c0288f02a3a7125421051d187260e341a351cf82d6005a8e6c10f0105472e06a8016a393170c832c5ef20ca08c28e3c7130e4d209e34486128fd714dc1bf87eb104d471602c91c38c0a10d28e0c5eb20ca213a8dfc62d0cb9457e8af84288933176c24c502987d240a23d4c7a906fe1fae41987eaa37b015c8b851bb8c0e08f2867d08f04fe433a8dcc27f0d22434284ac593212946de02b8088a19b43a4832d0cd0c310cf61a1906484730cf43058238902f21a440b512580ca415a27ac4f5224945ee2f7917aa36b17b421451b3a2ea0a1c8b251b18c0a10e28d7c33b20a546b62f79166a35702642aa51a980be10e28d3c5c30bd21a4430b51718c1645c2876c62d21d946963178554a34703f403650fd8f2e43f430b51a1a1fa1e5a8c7c6970c2d14460d7918e8a1b1444286519f8bfe10ec21a451580c6145421b519d8ae613f2431c05908691ab63568628908f218c423518b8baa00bc21184210ae60224043918b0e3e13f426c91888dc3172c27386e090c30c943f090e88f3321843cc484d90ba21323dec7bd057d1f9e43a87e706fd466e2ff8430a333174431686a30cc1465e2dc867ea32b0c8c8b551938bfe116c21a51918e260d2a281c1a9011113fe27f853b0a05463e0158088a31b1c4c28e518b8baa108421181352313028c00b51878852461606891838f36201a8c0c5b10cfd45fe2a585450a2d432e1c9829c858308bc16087bda1961ef28bec385053945ee1918230893300d424c515da2ba43a219cc339073d45e6117827b01cd45de196842b22d645768ae880a88a7174401a84530933126c210448f8932123c2aa450d8a1a15528bac5f1085145ce0bd81b6a2df1a8c8b7483788a618a23ffc863106e16b23c0c7810ffd2146405867110522142874c5f721d101ce316866080e301c40008072a2e30cf411e516f8c5a19fa83ec1ab20f94356128839e8ffb)) (q (ReplayFast.packedGroup 6 0x400a929c05d054549462c785a4a49f1364091524d86ea100a925c13f0631492626a8518a48f13245e7524580ba005a921c66d10a548562d99214a48312a4815523f90de20442cf523d861600dc113485390a61d3a91dc7e90911470630191c086d70f841b58402a473164480d5237a25a097a913c72b0e020b8c913521d87de487291ac60908611f763ee8304a4670c74918c39304f148be1c68278a45b0534801522b8c8a2aea914cb3b03d22a9a913c7ed0ea148961f182a2a4471c043a6522185c61f9a2b0c3ab0ac2487e09581cea43b03748c751e390ae478a40ec81d10f9486e30488629e973c640ec8f4aa43311e42aa521780723d5290ac5b90cb9401e1f08363200d484e01b8222a373018c219511d8352447222dc45b237127860d289e10f6a01c20e9c03102b207140e98554a02b016c80a52118bf208ba907c11d05dd076e02e81daa41b17bc2e2869b0c2d480e0778802a3ef017c8e144e789ce47da411c82306461f82900c5ef0c310a160188ced02b10a0e2e2801d0bde00fc3c8878f20ea1a04846821b1052457411882e307560a0c14291ff8fce1f2413151978b6e465a355c6ab0c5147f6019822487ff0ffc1cf51e38bf618a241bc5d5106d454e2f191529edf00dc7b751db8b2a404a8e9c11701891b3636682eea2db00c48b64313806e17841898226a39300d420f519381e6200a289c513087146162f1803b0849427e04c909e8e871e543a151838fb20afa87ec5ed088e007431ac5c521f9095631a8254a2f317a430c51538076108a87ed0fd00d94546143915ca22311447b850d38bd21a3c8884f758baa11747b84f738072476a7b8c03523a514de244880d0a6d17ce2f991509edf175c18582269e3f0bf478f4f6780c61eea7afc47b1e73173c2074f1f8b9a086a783c4730c6d384e2ff86289c1f0b941a4479d80da436411744b58f3a12d25cbc43d228d278601182fb0435266e21f804f22a521362f082268f33009421f87990435202615f90d30c35201e29c851a900b16bc21a47eb82de048a3f1c055035a02223cfc5d704491e6e83a80468f3341d441e912a8e87210430d46bd8a861692354c055010d0d8617d90ab0fc60d82160c04904fa17bc16045cba0861d3a2d4c5e3044d1676017845f010d166e2f1822489cb09bc11244b780b2464a259c35106960c8c5cb435d827e0efc2bd9002852b1a0414a916b002a47fa17ac5f900a209fc7b342958bf201443409178847f195436341db8532181c11f4007800e3c1a097c3690805034e318809681a3012c8ba82812309033e1728314812709442dd4091a096186a047c123002d011e41e8612800f3dac07c80cf000e46f43cc804b00ae278421d808f0c0245a47ba823b1e7209ec023408f819e001c3cc8057011e2782023c047230610aa047c04b1ed6109c21d84631eda17b421490b5107645ec7b785db1ed617b40258429216a20ec8bd8f6f100e21343ce808f1eb61a6c30984b50b52170423d8f730e8202447b8862d0d4a1972048c2810ce1023e7b582a913361a3c30985c10e423dca003cf6b01f21e647b580cf00ae278421d86bd0c023d7c11d823d07d2001c0478f5b07f2478c300823b052a08f41f4827b1c2a384402586a90e323dd42fa8429100e1e6c3ce8047096e12cc79c869908f60cfc7b7839f0ba218b43a1865c811f11847b08f6b0876172a003c0cf00ae1af4300823d064208ec1f4827b13c211847b08f5f1c2a384c7088e0f0f32012c7b5843b0b3616742e58f5b07f2023c04091e3052a4724402880710121e7c3cd87e5008e034c0688f3903ae07d40ed81ef0006001c0498091067e44741ae839f1e3e0e8409782f509ca1faa8f1cf5b1ed63dc41518693070a100c3138d04811f015c300823d047609ec02591c9100e1e6c02380d11e72023c014808302da005a8e4c04b085217d48f145cb80ae180411d827b00960aa44cd9175100a201c82a879b01a2023c0018029021e480c2e546bd9eda1e6406786bd13c1266e7ad90cd1ee11af6025843b0bda10a4403879b00ae1af4305833d04763ce413d80468d7b3dac21d85ed085242d441d917b100e1e74213805708c63dbc01785db1336433435e8f7111be1a3c04084b50e4e27ec23d91fd09ef13dc212499b9eb6266c7b64f578b6a197204bc09704a9011e02392008f3327843cc8f6308b63db23ccc61113c21e642028f5708c5456623e87869eaf033c02b9056819f3c1c7ab89e1087645648a380cf1eb545667ab89e122b2033c4f08f6b08764722900c1d901a547267ad861d1ed920c624190ac8f333d8c22a8f60819f3c1c7ab87992392278421d8f6b21ca201c3cd880520aa0124900920d021e03e4418800b00aa033a906c43b21ca201c3cd880520aa0124040807f01f2483c067cf3903b2033c001920ca41f03e40d48f1f0046483636085cb0906480c7b7808f04ea034413d82d88b97103c2e5871f1ee548062308f60a39327843cc915988b63d8a3ccc7991e0d3d961f6839e8f331e644f08f6b1eca118a7b4c40105bd3d9621d802f1eae3db47b18f650092439407c8807216a1e6c41d917b1ede3da48e48f3903b2043c8ac808f019d472602a81ad10613da67ab90e5216a20ec0248f6d1ebe18647b485c10e2e3dca8e0c8730e2945ee2df86950c251e667ab87991e0d4166026917a8f33) (ReplayFast.packedGroup 6 0x36e4758932f00164122271d08d216e10a20d2c5ed1d76071434881a5268643c40628019006a00cc12b8e070b8a1e6a0d2c5ed008a43e48d341899d7607147508e95092e4cbc99280c5003200cc73e82571c16469c83c908c81a307240e281c710ba396406892e11d4217a43488635234e170c41e884120aa1e54208806d00e2138c01e8041032a37bc0c4833b1cd606948b18dca8c6b3aec0e481cb1cfa00d400b92c9007a18d29a3c257018d4d1613b8f6aa687125c24d8e8081a33aec0e481cb0032000c00f801d26864b240689245267d4b262a981c50a9215042a781cb1c1a4b2473e5343838a072c74692c91c314cfe0e281cb1b464b246cb4e599d7607140e58e59219f00649a14d6d820e412242ecebb038a072c99f80430bde35b47268e5f10ba367486788032687007c00e8e491bfe4b2624d8277018d433e021800b00321e726b6d33f008606ec8678d6d2686002c00c803300da386414192c8a687433c6b680431d7606ec0e281cb2686125c99780c7020e09dc6db8e19003a0a0c0365343a19e3a840338ebb038a072c758869b21fa386413b80c726832ecc24d8466a19f17bc02190cea67f3aec7108e2b1c7a1a4487e91711bf91d4e3a9933d872a153c3a086d4a67711ec99cc5c3081d1d4e31687530d4a19f2984cd9722ea386272cd3091c9a396472f85e910054cde22892dc9c6f38dc71e91a71c4d4cc62289330a66b18b430286a70cfd4cc62499076a4a70d9c1b9818ca2e300cc998423987320e3c11c925322e14cae01d932a8f031a3c69246e18f021b82999c6b90c024bf2998c5dd04ee0892997c49721e147b614391ed15d14cb635c85d10cc1384e35c85d11c2539962a4815d0a9e14841c78399053a36747268e211cbe3994143850718f14cae138927ea65301e400b50a584fa076456145f78bee4292993c44d17654c9601a849521e14c8e2208428a64304440148086a63f110c5d9531d80ee005a98dc1c90396019400b531988ca2eca86bc5cf004a435a98bc04300d94c5618584fca6274c4c5428a1f03e625e2989d311162e07a44ed531183fe07b44ca52c580be4b12987ca9503da2ca2966c5bf0c2d35e66bc92cd1d014c367288eb10be638ba985c569076a1cf2984ce59088e3932465c8cb126942260329088a60f45c428d48cb9166081c0f688caa60b07b446d47bd84fe1ef42f951ad8bf646b2981cac3260307b451752ff868a0c8c5b552fd8ba218a297dce851d6e10fc74c52d78bb600bc22f92d6a5f337f413e8d96a5ef09f45b952ef87320e3c97752f580da1e4482a92f4a593154c1cc8549071e15042a781cb038e0a7c96452f5881e4bce2d38802a5e33a142258ea88e3b17441ca854f0c5a16ec391871d0da94bbe14f92c4a5d74bac97688f3055e24ea976c2ab056623ea975c8ed121e0ae44824f0380923c0a974c2a3047535fe74c84411d0935e66bc844d089e3a026bccd7f089235e2973c44d1d094b9601f8daea5c7119c5d952e18bda200a966d2cd228543f602290fca30f012c8c352df807244c296ec5db25ad4b6e2e185c51c9200ec6ff52d98bd6186296bc49308414b5621e8bb2a5a71adc3144b7b864a2dea0ccc6890c2901ae020819900d54b4674c84451d514b3e3fe806ca283072c0e3829901d9380e19d91409bbf07240e38195034a06647018ddf06760622966d1a100d94b2e02185f2a59303b46dc52c7a58e0a0413e8e3ca58f154c2a485410a9e366413f8db8a58b072c0e380ec8f3b072c0e380ed209209ec077879ca1b34364036479b8f364232961d08d258341d441e8614a57f07240e580169f9b083c7e652bd8bb6176427c52bb80624a6295cc207041a22020c2c17f030a005a3bfc5830e5606f42af877ea56f1b9c37985ba830f0fac2ca818703c54ad62c085831a2d4ace23684650bfe10e2958c3eb02e6077a957c59502ea0782956c59502ea078a1bdc3eb0306077a133c54b0a8a146a130c26706f609827edc8ab03de230a7e6c20503f2286a77acfcd1dea11047ed40738d4e01ca955c5af0b6a199436350c18ac61b7c39f90c1254d4aa63178478a54f134c27652998afa4a62952c13f06354a8e1d282ab25454a6e2f0822888fb15f494d42a58a6611f427542a1854a0e3415048218ab648fc41052a38486098a950c14109f54a7e0bc81b6a53b15c4811529b827e4a661e390029073090c1568838a017162c1ef870120154a5e15782430c86098a938d27110d54a56336929387be162c3a752918cd240aa947c3e30596100a946c63f25171294429527f8bba089293dc3e324fd1eae1d885610dbe1eac438927aa513159c39e51ff848647fa943c2af2485402e0b2875120160772942c7e70f92097a11bc061046d0be617c81cea5071224297859ea50317842ee8744a4ff0b2c81f527d84860abc131527b8c8a159c39f52798ace208293bc3c703a949d638d851ca4e71b7c3ee5271903213b288fc233223d192e328864b0b7549be1e9874c825f0f84097526d875e1b7c39d523b903a142a42ac8530d3e14bc91d8854a4d719b48155269897e15b42d25265815a4992933c66d0e9d49960508016a4c71e1c40c847d09d149862ed8422a4bf40d439d525d87f6409439e485f90be1d3292dc14709f949662b890030062029409880168fbb0ebc3ee873aa4af177c21052558ae2))) (q (q (ReplayFast.packedGroup 6 0xe3c0688601017601cc97440f38f221e3c83a90b50852169c2f882191c3101ce0058067006a01cc0799049020e4c620ddc20703f625aa0c4c1ef12e903ce01a8d7e817701ac06886011d76174431686a301764372068c0d100e63aec03585d10376002c01a8e271c56110400c8e3d25de17c48c98d9881a301cc005803500d63aec11580431afe03440c492ef258e03cc3c786810be608bc2fc8ea081e7006403680f31b5d062635b85d10c5a0622068c03500e635fc75d806b0ba2019c0688465235906ee31686a3031317ec2dd80bb8176038e876933c81a308ac00c800b25de03446d382f51b6d034602180f300da1e3c34090b50be64394750407380d63aec03980d10bfe00d4742803525e2010c01980191d76038c3c8878f20aa1a042f98ea901fe06242078e111d8211ec86b8257233106260198ebb0b4e173c1178e1904f60622071c0e300d906262e8862d0d4616ec3a980bb8cba02ec32f407380d6002c839807301c703fc754407380d600cc0398e33006a06240718e851c2239bc2e789e081c7153c00585ff1d761524071418980623742071d1690e3a08e428d905681a317fc35b845725f901ce005919f00d73aec035843b09324b9c75b406b9d6e3aec0e281cb01a206240358019003e00749a180e3018e18d49a2406b8312034475d8073037601ac3c1931b006a3a12035c0d1031201cc0dd8283263600d401880331c923a34348806b01de03cc8248da2850703440c4807303763aec0e481cb050641ec31a8f6b1d62394471785c50c390a0e7248e270822010c7248da301e60a0c03646358bb64442141ce49258e1e020ddcebb268606ec0e281cb001600f4032805f018e43c43ce827701de4cdc703806d1ad6389c1418da280e706240688ebb073207141c781cb080a01cc31a800b007a017c14e879d092e4cd499780c701de095c13b806d21ae37fc97c87808f3b39444048e2e8c6b01cc0c480d11d7618d43c1c79d1c5e010c3c1479d87320e3c99a8d6d05391e0e3dc85ef0f061e74404cdab01e6436441447839d760e641c787828f733aec1cc838f1c42394402185ef0f074cd43ce829c8c6b01cc2e184050312395420892c70c6a00fc3c080f300d91e063c787950d0221048ae8e368c6b366431a861d80864082208c0670196412431a80ef020e17a43488e2f008635e2039c18901a2019498d803100e603bc30e80f3082241246c7461d81de019482480f11b39104620880ef263600cc03285c301e618d43dc85e90d2220f4420907120ea1e5430e806f20924b92208c06522821042353c0f31b5510466d780f31ca901ce068931b006600c430685c303123aec20880731b82373c8d38dd70d4e4b648768dda80e7034498d80310066170c20880650312019c75d81c50f021e4482a90751bde139c3c1914100e63dac846825723a501ce75d8e111d8a42342ec825700e51e0e0328399071e1e0c15190888f731e0c31a91a71b391e0e0658635234e35b47284781834201c231ac5530a9215042a78db91ada3ac2208c00b107a210482a90750f2a10440388dd10c3b18746ef406b838e381c6e385c51d1a17a430b883d108241d43ca90ab00e201ac73381951c0637aa30ec129043506260c48035093e019c0d2c46d176506260d280d11d7607240e5931b031211ec24d86350f06187403687910f1e41543408781215a389c414801700be4cfa3c1c1a5031218d4068931b0f061ee231acebb038a072c07780ff017e18d482687808f73187403647839d76126c23d87910f2a41544208781215a4834713461d8392072c271418981a206940e481c50396031c878825701de062484687b90f2a01b4271c03d002d062687880ef1d76072c0e280c704ee4c6c6ff8dfd0d36010c2f7806d0f1e1e543408841105245748a18188834b034475d81c50396006400f801d09c64c6c07f869b01c6126c063825704ee37f430e880903134cfc13d92c481c745c470340d180ce3aec068818901c6006400f801d034a127c9a081c50396031c13b885d1c0d069675d81c503964d0c06382771c21038e75d81c50396038c3c18dcb01de030499780bf1bde095c13b8801034a3daa6e5c78301c64b846e54def88f64ce49a14dcb9d7607140e58e95092e4cbc08380c71b4e095c13b803f1c1601b43da908c8f071e0c24f80671d76217623584988f07127c03392e281c73aec0058035006621743c1847b015e038c82a93391cfa4d0c70380ff0d3643f242ec0330016154c2a485410a9e095c05680e320ea423470680fd25c1038e07187912345038e0e581c7008a010c01f8e2b1b4e0a640714783838a031407792e11d31062675d81c503963934022818909c601b43c8879520aa41d442086350f02031c96d912a8f0311ec24b849b1ca242b472446359d76095c13b908d1bfd138e0e281cb219d06260228ebb038a072c07781890032007c060849b1c9106260778ebb038a072c0c480c1265e02fc23d849b1ca2095c13b8e49215a37fc40081a58f0642320c4c0ef0bda07140198dff034a00d472492db0bda11ec8af840e81a3019c75d80d101de06247268e5f008a18d400c84e28c6b397c0e281cb01824cbc05f849b1ca2119c32a878089c717b475d81c500664b6c6ff90d31ca2125c0d2c0c504ae138a0c4c0ef1d76154c2a485410a9e03cc07f8189034a) (ReplayFast.packedGroup 6 0x377e38590949bb70b9c00b4d6d8ae6104c6b684f89baf15ec1df80b920061d2c0538dd1826e005a6e3c29f1b8e0a8a6e7c24f054d372e01a846c9b833704801479f80661e7a6e3c05d0479370601880c29b73400c01891089b6f0ba41cf4daf83c6404c6d5c05b01cd369e01a84249b4700540c74d9d892e133a6ccc4130939365e2cb83f30ea9364e33c85ba8d4715dc3514d8f8c8a098a6c0c3eb073d35fe3e692a289cb00cc272442b877e10aa6bcc63f095240346b54d6d8a9612726b5c63f25112e5e0a384fe93c3104c27f42358b761c2411a834692d71b643ff47098e121c442dd48e3877e400a42ec3bd0592087c12482788ce719cc33a85ba8f330f74943441188861042293c5ef25990a9629382a48b9f173c3cc483787ba499a414c581205d12d62f484b4885307c421448278b824b62409c2b125d9202602293229007135495047c1841e4ae23dcc3bf24951e760219150838301248b341198382046232dc3d90cb513de02c84f68f27014490847918ac649b23c7c5ff106d139e01184e68a271814289478380aa4472215c5772459013e027842a8f030f948c74753a06a42ba2f8c68d0be20a0431586708e97071c40943098776075208ec3090239138e2ef84e28b3700ec2cd471d88c245da21bc065086d1b3601d91268d6f0f9495646a7a576030a351d003012a417a32dc5872445196637884fc8a630f0c92c432ba0121d3c3a5853106561f9a327c3d30cda0acc42946358a72150c316c6f124b518760b983eb0689169e14f82a3012a49121bec3bd24620c5a19ac3f323650cce19a837d0665154e00e85c52059047608e86cc8a9f010c8ae44f788b24c82271c03909ed12d62df88268927015408d81a9031d115e31684538c0a19ea214c1e903ea22ca208c05121a50a6600584348507124c331415f89261972076c05b01d9038e5d180d1947601ce0f68acc80d701ac6c0807302060e3c1cc80d100ae0a7472a8daf25ee38ca068c029257d01ce01492bf00e610ec0148ebb0a92153c02c805700f2014c02a851901a20a64878845309360a0c00340d1871e0e6414e81c711aa221445d88e302be379c6f1827d1b2501ce0148ebb038a15242a781cb01a202fc229849904ae01cc95f803d00b2015c02980550a32001c14192fb0bf617f40718e651be50a0e0e581c5017e095c878847b1d76114c1418239085101ce75d80290932115c03980868473173c11c4073805243c475d81cb038a02fc327825708a601cc068803d00b2015c02992fb0822038c1414457805243c475d81cb038a02fc32c80730c51114e0e281cb04ee02fa214ce7d1c4e451c6d14239804a08e2141cdff1c92009414140fb850231f2071c0fb1d7607140e580bf04ee038a07dc5530a9215042a78e3d1d1a3ac47508b971b71038e9638399071e0a7c48480e3085202ec3d986810be64c3407d8d9888533a0407d8da281c73dac07d8d9681a3044499740bb804a173c10c4073838a072c05f8655018101ae75d806b00e602ec0718d7f01a24b4214cc0ef265d038e05d843b1d76126407192f081e70cb462840e3817610ec75d806b0bfe174496940bb80d6038c05d8457176502ee75d806b00e6038c06880f31cfa3aec0e281cb092e4cbc08380c701de369c13b803f0176382a071c0f31caa01cc75d81c903960a6474a80ff085245c4705801d01c63a8434984531cfa138c05d44539d7607240e281cb0936005c063803d00ba095c0368da70f260a048c140e3853203cc75d806b085218042e8862d0d46038c0338405263110a675d9171053203cc71580431caa3a5407f80731d7601ac2e88e0b003a01b43c786810be63a8431686a30bf602ec071ce7d0936197407185ba88230e641c790b081770074036879120aa07140e590d701763ce214cc0730392072c00b806b1d76114c039931b1caa0e641c7803d00be0a742089171053110462ff916e8533196c20882991d024c3400f90d8882307140e58e191d1a007486b806d04ae1e4406390551ebd0a660e281cb0d260a6412b80c708f610442f984b50f8110466fe8e27003a4b3c79c42998f7a37f486b8e2681e703cc00e8e1122e23aea079c04500e601ac75d81c503960a6407980d1092e4cbc08380c701de095c13b806d0f1e42d498490d71b4645d474640f38532011472a80731d7610448b884290cb601b43c790b526120114036879120aa3aec0e281cb100603cc2f88257018e11ec24d8f391d1910a60e481cb248910461cc838f038e0a7c2088429240603a2214c4110cb6200a14cce551d7601ac2e8862d0d4610a432e865f08f6125c24d825704ee169c75d84970bf61a8c316867f04f618d414c861d0cb703fc35346359d76126c24b847b008a18d407f8e2f2686484481c8f388c6b011403690d70f1e389c34092108b4f01147b58e0701fe4bd2214c06b0bf63aec351862d008a109c03985d107320e3c071842901de01b43c8878f20ea1a0433f827b2422169c86e829c8c3b0114036879120ea4bcc10c45a79d7601cc2148067020e0a642d3825704ee37f410c85cd0e8239022d3cbb3038a072c063849b08c910a60e281cb0182196c05f40e38bf61a8c07144118be217e471e42839d7607140e580c1017e11ec12b82771bfe173c11cc40f209a0862068c45d25b902ee23d934680e73954005806b0732)) (q (ReplayFast.packedGroup 6 0x15644a5531ba63622f29b1d077083a42842ef831a8d4f025435345d38ba6175c18b5361841608144b650a38b06208283dc5d50845217e1e0907a866f0f6442f83369ef73d047e1832d1ef52a5e47f8913055624fa440c55f0ab6156454b4429a14610a42cc90a31106080444f4429885207bc440535f91a207d444e535d840a07e4508535b87824adc3a25359910a07d445d53578e420c729aac37303714d4e1df8ddb1c0e0c6239fc64504861cfa057c0af002d1fae17387eaa6a315742af855b15392a062ae855b129d24c609d8016915b22b44988205150122b6107820711594d3e8f388db040a28d28f3c20f23cd4d269a481fb269b081c508534b8aba157c2ac8ab0a693286c5644deb806237aa919cfd91fce111c7794a1b83de28d20ddc3bd246506260dd8189037626441008a1a837708340dd418983ea06222edc5db0839369e2ed8da6a68f0e9c1d283a914a54d1602c802d010d3d9639782e51ec94d0e492820514e54d060d9830b036d1f062cc87c102b622ac100888ea67f0b9c09981229fb7016c02e90709f9b3f347ed820703f6227a99ec907055623d25b6c4a11041235646a8b6ca67315742ad8cfaa61b0efc0e28ddb073d4c2602c811696db2db49868b5c9f0b0a0413e8f8491ab4c2446a5337850e3e9a99ac8bb15920ac4561532fa646236c992c1f915914c8e0fd820f11754c6e93c88cea61b0ab446d52f98aba156c2ac8d38a1f7166487d930d25f14c6629d8122a61b07d410688c2934b0aac4d252f9910607ec44748d5a5f22352984c2b705622d5a97dc3a5075223f26d1c0111b454be615588d2a5eb004c0058158a5e716240b281dc8f9749f43e58836a2bf457c43d52f1a0ba06e2977c83725db410c6b552e9a0861cf2973c2e3257d4b960bb82330695200e2bb8802970f2e645c3835317514436006910ca5c706b40f140e5801a002c07252e1805a020a90fc3ad243d4b3e94c8131259e4ac290fc565243d2ce668181f716714b7696e820303ee289296eca8b03d62c723fbc7f70cb54b6e1d483530f22409681290baa5b341343fc52d382ca4402968c17900a606da3a8c029036118761ec8750851f187414792b0860b0e8c18252cfa57637ba966c17303694b2613a82daa58b0ea439e46cf8c121b3a23ac54508e94afe12183ab06fd46fe42b91bea5731b2c37b43c5878a0e7a3aac5dd0cb9039e00a801301cd1c36385914e8dab1c343aa415180620542369c6d309ba0bba181c2e30605137e26f86d4a51313ec27e86ed08414a1e176839ea4db005400780c08fbb1b7c2b181290fb91d462c38750a4cf0ebc6b5484990921922926c3e52499496e0b0910086930bac1a452598e022052925c669054d49162ff85baa45b0e7c12ac29704a944061ec87012202196a11dd2b102e608ec30e5223867e0a728e8c5d7044d0a3614691d08e271c4c0bd919121121472371c6ed0dc6364a908c569025649ca906c4d5227116a601d85a8a407014c07351fd801e004c04151d3806600c418a4d938cee364a79cd1931e72030a8e7c6070cf546ce0058152a35b0f048698744a3470c6401b8316a33f0a8c14f805d21dd464e008800b0185460e0149188a3030efc8b35177a02645be8a481b8a2d343b40168314a2cf04fc878473980b2021a12cc2590e71447e2eb85d30635416e209905a8307060c88f45d98bb2197a8b1c0610541457e3c4869ca2bb44b439c50ed862a43b41125151a25a09928a3c5dd0cbd1d463808750846b0b9437786e50469435639990d4a283060c0be8016a257449c030829c9b6f1cc46db5127854646ec14e485b8ae6216a88ec3f31c31443600580e684ab026c12a4dd18af602e40538dd111c537fe3788dfea1e343b48fe8314a1db0c542f08318a1b3018c0c750d78fd2205c242853309d11cfe1d98263225a1cfa6c0c2e51b01434e18b85dd1bc5433e015815289131fbc24450b78af2194c3a2432b87ba1f44195428b87ba19b414550b187ca404a857c573093908ee11d8348a15b1dc416c50958a9a14fc27d485589520ad41ee866d10a93ac681680291d6141ee2be9299061e1d12424c849107d1c1e13783148cfb05dc88f44db8c0e19f2174c4db0e0e1b9417450798e36365a777c43f1ddd41c61728344a0af078c02d9012a09b2194824d0090cb540e688181dea05b00a4041423b8c1608ea813c8770cb540360299102860f0c1c1cf4f5f80aa063a199c7df06653ce6007818e9d8b015c11e4ec19f4e3e8c3448fa49d6300440604ea988761862750c587106d3a661f7902690bb194442e4e9587521cea746c6f11d0b051c18d4e818c72098a1f8c3f10cf20a7c3058d969cfb00d427d4e6f80a6016c0d94e6b82f210bc28e4e67880e121a11dc05d04753996399824d073d397e1de821f0dde0c5a195c32b051139660b891ce9ca3084c36b831a9c9b014c0434e4982d6493a354c6a90369390626a91369c7b072417390269c6f1bbc3934def81c237ba719c21d02860c6a717c213062938ae25d823e9c4f08748794e21a216002c8844e19a02602546d74e118b2e406a705c09b1b5d381e09b8149002d36662b98d989c07166c27f4dff877e443223ac4751b5d37f62d791809be70e4c1c283169bdf037c00b4deb8266005a6f3c1e32062063a174c2e90da91b8637084e69bc70c5c18c80370449) (ReplayFast.packedGroup 6 0xa046d48e2d1be212cc74e85d7064e16ec14e8e4f0bfa09f41a780f31d4d12ce9a280550be637c402b8e2d07220e5c259835106460d145ca4281a68a0654178805500ae0a042598e35104637d2259c5f3087614fc2a693cb1ce2454c046931485030a0475c8327a68a01d402b805308760e6c1c885d70d5a1b0c15384d10ee60b72140d34500ea0e44029854700aa079c02b85f307360e5c2a6829d279e37dc2fe85fb069e14841b982811cc2367c71191ed1bd10a061c88397069e151c0f382811bca4bdc6ca42818502366c6d084b31b750a067398e251c8a38fc283832705023152739d1ed1cee3b4c259c507096537de1c8839b053a151c0f38db31cb638e46fb827d1ce60dbc0ec93349ce737dc71c8391072e4bfc73953cf87220e6c9a2805300ae0a7403a87330e6216ec2eb821f1cb640fc46a534588764c8421d802d011217cc29f854d100a16a43169152a3f33a6c75c8443277d20167438e9b087a3aaa2f9c5f31b0613dc21d88050be6360c8fc897f087617cc6c18eb526894cc613f8b76a3f34d149228e891d6b166c05a9076909349142f18eb31c724f3c2cd45f3a792201421d844f1d6a109c743859b0bc64f0c83b82571d66179c302847b10923b0c9e185e70bc617cc30a81990d0e1a448fc8e7ba6563af22f9c04320ee11ec2cd8257107a20ec42386810be618ac34486488be7109c73d8eaf265617ca73dd3311d79212673d8e3f0c561a2442481989d6b2014213843b1d0e16a48a986f11d6920169e4844d100a10ec22493d51b054f166c48d7307360e4414f93c51ae94f5639887330b761814759802d268a089412b80ef1d563b0c08581151b62395c71a93d18d2201243de4805a792113421d880500b2360a9e4ceb9248b175c92253c584fe2daa9bfc7330e5e18149e886b30cf5455e41f87d907f20b0a8a3c01f10613ace399873126fd191e423896b0c8d186e399872d04ee451a0afc7330e5a455c30d8687234247e48478eb302be3b3a8fcc7330e5a39740af8e52a3431a6c3478e60a1f3011487c4ed1887e139a74bd3c31d2e170475a8e63089e47e274bce97089e185c34d93c49d2f394c74b86051d6636b634886148be7394c8b285f31d663a5c8fb8dac9d6b16fc2e08ed11d6a4cc475251118e661cbc9e4480b8c2e468498b47c59c72010c72d8ecd0be61f1440585e32222439474e53d38c0a3a729e8c73307360e44397860523ee0a7434253cf84ae4f0c2f180431cb61814766827722223b2c75692dd8d1a03fc3de52458e661cc492246bf806609bc082910884e31afc1384dfb880a37ec3448ebc9cf738c47148e2d266238ea138c7330e5a09c26fdce9b1d0e3b0c30293c284e309c48a341998b7e066258eceb9088e360a545c7011cf639141918dfa944b360c74d84411d0d25fe74384491d55232e7e692dd119506260c4897f144a07cc0f48a8a944b2c740ff8a24a79b4f3422184491cfd4f3674b843f1d054f2e74d843f1d0d4f263028684a78f06a488753c58d1e393c3028e60a7871ccc39885e30b75481e13d868490eb1ccc39888750b76179c3029207211e3a3a7accecf234e3a2a43ac5dd0bc221d42f78e3b1c861a5c7ac487590ea47ec76853c18bda17bc71653bf9d7a4b5c75553bd9c6a395c8b28db0a777170c2e08e90a773454c25c9184a76f17e40e0868301754ed602890d0a767096c10c53b1809209f4868532fa65e2594322894ca65f190c320894ea1a317bc86852238726488a59cc59107ca078a472d32f16722392281c0550056140a3dac7b51e3d4ebe12d8c2ca75b1a4c3de47e18fc245aa9d5c26f0b351e7e137879ea1c717e4871466b8cd61de29d4c87710ce4c2a2a5c54b0a7a13e29d3cc350c8a34da9d2c205144d25169d28945094225329d2c4ad094e34824a0c4ab096225028d9c01323654e8e51e93a1840a23825b3c64316cd1d4e1d182b90c821d4a9cfc56b20214af6006800b00fe4bc28d2d2bd0cba1ccc8d2525b85c6496a9cec3ef0b2e48249cdc1e302d637ba9bdc6eb26f54e6615c83faa72f0d4c1fd53958abe22ba783c64d1e0d1fb639582430fda20da938c7910dbe49c29c9c3df03b94a862bb92a0843b0e9c10e52f387ae4bca8c1c10f2305392609a8e4889bf0bb426f451380c6144a14ac05b0529489e1ec922689670574259539187b231329c6cf1b130e08045085337a71a031a498c6f1082e24c427e4f8587a60f3c1e68c5a9ef33bb42248ef89e3707bc0fa896c9e133de47848f1b04fe3c327bccf85266e3de29c7c3b30e754e3600a8152a31b05ec8c64e03828e1bc47018e8ca717160c2c28ad2a71349e4524421d87620872582cb050cb62c8a746c3731d191fae008800b018d04ce09987eaa70f160c2c2858116994e162c1858511a14e0e93c88f2a7030fd41cf537f8c1a16ea9bec0350841369e24d8da6a6df0cf428b425384a618da9b6d36d1dda4dbc77c537b87821d129bcc38b07020c5a9bbc13f037148c600a800f0185389e1de8e2704f143b62be8744a1cf0edc873421d876a304a09dc00f05ce04ec87640c18182087491891d2885316642145375889a3f2a6c0c1c71b014dce13b92a4a6e3381c801536da6da3f442208fdca6df10fc778536d888e11347e4536b8ab6156467a53698bba19923f5c4dd0fd54d9e93c8a60a1934d7486453658ab6)))) (q (q (q (ReplayFast.packedGroup 6 0x3cc25a864710790896016803f0d1619a431c849f0cb208941378e4b0d8e089e2418d2e818320f48bd403f807e3aac060802301e61ccc39885a71cfe3a742e385d7044e3dbc19e8dcd1d4a139c3fd85bb0bce17ec2fe8ea31d4e18ac3648778844f008c2f985d701e61ccc39885bb1cda0e441cb85fd0c023a9c1138e2c8b4f4f2401fc023007e3a6a023c04321a100fe01f8eab0e661cbc76186050d5e19ea01fc03f1cae011c76385e109c9011e75580c10d1217a4023862b0b7e1cb42d386c517b1169e36b854d0a7e13e43628896808f17a434485bf01e6011a19ec7310e5a0cf201fceab061613dc01f8e868a9f09fc2a7403f81e6469c41d884b1d560c2c2f480c10d1218ac01f8671062709ec13f90891ae500fe0798eab234e007c334830b10821e5401f80fd11bd00fe154839b072203bc083931700da0a8c01f90891b350c2e0118e9a8183008c0608223a2e23a7a10fc7fd262d03069228eb90e661cc406086050b76177475e4181a0ce4dfa060c0c1061606041898e5d0446412c10f4313862614068b88ece862703cc8d3883d20aa3af410fc0f324fe087c00c933a861703cc1cd83911d163a3c72585dd1d6638a414f827f10d22dbc02184591af50606079818104463d642ee8eb310e9088e2e180f322f239820c0c181044345c472e41819d86060430d8ebc83031cc40c086090c963af20c0c83b0d02088c1cd854707221534844860d20a6019475982210872169c0c0851a84471aec71d84f704fe153c6c3421f8e661cb49b44191820640b2062c7330e5a1d5201bcd2f1a3e18842dd40238046196407981911d06087c6e4831310b23a242f693bb22e23a2c34a8617107620fc85a87d9006e392c08080c5247a0c2c2d7921304ae0afc13d822285871a147474223a1ca46d48458e28818b392c1c483910e5a0b0c7344037832245c4745821f1b9200dc011865904de0314111421f8322087c8b88e8a843f049401181911d06196407987330e621cb4397863910b23a242f685bf0d2a185c41d861317762ec45dc864516be09bc363821f10c2437474984db1c51087e079853f0e5a15342f0821f0a0212ec748461390b2184a26dd0b50d0245ac87186fd0e021de45ee863d178d119e8b88ebc8447008c32c842701e61cb4272826f0bae119c5dd8bb10c8a2d7a0c8c4db0d6503160878223032204fc06246b380463aaa161c40307f22eb45d086450585136e01186590e661cb426d84830d66175c49c86b50cb924e62eb80f30e661cc42728e5d0b7618042fd8e3b10130bd476746b38d86184e011842708c5136e011865901e62ec421387330e62118c2eb84b2867b1784189830d212a1bda011c0f30046136c30989391d0e39c476485c10bda47ec41e883b20aa1a0485a8ed11012374c6c186b31c6a0cf44cd8df4912f25ac5ea46b380a2416483290e31bea0c84282849284e31acc13846138046184a404c5ed1011218685a87330e6216ec30590e51c51184e76487171d8d183e0fc889a89b7008c38d8ec889772eec5da86df16fd0a468fe81568047216421380230d0e12ec26d8eb9052211a226dc0230d0e17d442c80f31d723a1c2e184db1bea455402744db9d0e008c34388591d7212ec0798547084e1be42a685170bea1cbc8a18bbd176e20ec380868122d62e4419d8e348977008c34385f50df2216421380f30a8e15347438eb90a2e39c42e184db0c2638d441e883b20aa42d40278df500c212ec75c86870c2620f43978bbd176e1bec3ff86bb0d5e3af43158ec2897703cc1cd83890a8e0e4429f84bb098e130c23492e1005a06a48018dd309ce3b1c2f0884d044a1dc435d86c51196389c809402380461b0a113c3472165008e0118859084e03cc3978eb91d0e3b0c234802d0c1e023476386c910ae48f41138dd305e21b82307c5c301e61ccc3978e7109b6473c71a44db80a22182148c02d1d0e170c2fa80f30a7e153404684f91d8e184c41e883b20aa42d4768804f1ba637d418593c684e31ccc397829109b503061388ebc804724e437c866910b2109c44b860f0bea03cc2a3854d1d0e145c2e1802322e23af43448613107a20ec82a90b5009e37d4030833b20fa374c27387211d8d008e8b886f910b21c9c07989391d7a12d441d90b522ea36c441e90551d0e170c44b85af0e620e2429f872d072e0c4c6e9909500461bdc207847b21e20254083826f2006030249cc8591d7122ce08a808a912f17d442c80f31d723a1c2e188050bba178475e8ec70d1218ac36490050c2521662f986c2900b1ccc39885ba8d8703cc5d945f38bae1ccc39884b38c4616ea079c4b30be64f0c2fe86010b520bc421d915301e613447b78ec91b061ab67388e35034e21622f9c0f30be62892355c5fb0d5519662a8853f22e21272290ce9b1b06111475544d18a7e153432c44b3896603cc2f98b1d1d3912ce2f980f3064f360c140c4471d35056e0ad87c1112e24e40ff88b281e717cc01680f323a216a414093cb1d390a0607985a9005a47441c8934500a6151c02a81e700ae0c9c25982811bd912ce21f8eb8864f03cc016826f044503ce2f980f3064e4eac40243279cae4d1402b8e3500a636c49a283910736014c02b829d25ed03ce21d80f30222022a140c39107360a747148da5214a392a079c391268a014c02a80570be61ccc1cd8731072e) (ReplayFast.packedGroup 6 0x1a8a033c0811765011e2528d1e808b12842558d2e807f2b3401f80451e8e076478a404588863d2a01fcf4903b23c5a011d0510b3d007e0118eab003e16a401f86f1008a007a01fc01f0b52166c01f85e3247a14fc2a684fd2772454c8c284bd017a0dc41b9815a807f007c01f8045892a461201fc01f2756007c9e180450c16180c01f845d08be03cc02387c51b09011e00f803f08be4f0c022860b0c0611442f385e301e6011c0af883b0d02019c7168ea32596393a033c01f2786179c07990f8808f03ec6be4045803e00fc22e8046807f007c2f18f708047007c011806d007e16a4396872f072e019c5e580451bfe2f445e98b9514764ea432d4045803e4f0c388804480cf007c9e1870f008b008c03680670c22011c00f402380da011400f85e30a7e1534046802280db019c308801f0b36178c399873122a646149d5806d21ba020a036c01f230a4eac8a980670c22166c0368083a34238ac5e7406d803e46149d585e3008a147c033803f278616a42cd80f30a8e1cbc2a686030a2e3a6c75e8e571c6a3b2432a869b00a22f5c8198bdb0e0239c41b38b9a80cf011400f86c308c23ae2022c03f003e0114033806d04464914424932b1d9501b6022803f0446007c9d5801f0bc63acc71a801f278618148d085a900ce178c04185470a7e1ccc2a8839d0d9e03041868045007e127c2f380f300860244036879510823a5a060c045003e4f0c2f187330aa20e742a383910a7e0e5c06080f51afa35dc75986cf0c0a35cc1a38d8d064a4f1207ac0c1008a007c2cd82572786178c07987330e62020c07a86010c1a437474e8e4f1cda3a8c8d09157211d03d60608083008a007c2cd8257278603d44248e9d1c9e38b42fd8043275a3a8a07ac0c10106011401f9171003e166c12b93c31d3e397471d86051bf6010c3de8ece818300fc73d801e808b007c9d58427093e007c9e185e30e661cc4022860121ba11ac00f859b093e41dc11f80f3018246845dc40c1807e0302033c03f22e2361a022c045007e019c34d86930a02007c07a93c280cf00fc1104045807e088400f93c3008a00fc03380f58bf60302033c067007e007c2f1859b01e61ccc39882f51d9e3b3425990770caa2ee2022c04501e903ee6ba8d7305ea362207ac03f01e6019c8b888091cb9020e01f80ff0441019e01f8082808b00fc0338045010745c471d4045803e01149e18603007e024472b80f301fe020c98b4091803e178c079801b22e23ffc6ea9033247a39d2041c0f30e85019e00f93c30c0616a40798d731b1a01448198d77061a362c9058826807f127c00f93c30bc618e401f8083012203d46c2869501f6019c6be40fb9aea0e6c1c88eb30c0a35cc3638d89053e4cc2033c01f0b3618e404180f30bc64f0c01f809101ea361434a85bf01f602542f3872d0e5e109c10f8d7300ce4ed4301861704f6363441d882509b635c405a8daa843f109c048803f01ea361434a801f0c72020c24f85e301e61ccc39890dd0d8e11ac69240fb9aea361424f873307361cc41c88d6f276235cc86e86c71b120a8c07d40f5803e166c04185a90a7e153410f80b5014203d483b421f9cae040446f40f580ee24c48c240c59bd6048a048c01f0b36020c01f93c30bce16a40798611248a17ec300809100ce118438e9153016a022c0a384d080cf35f46ba8d891ae618ac13f885121c9011e84185a8807f18e400f803f2756127c00f93c3008e491430286c6808f007c9e1861f00ce127c079846b176500fe033849f003e166c12b93c3007e020c4248091018a11ac02340c58bf618047618e351cae010c96e40918d321a2c72d85fb1cc1020e9d5801e808f03cc5dc403f8d2a2f3a011d23d09f9007e01f849f0046019c1859245003e11b4833401f88ce0c2c9228023007e03cc041801f0d2a16fc0488e4b1c52010c023902104f644447474091807e119c079802306164914041801f0d2a451c82a883d0a4e21d4711401f9d12396c71c801f0b8e120c07f821f081d020e233830b248a008c01f80f301063a2471c801f0b8e120c021840f10021e5c036830b248a008c01f849f0cb203d435f8db28107119c011803f093e196407987330e5e1a542df80831c52149c023883b04f61a0427286bf0b5e36943ce82c2810703cc0118467007e1a540489146806f17bc07f869b1015008e01f849f0cb2008c07987330e62020c2eb92451cfe08940628e9f090600da062c03f093e196435a80c4844b008c0419245044a393c01f849f0cb21a1c34c80c51d3d08963cf808380463a6c0418466818345c476540838106089475c8e870182016475985e120a6183421c91c70a8e15348d79306818300fc24186950c72127c32c80f3044e030471a85ef0c0a1a542df87330e5e185c41e90551062000490390d0844f3b0c01f84830d2a00fc24f86590d622f0a112c03f093e19640798d7b090611b45d840838106360a060c6c71785020e01f868b0cd218e424f865901e600b475c80c105521b1c11382a90b7e0164345866907360e241c8853f01060a8c6d29089276238a2041c103012a43cc04180170262400a060ceb90bd200fc345862b093e19640798e57018212d441d884b044a1afc6d242258ce209ec14390891c51030611285e11d7200fc24185e90b7e03cc763833d081a4154060433d890617a42df868b0c56)) (q (ReplayFast.packedGroup 6 0x3b1a010c01f1c2a1b0438f87190042175431486011ce23b1c76482fd0d59008600f839707121b0438f83170e6614fc396854d09f206042e88e130cba0084512847b04ae12ec11c8e9083031534360871f0a7e13e400f839707120c5c7388eab1d8e0074396872f05fa173478f84bb171a2e2c5c48b850f66289436c81811d7a3b0c31d866a85033ae4000801f07120e5c140871f062d0a060008eb905020a5472b83f91ce10a561c8838908062df2141c02b00aa046c0c7913d02ad0a0638f827f803e39c470a821985fa3b1a0b4c01f1c8e380417e8e62810b007c0428e051c3a0bfc6df40859bb20bf41808dc4809b2cc41d98ada806f180476240218d6a197a00cc01f1c3e0bec6ee4005961a1904587400180021c9475c4001800a000400c80370e421c6c3528bb305023b2471a81810bd63b0c34887c70a9d00660028001006e00640c087210e3613dc35282a907360e4414f8d731b1a36246c585ef0d220c4c364861516ee20f43ff86bb0c56361a00cc001000a0aa401b8019009a1c843528d8327964f0424f802f25ae00847168e9f0d2e185441d868122ca36a40888495221100869e5802f27820aa471a80210d2e185441d86810f264ef413d805304fd013e00f8e1504b60082026c0c1279500869df93ca8033000400280370e421c6c3528ec91b0615342a385170c3220ec34080191c5a45944278da91be204440148053035a021200cd0b50d020aa40278e35277a37d408581ad0529001601b800520ce0c9c5d940018002395a002c0572641000601b81010eaa1004362871b082217bc5d980050002360a002c5ef0086111c00e844d1d923a6c74381811d8600143ce822f109e36c413d8df5021a016c88140058e5a1efc3409075107608640cc825705063af2000c5470a9a22cc08a8195035a06bc16e82df0a3609ec12b804d0f7e1f0c83a87a10432000400c8005004239346ee8dbd1b2207641968168809b1e4c117804d239a37c2208c0370e361c945d985470a9a38d421b8b1d08223a6a21bc057116604540d6859d086e4f2a3aac7210d4900de5d987251d723aac01b8e570886181c4bf8e9b005e01643a1c10f010d1c4695f87f28d4b007c2e285c11c39186690086190bd63912303cd83089e3aaa208d1af0821177672d8e530886393a01bc037093217722f2c72109f9177601b81010552030424e8b608b8f38e471684431c61127612d8ebc890714fc2a691de887b1c6c28d44378a8e15348de84118a3610da13fc5470722040c13f4101803e385207fc5dd1d5d03061c484990b4d00de3928eb91d5610f4033803681230254018901480cf11245d940378d36007c70485c50122095c0338e29018235ec227801d006d0306714801f1c1217141c4853f005225fc9d88da500a6040c0429123035e400a033c0c11af600a402b9189011225fc03340c1803e382434d80ff21fa1c42048c01f1c12171434d80911af6113c07f801d006e43f43888e288123007c0608e090b8a1a6c01481011d1e024471484111cfe016404380ef02064f446d2409180520e5c2a6809100ae46243f1812324c90406014854d0d4a444c0808607210e024402b9189014247a213fc08525c6442a080ce29003e38242e282a907360e4413d829d23ee39fc9e693b481831a6c0608d7b16be4f34080827f0d4a2d9213fd0671d1e0aa41cd83911c520a7c13f93d111da040c6d240c1803e3824227801d1836423435290751d1e20f42f480c0887b1c9421e8e8912fe007c7048e8b04b60e6c154838904f22d7a21ec53f0aa212741548725003e3af42e387210bca1d0c21e869709063dac2ee80252585120e21e801f08921d5470a443d803e0e6c154838904f21ccc3988e171d5a096c2418699182e308c21e86c727a616ea3a1c7330e621d0a3aac6970b8e009412d879a8e87179c2dd4711a0ce39fa2fbc01d0bed1b3e5b58b5b04fe1b3a37ecd5518f219b46a846cf803e386c12d8ece8d87177c75946bf85fa2dfa359c11f20621a161c090028d070e4c1c28314815f028c057467b815633b2023c00f227d011602280471a4119c623d84a12315196606e92b08cab2064407464b84920b1c151464789560c2c41b463d8b2a0702310c2b507ba490a30fc583106d186e1b792a48c2f0f743f646138c821e622fec55d0be748fc04142cd87c60b34201412f877604ba2f0c6430f31177600f8f6b04b6394a2d3c39b0b4d175e2b184d3025249c22dfc811214d070606e81c08b574ba494945a7803e09e211fc2c5047d149e1dd84028a3f03749044511928a12944a04501888e3baa273c80d105d13961f581731c1d136e3788b9689a30bbc916433d876e0cf225ac3f3255912ce6b5863f10da2034243446786ea06e222ec375081911461f98dae884f0ea492f440f875e40d43c8440d810206e219ec2e506c60c62186c58324dd0c2e84d859e81eb03d47cb42f58b1a1462161c3e523b50a1e1b790e6847f0f8c86342278b924eca0afc15f21d1089612d93b684470fbc95642218a72400a10fc7170a2d07061f7901282bf1a0c78f415b889a3bba07ec2cb200d03ee0148dca81eb3eac2838f3c81e716bc2da866081e307042d586488123015c288404180820242060c5c50c2d024600e819f00dd023604680fd01ee3b52046cf0d01e23b8a041c3b30c82157439e406d8776) (ReplayFast.packedGroup 6 0x15962b2812b09d91d161e390ec8d5f003c005818e8ca300b48db45a78d5e1dda2a7c1c924c9038e1f482c704920a7411987450b4e49940e4839f077202b4050854f0ca2038a3aac125039d19468a091f48c97192c50893111591192e0f481f31469169e1f482c704920a74325872f0e621ccc2d390dd0ca2215a3a2c2eb24c919c604081b6846b0d9c11a40458ce20112224c1c71d31056e224815a8e870e2c911471386aa496a2e2c36d0b8917062ba85c0868b003c1a244918b164e4a05dc4910175169e1c485a68e1b11648e246cfa0ae379a365cda31e7108d61f482348d93161c91346c5877e4dc2361c3b31b1d1afe21591c886b7210c1ad9208878b1cb41e246bb898a43da35ac2e325a50c161a982e306091ab637590368c43160c31046a989c24862344c36d0e2519ae8af92928c771644934462f85c61f72315c55d1d2918662c1874e86571cac121866d065518562ae938e8c0f0b8c30b46038f5215822f6c4c50ccd17a67958f3505fa3c822f3c5e71dce068c76b45e7834e06847944197832e066c0d08f1c832f3b5c0cb8eda8bbb069c0cd8f408bb3101c25945cf8712400a2e3c15d220117160bd91908b831ba4808445588aa145a2cec5930e19153e1f48249038a0f0c1cf82eb014a02dc00b4533928612b625684ab12b1148699788f511f618fc47e451593f612c4449450393f612944f644f789622cea279cdef0545136e26d90771d190d7e008800b06bd12ee172836506311276242853309d5120e1f7918e88a30944783443787de03740ef44118b2e1142200c3ef05290d8615590ba86bf164472c80d903c10d6e06a9014865b0eec2b8832d20050d3680990570d450d1600a801326a50cb659c80910f010c9e1b981b4862713f496f84f8852b16448c7901503c509fe2c780ea84e301fc9944239876e4a3a118c56f0b220f1c80192bb231e078c04a90148433017c21942178d9613cc37b419989a61604284416982da05dc05740ff806a369c21285df0e8902ee317809908f1022e21a85b508f1021616782a080a30d9c83f404f89a600862b19270803300bc20f40058bd617a4769400197660014010808b0002008400280190dae007c2e08e150432419c3088e9b0bda2c7422191f91d56013c83a883d0c2a066434b8ec304e2395a027ce9b0886184458e801f1c2a085c0278084803339c400c8d831d8e0144045d067279502168c18e5680a3007c70a85c50c221ccc39885df1ee63acc86e85bb1ba647e476185e721561a249604019888e11347638e9b0d863a1a002c021000200145d986071c6a39c400c8d83089a3b1c74385df1ee100666c1801f072e0e2436b8317088e385474d801d04323c7c11c87b30a2a1a0482c8df4800b001400c86c5000200845d9897f005e01442818f730e86007c2a3854d00b2014c28c827f000d0146017810f0d52022a00cc001003e008400280190a060e441c484030d0e01440428e7107f238047118dc30b8a17bc96090aa810b007c1cb8389062a0e445c78b7d068e1c5c0424051871214fc801801f072e000418a839108061cb43978051175a2ebc5be8a35010a0ebc2b486d70e761dbc4328ba920124d24100865b134e4ab45d3405186420e2429f9003003e0e5c18a8391080639c41a98a310ede081c5c3401987220e242018547072e0d140f180191ce238d41918df480332e3c56381fb0ede2e62002c0210002007c1c48391072e001402880bb018200645dc823116be1c5c18b8b7f02d20ae42018b9e80330e441cb8051068a151c2a680190e2e03fc140d21b0a3103fe1cb802f01820e441a287330e621cb4397834d0e2a16bc30184210cbe12541cd8391053e39c41cb8345003e18442e385dd0d9e0c8c13f8de080331844393854d0a8e146c01780c10c22007c39983890e5a0e5c7b985d9062a120c8e68e71003212542ee80ff093a453200cc72f16b62da45b18b590e02006205dc0010042001402880bb0e2e08c49e584f712fd08c63978bbd07220e5c1a28b910a8e153428d8a8b176d02ee0008391072e00140288345003e0e2429f872d0a9a0c5c27c80bb172212ec73c8e43064637e205dc001004218449e58059052901461c4872d0a7e01542a383910e5e100c3bb93210b490016010800100a20404002801f072e0e2428183151ce238d46e990ab05f61ecc3db86810fca02ec19287171d9102ee71a85ef1ce20e441cb916b04623a6c02485151b620d1c084835f06b6082448a400582021ccc2a383910e5a0e5c1a28e711c6a37d419190590f7e41d48558dd31ee63a1c05d82570bb23af408781e3176600149e581d900b243bc6d84051803e3854000802105021844398853f0e5a1cbc2a68e711c6a08642f787270a2a3a6c02885cf1d0e00bc8a5819503521f8427e8dd30642108c93090ab06c216bc75e87b320ea0fdc38a8681107a1ddc1178199227609ec8428ec285030004010828100b2184414ac77d0e4d0a06000827f9ce2086471a8e9b1bea0674411402180023ae438f827f0041086610c8e7080433ae414080210e32000438f9183072e007c1c4831704730e5c1c883471ce238d45bd8ec88303060411c8bf10c7e2fd211cc6450c8232920c0cca717ee190c65a40219b063ae414080010d821c7c010849f02020604290844b0f1e3a1a0c0c01f072e0e2418b8e710d7e))) (q (q (ReplayFast.packedGroup 6 0x12b42588d249b77105c2344db3805e3d526d8c02f007206ca6d7c03902b136ae4ac84a51291306e8338f8091af306c46b4da98dee1c9a6d2c5af0849368631284248c6718cc04e84788d3f18fc15a869e9b3f12c42538cf89b37463483385c49b2b24dc49e8791122d201e29d88069b2315742ac89608b5347442d484689b1f12c42538d2e8a031c5c38d8318860f007c183415b9dea056c2808fc69b1b0f4c1ee93908c47188c31285ba8a970fbc2a54d6f9ade32ca426c5a9109a13e26c2c1791b09362e2538d329b130a8462f4d7b99f633d43c88c969adf33746a683551ab50e361c6905721d534862ca83ef2026078c0bf8dee910b129c679488390ce1e4467f45118a22220c4428c1783de22ba442cd8b11072214288935c8c5b13542b9862c8a23305c6c48d7b110a02f460b8d891aee144487d87711afa12945458d6f0ebe4e1484c87210ed2220c4678d21075e232426a857709f210142594d89910a445460bc5111722305c6c48c171b1722144634c178a222e4460b4d73802e39ac38d8d729b1307ec49a4d878942429a6c2c16f002d35f646681f5113135c645f81f5111114464428d710a224d626bdc1f5112535de44881f5118935be44581f5118134860fa8797119d144605b8d210a21347e25289588a2335bc1848d71017a1d7c3b887690a22258c4858d1f12c114464428d711ade1d7c3b88769270a02f42888907122224044878d75894a1e5a288cd6f06ea35dc4428d7106121d7c3b887691aea4e1405b80bd12b235f42df8d7b0a2135f643e886f252a25a43c889229af702946b94d7782de04c40da4d75919222fc46088d1119a2e1c4674d719ade221410581f91ae235d44c580bd03f2082c4c985990ebe1da44d0899f171a1dc45044d75816e34826b8c1f9041622144ca8d6f0ed235bc3b883090ebe07e405e88851ae22cc45738b2f16662be45c38b2a9ae322146b7875f0ee235c26b9c01704e24a7a6b8c1f9167a07e45748b3b171a2cfa6b7c885182e24d46a7c1fb118d348609f8133014a005c0bc8326982f07e41078b17110b16544428c1707de404c0f180df016e061268fc94b123a257c1d78ceda5da187a65ac75f13fd305e60b859507ca386262ac61f13f5308e49a862f841a224a1aac3550c5d305e60b88de98370d4c46c4c17841e2e8a5fbc61f094a0c2a5dec5830c3e12ac84d90a6910b22145de8bf1840a2f0e1078a84977b22bc4428bbb840e24d2442c6b70cc34d8445082011109047608e920f0e8a16cc3304bb98026002c0ab429180560a42139c2eb04e50d3e175834e976f15f4375837326e64dea5dac87305dd2ec61f783c3016e088441f80a51cb108860b5813104410cce1998878975315b42d084b910192e9e1c08e18973320fc2a1813123c92e5e96d8cd697230dd484c4833a25a20ca5c7c3bb215a49325c6c4a70c7e18825c3c61f10b3410c3c845ad814a2162143c2c5050d002600485ac970b15ec05c91f3014e04c472c883e84db09a4136839e8cff19fc6cb4b7f827e06d25bdc63f0c8230825a6c3d307a22d32404c57110110ce61f183b904920ce484c46c3855a090c3614b6f877e2ce2279c2c904920f0c1f781c710ba36dc05b8673054613cc07080df1c7a14fc3624b6396c6353a5b5c0b9169e029c8a0883e96d3129c4104b6393f2082c4aa428f85ca0a3a5afc58325192d6e172823a96b30fbc9cd8482967315c48018031163b0fac3ec8095231d2c36048929895170b141b890e6944b0ea4159902a866b182421c909700be0cd22cec1750b3924e61f2859512720b0a4d3c17712fd079e2ca818503cd266e03c897f814e02e400b494583aa0e04956435b87e60d6a430c1d507060e04055809f10c1193604a81b31cde00a400b442f84e206e210bc13f026619ec0bc80750365052e4a292af027a04c442741398b2a10ac26a8577038a04e4808900309f61bb41c08389082e085c0f18099030904e609c814b12d602540c28017085e19324b5c59509aa15dc0e281e1202606141c891aa928b05d495692af07160e0406c9003263219ea4a1c5951263213c49881e09283165416183e5253224e604881e29263027c0c248b382ea04fc1934897a4f20aac812487589ba05fc09b91ee90d305b40bb867a90c339244278e5903bd216672c87b690a34e9c39e484f81b2472a424d2b1104a472a421c14103aa02e41c180a71c92396400b83811cde077a41fc3ef1bde077a418c82507d6077c413c17d0cf5209606c837a90470eec1f2834c81ff0f1c2be80fe8f6f0f943db91f28cab458494c809124111216242865509d5203e82e8017083613ea406c0010aa9202e21884330b5e002c21048098786029480180b70801200636f90c28e1f13348eb4519a2721464387831e8ffb02040ba91390e3606da3fdc5710b491fb62b690628fcb18fc985464d8b2a49222a5cdef03cd135e2b986e90a9613e485784d70c9a16ea3f1c05f21011f869bc90708fbb04c433d47d98b2245040f147c7874a4e62359c1c50d6615523e2c2e324e51f0e1c5903a8f7b037415047b78a72078a3dac70b1b2d1ea61ee90168f4315c489d428b84860a2a3cec3b324f2191491b479b8c82403a3cbc55d247e1e423c7c57720be40423c0d05326dd0d061a0833f073d088611081e28efb1d5c33146618b721982020c7b50081) (ReplayFast.packedGroup 6 0x2b2a4a0c0831839207e40f80829027204c6bb8e3f1aee204c4a08893041e28763af89da928328744098d771c9e224c4ff820f040a160c4ed8979128220844fe4e4f8a2226e24d9c887041e26ca725c20f1125204e4098d770ebe083470ec20b126937fe3218d18902708346bb8813062236ae3b882ac9027287409c8d21041608046bb85110b32204c26788af2576198c2908fe89027287409c8d21041635dc2888e6d25761dc44094d77943a16540e081389ae3101c7e94a1d943a26aa6b7c1fb13b53216570864516a1287650e8e6898af30bc31f8c2c988b4e0c49e4b4f87d2438250ec20d03ea287206bc0d701b6005a579ca4724f229f250ecb1702720f8c16589c30776149c3af836b0ed21dc41b8871b0e4202c40fa8a1d1c9e160c59d84a51cb528762ad84d50aee287428b84f90afe101459d84a51b92121c3f4882d0b3d28761dd8b4f0cf5270e10081f5143d087e2528820827304e43af821e8f531ea44c981ef12ed1ea610081f514390b0e32184a50fde1f3c93e421f8272087c3d482c3138608040fa820b14b22b9c4838941126216540c38c73188a208c627835518d91ea610f813913ea08040fa820b153e2ccc4a88941126216540c38d451952208c66983551a750b0e10f813915e6312c4f682c30196160c1058e2504861dc44a68dff055e1ea2625cd7703f2082c4c94af3843e27b41008af302720f942ca81e302fe415c10f867b15292bce579821f13d92bce10f89c783ea2ca210fc139043e271c4e4820103ea082c5318af3122625044988595030e324c625882318b60d5464349c7843e398c09c89c71892271472585110b06082c45288ed128220844884c499ae207e4105898a938f087c7318139138e31244e28595094a160c1008a5b104624c44a08c7f18ee1e5c6234c499892087c4e24c4983ea087c57449c7938e08040fa8a5f15de16544a08187104624c46478c57190a0d546244bf78b3228246be421f935604e47318e771cf22fdc4a0820b1ade14444b489671b5623fc632821e9adf16544118187128224c46b74bf78b0625041058bf70a2214844ac84a50f32234a5fbc5830b2a208c0c389410ab624c45fb8e1c9cf339e473d47ef8ab620443f792829cf707d459f4e798b06156c5fb81f51cc62cea73bc1391cc639dc3b481389cef39dc4ff858313f627f44bc83b525dd39de3b4820b04024e340c38e771152144445a88a3117222dc1ea866d055e2d7a73bc2011cee2aac5538aa9149e1294336821e9cef0f941dc82d108060dc45558583154e2aa453583af25dd2296100820b114939ce1008a5a9cdb0804735c20b114139a60fa820b118d398e3b881389cb72cf44108adc9ca707e44494e4f96aa2d1c581835516211d262c1830b0e91392e25284a7121d391e321922a9c8b19146b44e43894a2a9a71fc4a7112538ee12192209c730f7439592e69c630ee4716c2d106d538ae47b882112b538a65a8927915c1389e6ab92791859285e1da83af142d282e4dd92791415372631f864315c5300e31f8643180534a625084a51a5136ae2538dec964b12942538898910b2cbc2558b24855b221449a4229855a03bc11449f38d3227ca692cd250a650c466c78daa860f0c441834b7f86de2dfa145c2af05151f661f587d880830074020428387a237220c8c053032106a60d48282879f0f3c1e989129c4b144447a4e1f841a07ec4ca4d8b9b16257270eccd91aae32bc1aa8d489c3734142528cf29c2f18fc962400988161024004424d8496093423c4c23998a49e45fd46038486180a26ec6430c9d04e609c81fb041a265409c820d138a04e410689ed0272083461184dd041e224c4fe8931030e385c4e983531399385e3c780b1137113762ca872d09b9308e09c896b841a250e103897886c30e941b04897820e25aa3c7c3a9112d087e1d982af205504e670a8e091286308c4ed8139030e24c470b41398b2a071426a8577027200042aa896b01aa0364045821f0f1d25ae055896a9c2f341c67f8cbd06aa3262498c59510ea02ac4984943928638564ed8e1383ea2c5a4a1c72d0b2a382426ec57d2576308c04f8943030a1acc26e80bb0e8a1c5c28d4e0993b638161008a848c070ec40de82e30c0538060fa8b149887310431f8c429bff25344a8866d120d31964ac89090cda2572156cc0b055a0aec6324dfb8cda34126fcccf9057630226eacd0719e620e46054c23a20e308a409c813041a24cc49e893f214623ca409c89b113a221c85188908b77252432288f688ef0ba437785ba84a711dc1294229857a204c15b8be8806700cc1144c9fa68e375464f4df7805e10926f8d077093209e26f6c967094a25426f4c19f1e91379e29c915a9bcb00bc01584fa8da71a347f546d1873e1b4c368851a89c706e427184689bc316bc7ab4bb59f3627cc7f886911fe927ce34686971fe5122e2ae855b13e508fe1f183b9091608fc5da887310ae435486e4bb587c60924893848b00262ed26eec62308d5376623485a91b4e09e2369c54d0da60e7a1ffc0cd0cda2cfa134c01f077209a41ff4dd5875e0eb4547454b8b2a05d42a54cb9997e32ec2038cb89b9712c46824dbd9b7a2c5a28bc4d50a2e018c8a74dc987a60f345884621896218826e2c4a71529370e2af8559150d36fe2af8559154136f60668c5e8a3305d42ca85189a4b)) (q (ReplayFast.packedGroup 6 0x4acc03184649d5b0db48b94eab87624a5a753c4d30e0d3a8e15791fe82fb05f40574d6d897a35b218ccddb1bd60c6268fc2e51a3d3a7e1ab87f680670f1c2be928100652d6e1b283eb16b5146628c92ae9d3b1f6c3f983609d3737ac0d84e99814249946c28075036d1fde1e987f68e831d048694e9785c60d4c9694e9582ea06da36ac14110d206d21f6c3ed0da93a4e17291809d2302049bb4e8f89b60dcc040901c9d1b0db443481b69ccf128c7334d7f8c8a35fc93c4e8ba09a49e23cec79d05f600826bfcd7f10d93a2633685aa9cef159c31f88549cdb25cc380897c89fb15ac27e4e4f870a093c6e04e019c0210c2707c8e3026e19ea703c2b9057a221a18fc435063e4c22700c219199d36064ba89dd0256272a667c60520ce0a8264bc46d0bfe11924e3c66d13fd25062e8865d0b6a4bf23d4c5671c2d18ce49384b1199d18c66388c7301062f8a280c63101370a2c04d814d023204e41ad82630f5209561df872f07e6165c058916120ae48246d186af1bb64c3470382550a02365a145c28b0c6304641ad820d041624ca1adc75f02990a2e0a6875701360534397811902720a2c1f9859704c6458490490570d5e063c1ad8121041a1d7c4a085770d9e18cc8948d9681370534397811904c60a2c106820b2412271c1df82e51b021f4404d89330c620d8c8e949c7829a0a2c1318655041608342cb8119027216644e38b63123224cc4a785d71046252a4e3c14d0516098c32a820d023204e4351875f128333dc67d8c970bae33d23e8ce4f22c11ea61068e00851704644e34263829a046410682010ebe2a0a0a6c1191a66046409c858304c61ea4145820d040233dc65d8a830e261c1c94c8c9709a6053467a428b823239b43d482630b06083410081f5041633e45418b1512664aec1f580b10d46027c70d8c0926d645042cf81df086e20ac0658c5d0fa20a2a3d4c76904c7160c73681190272083410081f50416098c67b9339162a2a0c49987a91976196c38981610e0221e464b8785085640bc67a47a999f2160c70d859f105639ec804861f18b9098e10581191cda160c09c82631cee1ea46968e0f128234c2707c9270cb61c4c0b0870110f224643c2842b205e252a4a0c0b11282196c66547a99a7a333c32d871302c21c0443c8ca50f0a10ac8178d3684c704646988e89023239b43d48e770776082c2c1855d1c1e3a2c188859f105a219c041826311e93a2e2ae8583120e20dc43e88110622167a707ce0f1cf6250430f8c6a928321dc43389409d1304647368d2e9cef080454a47a983ea0464736858302721ea46258b2d1cee2c1c32d871302c21c0443c8af90f0a10ac8178b2a9cef0eec5988b2f1c1e2b6c04188652012187c73b8ae68e0f196c0b087069cdb083408c877119e50c1e1838e3f849e005a418c031266d1e9e0b08701205d1a8e412883101aa1a8c82f8383015619ec8a0924e8f472194931886a84d31e8c3d382690f0d046610681189c570acc1588964845308a49754e1585662942705d3671489209e2cb83f31c16482208cc20b0232080470a8e2b104e19545424827827238fc7158d010b02156c7368e1b104e167a736c75b023138567158e149cd34e245474e3f9c5624d40588e049c571d7c08c49c385a2149a318d14122c104661068118878b15f439683bf0c61092e17283eb038e0f1412583bd1cca270a318c7650dd618c49bd4d1f8dd60d9c8d646319b020d9c318906b1be5209e41682a590ce38fa134c8190549046608c8e1d023209a419cc20b12b909a608c83390ed2082c13487710b06347c715426982722f2c10585830ab61dc44138d1f0b3e2a2c13447078e0248ea134c42b07760714415882d2012205c32d8e13200e0d8c172870704d2049418b86d7254e242c30f895e904f082c09c8bcb0ee20eec2c1855b1a3e167c415882720120b1432d836b11b1209e4159009104e244430f8964904f20b4433882b2012209c48792671201384e66c861f1205209e30f8958867304647364263858a0daa08cc26317a5002608c800884c70ce4734855b0272160c13188271c261294680859f105640246bb4e1399b2344c32d87010e26058443c8c9d0f0a10ac8178d0c95ab4124415482784c6160c19c8e690ab6384c4128e1b1a0a167c41590090c3e317c413843684c7160c19c8e690ab604e41318ad5094a02c4744859f1056402432d8bfd10421da466d4e8982722f2a716c76919152b5666c8d510cb61c04389816110f21e144148d49085632ba131c1f50672160c734855b1c1e2b5473d8263094a167c41590090c3e2f944108e278ed231fa131c3bb185a1da41b582a918fa090c7138d5710da0ecc32287cd04c52b5670783bb0b06156c59d84a50b3e20ac804861f1cee129456a88211c5939ee06e88309c5b1da45784e0f877638b24e1c3670dd6397c8d187092282383a19cc33904022aaa19cce7b138639a470285810ab6080419c8aa7094a167c4158e87a012396a19cc581038e156c55384a50b3e20ac416900910ce187c52d81c1086e151c19c8a4f24f239fa741c65b18a139fe3b48aa89cf704e41008aa29cf30b2c1f282491cc539de165836a9cd31dc45d14e6381ba44ac21b4e5b8cb629da727c825104d38fe6839279181535de32d8cbc929316046aa4139902627b4409820b129207d409c88130c7a) (q (ReplayFast.packedGroup 6 0x160c06c815d07ca40fc16886b71c0611fc3a68bcb10f21e144148bc881b30f9481f836f23e2035406c81091d3511fe5ad83290e022e52194c6b717950a26684847f0cfe4ad45ad82891d1e4dac70d8c3f06161dfa144c59908fe1ddc33f92b516b6149c3568e031a0233fc3bf887b0fa621e43c281bd07ba32f46828c0b0e0219b41d88243055e20a430b832905111dfe30f865b198518561ee8a8d14922a0c12ec2af04b911fe6848c3f138619fc95a8b5b0eca185405a8e8f08fd18561b98e03197a33fc6058d0708fe1c0432d84c110ee21e443387850c2a4c2c41486d70c72057440e81e103be379c2cd937888ff157c65e8cff19e6341c32d84d310ee21f43bf886710224c2c23f859e987f19fc68049c3818a2a120a7c09b0672053c4e18c3f040a257261fc2050d6e2f2c2c087710abe256430f887d18472044862859e93870ce404d814f078b081449a414f93862d8c5558b630ee21da416c814f115e2a9c54a8b8d1551053e3b886b709ca1da45e5814f115e0f1443e88110c5e308a0a7c36f07ca051c3788635203a27840a79057010d0b663b883e505b240fa611c5812696167a5b1c36f20460d7409f8e630a72271e8b790b0911f223c2cf49c3950a04fc4718539077e0dcc7318e1911230e2c8b3488f905620b480488670cb6308c65d461d9baa24d219cc09b0fa20ce451d861d016605344ff80b3029a1da44fe80b307ca0dc43b889c318aa21dc43389ed24f226e230ec9db029a149e0598a8486731f4404d85270ed20ce2293c3391c3a25d444789e70afa4dec3b286390c42278a19cc33913b6387419cc3e506e20ce430e83dd12f21dc429382a9138e226c44c866d0c3e2d7c43b889110ce02f40418886938f271c4f689fd171a27ea4e3c0bd13fa26e44fd89858c82188230ec599130a227450787710aba2834258861d16c624e62c0859e8c3b12c4416882f10ce1e2404189bd017a27d44e3869e8673140419c8e6b0ee210ac49c8dd117960d8c1058c65125218744a94b6396c6281649c813886c70f941b18fdb06f526de30f8aa6930322d445b8083114524e62bd893923e525be04189d48fa308044d547b9830e34023a4c3a92055026e04d8b828517036472480ae84c70a2c4e6425d8b0619b4321928a8137026c12e874904c603143dc47c986e60fcc2cb920922c2415c06a816b1bd63b3400b42638f92081c3e5825504c625c23e5c14d13891f2633f81388f73081c52d474984ba026c10380b314b51cfe7218a9484970acc51f409b84ba092c2cb83f3013648248b0905701aa37ac72c807b26a9026e39f813904aa026c4a142558fa20952382c2ab1c290e9615582b3187d092e12e87b9074a092c05888b284971d941d2824b16b6081c2c180b10d5a19fc74783c511022a9c43e8811152a12942cf424b8162081c356824b0a0204e44bb8e6d1302156c252866d0e910f1630f8cd90cb62ad21d2c3a5040e11f451d43a5878a1d94382850113ea26f450683a505851c1610384dd81662aaa1e2c765040e160c37587050a0204e426e83c50e8a18e44b783a50f964a8c5028cd920921f224b7c583136e26ec252864e89bb160c4bb896f1302129426e470581661c12728c50112d91ee612e82070f72031451d47b9840e08343dc825d016225e254bce5b15451ee63dc825c9167081c555481d81aa03646f580af020605ac0d847b98f7203141038a3a8f7308344fe89b9041a1cfc12182ab074a44bc4f6473f816625aa382c20d12f1031681180ab013e031233fcecb02863b2c0ba807b036518be2588aa68b734434884425d84ba083c31785b9123518ae380865b103a20a22dcc47d23cd104610788ae84bb083c484820f0c5e097448d8207041e0dcc73188ae84bb083c12e891a813b45840b59209096a165c39781c70af6210c208809d0aaa13842db85b90e0a1d6c33f425d841e18bc1fb837304ba479c1ae9023150214e470c835d07160fcc3dc896911fe2a5c4a886d70e7d09763178373040e083c72f88b31796479c09f90230a72406c12e90230a72406c5e5895b12523a2c47b425da5f6253c99e88f5124e090c32d8877209e219c12e8e510c5522ce45988ae9cbf083c103835d115d1c2652a865b148d13961de8373038e0fac17284e51cbe39943844e63827e238c05b80a50a7239640f092030361385e4b1865b12551f6e91f8e168c5f083c317458b841a083c4454349806244c217fcf2705f60bfc7ae929b1f65097e1d583db04bd0c0e2c581650e020cda17cc5690e520eac1a4927910ca21bc3f3878b05f1096617183ab0fe609643ed8302901f0f9432c8e63249915ce2b9880e9cc70e147314eeb82d23b1405743498c8a454493c42598e521fc43f987e710ce0962047c07b035e023a17bc16d06910bce1d790c084bf090c320872904be0bcc751425f8e524a1417b915d04bd3b7e1c181229daf003c00581929dab3de47794ed3807210826fed1971bfa1bda03ec07d26391e9e08d90de8c3b1e9c40e861c849b09342aa4ed182ee05b49324ecd80f606e2765d2af0266213a062ce590a7614e40f181e107160364062884e8f4f161c3d34ec9a2d206c273ec7eb1cf9333e66784349cfb031c82e8e7c9d8b0bac09a924e8483090414e417d87d620940be81de9d873b0c0d3819d1dbd3b0e774819b1e893af671c88769d5f) (ReplayFast.packedGroup 6 0x167a448c82703f21d7c08c842926be1da4215889b1b221dc444848a38c562232448c4290b0235f4750887710fa219c40880830b3e221c59280bd1895209e08c8986903b1604258830b1d41204e08c8d6f02321f6e70f89908e2b12943ed4119a71a04643af814d0ed2082c0fa80b30ee216644138429103a02f441988bc823308340fa859921f6036408c8b148b6716cc2d787148f17263c32d89a08afb15742af898287ff2d0c0418ade87cf366469241b18afa347a099c13307fe026c59b81ef03f225540d880b1154506c659b81f503de07e44aa89f915460dbc1db889106de40fc087937682670ffc272809b03621dc423d881306de0f9c3c5847b102604cc42ac1ef14751e2e1f381f903de0f6c0df847b10260dbc1db85110ebe1e2c23e813f10aa259c4b288fb0e5618b242ac1f90a2211ec2908585094a215441988d290ab23f43cc89688f1722d4451825d117118b6121826487cf2cec23d881306de18b41db885505a2100c1f3813314221e2c4c587e48f171da459e462d8ed211ec409836f10aa04cc1db875f0c5a240c3c583d507ba1a24588490395c22b8c57283b519d91e2e0de855b04860ec44348e2916a221bc394878b0eaa0992434c25d10662d5242ac51110aa1d7c48184a50c5a08149c288bd0bc2234242ac51108f6204c2ad847d0ebe16fc5a88b55119e372442a4265a4f20ecc32282648c5b284c5158a2707ba09722dfc5bf117a20cc46645bf90722b845c68ae483630ffc2728869121e1dc40fc81ef0ebe06c451c836f08fa04cc4a741b183de0dbc2c2835d132a18b40d882d1114a2ecc55384ab155626dc43e85bf147906c61ae87690c5a4d2c0f781b0937f2af41b18abe836306c4553499586ba07e460b494f929a253c4198e248ce3057433841b195522aac2fe8a4e826704cc09f809f015619ec6c280750361243e434890f027202cc78d491398aa27fa487c1f51ca521a61ff84e5013621a44878acb0ee202d4489498b90ca402430f8ad2930b2d445aa8bbd1689244e3b4875f0fa62cf459f83dd0c3221dc4338b3b01062b72487c5110ebe243c4628adb16661da43b88b31130a2cba487c35d11d9240e9d288cc9203233c1028a2891db287c10288c68fa71f4c59f48a5881a12f4040811710db02440db486987fe139404d8771027221a4059938c90d31da42cc8511103a209c4198989041622f2419c243055e20cc04148279412233240ec99f0416233a3e9c66d16751f360418ad08d5b231c105899487ff0ffc5e5426590ca21b43f387cd05c238bc132462f8232277a1ffc62f07fe139404d87d30d5a07ec09c87652692085c288820f119e35fc45e47d3962e286c09c8765042e144430e46ad99e607ec594462f8c5e026c0f781fb0a4e2a12317c09b0a4e17ce9a68b1687ff0ffc04d8b3703f634021ffc09b07fe34140fd8b3a8a4f02cc31743ff89ca026c29385f303f604e41ff86ad042e4d32356c6ad0566166428882db099e198c7ce820f0a410ffe15983ff26991ab62528b2887ff04e43ab80eb0b32085c5db82db01d2133c1888f9f1e160ffc63245f383f618bc10380b3143d149e272809b162e1614293813903f217cc356821714351ab628888f31266087c49e45f383de1ab42f98a848f97174c393477f9bd60c6a356c51107b61d5c0fc88f31266097449f45278136149c58b462fa1f60d747e6452783f207bc29389348bfb19041d98e888be711f4059813889ef13dc46344e585b2311a00dc40b003613aa16cc2d901361ab427280b115d207bc52d44e595d207bc52d86ad0be61d7c2fe877115d21614317855d06e60d7409f821707c210345d9877f09ca1f245f48b6d18e11f262ae84ab06c6167c56a8bde89cb324463a8d2909c91dfe5f3836319111ab657481f9121118be2fe85f30ebe0dcc6498af103de07e4530891106ba1dc4058821707c231cc6478beb1916316432184a50cb61fbc43e45fd8ed217ce57481fb18bd0116206804487c30b941df813f10d23b221b1c55d010612ac91f426da04614fc09f81c506de0edc1f082e5025e09b4067435b9bd606e216cc09b06c627141ad8c4901660b621b1c09b06c627040fd898a86c7083462f42d983ea080450a40d981660622062ca450572297a04dc09b01b20d8c16c8c47018a2d6c33f8c5f07ca1d7c3b88769207e0b4452d8c7918fa2f946288c7f25b23202272c58117da17cc64942d9813603641b18c470bfa317c35b8bcb0ebe1da43b882d909ca18bc102890f1222244c48189070cb6410c3f2462f96c6296a2fec909040a0d7452d4363813603641b185fd0d5a1d7c3e545fd938a02cc739436381b20d8c480820b137d0d8e2fe862f01b21dfc3e589c50416243c1b188ed017a22921b1c7691222244c04188652012229450283631796196c481477f8ebe17f2356c9c102323172317c7710bf90d8e1b18dd08bfb036404d8c5e88ff3964084c109036d09568878bb92071042680691f081b303645c1405d80ba0dea06cc0d902121f2412a4335866a46c46cb4339949e17f4554425581b2165c88e410981b2026c084875f13b61d7c19c82551c090ce63af89311c090426084875f01b10a26102862e829f0814550410981b2165c1f981c72412458482b882701ce04240c78f65077e1f02084c1391ba21f0206cc09b0672053c1448bd307ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7741478a05060e2f2c215876903060b34105895d12a63a9c49442358f9a25920c1c371038e0f8c1db82e521aa08d41a28182859b145416683070b3e20ac416900910ce1b1c32d896f13ad0b365068a0f137a207c49c428f833219820eec2f1033204641db81dd04cb0dc494741dd8332012c3564199876e0bc41b7819903ba0f9404d92ad207e49ec166828f0ebe0594811835d0a7242c4122d149129d05965e58165048a2a9c1028958848b2f2c041886510de402440885810b3e0a2424582138cb624a20b2c58102ca21f4408859f051223ec25888f683bb066439a836f00960bc40ee927b05b204cc282858104ca10ac1ae83e10ee21d7c12282131766282441991eb0b3d099617881dd24f604cc16c819906de0edc025875f0ee2099417283b110662cea1d8c5810e6a012c5098ae115ca240c41b8adb10ee191c4338bb31386020425e86d71bc60c5c2bc85e308d909960ee8e030ee21d7c178927b02660b640cc836f0096084c567858101062194804883715a5084e2c08ae115ca2b5c56f88370e02134c43c86470f0a2ecc338850a83bb066402582f103ba0d743af877104260b642df8b2f10662b6a109c1dd0ee21d7c1ae813f204614e429d81990e6a0dbc1db804b07c6439c372867922ce0aa40dc8327072645243c082a70cd2084c27b821716a633644fc858307b2172a10bc3b30f35084e5728ad715c22b6c1ec8b5e83bb012c476419986de066409f902306ba14e44e3819906ba11f402582f115c62cc40ee927b07c20b643b88b0f16a20f543af886883bb06641ae804b08fa2cc457190230a7214ec09f836f076e0bc446784a70ebe1dc45aa8b510b06372415d862105b20f8c372867922ce2c3c0dc832707260f648a487812496214a0ccc2f10332026c11c8769155208144ad41998ebe0dbc02582f1033249ec3b487711c060b640998ae316a228a45aa89850b020ec441b8bb310ee10343d2875483331da448041658e12081447b404b83ea07ec0ee89db042e084c0eb81dd0a4e06640fd858503f2012c49a824517660d8c3ad816519f109161b98e9082cb161470d8820809707740fd8b5c8013059426987290b0a06fc252863f0b3e1fbc29b882b105a21bc238846f0f5a206c3f48d6b21724bcc41485091cce121c1bc86d90dc21c0c0258008842f077431781fb1a0d084e0fd81ef150a07763af819983f607d410989db095610ac0eb82130a4e18bc0fd819903ba0f8410b8245181a33d46878cbf1d16342a122c4ab0c5e084c0cc81dd042e0f840fd8d01143632f20eec1fb03f224d20ccc373027e10ac0eb8527077e07ec2c281f9037e347460a893f19fa344439483e1042e49e46638d1710ca21bc1eb816509a61eb440d88110c5a09940ee81990a16361c12285f5230d12ae0fd81ef150a084e0fa81f905e20edc1b8821302324a3c44942138c5e21541b8842b076e16140df82f1027e1dc41ae821324f60f8420682d902662ecc35f83db09561cac3238cd91436357c61a862d1a6d12ae2558d631ac220cc61b44ab8cc6139c12184ab0e5220cc1328d42895735a46a282af0956190c2038f9502263f3a273c677184e31046c384e71ccd084e42a81d705e2084c09982618a0a19e2109c855027e0d740fc862f0ee2148481185390a760dc41db81d707c6439c372867922ce0aa40dc8327072645243c082a70cd227641ef929310ee413c43389e704c2084c18d86d7271e23a24f3c8fd1c4a2d7c47d49d992d2259c47f8ded12a20ecc815462f8eae07ec0fa81d70ed22854293847d085627644f3813913ba06c431789cf143705943154a158ed207ec50d4a0b89562a4a504c82b105a40244338a0924f22c1c596865b166528265878b550cb62d2a4fcce29165d27d603a8ddb22d11ac635882a693e330e45bd8c3a8dcb04fc1df81c505ca0fa437284ba8cf30dcc1ae919324623a4c0c98b7e8cef310c61343e186ca0f8223bc6230e4d0ba61b982e90e16377c33c86771b2611dc88f872686730a2419c8aa69387407c9c78a1293630adc5b04995a0864e3a4c8c03524ad263e02d916293170d7491891930325194e89583850ca5261e21b817102d6196406e83ef00f6043c34846538ca644aa4b6c2df224d253e06f80e106b52526172817306ca19f495880df121f37ac0da48d38e4e16cc21248b599fa196c65d4891840a371243acaf314e91f36258895a80833e3479e8ee31eb601047d4433d959e1f3456043078b06252211cc3710471060e1db83ef038e0b940c1833d062e468c1834827a0de46a2232c42508c9204e2228fdc8e833bfc76d85071de11bce89181de8dcf00d46f346e5a1aa08d22bcc5d31bc5114637786e50e2e11421e0c36705ca02d43bb83c10af21d049bd415b82b612ac4fd46c79362196c4de46919c7e449a339cf490a0e3f62329c39321e1024e89280930541140e76085030d1a1a447fb45039ff61a5c7fc44c191b2196c47544519b26365a042c4c1059e0f0432990b70de61b9c3398451010a1b1c30092b681270a7443988570c0a024a245cd59096225720f3c3ef10ea02e46f780a703cd046609984e50136204c3b8882703de04644b688130ed20464448875f116a234c05985810916140a469c769105620b48048867196a3a8432d8a0b1c62275245ac0b3091616044fa89f11d4221f440885038a06) (ReplayFast.packedGroup 6 0x322c61d83dd0ee209746b243c18d6e34b21dbc6b7187a35043d587691acd0ec635b837b805a32b2193c6b7060e134c193812b00420ec41bd84a50ed21dc46ab437b8256134c010837a8763167c41687a5243d0dee3b48d3086731da46ad43278d6e0c1c016809b130e10dc06e86590596057408b849f064e18ac64a4327805a2fe465488210ed232da134c2691a120ce43dc802d064e33cc6058d8d0e5632f43018c5e8673088c68043278136088c64d4269864e00b464c812b0e56134c2c081bd067233cc60582690ac10ce62cf882d19e6302c3d28560864f16040168cfd182a32842b087ab0f4a3474416859f094a1d9468d4285930e10dc0b8816b050a119a11ac6b70f2e1da455b41b1875629645418a7505560d4c85d41659b7e06c41938205040e059411a875f126d08d60d88327040a059410384b5005a1d7c11a4289805a246a11ac95509a6245c09580210eae24f20b2c327040a06c44a98165064e06c411a877105110b36010895a8513081c10281bd005a06646ca88f3122e087449e872b10ca04ac01084d31796061c11189251b1a38ec4824235840e08143b5893482cb0c9c10281b112a606c41938289005a081410389350672127c35b895509a60f9411a816502e60b3431c930b10d6206448d86df0ac90ce610286b712aa00b410285810b3e20b4433833906e31e5c4ad43399242247c3fc88ee851306c41938769040e0f1211cc75b0eae1d7c25a8bcb0b0200b4174828904721e5a193c3270ee20ce21adc79715510ce619386b717960c9c0d885810472167c41688670ed20ce44c0432783624d3a174c8a7041e2992144ca8f041e22da11cc289115d06c60d88a3b17921adc5e58239013604ac26980210ed22f42132c173036e08ec03d82eb1091092e41b8d56847310dc0b8816b015d06c60d88a3a83cf341c0278d008363081c5d1418985564b6a0c1c35306c1056e8cb84d0829f32f46808e39204d03f62c08aa281e728bc062c2ab1459012e1d18f851556012c042887f0f1a0fec1a98a32810b26dc52d404b84960312016c02d0abe15642ad804b01e6021407e842b0166053c10581f51191053e4cb81f9112903f6016855f0ab2156c02580f3010a16640c482f102320edc132842881e714044bb842b13dd0216025802d0abe157407e842b010a03cc9ca820b0ed2260a079c2f10096046411c808581fa10ac025802d0abe1574042857d041a2a3a042c2f10096046407980dd0c7a147c07e842b005a157c29285230b3202141e0896b14e625d45488707151103f6025802d0ab2157407e80b301e61da4500820b12c103f617881190ab2157c292852312f6082c10693951b86147c31e80fd15662ab43838a788097380c01685572046012c9ca820f02b5012e178804b013600b42ab90230ab2157c0a78e03005a155c811815ba6961da46e1414f83f6053a025c02d24f6012c2ab90230ab2157c0a781fb1c06370a0a7ce031441012e2ab9023038218d46df402d8306012c01680f30a0244640c1804b005a03cc280889281e71f0421582f1023243ec6eb8dd103ce02e42bf8597002603841bd8bcb107e057407989db041624fc4928ea7126d03ce106820f112a228c44e404b805a060c025814f0a021f6c178802d0232070429c80dd086e147c07982cf029e04e40c1859902b60efc73d87652006383c249898f0b4e045a0adc02d029e14040c18e51040e276a079c02d029e04e42808183009616640798989133a26644c98189094a16042cf88211056267c80481b10eae1e2a079c02d029e14041788119030603cc73d80ff92d6276a079c02d029e14040c189db05e200b408c8437029e04e46d181c10a72140428f81830b3225ac362805500c2018c3bb82f10232070429c851f12d610ac06e83ef0b3203fc9bd80f320d20a9c3de825102264cb40ad846b13d1053e0168183016625ac704402d85e200b40a7809b130e10dc0b8837305d2028c1ad42e9805a053c178809b05d20fbc21b80dd059e05ac0b88659064e050c348432787de10dc06e82cf06e6196432942e98b3200b40a782f101360ba428f81830eed0ba61b9843702e2070429c865901ba147c375937b0eca03cc83491ad047a1f0a16cca4b040e301a0a7c02d029e02ac04f813f077e0dcc4fa9376848b2d442528b30829f012c0c185f282673b5c3f5906d018d00b60c1804b05e200b423e835d048a0f5c0a782e905b204cc2c08327105a0dc42cf4327a09e219c98d820f16421b0c56c42e986ba464c918813f06e61b941748326848b0d74811853906e60bc404d83ef048a404a0a7c02d06ba0bc40a78133232648c409f83731d260ec21ebcb15041e23121d8c505064d053e01686e506ba464c918813f06e6053c193c1930369053e016835d06e604fc37281b90052030c1279149204614e429d847d077e060c193814f22ce1e041c586b10539053e2cc8776805b0dcc0c182f11f9a026c701814f08a248249ce8143063600b44a7428f828601fc0dc414f83060bc47e6809b07de4ab44a4819917960dcc147865b0e0221e43c2814f105205740ef80df01c2243a0a7c14f126e081c4584371918e0cce10782ac859b078c37386f2851f4d0c103820f115106660cc88b9040e24fa0ccc205041e2a420c1c2f10332046411c818283bb0ccc32d41838ebe1dc417881990232)) (q (ReplayFast.packedGroup 6 0x1d6c188859f1056206c41486f91b2e0a4c01380410f2e070a020c01b0ebe00b4019c20f1931009e1888599099e198c2c08289126a14843cb8f9d11fa0ae44b240218166047404e401b806603f4013802100362e3c1078cfe8067008400d8952804f008407e811d0036088c5e5802d004e4be46a6804119560ebc0b18033041e030c67f877119aa196c43b88670e7a499c9d340c3823a2f02020c01b004203f401680271a9500ce00d802101fa0474016802704462f2c47c894b12c249e4432900902c6385a013c11d0185008600d8027006601040b38021179603f495792ad070236e429d81870d6e363404d858322721be43a6887710ce1e444ad81c3841e341a010c0210386363c1078daa8387026c2c185590b3e1e5c41590090cb6336c2dc92b082cf059c07e801b00661a9c9578bcb2532049402080270ed20ccc26985830ab216642cf882d102e13b436b87450eca4b246ce82291f31059e07e801b00661a9c9578bcb2562009c2c18559042621f4408859f0eca0c42020c033004e006c02080fd04462f2c2c185590042059c0b1820f03861dc4188859f0f2e20ac804865b19b5070e2c182ad111d058e0b9836d02c604f43a84167805a2e0a010c4d30512256c3c8802110ca0494804865b125201761b692cc808303f400d8033005a030a019c01b01fa047401992af01ce25fc029805f02ea0102019c03301fa006c5e5811d02ce2e3c08e809b03ce049402e4167841e134c08e809b00ba0494166405d823a02e42bd9003014e0e0472c81df1cde40e2019c0fd0172009c00d92990262029c4bf8e5900662f2c957805300be010693a8e948067160c269803300824a64092811d0ab21da43b2822905b6372c2cf882d102e13b436b8745092e3e62020c769126900ce107811d01360e8c1e983f709a602e40538e59253204c44bf8125005a00cc2c185590eca08a416d832700ba21dc43e887f102e20443c684ed0b3e0fec36b8533095a0d444cd804080bb0c3470986f906da01741a5411d817204740538e58823b0fbc41f81e3026208842a18ede804f006c07e8167004e047435b92af044633f449f8c1518d21a9c41c8d1c823b059c00d80fd1796160411d809b0386362c08e41c3804e070a11dc581005a362c0618265023b1e5c6ad40278036009a061c3ef038e1cb494c92bb259e0f1c061824f073e1d9408e4167803603f40b386b7004e2eba0b3c57b1796134c01381670136070c6848d5b23e60856092802083871da46844167970a34220b1d01b02e62e62013c20f12b9006e07e814b003630a46a380fd0586006c013823b06b6026c05983ab02c635340b383c110c9059e1ee816704ba49e46af87711a1d059e97c8cf51a721dc4041885082c70b0c00d876919fd009e1ad8c7680370b0c07e835b02960c1c059801b0136302c3b88769183a30bc6ba8c2c80370b0c07e835b0136052c18380b300360bac0138d55025a1e444329009106e34043b88d50825b34541f08d3e804f052c3b48d0080370b0c07e823b060a2e54269855906b6026c0a58307016603bc0e681d7032a1044214865b0c5621dc43d816702c6205c4338e3904221e440e187b11a621dec10a812d0816006c01344299a1234cc6ad8771043e3562208c55902960c1c05987691a12196c43e88110b3e1d9470d430581fa08ec1ad8c51058603f41ad8c5f07760f941108c810c5605743db91f1027a213a161c0fd058630a411d835b013602cc0a5830519be320c69a835308221e3c6ae430584760d6c04d80b316ea0c1466a82ab07460d4c1938d630f1e34ea182c35b0476026c94c8125060a3352161cb6101fa08ec1ad809b02960b0c175841119ae0aac96d8d5288230d6c11d809b02964a64092830519ad0bae1ad814b18f10b0e11d835b013602cc26982eb0556090c16184111996336c3ce878e88230aac1d1832725b6356a161c35b01360e8c11d80b32532049418282c30eca3362161c2c319950c1612182ab07460d4c74e8361060a1fcc36b904f1d021d12175c23b06b6026c05984110eca32046358c511d1631fa11dc35b104a0fac1b6823b05d619ea208cc7d06e30e8c15c8c81064e31421adc43702e205ac33d42858572257a134c6b71a1109960168cb284732a4432d8a7282cb0fac13240fd81fa05949d08165154108d63b4895a82cb059407e8235040a081c3af8934846b059407e823882cb03f49d180fd046a08140b2888104d21adc4aa85810ed21dc41888371051109a61038205005a066447989171266160c2b087a5105a0ab42cf423581fa0594134828501360d6c54286b712aa2a6455c84a70b0608d21adc26901fa05942c08a85152a1da45278aa910422244457428584460c1c1348165150a0a143b487710e7e0d6a142c02d14d509a620880fd84d203f414282070ebe33fa1dbc24307aa0be2142caa101fb09a407e82070ebe2e8a07ec2690a3e12d40b2888101fa3844142875f15090a1604d8285149e29dc52d83530f1e1d5c554428581360fdc52c8a4d14ea06c415587f525b6204454e87590e7e167a134c3b7040e06f41348165005a35346958cff050a026c6148c7707ba090c3b8876904ba0be46ab43c1a012196c66a43b784d22a821d8c2ab064f0d4c3fb426982ca22040168a3b040e09a435b832707620edc1e082850ed20f843d58c2a87c3) (ReplayFast.packedGroup 6 0x3160de8c1519fa0edc634408584860be2025c163001a009c684400d8642010439a8021003621841fb83a9001a026c025865b064e21dc43f820710ce1e3404280c51c1502160d88a4c80970d4c1038a55153e1e3c531400d80360c84020855d0042218401683ef038210dc06e81630a8614e40b8816b001a081c1e683a90e6a29c452a8a9f157a391c1a982b924b90106010801b010a0274020814f02ca012c0e18167045a0f7412e823b0ee21d94662404b840e012a0b2c09d01fa2ffa025c041003602140c1809d10c229f411c87650095053e04e8cdc808302740428bfd004202140208165037a141404e820702ce026c0e181e707ba097411d8771029d08ee67387691985079e62c87691899070e65d876919a1059e04e80271979059600d809d10c2291c0b28166813b196404e416794fa1da45394165803621841fb812d013602741238a56825b218432c8a768083021400d8861008209ec04e8ceb14fe1da40f3408580360594042812d03861da407e8c0e825b081c00d8861149d0216010816502ce160c0c182e307b2006c1d58085037a081c0c4822d0c2e38e443b874d0df2483409687690eca344a116c0fd1c5a318a0c4c63d004e3402042c1650036218404281890ed203f4544408582ca059c0c1801b10c20d4c11c822d06c21fc480480850eca2aa211cc861044108b643080fd14b9088631e8aa28307026c31e837a82cf059400d816701fa30f20b3c01b02ca059c110804103061dc43b28d1c8443006c0b2820702cf218455c80fd89aa1ff407e4165803621840b2827b0136059c110822d040e302c3b48c2e845b294c3b48a4907460314193422182ce196c43b872b003621840b2827b01360b8c1ea83ab257e0ec40de82210ee21d945474221803621840b283d504f6026c17181670cb621dc39592bf037a0eac1d880211cfe18520b3cc31003621840b281670442060e13d809b07560b8c1ea8021040e0ce42af81bd19fa346c32184a51d563a8c3e785350911059e4308aaa82cb01040b18a2f0082081c0b18e2718bd058e0b182e30cb621e43ef88770f4a1c041ec8021086e0d6c4c3815d102a0cc41a88027037204945d08a350ab60eb40e74163805a026c1ad802714d6081c64c409d86da0592020c01b0082324c3b4927718d2081c531400d859e39f4006869080830d6c5558167004f0b2c4074021803602740b1818319ae08b4059801b0042026c04e8163030635540138771185601041038d0080832a5c544804110fd009e11680b30036008404d809d004e058c0c18d5507ba1bf430c88771856219c71c8083037a2ad2116c01b0306058c0108c7882c7006c04e80270042026c0598163047208ec3b8822d17fa091e53b81bd0a0a081c0a7422d8ee21a1c1ee83af0aba1ca423d82e30e02196c43b887910ce1f7c39e873b0dba1b6c1278a4f037a0dfc1238649108a1de4116832f06a62d72127c65b10ee38e40de83b1150908ee11d801b013a2e5211dc01b0166008404e802701360ebc0b18239047606f42c0855d0cb621dc4338e39203e1cf436b86391ada30643238c2c84771604282855d152e21dc43e886710221cf439d86390dae35b45538a0b0b3d08e600d80210166296c11c8771040e317a11cc01b0166008404e802701360ebc0b18a5b1d0616042ae887710ce407c39e86d70c7235b463e86410f922f820b1c4dd02c608863b8816683cf081c6634167840e34220b1c01b013a337400d809d004e058c010809b09ba30c41ea82e3037a0ebc39482430fce21940418d5882c7006c0108c80813b209477540278166006c01680210136009c04e81630ee2327c0c18d0702ce081c55b4183a55a4abc1c5828a82cf059c1038a53076229f20b3c207157d058e00d8027013a008404d80b302c6059c0c18583049621dc0c481bd038638e467186b71989070e61d86b71825062654786b7156d060e1348d5482cf00b489a83a51ab6160c125887f0f1a42ec1a9820714f9058e00d8021004e027404d80b302c6336c32d8877155206f471c8c2e82c7009c6ad409d804231fa013c01b0042026c05987690eca027401380fd0dfa31e40b18a7b040e33020b1c30705c6058c68b8c0f1512344c1d581bd0c2d058e1ea83a306a6355430c887f040e1e3438290ba81fb135428c402780360084075809b0166009c07e81630abe29da0b1c58119ba33243238cd881fb03f4294852b0abe058c54882391d7a29220b1c3d505c60e8c1a98705064e42ec3888a5481fb160407e8163182a30443238c0682c7090c1d58d091bf63afc36440fd8b0203f410382d914aa191c52840fd87460aac19388b281870e8c19340278036008404d80b318be009c1038a44813b1ba40408d6d082612f464b865709ad009e1b8820714bd00860e084370146150c0b8816b0ae5006e06180fd0036027432a8021004e384497c875f0eb6058c0b38cd519fe0ebc1e683530306083c47c41838c8a4974107828482cf252c1078cf482c725841078d0e8187009c0168caa804f009c07e801b004212d432a875f013a2f2c0618163041e18720b1c58118d62f945b48c7e818703f400d809d0ebe38440138655013624d4484895b11ee0624494409d81fa006c8b0816b07e6165c82b867a80831e340c1402781fa006c25a851f179616042ac802122c2057490486550ebe))) (q (q (ReplayFast.packedGroup 6 0x87c32180df04ca056c1428b790f322f720c4c04d02b6099402280df001a1d7c0e6855b01de0fdc0ca9387050a08b493c821f10ca2d4c5a48b4315de4024269821107ba1d3430c81890f621bec37f866f08121ffa026c0df0ebe00b4006804504ca01340ad80df050a09142724285877609761ba928e848b161401683db1712087c12e8cb682b700b40228265001a056c122858503de0a14557821f15610a160f78585037e0a142ad8abb10420a242698ab4851349e4432872922b20622142c1ef0b0a09a610f8aa8848b008c2c08a2316821eac5a540238046289c10f8a288047156c23d8269048a008c5a242698f56087c5a1422d88f62d541228b510bc22bc20adc04d0b0a07bc537821f14d9013657e85811602087c57f402380461582022c0df0ee2037c11680b304ca4be402680451a7a34fc1dd80b30ebe0dd46a0928f0bfa31ba022c02d01be056c05992f90776011469b8d390ebe0dd469d928f0bfa31b2022c0df0ebe161406f80b304d20da4698804f0f2e0494022426981be0eec0598375251e09a466c8c4f19a617f46684269943634ca0adc0b325f2329465383bb01661d7c1ba8ca9251e17f4272404d84ca08b405992f9001a00b457c804d16562cc459686df09a60174027858110d604943cb881909d210140ad42658ed2037a127c2e30e520eac3c888650fce090c517424783de29b41b18a66847707bc53742398256013a116c00d10aa2b32110cb1503f224ca0f3c93703f22c620efcb2103f224f206fc0df1745070e3228dfe82d72c640b58b1283630db40db4189900249e20c1c353158d05ae2ad84a1080e05ac416859f0a5e14b4242416b8fd2205c24e41678fba4a620b2c3cd272d056e24f8b310cc62cbc4428641010211b40dc87231ff905163208d44826b0db436a412d97e61e4461440df83f603560068acc818b1f4c574405d805a020c39d83ff0dbe2bfa025c16d1d89010657f8b030c3e1392019c00d15b9009e0168bf280370bfc7c7400d804e1d7c01383f30b2e003470c8027003600cc0a0939d006a0352019c0270eb6006c013859d009600341888599099e00cc070801b01be417401680410792009c1f9833500ba04b403f82711cb20b7c7248ec505da0e4c1f88dc7018a364c20a84fe825b038406f905d07e61cbc0e381b9256641e420b8415052e005c9438d9280bb038400d80df20ba009c02e939d005e035627f80c58e2e1b8c6cb405d81c2006c06f905d001a06e43929233115901063ab802680674824013c027065200cc00d8027179625145f84033818a006c013800d179625140199351005a327c2ca8175229e1be406a8583255a0f2c4ad874d10ee219c2dd873c8067006c013800d179613540ba8595018a00b42cc85750eca1ba42e084cf062213e40a281350d9a152c7b5809b05b608a47d0843d05fa3e2a013c033004e010400d8309041e2d72019c041018a0354013802d003649dc1848033028201741079339197a05040ea8381070639240ad815d061249dc32d82e310ee44044338351037245248098543226e1b5c9c78bac804f035400d804103aa0e0c724838102820c24006802d004e23bc479805d02b60594478402781aa0314020812d004d058e17183532201056e32681de825b006c93b800d150207541c08141061200b402e812d02c6056c0a785431252078c0b2c2e306a6171a0b1c933188a4134492415b8282189c02e81d5070a0e841c0850511ae056c2dc9149221236ec41382a9064e23620adc1d5070a0e841c0830924ee404c0ef8543226e1b5c0ad82a9225623520adc3d3064e109c496414f828215dc89b84fb0dda4df2096c91912423a2c48a40d58082006c06a8309041e342206ac00d12b9031600d8843008102161028207122d01060208771004d010602082051786010601387710081009e00d8599004e49dc1848776808301040068bba8097006c4218026808300345e188ae804f28ec006820511bd00860a2841b09fd003600691612412035472c807b0a3e006c430802d22c205ac1f9859720ae3844904872f038e1d7c978875b0eae0f240ad9078801b0314025800d0082008400d80fd10c202746668ce517fe29ec2c1802701090316025801b01fa21841038aa280970314020804b01360ebc2c0800d00420274096814f199602145fd8bdf0ee24bbc600408581360ebc042877118a24bbc66c4085837a36340428c4c829f081c062412d980a316c419820719d21dc466340c580820034010801b0e6a218404e8a7f10ea3a1c432404b8096009e32c800d004e081c65e404b801a04b400d400d803603f40108041001a012c04d8861154603142c183af029e30845f392ef18721dc41038c0e829f0f642c181bd01360ebc1718207029e49e417c886504864024631874f0ee21bf20a7ccf718de1dc430b8d3c818b06f461e8d41076e3232025c00d00362184110820703110036020804b01360ebc2ae80c50cb621dc433873d07b20b8c0068735029e49e40b1877118ad058e025809b0082031432d8877001a0b8c1ec814f0e6a0a920a7c0410e52026c1d7801b10c20084433814f037a0dfc39a81630ee218c41218c1c82c7302495f8c5c829f1cd40a78e6924f2499c3b88a50829f293454180830ee22a6a062c04b0136003402080210036218455580c50ee230c46ac88331901) (ReplayFast.packedGroup 6 0x7e444e40dd810a2aaa06cc95d010b1d6c06e872f010a00b406c81c70b2e0fcc04d916124121d2c28f8e3d205237bc288818f06e6114471940d98ebe166409c81ef01b208ea09cc085005a1d7c2cc8511119643ec5e580bd08fa04e42c081fb041e0f5c467822d119904e62cc88cb005a43ec05285111796160423e80bd077a0bfc97c813f05da077c0f382210c7e12942cf87ef06e620b443787e90e6e399c36b8bb3068a10ba042c0dd010a04e428f809a827302140f780dd027207ec106898c827302140f780dd0ebe2bd40fa89ca810b03743af80850272056c006858b01ba1d7c042813902b6003448b820b1395056e06e809b017a2ec4131413981ba1d7c09c4085810a0ba209cc139122e07e457a413983f6083c4604127925a1ea449340dd81ba04e43af82ae81bb04e43af872f042e071c2cb9209048a1f0411d81c101ba090c134870b0eb61ed43ab818702b6076c149828b024e081c159897325b625ea093c127139d0a2e42d847322fe18148a2412785c625d414982f1024e27740aa8dfd0dbe484479b83251e4509163af82450272479c3af8245078a0a2a165c5810f2d0a2e3af81391509085e09c875f269104e614b81390ebe0bf42cb83f30caa0be4107820d0eb6226c44c855d061a22541a683c313660b2c04188710f1a0594446828b0cd2145410b430d91361e44438878d061a2f2c288818705960594446430d8b0214543cb4305856e0af457042ff83aa43ea17ed32302730a5c3af82fd0b26144409c800d21f60fcc8b0905702fe25fa17ec75f05fa0be4882893485fb1d7c5e5858121f6003405e9061055a079c3cb875703bd0be62cb800d17624472176c93b03f22c7a175cdbd12690b6616c895f056e30d216cc2bd057223e2165ce0711320adc4dd41398272144400642c999b20b0e136891e855707bc4ac4289801a0a5c14482ab131220cc4ce42ab801a0a5c14481f9110e20cc6be42898c1e267a142d117111109762c08583140d06f625884a7165d05f6164904482db4db45cf415ba15208041068a8c824f3604093820114c904a672c81e0824f049c0948a8681ff05b48f240dd83de03744e6823b016a00b206ec23b01660b0c06e81ef1439037614b82c301fe0ebc39482f10512160411d81ef05b206f411c82eb038210dc2a1853901ba0aac142834902fa056c4dc824184ba274a0adc55d047607bc50189bd02b6090212ed04d01050906189905b0dae26d44ca825c82fb05f411d40dd886e057406e83ef13c62834165817d13aa0b8c1ec865b0e020cdc43b822b04820dfa175c0ff051208ec0f782eb138a244c43b8867010602d44dc42eb851207bc4fd42d983de25e207fc23b016603fc0f782cd8ed227f20bec0dd02f90b0e0f7894285130a5c3b88289055f08041068a84855707bc4ed42a5805a273214bc0b3047503fe0f780fe8527260c10389e48517165c1f6428983de26aa142ce311cf109a64ef820712f909764e8865b13d5090e4b88207138108ee0f78189135507be00680b5048a1dc400682d10ebe0ee4926825d047607bc06280eb048611740928b3f048a1dc400682d10ebe0ee4926876904ba03149c5837508060f2c11d855f0e9e21dc59e87a5076a073a121c5990486132c7f5426585662dc2123c24719fd093e6fd8d08848f084465e42459746081c11d424396521284593423f9bf6317a11dc00d016228ea0eec70103b908b62b38714843f161c38342118ac61f1206ac00b01a905961d1816482330bc408c414d832a05320c4c1950a01037e162823e81ab003c057400d81aa07bc06f800d061228ea0adc58106c504b61389019002d009e9b68bb2801b009c0068c28804f009c3b880de8067219c0964027804e003401981f911ed009e0068c2d001a00cc0ad81890b0a009c06f837507764a3c13280b3042230bc1d792ef17c908466128b8717c5062600680df0ebe30c20adc00d006607bc527405d870a4892019c033001b035400681f911bd01364a88837120d011641988be804721b40dc400d81be1d7c06f8771008a037c132802301660a14006802d0d1201340df858500ba0eac0ad872903122ddc5ea8b9b07b6090c85e87908313020c10f8865178e2dc4804883682b70eac5ce8bd917ba181c5bc405d97162e2410f8b80809b01345678acb2716087a026cb3116aa160c1164023801a0994026805d004616140f78a3f04d228e2011cad30b06008c565405d808a017475685c5231a0204833405d80ba06fc02680df06ea09940ad83df031207bc51e8a41049e28ca0c4c58504ca037c16588a503de28fc5208363146d056e02e804d01be09940ad82cb03de06fc55f8a63156629fc1ed824e82b7017406f837504ca22942c281ef137e2eca02ec04d0756099402280df001a01743448ad3067a2b3c5638ac310ca0abc195405d86ea0b2c4528bb315a6160c5688363159d0136132800d005a013402e8585047607bc536821f14d101765808aff15f22c0c2c1821e809b037c1ba8265269600b4026823b00ba13940ad85fd03de29b20adc1ef14e101762c2837505962294123404d84ca4d2c06f800d005a2c0457f8b03142e01742c1886506c6402457b804105962292022c0df0ee2037c3af81890b0a0134022855b02b608444108bd5037e0a242698bd68423056c1328bd882b706242c28045094a)) (q (ReplayFast.packedGroup 6 0x344bc829700120834725800d8012083c10380410012083c0f7800d03f600845d888c68043002410781ef040e22bc00690610012083c0f78953004200341e18045005a026c004820f03de14444aa8791009e219409290092006196c29c901b1251011601680210136002410781ef001a14444aa8207010a22e483080bd12c6362c165402d805a002410781ef03b500b600481ef07ee00b49a781ef0012083c04283cf001a14444aa858120c202f49b2831118ca0c2c30c402d8012083c06c40218012083c0f78d4e801300843e88008804300843b8802c804300340418009040a07bc48481ef001208144738045019e07bc06f80dd001a0dd400482050a222554036809b0472187c43b8867203e1b5c4708021015211fa06fc009040a07bc4848009040a0aac06e800d001208140f7851112aa01b42c083b525de237206ec009040a036604281ef12b9033e004820503de0034288895500da011404d82390b020ed42af81cd010a0664482893b126e187c97780cf10ee24cc45687a510ce407c36b875513c101160228008819f1604323406d801201b410082cd0012080403689da81072e44016406d801200b410281ef046901160f781cd219100b600481ef0789002651d800902b601140678771052e021406e806d029a082c05e802d123602140a680bd052e085c5e5820b060e175c06c871301be020c4af812f19b1020e2ae8083184621ba06fc8f9025e23c2036c06d017a00b44e6806d01ba0a5c28a821717960b2c0c480df135a04bc12089ae81bf02f44d1406d80da0a9454589cc80db0a5c06e8515042e2f2c1dd83e3038a0bc41d782cb00da27dc2bb88231c9e37046dc854723e20e7c6d1833f0e860a9c15489af252226a2036c3bb038a0214162836b01be038403689ac808b00240ad80cf0ee2011206ec9ab041607d414b88c6808b0a5c08c8085008a0f9410b809b17960ebc2c080dd029a082c0c7847501b20424484808507ba319430c41098aba21dc43e886710221cf42cf8639093e0f9a06ec045042e0a5c06e80bd0212271428a8bcb0b0215741858c54821302144e48a0d106626f206ec045023206244e28297042e2f2c2c089fb021227b2022c297010a2fdc06e814d03ea082c05e80451179037614b8bf702321cd404282850512144405e825d18960374084ce7725de0ebc44540dd810a04e44d040cf852e387400489da809b3034686861318c1002600680cf1722033c0ad8009009a1dc45178a3f001a15740f785111796207406e404d801201060f788ae8013033c0f7815b001a14445e59061016e02f40048269013616b4092804f12a6010469581ef001a14445e58771009a21dc43392671a9101360e08d490cb639dc629404184d207bc0b98369021100260678243001a02f4067815b001207e40208771037901060fc800d017a07bc2888bcb0aba02140208b3315ce20743b88b2e808307e40069061010a01045a38aeb171a1dc45a140418ee215740f7800d0a222f2c2c0859f1056402416581f9010a0104136804d16a6196c66c404d83f215740f7800d0a222f2c2c0859f1056402404282cb008220bc3c4882d10ce139431f869f056a42e433486a10dae184430d826f04ee140a004c009019e056c3b8800d017a41840f78511179616040428ded02d62534462804d1296286c43b863310ce09b43c8891882d7003405e808503de37b48308511179616042ae84a512be233426981bf1436092c1644009819e1dc400680bd03de056c2888bcb0b0215740428009129a0c2c0264009801a418406781ef02b614445e58581010a05ac272800912be258c464891d0c7e4bbc33683dd04da490c1bc892b060609f4805400982b60034830816b09ca033c0f78511179616042ae859f1056402400488370586098a004c1ef02b600342888bcb019e1574042896711a2248c1368009048905ae0f7800d0a222f2c2c08085075e0b2c4af896325de242a067c15b150a07bc0068511179616042ae808520c202f40b58bb103ce08840ef81f9094e033a0efc00d20c207bc0b58bb103ce02f42888bcb010a24fc46181bf1436249415681de82d7003405e906103de14445e5822d01360ab40b5422da64a08b2125c7290f221b7c3d141df83de00342888bcb20c224dc26980bd12660f0c2c0855d0e520b2c2cf8917105620b409f878710ce12ec36b90d709021cda067c2cb0b3e033c4159009160905ae1658cfe82b7056c3b287711a0d056e12a815b02d62aa40ef820b13f9077e0778583001a418405e851125f22f2c0ef82431b1e167c41582932012092c6474293903a31fa0efc0ef001a14445e580bd20c24be468c81df04d22074633416b8ed209540ad8a850416276c94c8125257607e40778583001a418409880bd0a2202946cf8bcb02d609a49b58d05103a317a0b5d36b010a2c540b5859f10564024582836d02590a2e1c081e284d32ec4006425584aa2aa43b48255115607bc704425584aa0a5c4ad42558ed20952131c65b1c25095614b893482b702146ad876902b50916042892f052e29fa097c3bb16d5033e5d88249078607140978af5027e0d94067801f169d090e5c8800c825f0b14097423b86a60842116c1ef1269085e35b8a0483b71d944ad41c1810a35320c7c3e50af647cc05c8254831302144ff415b810a342209cc189010a) (ReplayFast.packedGroup 6 0x20243b3801b0eba06dc031808d07460a0c02282a9025a030c66c812f173a03646bc8611004d03660fb8b06808b0a0c1d1815d131e19a402285870e9e21dc43c88670fbe496466c8127057a03849208b92808b011406c408d805a14c40db806320c201048e4876700361d7468488db011a0aa45d683af02da18445d085671af2336468686df00990236016853100b60034124801b2256263c1e58669011903e64968e97119d03661d180d9007e03e466c823b1ac103e61d182bd205607dc02540d9928e25444b489670bb2258a046c02d20c21d9c3ae8d090b0e1d3c43b8867011a3652066c79124ce3432020c02d016e4184298801b0eba141403c81b700c6036407c862508ca1414016875d0036418405b853100f206dc03180d901f218440068767078601842d480410552016c2b89003024a004c1248809038a168406683cb01fe04b40b5c0c3025e05360fb8b08825f24b449588d7081d04b609c8129925e235c4b4821112c503fe00683c30a6206dc02082a91a0e0ebc46d8bab1af233ca07cc8d308d1036638f84e2819b0a9c8e08873213e215c17792b921aa11da020c24904f246fc4c7403f92d207dc5aa401b801a00b43b380cd0b0e00fc1b68141037200a40da815d03aa0e84020857120c2393c1f4923905be467c33480d907a61d3c43f878d003603960fb8acc80370f4c16f86630a4223a445d801b0b560fe447385670f8e23d206cc2df0cc62eb446d8b17252621f43d7849101ee006c67980a58c8a302a01fc36d001a00fc05e80b9014a0b7c06c8e4d004503661b680ff025d0296016803f06da029c06c409390ee219c3c888e0807f00b43b392390eba15c40068093007e393c16f80a501ca4422052c36d07d203fc14e82a310e6215c8f186f70e4e0d0c0da81b7027a021a01fc093099a00b41b6800d24721414298817725ca06dc38c923500a600fc5d94093805a15c4006836d014a393c3b38663019a161c1f492390eba14140e29231232643bc89982df233e0a74049866910e6427c42b90dd09c21bdc39985550b42053409683d30e9e21dc43380e10f2204a416c8f0f01f23e72096c66302d604b409e842508c618440b983af162e16ac0c485631a1906262d5866b0ace37e20b9cb211a32304c15d866a82d7056c094879110ca40249498b1f1b922c520adcd191826190c67d414d8b0e236c1e9874f10ee219c470879112b504b60dc85e9000e0c0417d8fc4814b14c405b80a5002604b209cc1f715a504be05c897f010e04c40dc40ff87d208cc865867c81b302e43f6812d0a8604c407f40cd805a48e43ae8085967e23ac0fb8d08809f2d5468e81f712d100ce1418b1115ca0adc1d783fb084e14ac12c400d801a00b494e8c47005a1dcc042802d253a00340668587009e1dbc04d91d70452127c06c812f0272210c6578587106e193c43b8641006504e61ee87350302490c5fa8839194904be1ee8bef193a190492140d9922e247c47786410c9d013e027802d253a003406c811983ee2bea06cd29d19310336016875d253a00346594085805a4a7400687671961013e016929d001a246a026d04d0e750036178800d005a48e4196804d02321d743b7809b045203640a08c61190e030c629404d805a00341969239010a0334026804f0ede08a406c81411a9a030c66a4129a74e190431f8c1e809f0134066800d009e00b4042832d24721dbc114879125b6219466c90091d423372026c0cd001a013c0168085065a1dbc8eb849f023203640a08d110b0e013208cc02d001a013c269821501b104268ee81e301d30e046dc40d98ae216445d39002819b003401682f10135013e00682f1009e033491c832d0ece1d743b7809b18b2319c6498229018503360048c7b009f013c006802d24720cb43b3875d1a0e0ac46ad80c319b5026e8eb876f065a16441e1853120c202dc052809b002605c40948271071a017c0db872505ba376204dc0bd099902161f985911c3101be21d806e809f002402789110ece2432027c0a90ede013c054800d24721d9c3ae892d1c56030c4b4404f801a02a41968767127900360068acc8097013c595400d801a03643b7804b010a003406c906107ee0b6c114814103ee1d7439a8505013601044ae80c3125101060a0804081370bc43318521246238848c98f0f03b23cfc0c9836d037200a400d404186da0102025c00d03ee2424054804b12a61dbc042879110ca402400683d10b120fdc04d8229081e25640df883704be23fa04dc4d30ae20f0c10a9002809700243ae8956801b012c3b7800c809700343b880208083012c4d381b4801b2dcc0168773001a00b404283af163e1d74591858701364bbc58a400d805a1dcc006802d010a1d7407482db0452033402040e99a0a02f4830858905e2342439a8e77106e410c6bd40df8c8218fc604400d805a021400688c3117e23341848763119223442c38859106d0036016800d0ee62412006c589005a1dcc0168085075e003449d92ef013624ca042c08501ba037c070c1f715a1037e47480dd8ece00b206cc00903ee255a042c085019f1dcc01640a98012255a04dc0bd04520b6c3a380e901d608fc1758f10810b00b43b38d068107483c9c0406d8eda00b2022cd5912ba12bc693404181d203ac1278f10805b00245e640218012340a006c75d127d00260048207041a)))) (q (q (q (ReplayFast.packedGroup 6 0x44f463b4187829626ac0c3818f243a06f20c3c199037e061c90e89310ece314463f8355188d06fe90e8c7883331d740c7819909a6052c90e89c51902175c10f8c4718a22dbc0dec1ff14b506660c7921d1902052c4d584d3043e487463f8c5107d607fc1188a5a831f487462f414b8eba4874640863b031e48e490e8c51243a06643b98c5f037e31e40a5867f14b6311c1a982e3242206f20dfd21d0ee6317c91c809310ee219c3d481bd8ece31fa0ccd21d0c7606642b580fd10c21dcc35d84db0186317a0ccd21d18ed063e0eb808c8313040c01141738c7e30720a2c67702e6190c0a241739c8a350a0b8ca4d0c822a720b6cdc915b61904598416b990a2cba0adca511c8e2a6a0a6c397003e0c5209fcf2703423b9209cc32d005904c60668376825b080c06c412993e62ed4349869b2001023e0d6808e824f0ea492e411d88c242fa022c56b20ba011208cca8d03e6289a07fcd0703e607fc51440f98b1a1fb2074c5410a7e09cc93240e783e62b3a004c0090d72198c3b38bcc81cb15c447140e1894640aa06cc0091549033601680c38eba01ca05bcb3b013b07b451d408d98d648745944073947601cc3b38d55010a02340f680c3195a354c59b8c791a8e02741598b96811b0e9c2b581ed016e0234061d21d166d02363b786fd011902de31d8b36811b023424f8d5318f22894696408da1ee16945a58b2d15da15fc97740858ede3542039c76700e501e68dc8433239a4bd40d9407397a601e451d8073010a027490e8093011a336c06182b316f1024e7508e82811b18ec90e887710ce1ea404682650185023631d809d1725021603983a7196218ec90e8587188e4bbc65140798ede2f3a02bc05f2361013e5a181ed155d01060068bcb255e05d411180e70081012e0258ba2809b00345e592af01d24ab2025c00d179600b42b8801b01ca4abc0ba92ad0446039c1c08db9008325fc02f927525a100fe0a08e411006264405c81b3014e361201bced5006e3f9c2258fd0806f113c9ba401b801a2f2c05e80b7005a15c489d85310022004c3b78d7309990036006801b027e00dc1f1835d20460a1c1b7853922ee003400d8037050e098201bc01b027e00341b9803706ba408c29c803f07de45da01fc03700360dcc00686e5027e14144c581b4806f006c006929d1762239200dc02d0ee6006c01b800d023a00fc64c4037805a1dbc00d8037008200b42b8800d1c9e012c0fb8afb025e1c3c09e807f03720b7c392804e8097006c48d4041805a0034404801b007f046448d40379932006e0168773003500ce3b7802c803700b43b7801b005a1d742b8800d0ece00dc08e80bd0082050402286d70e4206d40ae8033007e058c0a68928807f00b43ae801b0ece003401b811d017a01040ea83a10ae2050402286d70e4206d40dc805512fe13641c481c509f6123c2bf803302ba341c65e87010cb6013443c85250f0a142a019cd09050600fc66e8353009607dc019404b92ce1d4c47f4045a33a13fc2a184950b4901060168037017a003408e876700361d740228041009603840a6404b801a047449482e306a64b4c4634041805a1d7400d8767001a00dc08e80bd008a341c65e865b110621da01bc01b005a15c400680370e42010472782df009605040ea84ff0702464c01a9109224d012e01680370e4a15c400680411c9e0b7c02783510ece006c3ae804500f2036402580e100ad01e6016875d00361d9c0664045808a2eba027c00d0a0a16441f78483025e1c3c9718827006a11a2022c127009d010601b8351005a1d9c00d8571001a20241e1906120060494022804080af0a0c66c82bd081e07dc585404b81261302022c05701b201140a681f70186084415e8b42808b024c1094041805a15c41e19003024a41840068809006e0d443b3801b0eba34241418129007e010410881f7168d010666c8ce1057a103a01bc02d0ece006c3ae8505008200dc38780852392011404683a301f201e409280ff01c233645d981f7095e012c2ec8b0a81ff148407f83530186084416c40ff85e624aa07cc0f901fe03860fb83050185023633180e1011a2194804865b116a336465c8c031fa503863318cef02b633ec6b88d0e810b050403cd19300f1011601680370e1e01043b3801b0eba0114093803e80f306d49188192808b33c468e8d11127e346c67e84af075e176201bc02d0ae200340208e4f0ece006c3ae8045019a0b7c04283d3025a01fc03c812f01c219a401b82a101d20a7a01bc23d006e16dc2d7860b1b5104b600681b9036e04f4098812d07a6141407081930cd2263a042c02d0eba006c3b38041001a15c47278045019a356c042807f024e04be2c88b58824f04e409340858a0a0034016801b0eba06e40db813d026204bc0b88084825f064c096cdef0905049e497896712c623fc1a983cd0dbe1d4a066cd0900af341c6bb9043011901160ea92bd0702464c884896c808300b43b3801b0eba15c40068809078614c48309003024a0104022805700a60334141812d01c219a415082a902d503fe0fb8b0e81c3161c3a7887710ce03643c8809301c207dc5a140e187460af492080c31725036607080f8819b00b4830876700361d7468488db175a0ebc04688652012196c45a8cd9197212a4259408d819a35ea022c02d20c201048e485710786400c0928531001a) (ReplayFast.packedGroup 6 0x9ce3b78254842f06b401681af042e048e2c881e30716477403d810b109e04640914217805a06b42c881e307de477410b802d035a16448ee87ed00fe43ca096c12d015101c621d807080d301a45d9427188962eca137c447176509b62228bb284d711045d94269887e2eca04dc8090135077e1cd81de84cb08049ad414d8712053208ec5d502390236046802c84c702b474c42619a0a34243358b1684bf47348cd803684bb07cc4d5425b8dde1f2a12cc2331f75095616b800f05b9093e0fd8fa4827f07ec09f424d85720acc5ab424b83062eaa09ec4c5023202043d09137027a109475740f184b6172413e82bf0fae1f54423868101e1091607e820918c905b6521866d145d05ae0b6816a840b41dc9b18e8509de1bd42108de5203904a60948bb5040a2ed434786951f61019630680650b1a10e2121c0910bcd04ae5d28a3502562df20c5c0551ebe46540c5424181ae0a8211fc1b9047b179c4d5411f823e048411d4213a366084a11dc1b3042508e60d08efc846b3d3c0cd8efc846737a477941a585662dca01bc037034908c62518bb2817f404c0f186cf017e02442e740bf9b461abc05f422d8b6638da01dc46b00762eca110c407176505469368150843f13548d24217a21a393210ac2dd10120b7a0a7c0b3029d0046219801100261aa2109c1971355083e87a820f126907a658d81e915110846058801a841f07cc0ff889e841b1634016420ba43a00b2103c4c5040d05561c082a281ab05544d5408f80ea023a01dd23300760354778415582aa179a103c0810312045a102cfad0d163eba100c56f005907ee0fc817382e62d9c5e241738c8205ca0fccd2f16ca19145ec404b81de012a0fac5ff2555067e7a38fb7033e3bc20f7c00f208103562218ef88077113c409400f805a003c16982c705a202c406a803b0c961d7407e81ff154e02343368aaa81d319b45e9403b8eba00ec2c880e883cf2a540f481ff162900ee0f382c705a603ac01d8fd483cf043c16382d301d600ec0f3849f03de07d45d9872508d907be0f781f588963bf20f7c0d50162003c5d985ed1d8607d40d081a703de3cb20facec31dd2068c76c81ef823602b40a941e7858e0b4c07580d503f207bc0f38ec3087607d47b38efd034e11047dc41f9858e0b4c0758feb058e0b4c07584c517661c940facefd089a3fe20f0c1e1262507be77b81a71f79079e2628bb283af03140f980fc83ab3f040ce8f4e830718fc67941198a761af201dc03b01d302c400782d1262500ee08985910162003c333803b0f4e046201dc1830e42164401d80e9077a0c741c582e720ae4992074c5910306169400782d106ee20941f580e8830718ec2c880d50cce0754050818283ab37dc21280390bcd060e06a818303aa1f620c1c0d50306075601c802f0bcd060e2ef85d50eba1c9c2d98185023304148ee403b8bc600ec87f90f681ab003c4d540b79efe3e1c2838f3a812704640ff81e9163d013e0ce81a71db9003e05b800f077a024c01680d5098a073408782d3058e0b443ae837301d60fd40dc81b70236013c2a0826b04ea49946db863700c6377205bc00f021e0d9476881b6809f043c016800f01aa131416882d306e606dc0dc811b058e169413f854924a20ef404981cd04d609d476892650c6e0fd40318db71bb9003e04980b7005a02c400782d3058e0b44154875d0ece07542c6868924d22e8c7c29303009e079c59e404f8752013c566929517a5024e05b802d01aa02c4007810f058e0b4491c835f0c761aec29d856f0eba060c3fe80cd1a0e34040498d7b208622d2049ca850fca219480480931a1102de01680d50162043c16982d1016e0d7c35d853b0ffa060c0668d0483070dcc20681b70236499205bc2d305a2341405882d3016d035606a82d3179d0356016814b05a2035458b80d5029602c450f876702962ecc16380b501aa060c15483a715861d745688ad324d62b2a0c1c4a3165103863dd8f670026002c0db81b306e6056206acbb301620aa406a818303ae03843b381e783da2aa2070c3a901c1075e06a80b103ae1d7433681d983da2aaa0ebc0d5058e02c4980418381aa02d4058814b261d03f611f824f18d1027642791dc801f00b41688183093e12fc2628ba305a20b1c169800f028200b407e81d70eba0aa43b3809d018a0764578874915cd076659e8a251651075e05b8d048307003c0a3802d028244f40c140d585a22e8a007c1db001e043c0dc802d03b217b2007c1db03ae035416982d103b6075c007800b005a043c0dc81b301fa0db40c98721273d03f60a580fd1a09077e1cc824c83b715ac01641d7805a043c0dc81d703b3150c2f241d7a4d24a24087935509aa0756058818385a205960668ba2809f21dc43f88670f1a0fec02787a902ca2be40f68a6882cb05940c181ed1465013e6578791009d073629e91e08383201c89d41bd8eba00b20ccd29d1355052e0a5802c81fb218407e84db0185052e3ae814a831f19041d983cd05720d5c92e418786be1f720a5cbb3029602343b3863b17a62f445df866d094628920a5c773174502363b9921d030e31dc2c8808d097e199a046c14b1356063c3ae8199243a075c0e08c79011a1d9c63f87a910ca402404986a30379070690e8c80837f16442f64199a43a317c0a58187135648740cc81ff18ee487444b8a5a8333)) (q (ReplayFast.packedGroup 6 0xaac50f8735009e0024155800f05520144059816b00e60f4c5df8567024e0d645624073855606f459f404f8556033c56480dd001a01cc02782e5011e026c1558a1e81370374155800f005a02cc21580e5077e05ac59a81250226043c2698563258a21ac40c84ed09d61b5c20283170f3e00da047c2ab1679013e03980dd0a0a00240ca82ab001e06340278a29161e02cc1ab816102d6198c7a1404f8a0a0aac0048195031a0374007802d0552023c2b880b3085605ac3318b350226043c2b192510506013c093408f8752286474f875d145501ce00482ab05520d441b380730752023c21581bd14323a7c515408f81ba0024155800f005a0aa459a8563011e02cc3ae816b05060a1a047ca27149e063c50c40738a0a0aac929836701ba00240078a29161e02cc0b0816b0cc63d32006c0090556033c0ff8b16801326ac0168009097e003c154875d039a00340cc8033021e01cc08280a304e609d41b980dd036e06e40928deb00c6018401d86110e3e37cc9bc82a70cd2026c949887710f61e943c4808f021a1a7451f410d801e293c5208641147d026e06781d9175d023e067800f043a07b40e785691a0d01ce1558acc80a30aac0678b16801b0024016856d097e44ec05980cd05690026067802d13560034004805100e6023c26281150992043412a8ead019a026c099814320ce04aa0a1c0271eaa0b42099c02d0ece070a095d23523b246e481e409b801610cc013803906da08fa047c02d00e60144067876f06da09541f4802d001e041408787eb055a00ec0db823f20ba199c28980651b9d01ce028802d0556033c00782a90c2201cc360825507d20414087875d06da1c643b38ead051a06dc11f82f70792198c066803102b2070c3338ebb0a8e0d04153866904c101ce028802d019e003c26281150992043438c825507d21d74756836d00e6478c0db828d054e4ccc3b383c90386000475d834080a3043c7464009821e26ac0068365005a06640db823f203a05ec0bb8051011e44948668deb0286003c01d80090d8218041298265055e026c15e408f847e003c01684c509924d8c8dc80270012037415782bc80a30d9401681b702f64074067808f098a13249b191b9004e1c640288254811f0d94067808f00761b0412a83e90e3241fa047c365036e05dc11f814302f64074007808f25660b0c212408f801e0b2a006c113001900f632189f0801b26ac0168133001a023c0cc85710556033c00780ef227604642d29133058e1dbc3b387250e421c6c12a8663006e00ec89b827b083e109403285bd0b5e10e401e806303f63ffc09585eb1d5220ec42086810f2a08bc0388ee082573c047c48f770bee3d4a006c133005a26ac164800d0eba00b4262913b0ade155c2c685ed06a20aac06782a904e60b3c157837302560a0c09382b0825704ac6834273805a033c139400d805a1d9c164813313561c9401682470ede0032123c58d048e13540d5843c801b033c006800f0cc60b4c15782be85a7033c006800f0cc6107c20e800b0b5e10d415782d19fee3f7c1378efa859b1634829878105e90b2e3f58432859304cc4d580cf06e604c45d142c79dae36c4162c725006d0b0e2d787eb08710afe77d8fd3264e3fda15ed0a1056d0abe155800f055d0aee66c8c0319950ade77d8fd304d63f7a099c133027b04f415b42b181a2341a09ec02d02261e82099c9ab005a1dbc155800f01ba044c087875d036e08fc09981990fba018c01d871f0562189409e42b18226003c0fd800f0cc60aac06782b1177e08c47f442b78556034415ac0cf17450ac666c8caf159e2eac5eb8e9717b50abe0e1815b82d607b40ad42ad836e08fc01b811b1b5d0aae016876f0416033c12a42a58b62106423c4171846233ca0adc15b149e190c0b841c3819e003c06fcd0701be304432081c31a5d090e0818242853f3cc40d18fbe852f15c4016412d9dc609ac7c940a9870245f2010c771098e130c054812d0042082402589aa825b130c01084c3098e04b2149c4f3107e348436542898ce63fba111c20917450776048823e82fb26c45d141639e2e3c5498f8f1882bb026414440d9805a1dcc5d1829301de0adc158820307f2012c06c81eb149e28bc2c8923907de088c3b08a3303c62f2c521815d03ba44040b1822b05c228c40be844910ba19d440242939746012c15e8203147d0a262468478840b081c1024219a39a086408b4287824e158c0f98b34850b3d047db85071f85091e2c6856b09aa4e7c27d85df0e421c5c11f8455048d0a0628b843484eb166c8b89204848f10847b98de5047d07c63ba802c818726ac0f88acc81373684959405187d20142043c375001b003404d80870186091c50f40c38186003404388ae83d709d450840878136003414081eb010d0a0604d80c3118e030c982427784062c5a13ac8a1048f07dc51a421783d64c120d6c02f035a107a0d7cfe31fda4b547eb41ad8ad64a22091cd1b1a2632bc58f86b51985030e016800d06e6048c0618ba2825704ac1238b7c824706b40168081022203e62c6811905020702043cb170406287a006c02d035a00a4047800d010e2f2c07c873924e9023e0d7857120060e0c088809f0232023a043c02d005208440d6800d23262f2c043927508b21e8204dc02d035a06bc2c891dd03c60e040918217253a15c404d80411b71) (ReplayFast.packedGroup 6 0x199c01640c98b1e00b205ec591005902e625f802c80ff169401640718b4600b2037c5a10059015e2b6802c809b05c4682404380424bf201cc1b5010e06ca015cf93264e3b8a010c0dd1bc1007e02b8116803b00b425f8009022e00ec934803700be163424d91b10251006e016856b1099001601685470a7e15441ce854d1752021401084c50036001400e8db9003e0e448c7872d0e5e02f43b9872f01d61cb433182db0452398472e810f18c9007e01683910aa20e742a68547010a0084262873307361cc43978f69053a0a8c42b90dc80370014093802d0a7e001480180310aa20e742a6854717520214262801b1356008400f839b0e5a033c12a8279234a0134148910f0e5e03ac1228234803b00b439685470a7e15441ce854d1752021401084c5000a400c018801f0736033c00e802b0072006c13c89ab234a443c1488052807314fc3968db90cc607ec73a8db51cba0fe407b88da805700b42a3839d0aa215340428005098a013200ec2df024e0952002c02b007200b42a3839d0aa21534042808706da0654399873106ea188c390871b06e601fc0d58b83000a3ae46c1801d0aa6040200ec01f0aa2151c29f854d1c1a37341808ea4800b00b426280210e661cbc22990531b06065475c86a5000a3aa441e884120ea1e5403880d902020074846806f04ae010c16f8e2280ff0dd40168547073a15442a68085098a151c1c880b8807300b40158547073a15442a68085098a00e401692bd0a8e1dcc1c8812f00c100e6016802b0a8e0e742a8854d010a13145d4801f0e661cc41c883970c4601fc0db81b9023600e4031909701920a3c12d88051d6610b41a38193025f04bc70c40c98062056201cc1b9036e046c01384e300720c5c0ac407f805a151c1ce85510a9a021401584c5004201fc01687731ce200b45d1806107f204bc12a8e568173078c030c1eb042e09dc45d402b805a151c1ce85510a9a02142628391026e018409c814d005604fc06481e30ee602e209fc01f072e1bc418b4139805a151c1ce85510a9a14fc042806108be04dc262801f072e47f49ab830f09f2433a030cd83005a15441ce854d0a8e26ac09b81391ba60bc404281010336069c00e8df51ce20c3c76385cd0e4a3ae410d9075107a04fc71a806106760b3483e413f8bde3aa209bc02d0aa20e742a68547175226ac04284c5026e04e40a88dd2827306846c14137805a151c1ce85510a9a02145d484c51d6104ce92a802c825b01648d8402788d2009a029c5dd00a5049e01680cf0162006c40489ab224224d40f988c68213177477340e58012045a062c31b0f061f8205fc03520f5014e0298eda817b03ac331816b018a3b3a05cc20f1355029e264802c813b0024120400f833e003c12c826d00a70674773404f9f26202c7cb404d809a00b494e89ab009e07cc49a404f8082231a026c02d253a26ac8908041805a01340598041009a02f409c80b30af6013c80180b9014e100446a82d50266014c2c891d7213a12e424a86b312fe02748ee80630135027602f812d004d013e02680b3017a16442bd838120ae078c05f90f6809b013c01682110b2215c40268187200602ac04f8e590515013e016810901ca1d7409b8149024e00240278931109e02740c5811704161324075806100123c240464127829e0424072814902721d9c093813f0ede198c1274011802216dc218414f821203940a4813716de04e40a78293024e0b520a7c139042904fe46a9109090504f61268ba282130424016857101562c7409e8191022207948ee81a9200504f60168767027a00b408480ab013e15c4093814f027e2c7400491dd022e061408d84c50992436433181431eea0ada0a7c02d02120024093814f022e13240fd414f8ae204fe08390f6827b00b408480ab02722c741bb823c826715c41c88389052a400a084c1390212049c0be88de8213049c016810900a615c44d5813902662c346dc81d10ede0b7c331813e8267049c0168053135604e40f2848316720b541bb812a821315c42c88108817f15c42c880b912fe123458e811b02fe1a1405f412d8e4a26ac095cf8d034e3b8a02ad1d70059014e02980552059014e8ee8053205902360468bce824f04e410889ab044602c446f41259fd23f4c96a8fde822b3c140164113898a00b2087c1f701bd04363698f98820b0e0491740e79dce3ed41358fb6814b3f2c779826b1fb1026e0968f96810b168c406403d8ee60036680809b097e34b405283d3010a026c25f80b1001a10ac3b38105007a354c6568567024e0d641a989ab026a335a01ec6870079003604d84bf098a021434380b1001247243b38663020a00f40068f94814b1d746aa409b8eba35540598d2d013602cc052409b8136199c2c88543029e039a082c2b91855026e059809a81cf097459b409b8eba026c6968d55014b1d9c6a980b1010a1a1c3b386630eba475c5a687fb0afe00243d4886520122cdc3a7866902521c940f982071355026e04280b10012472404d8d2d0d0e08c41108f910ece0ae433189f11f9d026e3438c331a6a0ae432182311f3a1d9c331400d8442351a004c13d001a002415582b503e62cda047c1e903e607fc5114073814a341a028c0e71755013e2b88e0e801b00b43b7800c801f3d1c7a4826d1db50036004800d03e60ad2006c00d0556037459e400d801a))) (q (q (ReplayFast.packedGroup 6 0x560198000801700ac7d140018002002c06e8de110c6010a005c0dd1bc2002c11f9217000200dc036871908623d9c0b8400180021332005c0010e4a133401d80370106176a000c0dd037a18e400080a100e246fc0058075014600e400a8725007a009c0a189ab242e011c04680a501d22f3a052c2391e65005606e9215014218e4004806b00de028c05d802d00ea005401c84e1000201c4005823f09e2029201cc0a10c72002403580a300020374038800b0072176c052c941004d028e08880a0802b01bc00a8121255200b203ac0dd014201bc33180b1019e01d407c810b03c101d600080dd014201c400581bd237e01bc31c800900d6198c0589215017600b408f807509c208ec05184f10ba2009a051c23b1da6009c38c80cf037a009c39281b7135608d42ee87410dfa082c0474075800203740508071001618e4004806b007214742ed8719004d002e31c800900d6198c0588de110c610c421a80bb0072002c031850d042606dc0d9837300e9028606e80091bc20c7c021c0a10086063a050c0351ea902767f38f991e2e45947c04097a126107400c841f0b5e0a6401d406d814a01b477692d51de1021e004845b0fc6045a041c1011016097a040c16b03e6037a039c26b1df901b6052826d04e23f22026cf7b06460c947a8403f8d361a647fb4039841a076c10f4013812a045a002c00b083e083406c8179007200f4009807320ce029c97a80b1000a027401f877d08ad00fe04182be800b083406c8073002605e401c916d000a4bd405881c50016107c0db813f1b36013436880d3007d01361fe81bd07e900fe15f8073014e020a010c03d041a036403980a7009a10d40588167007e00848e481fb057d013601e820d014e10d42da8021010205bc287804d24ca076c73e815d039600b2026c17502de00f40318045009a029c21a85af0042107415f9265010e0afc0368173021d021e06e807a8103020401e80450072017421a8609006201d2041c0dd03f502060bc803900ba4bd203dc15b01bd004602e8045007a00e40db807b06e610c42da85b7086604fc0058013001238040ac916d038a0a5c05880050022025c06480cf01050176022803d007206dc03d8081057e029c0a081470316033406e80cf00b90206850818b101501ee01e80450012045c01b805f012a41748e4407580f20564106811f0a3501ce080804da39200da01ec0dd007a011401390770076029c026823f2142485c80e82d103f601140db823f02360024082826303de033402ec24b1a0d013601e8045004e00ec026806f019e017401a814280bb00248e481db018241dc05381071ee200d405085df054a017401c84f109ea077c1c38df080bb002431c8105024e02841a881ab1da236140dd80cd037a341c0c18122809b033c022803b014e198c168803d01be07e40a5815a807b011401d80a7004e02c40208137239200fc0a0813524ee126401e81b905a20d440b58181057606f435a8144808b013403a8045010202cc07c80d9041a10cc2a1808700f6033c86d819325420432026c04501b2020405980f900ea083421985430fba06140c7404581b20324026804500ba00cc06780fc80bb01140438189009a19a45d1800900ba4a3a022c045009a19a4043818901f201d404080d9041a10cc29c854300f60024066818f1d6a01cc0bf80b5014602bc6ed8deb267e45a4341816902aa08da039c081010e01d406c820d086603e4022818f1d6a033405e80c900f618d42118835018a08b2022c08100f601d4039871d20f6028c38f804480e70ad406c820d01f201d40408433017a1514043807b0066033406e871f00e602d405181870efd01ce02180d10249013607c80d9041a02f42a28073019e00cc040811500ea10cc043807b01ba1c7c05490db00860494068804d1fd50346066815b01420ef418c40a9810e01d405a80a3030e2e8c3bf80cc80e7021c0c480f900ea020406c820d086602f4064854500f600240ca80cf0066037409c885701a246ec05480e3208e01cc0be80af084604ec0b240e38012021c0c480d9006604e403a80d1237602a407c8081041a10cc05a82491be2063a068c0d9006604e4043818901c60364064803310ae03e406e80cf00ea02041068433017a151403d904700e63bac211817c80e710840688073024906567fc8feb263e3f8207cc06f01b3020403a814d01b203e40539073179e1c3400480a710c60084281407380e62e8207cc0f9032a036207cc07f040200240a6808101b201ec03a84b710c603e42d785b5014219940fa8129179d03e62198d8501f10656040807523850366088814d010e020406c91c90326033c08641939f6e3eec96a8fb4821b00248e4819107f2063c08a8033009a010c7e58fe919fe04341108d2e83233e5c7cc92d51f25063e0c78fcb1f924c7c7e8418f831e3f641348fe6831f4b540338fdc810b3dac96a8f62805b0214016400d801a00b201ec03d0059062e123802c830f09d40164185835a00b20bfc20500590196032802c81f303e4016417da40a00b20bdc4fd005905de103802c82e3070401641618ff600b208cc119005905460e6802c829f06fc0164045808a00b20a6d2690059052631d802c827f0d7c016413984fe00b209bd29d005904be89d802c824f463c016410fa48e00b2080d13d005903de87b802c81b3) (ReplayFast.packedGroup 6 0x82c00480111f4e0acc542402b801a26ac01980cf007900660de8033003100a600280090486045a013c00500a9009689280650a35005606e865c8027080c5d1400d819e002400280450002003408b8013002a00dc01d80fb00be005c012800f06e60db438d82b5026205bc0b840258012001400a80450026045c01d805f0232003482e80238e4205ea008c16d154d003600481770001000e00a89ab0022466400680cf0c4e001406e872500060a5c02a812f01023efc0ce81a700363d343c18efa80071c9400a800d019e189c01189ab00123e347df802101be082c00140238e4a00544d5800d019e189c00d8831029e192a00dc1a300120a7c79283f901bd006610580ea802b0034004872502ed00460068627037a03ac0088015016217ec0068625100a001400481170e4a02b414d80d702ee38f406a4011801a189c0de80eb041601140588010802b00340a780cf00121c940bb89ab0162192a007c005052e02cc0978da52351001e00381fd04122a12003c8db03fe2282001c003134a268a001c1ff01e500060678001000600bc00384210bbe36cc00a87450162001404b81db01ee01144d5800d001e006c98f80191fd1006e00c8ff6801f0004001802f000e10842ef8db3002a1d1400780b1000a025c0ed80f7008a26ac8e68fdf003300cc0404015800a0004003809703b603dc0018045002326ac005c0cf0c95001e23d8003001e47340068001005e01140028009020612640038fd91fbe3e5c01f91b71d6a002a003c011001a00140018103016602d4000849902920114004864b07ee07c40038fe71f4600fc9144007801a0014001800f239a058c022800901de4c7c7cc8fe90d2e0b047c08651275e001a008c003008a26aa006c1150006000438e8149001e00443c18033000601144d580010e3a052400780cf0e321c940ea800d00060114000802f236e0d2c007845b000a0024142828901ea02dc1fc8693009a330a008c0010006047438e80110a861c7c8ce40118002000c0a6871c801f000c000820d001e053400c400f800a0402001c0050012000c08b400b801203bc78a8f971ec603c47bf40038002001401a8003001600ec86d80bf02321c9438f8023233a26ac048800e8007076c02b91c8800300140048003023200040368117010e083438c872503ba146a000c103000a000c00084b70021000e0028003006d0006000801b000a000e0c78059008a00a40444001803612dc00d8033004e424400080451356005411580cb000a0024077819104fa00947b08fc90bf21e4c6918f030f7e000c83a8227037a3f4c06781f320d23622012c0050066009c8488001002a012496a8085004a1c7c38c8725035e3f940af8192804f000400a822b019600cc00280090bfe17ec0c882a11e1231f43498fe125aa3f52000c0150456032c00280091f3209f401380010bf60a845b94001804e00140048f991f9600cc00d8045135600548488f6b00563f641128fe90002033c0a480b30c9500ae01384b70035009e00a80051f96006c0c78863000a08ac0658009013a1a0441d8f991fce17bc2e186051b5a3faa00dc0cb004d005600280151836005400d80670056419c7c1402b8196005425b8027800a039200dc01520ce3df200ac00500da011400d80151ef9006e00d800500da011496a80151efd006e002806d008a3e0400ac029236d00467898f1525aa3c5a005c005001201fc1068218800b01bc038801102ba16d42d881110056029c08980050c52009a002c15d0b6a02e484f8009022202ec04c802b0226022c218806304ce1c6415f800b002a006c4d5805d0009006e0888030802b044c088802b0012002c0db89ab005a3b0a008c1110226004439280151ece06dc02989aa802b044400d801500221c9406780dd037a047c01580a70226002404d82b7008619a401c80fd07f2039a01cc1110172029c004820b007226ac0db898f0cf6499403d40438226044401581151fc201cc7ea403d9a0a07fc55340398172029c010c0810162079c049863f01fd004600889ab002a006c01581110226002415f800b004e00848dc91d9006308d4016c68d021d0086089802b0222009c05c811f057e029c4d584d50a1e08ec018815302ae02c4029885f03f5004600a801b0056044405c8113004e004426a850f036e00161b98005004100460158111004e02e408991b90362004200ac0b90226005200dc113001200b40358639022600b40e2802b0222041c05c80a70012033c01e802700361fac01c401b80120e6408980cf070e07140e381110a9e02b413c8063262606dc9a0843d003601e201ec113005a033c1ce839903920e1c0e2838f072a072c0158111020e02e405380090e4a1c7c11f84f90062074c0a980e1018e174c1be809b23aa1aac14e92c716ee06945d140398016009c83391c3199e4b1c09e8b768057044c7b880b923923dd4004803d022200d40a1802b0b5e16c40ae80390d2e043a015c111022600d405c8f75001200f40a191c91ee216bc2d8815d0072029c01589ab20ee041c77c80691d6e3c647b68fdd1d72089c0d087b31e5e212c27a85f10192215c7fc403d9ee216c40ae85af093241dc8e484351016083426a802d038a0e1c1cc82790fd500e67d184051dc6076c1378e551cae013c7cb820d0a1a0a02015c0b9022600f2006c00d011d)) (q (ReplayFast.packedGroup 4 0x33c00689ab00660024002800b022e0254008800f01da06f40eb8234801f003c0678009000a002c08b80db012a0044000800d006604644d5801d002a1c9438d803b01f6005c01180190055008e0128022803b00344d58351034e06740148eda801f033c005800d000a0024007803313561c940958029046a00741fc82330d262eaa00ec00d1356002c00ac0290211003e01980cf000a004400689ab001e08340b0864a801f00344d580cf00120014005811701b60044000818d007600dc07d8197235216bc2da800f012604a400e8014801f00240028117012a417c007400b819e003401989ab0022002c32580b10166009e06e86628017003401989ab0002002c00281510022192c14b8161025e0324392871f0e32027c03e84df0c4618dc1c282510266075c3c181d4801700cc06e800b001a26ac00880cf005e000403b84390b6a16bc0028009004e00aa005c00d1356001410681610022002a017c0cf001a26ac0008005005a02c4019846301ba00440028009223600aa016c011001a192a015c12900a1007e0028009025a007a013c65d016a197a011c3e9069d00660048005022e024400c8101047e369c1624019800a0464004811700b6024400092b31b4e008c11f4011801a26ac00881ff0569004601381bd003200ac01980cf011a) (q (ReplayFast.packedGroup 2 0x237c000c00d135600040078033001602c40134001819e003c004800500160a5c097801f0002000c01d4001801200cc002800b0002058406488570156003c14b812f003e0044212800308c500460008077000a002c08c809f001e00cc058801120be4a640bd80210e42006c7df400f8166002e067802c8013) (ReplayFast.packedGroup 1 0x600040678007001200140304007800e000c0678005002628ea003c041000e26aa004c0c30005001e00080cf000d0016067804a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30240 : (runProg 6 (evenMask 217) (s30240,get4 s30240 0) p30240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h70 h80 h84 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have good : Claims4 f s30240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,Z7833,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z5040,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u128 Z1650 128),Z5450,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2605 113),Z6356,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,Z4733,Z185,Z185⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨Z1930,(R (R Z5565 u39 39) u103 103),Z1930,Z1930⟩,⟨(R Z2837 u103 103),Z6538,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 Z373 16),Z4813,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1327,Z5245,Z1327,Z1327⟩,⟨Z2187,(R (R Z5726 u39 39) u103 103),Z2187,Z2187⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨Z554,Z4917,Z554,Z554⟩,⟨(R u93 Z1484 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z6002 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,(R (R Z7605 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z5066,Z928,Z928⟩,⟨(R Z1761 u97 97),Z5475,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2660,Z6402,Z2660,Z2660⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z4752 u20 20) u84 84),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1197,(R (R Z5165 u39 39) u103 103),Z1197,Z1197⟩,⟨Z2041,Z5607,Z2041,Z2041⟩,⟨(R Z2866 u64 64),Z6586,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4836,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,Z5266,Z1360,Z1360⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7210,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u16 Z576 16),Z4936,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1500,(R (R Z5364 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u128 Z2469 128),Z6128,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3427,Z7664,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z5086 u20 20) u84 84),Z1042,Z1042⟩,⟨Z1822,Z5505,Z1822,Z1822⟩,⟨Z2749,Z6438,Z2749,Z2749⟩⟩,⟨⟨(R u70 Z295 70),Z4771,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R Z1226 u20 20),(R (R Z5193 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2072,Z5657,Z2072,Z2072⟩,⟨(R u128 Z2884 128),(R (R Z6638 u44 44) u108 108),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z498,Z4859,Z498,Z498⟩,⟨Z1403,Z5292,Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3195 128),(R (R Z7346 u44 44) u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4968,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1533 93),(R (R Z5383 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2524 49),Z6186,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3501,(R (R Z7714 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u6 6),Z5113,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1860,Z5535,Z1860,Z1860⟩,⟨Z2783,Z6480,Z2783,Z2783⟩⟩,⟨⟨Z343,(R (R Z4792 u20 20) u84 84),Z343,Z343⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨(R Z2133 u97 97),Z5692,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2970 u60 60),Z6813,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z522,Z4887,Z522,Z522⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),Z5849,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3298 128),(R (R Z7524 u44 44) u108 108),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R Z772 u80 80),Z5007,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z5421,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6240,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3581,(R (R Z7778 u44 44) u108 108),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3647,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 Z794 16),Z5047,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1729,Z5455,Z1729,Z1729⟩,⟨(R u113 Z2615 113),Z6364,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4737,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1170,Z5142,Z1170,Z1170⟩,⟨(R Z1948 u6 6),Z5573,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2841,Z6548,Z2841,Z2841⟩⟩,⟨⟨Z385,(R (R Z4818 u39 39) u103 103),Z385,Z385⟩,⟨Z1343,(R (R Z5250 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2211 u44 44),(R (R Z5731 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3029 124),(R (R Z7100 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z559,Z4922,Z559,Z559⟩,⟨(R u93 Z1488 93),(R (R Z5348 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6016,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,Z7618,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3756,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z934 u81 81),Z5071,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5481 u39 39) u103 103),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2677 u84 84),Z6412,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u70 Z283 70),Z4756,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1201,(R (R Z5170 u39 39) u103 103),Z1201,Z1201⟩,⟨Z2046,Z5624,Z2046,Z2046⟩,⟨(R u128 Z2871 128),(R (R Z6602 u44 44) u108 108),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z475,(R (R Z4841 u39 39) u103 103),Z475,Z475⟩,⟨Z1374,(R (R Z5277 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2300 45),Z5785,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7241 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z593,(R (R Z4943 u20 20) u84 84),Z593,Z593⟩,⟨(R u29 Z1504 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2491 49),Z6136,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3456,(R (R Z7670 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z5091,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z5517,Z1830,Z1830⟩,⟨Z2757,Z6454,Z2757,Z2757⟩⟩,⟨⟨(R u70 Z299 70),Z4777,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1231,(R (R Z5197 u20 20) u84 84),Z1231,Z1231⟩,⟨Z2076,(R (R Z5664 u39 39) u103 103),Z2076,Z2076⟩,⟨(R u49 Z2895 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z502,(R (R Z4868 u39 39) u103 103),Z502,Z502⟩,⟨Z1409,Z5299,Z1409,Z1409⟩,⟨(R u109 Z2321 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3232 u64 64),(R (R Z7370 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4978,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1552,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1552,Z1552⟩,⟨(R u49 Z2529 49),Z6196,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R (R Z7734 u44 44) u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z156,Z3875,Z156,Z156⟩,⟨Z1122,Z5118,Z1122,Z1122⟩,⟨(R Z1868 u108 108),Z5541,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,Z6496,Z2787,Z2787⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4797 u20 20) u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2157 u44 44),Z5704,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z2984 124),Z6835,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z533,Z4903,Z533,Z533⟩,⟨Z1445,(R (R Z5326 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u45 Z2339 45),Z5871,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7535,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5013 u39 39) u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),Z5427,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6248,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,(R (R Z7798 u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z798 16),(R (R Z5057 u20 20) u84 84),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1736 u33 33),Z5460,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2628,(R (R Z6374 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z206 1),Z4742,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,Z5147,Z1181,Z1181⟩,⟨(R u70 Z1960 70),Z5583,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2847,Z6560,Z2847,Z2847⟩⟩,⟨⟨(R u70 Z392 70),Z4824,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1350,Z5257,Z1350,Z1350⟩,⟨Z2232,Z5737,Z2232,Z2232⟩,⟨(R u124 Z3034 124),Z7114,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z563,Z4926,Z563,Z563⟩,⟨(R u93 Z1492 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),Z6104,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7644,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5075 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z5487 u39 39) u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),Z6420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u70 Z287 70),Z4761,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1209,Z5176,Z1209,Z1209⟩,⟨Z2050,(R (R Z5630 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u128 Z2875 128),Z6614,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨Z486,Z4849,Z486,Z486⟩,⟨Z1383,Z5283,Z1383,Z1383⟩,⟨(R u45 Z2305 45),(R (R Z5794 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7273 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),Z4954,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5373 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3470,Z7678,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3824,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z5098,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R (R Z5524 u39 39) u103 103),Z1845,Z1845⟩,⟨Z2773,Z6462,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u39 39),Z4783,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1241,(R (R Z5206 u20 20) u84 84),Z1241,Z1241⟩,⟨(R Z2081 u103 103),Z5678,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u113 Z2934 113),Z6680,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,Z4875,Z506,Z506⟩,⟨Z1413,Z5308,Z1413,Z1413⟩,⟨(R u109 Z2325 109),(R (R Z5824 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,(R (R Z7381 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u70 Z714 70),Z4992,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R (R Z6206 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R (R Z7748 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3879,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1134,Z5126,Z1134,Z1134⟩,⟨(R u45 Z1880 45),Z5555,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2810 u39 39),(R (R Z6508 u44 44) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z358 16),Z4801,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨Z2171,Z5716,Z2171,Z2171⟩,⟨(R u124 Z2988 124),(R (R Z6849 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z543,Z4907,Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R Z5331 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2359 109),Z5968,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R u124 Z3308 124) 128),(R (R Z7548 u44 44) u108 108),(R u128 (R u124 Z3308 124) 128),(R u128 (R u124 Z3308 124) 128)⟩⟩,⟨⟨(R u16 Z782 16),Z5025,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1594 93),Z5434,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6260,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3614,Z7803,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R (R Z906 u17 17) u20 20),Z5061,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1755,(R (R Z5465 u39 39) u103 103),Z1755,Z1755⟩,⟨(R (R Z2652 u20 20) u60 60),Z6386,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4747,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1193,Z5159,Z1193,Z1193⟩,⟨(R u70 Z1968 70),(R (R Z5600 u39 39) u103 103),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2856,(R (R Z6574 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z429,Z4829,Z429,Z429⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5748,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7152 u44 44) u108 108),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z567,Z4931,Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6118,Z2435,Z2435⟩,⟨Z3382,(R (R Z7660 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5079 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5495,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z291 70),Z4767,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1216,Z5182,Z1216,Z1216⟩,⟨Z2067,Z5653,Z2067,Z2067⟩,⟨Z2879,(R (R Z6632 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z492,Z4854,Z492,Z492⟩,⟨Z1389,(R (R Z5287 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z5800,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3180 u64 64),(R (R Z7313 u44 44) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4958 u39 39) u103 103),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z6156,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z7701,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z5106,Z1102,Z1102⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨Z2779,Z6470,Z2779,Z2779⟩⟩,⟨⟨Z331,(R (R Z4787 u20 20) u84 84),Z331,Z331⟩,⟨(R Z1250 u84 84),Z5211,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u109 Z2116 109),(R (R Z5683 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,Z6760,Z2952,Z2952⟩⟩,⟨⟨Z510,(R (R Z4879 u39 39) u103 103),Z510,Z510⟩,⟨Z1425,(R (R Z5314 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u45 Z2330 45),(R (R Z5834 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3292 128),Z7503,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u16 Z729 16),Z5003,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1566 29),(R (R Z5413 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2553 113),Z6224,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R (R Z7769 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,⟨Z1143,Z5131,Z1143,Z1143⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z5560 u39 39) u103 103),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2831,Z6524,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z362 16),Z4806,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1315,Z5238,Z1315,Z1315⟩,⟨(R Z2183 u108 108),Z5721,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R (R Z6863 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z547,(R (R Z4913 u39 39) u103 103),Z547,Z547⟩,⟨(R u29 Z1469 29),(R (R Z5338 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2363 109),Z5990,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R (R Z7571 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z5030 u39 39) u103 103),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u16 Z1623 16),Z5442,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R (R Z7819 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z791 16),Z5041,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1653 u80 80),Z5452,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2612 113),Z6358,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4734,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1160,Z5139,Z1160,Z1160⟩,⟨Z1936,Z5566,Z1936,Z1936⟩,⟨(R Z2838 u103 103),Z6540,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u70 Z380 70),Z4814,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1329,Z5246,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R (R Z5727 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3019,Z7082,Z3019,Z3019⟩⟩,⟨⟨Z555,Z4919,Z555,Z555⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R (R Z6004 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3328,(R (R Z7612 u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z930 u81 81) u84 84),Z5067,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1762 u97 97),Z5477,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u124 Z2662 124),Z6404,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u70 Z277 70),Z4753,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,(R (R Z5166 u39 39) u103 103),Z1198,Z1198⟩,⟨Z2042,(R (R Z5617 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨Z455,Z4837,Z455,Z455⟩,⟨Z1368,Z5267,Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z7224,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4937 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u128 Z2475 128),Z6130,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3451,(R (R Z7667 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5087 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5508,Z1824,Z1824⟩,⟨Z2750,Z6440,Z2750,Z2750⟩⟩,⟨⟨(R u70 Z296 70),Z4773,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R Z1227 u20 20),(R (R Z5194 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2073,Z5659,Z2073,Z2073⟩,⟨Z2885,(R (R Z6640 u44 44) u108 108),Z2885,Z2885⟩⟩,⟨⟨Z499,(R (R Z4860 u39 39) u103 103),Z499,Z499⟩,⟨Z1406,Z5294,Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z5813,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3199 128),Z7348,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4970,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),Z6188,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3503,(R (R Z7716 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u6 6),Z5114,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1865 u108 108),Z5536,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2784,Z6484,Z2784,Z2784⟩⟩,⟨⟨Z347,(R (R Z4793 u20 20) u84 84),Z347,Z347⟩,⟨(R u29 Z1255 29),Z5220,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R u124 Z2975 124),(R (R Z6822 u44 44) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z528,Z4888,Z528,Z528⟩,⟨Z1440,(R (R Z5321 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z5852,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3300 128),(R (R Z7532 u44 44) u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z773 u80 80),Z5008,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5422,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6242,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3582,(R (R Z7779 u44 44) u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z795 16),Z5052,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1730,(R (R Z5456 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2616 113),Z6366,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4738,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1172,Z5143,Z1172,Z1172⟩,⟨(R Z1950 u6 6),Z5575,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2843,Z6552,Z2843,Z2843⟩⟩,⟨⟨Z386,Z4819,Z386,Z386⟩,⟨Z1347,Z5251,Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z5732,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3031 124),Z7110,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z560,Z4923,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z5350 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),Z6020,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,Z7635,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z5072,Z936,Z936⟩,⟨(R Z1789 u33 33),(R (R Z5482 u39 39) u103 103),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2682 49),Z6414,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z284 70),Z4757,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1203,(R (R Z5171 u39 39) u103 103),Z1203,Z1203⟩,⟨Z2047,(R (R Z5625 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2872,(R (R Z6604 u44 44) u108 108),Z2872,Z2872⟩⟩,⟨⟨Z478,Z4842,Z478,Z478⟩,⟨Z1375,Z5278,Z1375,Z1375⟩,⟨(R u45 Z2301 45),(R (R Z5789 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7243,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z594,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z594,Z594⟩,⟨(R u29 Z1505 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6138,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3458,(R (R Z7671 u44 44) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z5092,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z5520,Z1831,Z1831⟩,⟨Z2764,Z6456,Z2764,Z2764⟩⟩,⟨⟨Z300,Z4779,Z300,Z300⟩,⟨Z1235,(R (R Z5199 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2077 u103 103),(R (R Z5672 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u113 Z2927 113),Z6656,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,Z4869,Z503,Z503⟩,⟨Z1410,Z5301,Z1410,Z1410⟩,⟨(R u109 Z2322 109),(R (R Z5821 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3233 u64 64),(R (R Z7377 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4980,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6198,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R (R Z7741 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3876,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u70 Z1124 70),(R (R Z5119 u39 39) u103 103),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1869 u108 108),(R (R Z5551 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2792,Z6498,Z2792,Z2792⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4798 u20 20) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1292 93),Z5228,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2158 u44 44),Z5707,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z2985 124),Z6840,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z539,Z4904,Z539,Z539⟩,⟨(R u124 Z1446 124),(R (R Z5328 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2356 109),Z5915,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3305 128),(R (R Z7539 u44 44) u108 108),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u16 Z779 16),Z5020,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1591 93),Z5429,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),Z6254,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3595,(R (R Z7799 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z5058,Z883,Z883⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨(R Z2649 u60 60),(R (R Z6375 u44 44) u108 108),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4743 u39 39) u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,(R (R Z5149 u39 39) u103 103),Z1184,Z1184⟩,⟨Z1962,Z5586,Z1962,Z1962⟩,⟨Z2850,Z6564,Z2850,Z2850⟩⟩,⟨⟨(R u70 Z395 70),Z4825,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1353,Z5258,Z1353,Z1353⟩,⟨Z2233,Z5739,Z2233,Z2233⟩,⟨(R u124 Z3035 124),(R (R Z7130 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z564,Z4928,Z564,Z564⟩,⟨(R u93 Z1493 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6106,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,(R (R Z7645 u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,(R (R Z5076 u20 20) u84 84),Z979,Z979⟩,⟨(R (R Z1813 u97 97) u103 103),Z5488,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u70 Z288 70),Z4763,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1210,Z5177,Z1210,Z1210⟩,⟨(R Z2052 u39 39),(R (R Z5631 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2876,Z6616,Z2876,Z2876⟩⟩,⟨⟨Z488,Z4850,Z488,Z488⟩,⟨Z1384,Z5284,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7274 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4955,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6148,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,Z7679,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1088 93),Z5100,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1847,Z5525,Z1847,Z1847⟩,⟨Z2774,Z6464,Z2774,Z2774⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4784 u20 20) u84 84),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1243,(R (R Z5207 u20 20) u84 84),Z1243,Z1243⟩,⟨(R u45 Z2084 45),Z5679,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),Z6696,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z507,(R (R Z4876 u39 39) u103 103),Z507,Z507⟩,⟨Z1414,Z5309,Z1414,Z1414⟩,⟨(R u109 Z2326 109),(R (R Z5826 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3242 128),Z7383,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4994 u39 39) u103 103),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2550 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3540,(R (R Z7749 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3880,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u70 Z1135 70),Z5127,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u109 Z1905 109),Z5557,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2817,Z6512,Z2817,Z2817⟩⟩,⟨⟨Z359,Z4802,Z359,Z359⟩,⟨Z1309,Z5234,Z1309,Z1309⟩,⟨Z2179,(R (R Z5717 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2990,(R (R Z6856 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z544,Z4909,Z544,Z544⟩,⟨(R u124 Z1455 124),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2360 109),Z5980,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z7549 u44 44) u108 108),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R u16 Z783 16),Z5027,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1595 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2588 49),(R (R Z6266 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3615,Z7804,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5062,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1756,Z5469,Z1756,Z1756⟩,⟨(R (R Z2653 u20 20) u60 60),Z6388,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4749,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1194,Z5161,Z1194,Z1194⟩,⟨(R u70 Z1969 70),Z5602,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2859,(R (R Z6576 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4830 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7154 u44 44) u108 108),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u16 Z570 16),Z4932,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1497 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2444 16),Z6120,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3385,Z7661,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨Z2736,Z6432,Z2736,Z2736⟩⟩,⟨⟨(R u70 Z292 70),(R (R Z4768 u20 20) u84 84),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1217,Z5188,Z1217,Z1217⟩,⟨Z2068,Z5654,Z2068,Z2068⟩,⟨(R u128 Z2880 128),(R (R Z6634 u44 44) u108 108),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z495,Z4855,Z495,Z495⟩,⟨Z1394,(R (R Z5288 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z5801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3181 u64 64),(R (R Z7325 u44 44) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z618,Z4962,Z618,Z618⟩,⟨(R u93 Z1529 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6164,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3496,(R (R Z7705 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5107 u39 39) u103 103),Z1108,Z1108⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨Z2780,Z6472,Z2780,Z2780⟩⟩,⟨⟨Z332,(R (R Z4788 u20 20) u84 84),Z332,Z332⟩,⟨Z1251,Z5213,Z1251,Z1251⟩,⟨(R u109 Z2121 109),(R (R Z5685 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R (R Z6772 u44 44) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z511,(R (R Z4881 u39 39) u103 103),Z511,Z511⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5315 u20 20) u84 84),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7505 u44 44) u108 108),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z5004 u39 39) u103 103),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1567 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),Z6226,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,Z7770,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨Z1924,(R (R Z5561 u39 39) u103 103),Z1924,Z1924⟩,⟨(R Z2834 u103 103),Z6528,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z363,Z4809,Z363,Z363⟩,⟨Z1321,(R (R Z5239 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z5723,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,(R (R Z6864 u44 44) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z548,Z4914,Z548,Z548⟩,⟨(R u29 Z1470 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z5992,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,(R (R Z7581 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z5032 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1628 u64 64),Z5443,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2602 113),Z6288,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3632,(R (R Z7823 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z792 16),Z5043,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1712,Z5453,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6360,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z189,(R (R Z4735 u20 20) u84 84),Z189,Z189⟩,⟨Z1165,(R (R Z5140 u39 39) u103 103),Z1165,Z1165⟩,⟨(R Z1946 u6 6),Z5568,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2839 u103 103),(R (R Z6542 u44 44) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u70 Z382 70),Z4815,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1330,Z5247,Z1330,Z1330⟩,⟨Z2189,(R (R Z5728 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z3026 124),Z7086,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z556,Z4920,Z556,Z556⟩,⟨(R u93 Z1486 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z6008,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,(R (R Z7614 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z5068,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),Z5479,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u124 Z2668 124),Z6408,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 Z281 70),Z4754,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1199,(R (R Z5167 u39 39) u103 103),Z1199,Z1199⟩,⟨Z2044,Z5621,Z2044,Z2044⟩,⟨(R u128 Z2868 128),Z6592,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z459,Z4838,Z459,Z459⟩,⟨Z1369,Z5268,Z1369,Z1369⟩,⟨(R u45 Z2298 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7231 u44 44) u108 108),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z579,(R (R Z4938 u20 20) u84 84),Z579,Z579⟩,⟨(R u29 Z1502 29),(R (R Z5366 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6132,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3452,(R (R Z7668 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),Z5088,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨Z2754,Z6444,Z2754,Z2754⟩⟩,⟨⟨(R u70 Z297 70),Z4775,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1229,(R (R Z5195 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2074,Z5661,Z2074,Z2074⟩,⟨(R u128 Z2886 128),(R (R Z6642 u44 44) u108 108),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z500,Z4864,Z500,Z500⟩,⟨Z1407,Z5296,Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z5816,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3209,Z7349,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4971 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z6192,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,Z7724,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1120 u6 6),Z5116,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R Z1866 u108 108),Z5538,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2785,Z6486,Z2785,Z2785⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4794 u20 20) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1281 93),Z5221,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z5697,Z2145,Z2145⟩,⟨(R u124 Z2976 124),Z6824,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,Z4899,Z531,Z531⟩,⟨Z1442,(R (R Z5323 u20 20) u84 84),Z1442,Z1442⟩,⟨(R u45 Z2336 45),Z5858,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z7533,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R Z774 u80 80),Z5010,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2574,Z6244,Z2574,Z2574⟩,⟨Z3585,(R (R Z7780 u44 44) u108 108),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z796 16),Z5053,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1733 u33 33),Z5457,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2617 113),Z6368,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4739,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1175,Z5144,Z1175,Z1175⟩,⟨(R u70 Z1954 70),Z5576,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2844,Z6554,Z2844,Z2844⟩⟩,⟨⟨Z389,Z4821,Z389,Z389⟩,⟨Z1348,Z5254,Z1348,Z1348⟩,⟨Z2229,Z5734,Z2229,Z2229⟩,⟨(R u124 Z3032 124),(R (R Z7111 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z561,Z4924,Z561,Z561⟩,⟨(R u93 Z1490 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6024,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,(R (R Z7636 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z954,(R (R Z5073 u20 20) u84 84),Z954,Z954⟩,⟨Z1799,(R (R Z5484 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2708 113),Z6416,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z285 70),Z4758,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1204,Z5172,Z1204,Z1204⟩,⟨Z2048,(R (R Z5626 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2873,Z6608,Z2873,Z2873⟩⟩,⟨⟨Z479,Z4847,Z479,Z479⟩,⟨Z1380,Z5279,Z1380,Z1380⟩,⟨(R u45 Z2302 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7244,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z599,(R (R Z4945 u20 20) u84 84),Z599,Z599⟩,⟨(R u29 Z1506 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6140,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3460,Z7673,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z5093,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5521,Z1834,Z1834⟩,⟨Z2768,Z6458,Z2768,Z2768⟩⟩,⟨⟨Z308,Z4780,Z308,Z308⟩,⟨Z1236,(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),Z1236,Z1236⟩,⟨(R Z2079 u103 103),Z5674,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z504,Z4872,Z504,Z504⟩,⟨Z1411,Z5302,Z1411,Z1411⟩,⟨(R u109 Z2323 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3234 u64 64),(R (R Z7378 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z671,(R (R Z4983 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6200,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,Z7742,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3877,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1132,Z5123,Z1132,Z1132⟩,⟨(R Z1870 u108 108),Z5552,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2796,Z6500,Z2796,Z2796⟩⟩,⟨⟨(R Z352 u103 103),Z4799,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z5229,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u44 44),(R (R Z5709 u39 39) u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2986 124),(R (R Z6841 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z541,(R (R Z4905 u20 20) u84 84),Z541,Z541⟩,⟨(R u124 Z1449 124),(R (R Z5329 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2357 109),Z5939,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3306 128),(R (R Z7546 u44 44) u108 108),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z5021 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1592 93),Z5430,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2578 49),Z6256,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3596,(R (R Z7800 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,Z5059,Z900,Z900⟩,⟨Z1752,Z5463,Z1752,Z1752⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6376 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4744,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1187,(R (R Z5157 u39 39) u103 103),Z1187,Z1187⟩,⟨(R u70 Z1963 70),(R (R Z5590 u39 39) u103 103),(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2852,Z6570,Z2852,Z2852⟩⟩,⟨⟨Z398,Z4826,Z398,Z398⟩,⟨Z1354,Z5259,Z1354,Z1354⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨Z3051,(R (R Z7138 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨Z565,(R (R Z4929 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6108,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3357,Z7647,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3765,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,(R (R Z5077 u20 20) u84 84),Z980,Z980⟩,⟨(R (R Z1814 u97 97) u103 103),Z5490,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u70 Z289 70),Z4764,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1211,Z5179,Z1211,Z1211⟩,⟨(R Z2053 u39 39),Z5648,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u128 Z2877 128),Z6620,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z489,(R (R Z4851 u39 39) u103 103),Z489,Z489⟩,⟨Z1385,(R (R Z5285 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u45 Z2309 45),Z5796,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,Z7284,Z3158,Z3158⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4956,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),(R (R Z5375 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2511 113),Z6152,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R (R Z7690 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1091 u81 81),Z5101,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨Z2776,(R (R Z6466 u44 44) u108 108),Z2776,Z2776⟩⟩,⟨⟨Z328,(R (R Z4785 u20 20) u84 84),Z328,Z328⟩,⟨(R Z1248 u84 84),Z5208,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z5680 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R (R Z6741 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z508,(R (R Z4877 u39 39) u103 103),Z508,Z508⟩,⟨Z1416,Z5312,Z1416,Z1416⟩,⟨(R u109 Z2328 109),(R (R Z5827 u39 39) u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,Z7492,Z3263,Z3263⟩⟩,⟨⟨(R Z720 u80 80),Z4998,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5399 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),Z6216,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R (R Z7750 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u70 Z1137 70),Z5129,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u109 Z1906 109),Z5558,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,Z6516,Z2820,Z2820⟩⟩,⟨⟨Z360,Z4804,Z360,Z360⟩,⟨Z1310,Z5236,Z1310,Z1310⟩,⟨Z2180,Z5718,Z2180,Z2180⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨Z545,Z4910,Z545,Z545⟩,⟨(R u124 Z1458 124),(R (R Z5333 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2361 109),Z5984,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3310 128),(R (R Z7550 u44 44) u108 108),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u16 Z784 16),Z5028,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1604,Z5439,Z1604,Z1604⟩,⟨(R u49 Z2589 49),(R (R Z6268 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,Z7808,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z5064,Z926,Z926⟩,⟨(R Z1759 u97 97),(R (R Z5473 u39 39) u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6392,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4750,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,Z5163,Z1195,Z1195⟩,⟨Z1971,Z5604,Z1971,Z1971⟩,⟨(R Z2862 u64 64),Z6580,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4831,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z5752,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7181 u44 44) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4933,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1498 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2450 16),Z6122,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3403,Z7662,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5081 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨Z2742,Z6434,Z2742,Z2742⟩⟩,⟨⟨(R u70 Z293 70),Z4769,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1221,Z5189,Z1221,Z1221⟩,⟨Z2069,(R (R Z5655 u39 39) u103 103),Z2069,Z2069⟩,⟨(R u128 Z2881 128),(R (R Z6636 u44 44) u108 108),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z496,Z4857,Z496,Z496⟩,⟨Z1395,(R (R Z5290 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5803,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3182 u64 64),(R (R Z7336 u44 44) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4965,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z6172,Z2522,Z2522⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u6 6),Z5109,(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1856,Z5533,Z1856,Z1856⟩,⟨Z2781,Z6476,Z2781,Z2781⟩⟩,⟨⟨Z334,(R (R Z4790 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1252 u84 84),(R (R Z5214 u39 39) u103 103),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u109 Z2122 109),(R (R Z5686 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,Z6774,Z2964,Z2964⟩⟩,⟨⟨Z512,(R (R Z4882 u39 39) u103 103),Z512,Z512⟩,⟨(R Z1436 u60 60),(R (R Z5316 u20 20) u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2332 45),Z5841,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7507,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z750,Z5005,Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R Z5417 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2555 113),Z6228,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R (R Z7776 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z180,Z3885,Z180,Z180⟩,⟨Z1154,Z5136,Z1154,Z1154⟩,⟨Z1925,(R (R Z5562 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2835,Z6534,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z370 16),Z4811,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1322,Z5241,Z1322,Z1322⟩,⟨(R Z2185 u108 108),Z5724,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3015,(R (R Z6865 u44 44) u108 108),Z3015,Z3015⟩⟩,⟨⟨Z550,Z4915,Z550,Z550⟩,⟨(R u29 Z1473 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z5996,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,(R (R Z7590 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z5034 u39 39) u103 103),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u128 Z1639 128),(R (R Z5446 u39 39) u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2603 113),Z6350,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3633,(R (R Z7824 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z793 16),Z5046,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1723,Z5454,Z1723,Z1723⟩,⟨(R u113 Z2614 113),Z6362,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4736,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1167,Z5141,Z1167,Z1167⟩,⟨(R Z1947 u6 6),Z5571,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2840,(R (R Z6544 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z383 70),Z4817,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1341,Z5249,Z1341,Z1341⟩,⟨Z2209,(R (R Z5730 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R (R Z7088 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z557,(R (R Z4921 u20 20) u84 84),Z557,Z557⟩,⟨(R u93 Z1487 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3334,(R (R Z7616 u44 44) u108 108),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R Z61 u6 6),Z3739,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨(R (R Z933 u81 81) u84 84),Z5069,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨(R u124 Z2671 124),Z6410,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u70 Z282 70),Z4755,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1200,(R (R Z5168 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2045,Z5623,Z2045,Z2045⟩,⟨Z2869,Z6596,Z2869,Z2869⟩⟩,⟨⟨Z471,Z4840,Z471,Z471⟩,⟨Z1370,(R (R Z5269 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2299 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7233,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4941 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1503 29),(R (R Z5367 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),Z6134,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R (R Z7669 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1057 29),Z5090,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1828,(R (R Z5513 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2755,Z6452,Z2755,Z2755⟩⟩,⟨⟨(R u70 Z298 70),(R (R Z4776 u39 39) u103 103),(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1230,(R (R Z5196 u20 20) u84 84),Z1230,Z1230⟩,⟨Z2075,Z5662,Z2075,Z2075⟩,⟨Z2889,(R (R Z6644 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z501,Z4867,Z501,Z501⟩,⟨Z1408,Z5297,Z1408,Z1408⟩,⟨(R u109 Z2320 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R (R Z7363 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4975,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),Z6194,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3506,Z7733,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R Z1121 u6 6),Z5117,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1867,Z5540,Z1867,Z1867⟩,⟨Z2786,Z6494,Z2786,Z2786⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4795 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1286 93),Z5226,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5703,Z2156,Z2156⟩,⟨Z2979,(R (R Z6832 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨Z532,Z4900,Z532,Z532⟩,⟨(R u124 Z1443 124),(R (R Z5325 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2337 45),Z5862,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7534,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z776,Z5011,Z776,Z776⟩,⟨(R u93 Z1583 93),Z5425,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z6246,Z2575,Z2575⟩,⟨Z3589,(R (R Z7797 u44 44) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z797 16),Z5056,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1735 u33 33),Z5458,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2626,(R (R Z6373 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z194,Z4740,Z194,Z194⟩,⟨Z1180,Z5146,Z1180,Z1180⟩,⟨(R u70 Z1957 70),Z5582,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2846,Z6556,Z2846,Z2846⟩⟩,⟨⟨(R u70 Z391 70),Z4822,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1349,Z5256,Z1349,Z1349⟩,⟨Z2230,Z5736,Z2230,Z2230⟩,⟨(R u124 Z3033 124),Z7113,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z562,Z4925,Z562,Z562⟩,⟨(R u93 Z1491 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6102,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,Z7638,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5074 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1800,(R (R Z5486 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6418,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4760 u39 39) u103 103),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1205,Z5174,Z1205,Z1205⟩,⟨Z2049,(R (R Z5628 u39 39) u103 103),Z2049,Z2049⟩,⟨(R u128 Z2874 128),Z6612,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z481,Z4848,Z481,Z481⟩,⟨Z1382,Z5281,Z1382,Z1382⟩,⟨(R u45 Z2303 45),(R (R Z5792 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7272 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z605,(R (R Z4948 u20 20) u84 84),Z605,Z605⟩,⟨(R u29 Z1507 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,Z7674,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5523,Z1837,Z1837⟩,⟨Z2770,Z6460,Z2770,Z2770⟩⟩,⟨⟨(R Z322 u39 39),Z4782,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1237,(R (R Z5204 u20 20) u84 84),Z1237,Z1237⟩,⟨(R Z2080 u103 103),Z5676,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u113 Z2933 113),Z6676,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z505,Z4874,Z505,Z505⟩,⟨Z1412,Z5303,Z1412,Z1412⟩,⟨(R u109 Z2324 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3235 u64 64),(R (R Z7379 u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z696 u6 6),Z4991,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u29 Z1555 29),(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),Z6202,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,Z7743,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3878,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u70 Z1133 70),Z5125,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u45 Z1879 45),Z5553,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2802,(R (R Z6506 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z353,Z4800,Z353,Z353⟩,⟨(R Z1304 u81 81),Z5231,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2170,Z5715,Z2170,Z2170⟩,⟨(R u124 Z2987 124),Z6848,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z542,Z4906,Z542,Z542⟩,⟨Z1451,(R (R Z5330 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u109 Z2358 109),Z5960,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R (R Z7547 u44 44) u108 108),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨(R u16 Z781 16),Z5022,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),Z5432,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6258,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R (R Z7801 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3708,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z905 u17 17) u20 20),Z5060,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1753,Z5464,Z1753,Z1753⟩,⟨(R Z2651 u20 20),Z6380,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4746,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1190,Z5158,Z1190,Z1190⟩,⟨(R u70 Z1966 70),Z5599,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2853,Z6572,Z2853,Z2853⟩⟩,⟨⟨(R Z404 u80 80),Z4827,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1355,(R (R Z5260 u39 39) u103 103),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z5742,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7145 u44 44) u108 108),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u16 Z566 16),Z4930,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1495 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6114,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3359,(R (R Z7653 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5078 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z5493,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨(R u70 Z290 70),Z4766,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1215,Z5181,Z1215,Z1215⟩,⟨(R Z2055 u39 39),Z5652,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2878,(R (R Z6630 u44 44) u108 108),Z2878,Z2878⟩⟩,⟨⟨Z491,Z4852,Z491,Z491⟩,⟨Z1386,(R (R Z5286 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2312 45),Z5798,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3179 u64 64),Z7290,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4957,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2512 113),Z6154,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,(R (R Z7698 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3829,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z5103,Z1095,Z1095⟩,⟨Z1850,Z5528,Z1850,Z1850⟩,⟨Z2777,(R (R Z6468 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z329,(R (R Z4786 u20 20) u84 84),Z329,Z329⟩,⟨(R Z1249 u84 84),Z5210,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2115 109),(R (R Z5681 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R (R Z6757 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z509,(R (R Z4878 u39 39) u103 103),Z509,Z509⟩,⟨Z1419,(R (R Z5313 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2329,(R (R Z5833 u39 39) u103 103),Z2329,Z2329⟩,⟨(R u128 (R u124 Z3291 124) 128),(R (R Z7494 u44 44) u108 108),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z724,Z5000,Z724,Z724⟩,⟨(R u29 Z1565 29),(R (R Z5404 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R (R Z7751 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z174,Z3882,Z174,Z174⟩,⟨(R u70 Z1140 70),(R (R Z5130 u39 39) u103 103),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1917 109),(R (R Z5559 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,Z6520,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4805 u39 39) u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1311,Z5237,Z1311,Z1311⟩,⟨Z2182,Z5719,Z2182,Z2182⟩,⟨Z2997,Z6859,Z2997,Z2997⟩⟩,⟨⟨Z546,Z4912,Z546,Z546⟩,⟨(R Z1460 u84 84),(R (R Z5336 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2362 109),Z5988,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3314 128),Z7552,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z5029 u39 39) u103 103),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u49 Z2590 49),Z6272,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,(R (R Z7818 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,(R (R Z5065 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1760 u97 97),Z5474,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2659 124),Z6396,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u70 Z275 70),Z4751,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1196,Z5164,Z1196,Z1196⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R Z2864 u64 64),Z6584,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4834,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,Z5264,Z1359,Z1359⟩,⟨(R Z2240 u108 108),(R (R Z5753 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7208 u44 44) u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z573,Z4935,Z573,Z573⟩,⟨(R u93 Z1499 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6124,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3413,Z7663,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3795,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z988 u81 81),(R (R Z5084 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1821,Z5504,Z1821,Z1821⟩,⟨Z2748,Z6436,Z2748,Z2748⟩⟩,⟨⟨(R u70 Z294 70),Z4770,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R Z1224 u20 20),Z5192,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2071,Z5656,Z2071,Z2071⟩,⟨Z2882,(R (R Z6637 u44 44) u108 108),Z2882,Z2882⟩⟩,⟨⟨Z497,Z4858,Z497,Z497⟩,⟨Z1400,(R (R Z5291 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z5805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,Z7338,Z3183,Z3183⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4966,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z6180,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3500,(R (R Z7713 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1117,Z5111,Z1117,Z1117⟩,⟨Z1857,(R (R Z5534 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2782,Z6478,Z2782,Z2782⟩⟩,⟨⟨Z340,(R (R (R (R Z4791 u20 20) u39 39) u84 84) u103 103),Z340,Z340⟩,⟨(R Z1253 u84 84),Z5215,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u109 Z2128 109),Z5687,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,Z6775,Z2965,Z2965⟩⟩,⟨⟨Z519,Z4885,Z519,Z519⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5317 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z5848,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z7515 u44 44) u108 108),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R Z771 u80 80),Z5006,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z5419,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2556 113),Z6238,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3575,(R (R Z7777 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z182,Z3886,Z182,Z182⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z1927,(R (R Z5564 u39 39) u103 103),Z1927,Z1927⟩,⟨(R Z2836 u103 103),Z6536,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z372,Z4812,Z372,Z372⟩,⟨Z1323,Z5243,Z1323,Z1323⟩,⟨(R Z2186 u108 108),(R (R Z5725 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3016,(R (R Z6867 u44 44) u108 108),Z3016,Z3016⟩⟩,⟨⟨Z551,Z4916,Z551,Z551⟩,⟨(R u29 Z1483 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,Z5998,Z2382,Z2382⟩,⟨Z3325,(R (R Z7598 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z5035 u39 39) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u128 Z1641 128),Z5448,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2604 113),Z6354,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R (R Z7825 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30240 ok30240)
