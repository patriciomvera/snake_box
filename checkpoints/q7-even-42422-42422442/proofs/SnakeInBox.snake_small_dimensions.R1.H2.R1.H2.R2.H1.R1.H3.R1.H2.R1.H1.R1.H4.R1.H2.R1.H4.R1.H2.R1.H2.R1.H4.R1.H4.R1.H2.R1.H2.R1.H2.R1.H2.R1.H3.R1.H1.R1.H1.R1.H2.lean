import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s26599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 8707755023276515573828) (lf 57349)) (node (lf 13745439023113) (lf 123158188458008) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638497305) (lf 1130534357481406472) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728667) (lf 7305703361494888349704) (lf 1728667) (lf 1728667))) (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (node (lf 999903581552459918) (lf 139653010391068) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304816) (lf 792718756635082774) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 9076770938758344933388) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448974183116652550) (lf 117653516124227) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90671650296583557193433100) (lf 117653516124200) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323589) (lf 1130534360165761072) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 7305793440084505690132) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 95667175669776) (lf 14161207443) (lf 14161207443)) (node (lf 105564995960976) (lf 17047126068) (lf 105564995960976) (lf 105564995960976)) (node (lf 9003002018649834406084) (lf 1071986464089030764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260687) (lf 127557845057568) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3473749) (lf 1108013064970485830) (lf 1335431)) (node (lf 48932092911641) (lf 6641539521041959993372) (lf 48932092911641) (lf 48932092911641)) (node (lf 516147) (lf 972862741059141644) (lf 516147) (lf 516147)) (node (lf 1843423) (lf 8707754990291166740488) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 139648446259228) (lf 84122371432583) (lf 84122371432583)) (node (lf 88253503491431971867082756) (lf 1008905283181117470) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 138001997414432) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1098956382188863502) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 1835203) (lf 11745353871) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 7896017206044386557996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730823) (lf 1130538758749208632) (lf 16040730823) (lf 16040730823)) (node (lf 140204310192311) (lf 972859988789952534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108257235091) (lf 12886081552) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 17047224392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881991) (lf 6051171642093026263048) (lf 122610110881991) (lf 122610110881991)) (node (lf 3473693) (lf 1044949473765752868) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 1099009166532313198) (lf 4630683653)) (node (lf 972878684850667668) (lf 7895981168451274506268) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056371) (lf 891797947900542990) (lf 2056371) (lf 2056371)) (node (lf 123709823844560) (lf 7231790286609372577804) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 24740957888523) (lf 13087801384) (lf 24740957888523) (lf 24740957888523)) (node (lf 88859811120682653817520134) (lf 117658348077086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1062939682415673380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 7969885230639977381902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26940249612301) (lf 864776900026007568) (lf 26940249612301) (lf 26940249612301)) (node (lf 97318524510351) (lf 17047060524) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388905489) (lf 1130522267014070342) (lf 44535388905489) (lf 44535388905489)) (node (lf 1693418338862694456) (lf 747687700647411744) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7822230220957885309060) (lf 702645107438092312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 15034056780) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7305577260705321746440) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 9002947947960004640806) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 783715955024183312) (lf 4764803079) (lf 4764803079)) (node (lf 846763051944411276) (lf 954868684588482588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 882790749048438804) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 1098955282677235724) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 11678277678) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 123156979630120) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925323) (lf 1071947981182058534) (lf 1925323) (lf 1925323)) (node (lf 1144045712696983726) (lf 9002686729286012026900) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 97316510998665) (lf 819734300642836496) (lf 97316510998665) (lf 97316510998665)) (node (lf 3288719405) (lf 15033810990) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 1130537660848177232) (lf 64327403610181) (lf 64327403610181)) (node (lf 3350935) (lf 1071953475719790624) (lf 3350935) (lf 3350935))) (node (node (lf 100615582834823) (lf 83567715876888) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 137997836353544) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 882780298318970888) (lf 761931) (lf 761931)) (node (lf 3375413) (lf 9002983982254581809200) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 9002947964452679057476) (lf 155655)) (node (lf 31338296188951) (lf 10201137176) (lf 31338296188951) (lf 31338296188951)) (node (lf 11511025036863824265240) (lf 698139315498287116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241820749) (lf 8707655911099364409352) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133852209159) (lf 783715955829489692) (lf 40133852209159) (lf 40133852209159)) (node (lf 18144022437905) (lf 819741997224230942) (lf 18144022437905) (lf 18144022437905)) (node (lf 565315) (lf 936833944711200790) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 675618011578810382) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956875) (lf 13691543628) (lf 9731956875) (lf 9731956875)) (node (lf 90673421238059478307602444) (lf 139651667558440) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 1130511270958104632) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 7969885233938512265236) (lf 7852433461) (lf 7852433461))) (node (node (lf 29138736029715) (lf 1144013271062708240) (lf 29138736029715) (lf 29138736029715)) (node (lf 12282405043) (lf 123158188703798) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 5239505895649074839560) (lf 1761367) (lf 1761367)) (node (lf 3457297) (lf 134155988795424) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3424599) (lf 1099005866386817104) (lf 1597579)) (node (lf 84122774184073) (lf 86871887822876) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558540946620442) (lf 1062934733606715404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587351) (lf 9002947931467330224136) (lf 17114587351) (lf 17114587351))) (node (node (lf 79174032212100) (lf 107215269904414) (lf 79174032212100) (lf 79174032212100)) (node (lf 99517413499013) (lf 1144014371513876510) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284410613892) (lf 16846225440) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781927) (lf 9002758783581515202574) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143082831885) (lf 2080963) (lf 18143082831885) (lf 18143082831885)) (node (lf 8707709974640019669132) (lf 918839888643194924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1130517868833275972) (lf 13624729743) (lf 13624729743)) (node (lf 1112522164304265398) (lf 1107967979624333334) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339658901) (lf 123154966577168) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 139652339597398) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 7305550239107557474312) (lf 135804250415255) (lf 135804250415255)) (node (lf 3473695) (lf 1108013062688784420) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 253979) (lf 1008901984511967260) (lf 253979) (lf 253979)) (node (lf 9224227824150015983770) (lf 1130522263255973902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 42334217805837) (lf 42334217805837)) (node (lf 819750800901554310) (lf 783720896249823272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1130504672680280102) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497500845) (lf 1044949472289357838) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44532435656713) (lf 1008892088101863440) (lf 44532435656713) (lf 44532435656713)) (node (lf 131403384971407) (lf 7896026214343152943150) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432081) (lf 1130533262130511942) (lf 14027432081) (lf 14027432081)) (node (lf 1148555360443678942) (lf 127554354970656) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 47830836371475) (lf 702645109585575960) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 17047388244) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 8707529810309797806088) (lf 5973401625) (lf 5973401625)) (node (lf 3375401) (lf 1099005863568244774) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 918813493921603600) (lf 4765048839) (lf 4765048839)) (node (lf 8117414155484147122316) (lf 918820090991411228) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114341567) (lf 936833944576983060) (lf 17114341567) (lf 17114341567)) (node (lf 7852630117) (lf 1044931879968833548) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 954863182198366262) (lf 112711552835717) (lf 112711552835717)) (node (lf 10920724719606218129416) (lf 123157382332456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388921869) (lf 882802294390292528) (lf 44535388921869) (lf 44535388921869)) (node (lf 909393) (lf 936830091722489876) (lf 909393) (lf 909393))) (node (node (lf 792713258540826760) (lf 123154966315024) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 26941055115281) (lf 100067638165556) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 138004280311896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 127555697311776) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 7895981166252251250712) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 792718755695558664) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 127552475889672) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359031) (lf 1108013063494090800) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 1099005865581510724) (lf 77978150488493595035746308)) (node (lf 18143619751945) (lf 1008923974476415000) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288703129) (lf 747682759690207244) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 7969822176946659196936) (lf 15101305037) (lf 15101305037))) (node (node (lf 40134926016521) (lf 85766739353628) (lf 40134926016521) (lf 40134926016521)) (node (lf 303139) (lf 10603528222) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1130537656955863062) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 747675606019473422) (lf 7449927719) (lf 7449927719))) (node (node (lf 10671497359) (lf 139651668533324) (lf 10671497359) (lf 10671497359)) (node (lf 130303739125925) (lf 1835048) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1130522266074546232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1103514964915290292) (lf 1044953870738587668) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46732801155093) (lf 7896026197850478526480) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 12214403126) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 6493884492663606050824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 8707610890496253411364) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3391835) (lf 1071984269159415896) (lf 872488965)) (node (lf 119307280507017) (lf 819740897712603164) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548443) (lf 698140415144149006) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 1099005861554978824) (lf 17114587295) (lf 17114587295))) (node (node (lf 1006739467) (lf 123156242350110) (lf 1006739467) (lf 1006739467)) (node (lf 810742502000967812) (lf 123158188507166) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 134150821412896) (lf 1630279) (lf 1630279)) (node (lf 15638249700) (lf 9002803819577788989454) (lf 15638249700) (lf 15638249700))) (node (node (lf 26939175854089) (lf 864774701002719248) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060967) (lf 11543314476) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065159878) (lf 138004280148036) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7986913337) (lf 8707745990788493377558) (lf 7986913337) (lf 7986913337))) (node (node (lf 117110136316053) (lf 1144026465202438160) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 13690830920) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 8707502788712033533960) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 7231952430489609371686) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 1269899) (lf 98966515908636) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1071941932995690510) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 738667307118886924) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017453136398098436) (lf 11544059948) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8486322024707295297670) (lf 918828887084204072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130512369261789222) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833036972) (lf 1071984264193359886) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 82209907429036952849072136) (lf 6346391609265000529936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8781505959783715651750) (lf 123158188638254) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 1130538759688732742) (lf 1728595) (lf 1728595)) (node (lf 9408965512754617893054) (lf 936839987327189024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 84023517546404981246148614) (lf 711652306692849688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104703966975552176150) (lf 698134917183275016) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 7969669054559328321544) (lf 5973286937) (lf 5973286937)) (node (lf 3440941) (lf 1044936280431329328) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355786375) (lf 13087408144) (lf 13355786375) (lf 13355786375)) (node (lf 86440483642843358226989070) (lf 112160655638556) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819226783) (lf 138004279754772) (lf 12819226783) (lf 12819226783)) (node (lf 7852564517) (lf 1044942875085275148) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 15033983168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234443) (lf 12214255656) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 936845489918836784) (lf 59928551661581) (lf 59928551661581)) (node (lf 892977) (lf 1098959680723746836) (lf 892977) (lf 892977))) (node (node (lf 936845489248256136) (lf 774698305577123856) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11215841098488869093392) (lf 954862082686779444) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 117112149942421) (lf 129757942603884) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 936856480001851424) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 864790094702608408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 1130512367248523272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 8707601867903835865096) (lf 2056413) (lf 2056413)) (node (lf 3359035) (lf 1044949475107930168) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 9002947965552190685254) (lf 1335429)) (node (lf 48929945329673) (lf 17046896664) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565532897432) (lf 1130511268005314572) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832738461) (lf 1044942874816839688) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760605864921497911300) (lf 954870333855924252) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400995) (lf 6715398556030482104350) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 138000520839200) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 936826793187606542) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222795) (lf 139652204494915) (lf 11745222795) (lf 11745222795)) (node (lf 103915728511117) (lf 1008901985585709100) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415751) (lf 1130533261190987832) (lf 14027415751) (lf 14027415751)) (node (lf 140204310421719) (lf 1108013061615042580) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 83418980840614172431630340) (lf 105562780532752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 15033876534) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511405016791359471638) (lf 7969624018563054534664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3490073) (lf 8707691955289546227748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 9076897081329353392216) (lf 1409392645)) (node (lf 119309428007061) (lf 123155771621404) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564827) (lf 1130500273023090702) (lf 1564827) (lf 1564827)) (node (lf 1013431976714764496) (lf 7674485122781442850828) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 94568939094056) (lf 11476787339) (lf 11476787339)) (node (lf 8412526040113556504708) (lf 112160789856286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 882795697320525860) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449976939) (lf 1044942875219492878) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 5829873768000938803216) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122169894) (lf 7896161321232462676012) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 1130534361507938372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 958553) (lf 1062977065475473430) (lf 958553) (lf 958553))) (node (node (lf 7822122132367603810436) (lf 15033565200) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759956) (lf 1835080) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076770979996205891734) (lf 666607513789169672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309861) (lf 7969876236634862157862) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 702640711203520528) (lf 1105927) (lf 1105927)) (node (lf 85837127663781805736280084) (lf 100066027552796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685058205) (lf 85222083526676) (lf 12685058205) (lf 12685058205)) (node (lf 1892515) (lf 936825693675978764) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 95668450951214) (lf 95118293049483) (lf 95118293049483)) (node (lf 31339370061863) (lf 105564793585704) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 127554490163238) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718443) (lf 6789077440436839301140) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059469) (lf 1008893187613507600) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 138004280246352) (lf 16309215443) (lf 16309215443)) (node (lf 3219847) (lf 936845484885409824) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 86871619387416) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 1130484879457419272) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622493337) (lf 738665108095631368) (lf 123709622493337) (lf 123709622493337)) (node (lf 3440943) (lf 1044949474571059248) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 107212584845336) (lf 11208417415) (lf 11208417415)) (node (lf 86441664369572064459407374) (lf 1008923974744850460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557171377) (lf 1130537656821645332) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241477) (lf 9076689873965052117004) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 17047224387) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 15033958440) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 138004279984176) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986913395) (lf 1044931880505704468) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 94567664025616) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 116560312827956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134704738771093) (lf 134155989114996) (lf 134704738771093) (lf 134704738771093)) (node (lf 3293453) (lf 972886377069330464) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551489900678) (lf 864791194214252568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655861) (lf 138004279656456) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 1044926382142177288) (lf 2056415) (lf 2056415)) (node (lf 3178821) (lf 1108013064030961720) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 9002902928456405270596) (lf 90117)) (node (lf 31337759301653) (lf 12886147096) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639465) (lf 1130537656016338952) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 7674638242969750470664) (lf 2056395) (lf 2056395))) (node (node (lf 13745036271623) (lf 139648177823768) (lf 13745036271623) (lf 13745036271623)) (node (lf 8191210140077751713934) (lf 17046929436) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624272048) (lf 828747553654112278) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 1062977064804384780) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961448981879765196806) (lf 589891) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 90673421238059478307651620) (lf 589864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1098975076504469552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16309182643) (lf 7674728321559367811092) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 7822230214356251344912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 105565330669622) (lf 105564995944592) (lf 105564995944592)) (node (lf 8117540287063797563540) (lf 1130534364192292972) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3375377) (lf 1098997064119549984) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597575) (lf 3539285) (lf 1044953874765119568) (lf 1597575)) (node (lf 48932092846089) (lf 864778000342958108) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 1130522263121756172) (lf 516139) (lf 516139)) (node (lf 17114603743) (lf 9002902895471056437256) (lf 17114603743) (lf 17114603743))) (node (node (lf 84122371432581) (lf 89620801191966) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274378863047984037892) (lf 98966650126366) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 114359611818016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 6125057700878335901710) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 17047486627) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382927) (lf 891820488761327684) (lf 14027382927) (lf 14027382927)) (node (lf 1144050111280365782) (lf 127553415413782) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99516339626131) (lf 139650862809104) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 13691781196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122610110881943) (lf 6124958618387998687240) (lf 122610110881943) (lf 122610110881943)) (node (lf 3522845) (lf 1044953871812329508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 1108016365787070574) (lf 4630814725)) (node (lf 972878684850667656) (lf 94568469331996) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 1130512367651176462) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 7305577262904345001996) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 13086818344) (lf 24740957921293) (lf 24740957921293)) (node (lf 88859811120685952352403462) (lf 1144031963700183070) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1071946881670430756) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1044943974731137038) (lf 1941613) (lf 1941613))) (node (node (lf 44532435656717) (lf 702640711539064848) (lf 44532435656717) (lf 44532435656717)) (node (lf 97318524477583) (lf 98967723868206) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 127556637646918) (lf 5436448785) (lf 5436448785)) (node (lf 2089211) (lf 792723697592205344) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 6346382606463792283672) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 17047322700) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401685) (lf 7674512142180183867400) (lf 5973401685) (lf 5973401685)) (node (lf 3260711) (lf 1044953871946547238) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 107215269789712) (lf 1543626759) (lf 1543626759)) (node (lf 990878240020267148) (lf 123158188490780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 1130511268542185492) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1044925282898968588) (lf 1990819) (lf 1990819))) (node (node (lf 112710479126669) (lf 963869282075697204) (lf 112710479126669) (lf 112710479126669)) (node (lf 31338833158153) (lf 11677319208) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663115) (lf 1130534359494672422) (lf 1663115) (lf 1663115)) (node (lf 909421) (lf 792714901499150356) (lf 909421) (lf 909421))) (node (node (lf 114908697043081) (lf 105562780270608) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189333009) (lf 17047076910) (lf 26941189333009) (lf 26941189333009)) (node (lf 48933972254741) (lf 1107999867945271376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 1098975073886666784) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879239) (lf 123155503185944) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 738675560167014408) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 891787497707929608) (lf 1007709) (lf 1007709)) (node (lf 3424565) (lf 1062977067220303920) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 1044953873959813188) (lf 155659)) (node (lf 48930482233367) (lf 112160387203096) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115288719541) (lf 1130484879725854732) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820701) (lf 9002803816279254106120) (lf 6241820701) (lf 6241820701))) (node (node (lf 40134925950983) (lf 878297595318222876) (lf 40134925950983) (lf 40134925950983)) (node (lf 18143888220177) (lf 105563719794718) (lf 18143888220177) (lf 18143888220177)) (node (lf 581699) (lf 127553751924758) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365063) (lf 13690830915) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390292645) (lf 14227767336) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 1130512370469748792) (lf 130305886822541) (lf 130305886822541)) (node (lf 134706416615636) (lf 1044943975133790228) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190509587) (lf 864791193677381648) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 12886392886) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 5534653800828964536328) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178773) (lf 135255500439584) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3473751) (lf 1108013065641574480) (lf 1597587)) (node (lf 101715094462613) (lf 774704900767809564) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 1071941932861472780) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1044953869933281288) (lf 14967038111) (lf 14967038111))) (node (node (lf 83572078723204) (lf 86866250981406) (lf 83572078723204) (lf 83572078723204)) (node (lf 125906229502117) (lf 105563720056862) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 129752774836256) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 6789194530728616263694) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854093) (lf 5756068777307456864272) (lf 26939175854093) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 123158188621868) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040681615) (lf 972885282054144068) (lf 16040681615) (lf 16040681615)) (node (lf 1144050110474928310) (lf 1044925283570057238) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117108525703317) (lf 9664266256) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447573) (lf 1835200) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 7674485120582419595272) (lf 135804116164807) (lf 135804116164807)) (node (lf 3490079) (lf 6789194543922755797030) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 127553751859214) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 7305586270103599759372) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 878297596391964716) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652258) (lf 810742494416699432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 882796796832153638) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233612) (lf 1044953870335934478) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 44533509398537) (lf 85771570872336) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403384938639) (lf 100067235512366) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 1071965573368102982) (lf 15101206673) (lf 15101206673)) (node (lf 1148555360443678910) (lf 792724797103849504) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 47832447049751) (lf 7895909108658213191704) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 15034138710) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 9002677715489687502856) (lf 5973385289) (lf 5973385289)) (node (lf 3424553) (lf 1108013062823002150) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 954842291477438480) (lf 9597689991) (lf 9597689991)) (node (lf 1302559) (lf 954848888547246108) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 972862741596012564) (lf 12819292335) (lf 12819292335)) (node (lf 7315693637) (lf 8707655913298387664908) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 112163273834572) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 12080021544) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1130511270421233712) (lf 59928820162629) (lf 59928820162629)) (node (lf 909361) (lf 972858889278324756) (lf 909361) (lf 909361))) (node (node (lf 936828446616682632) (lf 9664004112) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288703017) (lf 123158188687412) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530437) (lf 1062968269717995608) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 1062950674377408544) (lf 3260681) (lf 3260681))) (node (node (lf 100615985488007) (lf 94568200896536) (lf 100615985488007) (lf 100615985488007)) (node (lf 7010591510958326464662) (lf 1130500272620437512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1062924286098145288) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 7305793459875714990136) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1108013064836268100) (lf 1106053)) (node (lf 31338296188949) (lf 117657945423896) (lf 31338296188949) (lf 31338296188949)) (node (lf 864792845495992472) (lf 792718755963994124) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 1044936277746974728) (lf 15101304989) (lf 15101304989))) (node (node (lf 40134926082057) (lf 918820090991370268) (lf 40134926082057) (lf 40134926082057)) (node (lf 319523) (lf 139648580255774) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 90170355646496) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 792711602964267022) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745239183) (lf 14228414548) (lf 11745239183) (lf 11745239183)) (node (lf 103915728511141) (lf 2080808) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 127555698122808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134705476960436) (lf 9002983966861419020308) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 46732801187861) (lf 1008906381753237520) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 139650191130678) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 6789032397843495747592) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408153) (lf 1044931881579446308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1099005866923688024) (lf 1409359877)) (node (lf 119309428007063) (lf 105563585576988) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056381) (lf 85221680873486) (lf 2056381) (lf 2056381)) (node (lf 123710025179345) (lf 1108013060809736200) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9597722763) (lf 10940039198) (lf 9597722763) (lf 9597722763)) (node (lf 1026919682631049378) (lf 12886196254) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 138005084799008) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249700) (lf 7305793436785970806798) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361898505) (lf 7822104113566684741648) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026184060943) (lf 7822338316140471222316) (lf 61026184060943) (lf 61026184060943)) (node (lf 999913480043151502) (lf 1062957274601717828) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974937) (lf 1044943975268007958) (lf 974937) (lf 974937))) (node (node (lf 99516339626117) (lf 1008922874427899920) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 14227767368) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571270) (lf 9002650693891923230728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178789) (lf 7674674288259443916838) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 18143888187405) (lf 1144013271868014620) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 1130534357884059662) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 747674506507845644) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 11543273516) (lf 86321394720907) (lf 86321394720907)) (node (lf 26940786663461) (lf 123156845396008) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 936839992360697894) (lf 48933166948361) (lf 48933166948361)) (node (lf 1067481769849749676) (lf 1099005861957632014) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 82209907429036952849055752) (lf 6420178585559972954128) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8781442908838841073806) (lf 12886327342) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5839167571) (lf 972891879123910736) (lf 5839167571) (lf 5839167571)) (node (lf 3162371) (lf 127554489204768) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279848181766) (lf 6420178589958019465240) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407757334) (lf 698136016694919176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509781) (lf 1044917586049024008) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 7305793455477668479024) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 702645109250031640) (lf 10134610055) (lf 10134610055)) (node (lf 86441664234464075638292494) (lf 1144026466007744540) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 17114325167) (lf 1062934734143586324) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 7674737324360576057356) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 1573027) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 15772000427) (lf 139650190983208) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 972874286937866288) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315529777) (lf 1044925283435839508) (lf 7315529777) (lf 7315529777))) (node (node (lf 936845489248239752) (lf 7527046280379342618640) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 12080185396) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237781) (lf 138004548878444) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 127556502716448) (lf 3195149) (lf 3195149))) (node (node (lf 7895918115861830975622) (lf 810731500642664472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 936833943771676680) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 6789149491433807593480) (lf 1810587) (lf 1810587)) (node (lf 3473723) (lf 1044953873154506808) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1044953874094030918) (lf 1597573)) (node (lf 48932092846101) (lf 711654505716105244) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532881048) (lf 891797947766325260) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826911) (lf 8707745983091911983112) (lf 1826911) (lf 1826911))) (node (node (lf 79791760605869319544422404) (lf 963856087936163868) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 864786796570329118) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 101165472088096) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 972855590743441422) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 139652338729027) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 95669054717996) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730827) (lf 1071957876786708536) (lf 16040730827) (lf 16040730827)) (node (lf 140204310421687) (lf 828744798566613014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 83418980840616371656237060) (lf 918839886764146704) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 17047142454) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 1044912088490803208) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375389) (lf 9002839860469435924516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 1071986469256413292) (lf 2483134469)) (node (lf 119309428007049) (lf 10469310492) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056383) (lf 828747553117241358) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 1044913188270882828) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624270987) (lf 107213926793256) (lf 13624270987) (lf 13624270987)) (node (lf 1368103) (lf 7896161313535881281566) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 891802896575283236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 8707745986390446866446) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 702640709391581200) (lf 18143082815497) (lf 18143082815497)) (node (lf 91277957880799342247591950) (lf 116559775957036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071978770662473870) (lf 936857584546742342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 958521) (lf 1071984264730230806) (lf 958521) (lf 958521))) (node (node (lf 7822230220957885309074) (lf 139653010292752) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002839869819446395028) (lf 2080840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 6493920521460625080328) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326245) (lf 1044942876830105638) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 878287698908119056) (lf 1006706695) (lf 1006706695)) (node (lf 85837127663781805736280076) (lf 1144014371379658780) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 81372115107860) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 972854491231813644) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 918829992434565166) (lf 86321394720901) (lf 86321394720901)) (node (lf 26940786663433) (lf 95662343831592) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460473106039078920) (lf 127554489901094) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114718439) (lf 7969669061156398088212) (lf 17114718439) (lf 17114718439))) (node (node (lf 97316511015049) (lf 86871082516496) (lf 97316511015049) (lf 97316511015049)) (node (lf 1450033) (lf 116559910174766) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1062963871671484496) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 972874282441244704) (lf 3227907) (lf 3227907))) (node (node (lf 87421443301511) (lf 783709901133512728) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 698140414741495816) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905638552) (lf 747672307484590088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457327) (lf 8707800048277673082928) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 918841536568459288) (lf 13355901063) (lf 13355901063)) (node (lf 855771350710796430) (lf 117658213859356) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 85222217744406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 1044949472155140108) (lf 15638241445) (lf 15638241445))) (node (node (lf 25840603766799) (lf 112155286896675) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416805) (lf 1572904) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1062946279485440048) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577896691) (lf 8707655917696434176020) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 1144008873016131600) (lf 12013707411) (lf 12013707411)) (node (lf 105564995961004) (lf 1144030865664933940) (lf 105564995961004) (lf 105564995961004)) (node (lf 134705007206597) (lf 138005085749364) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162383) (lf 127556636950560) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 1008906382290108440) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772715033) (lf 1062934733338279944) (lf 31339772715033) (lf 31339772715033)) (node (lf 1826971) (lf 8707610875103090622472) (lf 1826971) (lf 1826971)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 1044949475913236548) (lf 155653)) (node (lf 48929945346069) (lf 954846689523990552) (lf 48929945346069) (lf 48929945346069)) (node (lf 3825639449) (lf 1130538755527983112) (lf 3825639449) (lf 3825639449)) (node (lf 1663131) (lf 7969786148149640167432) (lf 1663131) (lf 1663131))) (node (node (lf 22541129293831) (lf 107212853018652) (lf 22541129293831) (lf 22541129293831)) (node (lf 18144022470681) (lf 774706000279437342) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115490054320) (lf 882790749182656534) (lf 106115490054320) (lf 106115490054320)) (node (lf 16443547813) (lf 1099005861823414284) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365067) (lf 1597512) (lf 87420906365067) (lf 87420906365067)) (node (lf 90673421184014633310388236) (lf 17046241320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306155323533) (lf 1107982275759226928) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 1044942875622146068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1008905282241593360) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 918839889314283574) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1099008061853302892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3408145) (lf 129757942218784) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1204363) (lf 3359063) (lf 1062977069367787600) (lf 1204363)) (node (lf 84628054252200188107210772) (lf 7526983236581629083676) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1007679) (lf 127553751842828) (lf 1007679) (lf 1007679)) (node (lf 15101321375) (lf 1044949471886704648) (lf 15101321375) (lf 15101321375))) (node (node (lf 684626317392527492) (lf 107212987236382) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88255274414891845003001860) (lf 7896026205547059920926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 118757658394656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 6493992582353198022670) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 2080931) (lf 1187857) (lf 1187857)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 1130512371275055172) (lf 16040730767) (lf 16040730767)) (node (lf 1144050111280365750) (lf 1062931982679539734) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117108525670547) (lf 918813493921644560) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 14228652116) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 6493893499862860808200) (lf 135804250415303) (lf 135804250415303)) (node (lf 3359007) (lf 1062977066414997540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 1108019664321953908) (lf 9463472261)) (node (lf 972878684850651272) (lf 1144008873821437980) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056363) (lf 936833944174329870) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 7674512144379207122956) (lf 843811) (lf 843811))) (node (node (lf 42333143965709) (lf 15033720872) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617059360903) (lf 15033679902) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 792724804284579878) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315497005) (lf 9076689875064563744782) (lf 7315497005) (lf 7315497005))) (node (node (lf 44533509398541) (lf 7526974222785304559632) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221927) (lf 1144013273075974190) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436416017) (lf 138004280164422) (lf 5436416017) (lf 5436416017)) (node (lf 2056435) (lf 828752495148040224) (lf 2056435) (lf 2056435))) (node (node (lf 30238650343447) (lf 6420169582758764707864) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 1008923978502946900) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603545) (lf 7969660047360073564168) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 8781623047872106397734) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 79169669586960) (lf 2617368583) (lf 2617368583)) (node (lf 990895282651873428) (lf 12886179868) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 891797948303196180) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 1044926382410612748) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339370061833) (lf 105565196288040) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 1130538757541249062) (lf 1679437) (lf 1679437)) (node (lf 7449976913) (lf 828743699054985236) (lf 7449976913) (lf 7449976913))) (node (node (lf 114910844559501) (lf 918813493921382416) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288719401) (lf 864791196093300788) (lf 3288719401) (lf 3288719401)) (node (lf 64327135043605) (lf 1130538760359821392) (lf 64327135043605) (lf 64327135043605)) (node (lf 3547567) (lf 936849882931986464) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 10200875032) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 747682759421771784) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 936823494652723208) (lf 778315) (lf 778315)) (node (lf 3506485) (lf 1071984266475061296) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 8707836088069808390212) (lf 286731)) (node (lf 31337759301641) (lf 7896161310237346398232) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 85221546655756) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241755165) (lf 7231952413996934955016) (lf 6241755165) (lf 6241755165))) (node (node (lf 22541666230281) (lf 105563585798172) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625473221738958618640) (lf 86866250760222) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 614467) (lf 138004279771158) (lf 614467) (lf 614467)) (node (lf 7986864231) (lf 7969669057857863204878) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387271) (lf 13691805772) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390292621) (lf 14362001448) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 936849887965347896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134706416615604) (lf 1044949472692011028) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 29139004497941) (lf 819734301850910736) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 139650863120438) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 630578716770140168) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277077) (lf 1099008059235991584) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 9003074071839315427408) (lf 7158066364012550996100)) (node (lf 119307280507029) (lf 783712100156768284) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548467) (lf 1130534357749841932) (lf 1548467) (lf 1548467)) (node (lf 2089183) (lf 1062977064535949320) (lf 2089183) (lf 2089183))) (node (node (lf 83572548509830) (lf 918841536971112478) (lf 83572548509830) (lf 83572548509830)) (node (lf 125905692565637) (lf 918839887703670814) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 130852286480416) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638249700) (lf 7674638246268285353998) (lf 15638249700) (lf 15638249700))) (node (node (lf 44531361898509) (lf 684626310882066448) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 12886310956) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1130522266879852612) (lf 14966907023) (lf 14966907023)) (node (lf 974965) (lf 1044936278686498838) (lf 974965) (lf 974965))) (node (node (lf 99516071190661) (lf 139647640993808) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 17047486656) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 7969633025762309292040) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522847) (lf 7231916401692590342182) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 1302683) (lf 810733699665920028) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 138004279705614) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 7969669056758351577100) (lf 1990885) (lf 1990885))) (node (node (lf 81000833945388945089052676) (lf 918828892922937388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 105564659351592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 1130511269750145062) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307833233580) (lf 9076770939857856561166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509529617) (lf 1144000076922978320) (lf 44533509529617) (lf 44533509529617)) (node (lf 131404458745999) (lf 1144014372587618350) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556881) (lf 1130534361642156102) (lf 123709085556881) (lf 123709085556881)) (node (lf 1148555360443547838) (lf 828753594659684384) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84022336846697872777953286) (lf 1008892088638734360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 17047404630) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972287513) (lf 675614713043927048) (lf 48933972287513) (lf 48933972287513)) (node (lf 3457321) (lf 7231952435987167510576) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134560903) (lf 10939924496) (lf 10134560903) (lf 10134560903)) (node (lf 18144022421519) (lf 10469572636) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819292319) (lf 1130522263658627092) (lf 12819292319) (lf 12819292319)) (node (lf 7315693605) (lf 1044936278015410188) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 116561320345684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154485291) (lf 105565330522152) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 891809493645049904) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449747505) (lf 127553281196052) (lf 7449747505) (lf 7449747505))) (node (node (lf 7674638247921714299016) (lf 139647640731664) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 12886376500) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 1130537661385048152) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 1098979471933243424) (lf 3293449) (lf 3293449))) (node (node (lf 118208171532423) (lf 1008901984243531800) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1098953083653980168) (lf 1810643) (lf 1810643)) (node (lf 3473719) (lf 1044942878038065208) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1044949476047454278) (lf 1138821)) (node (lf 48930482233365) (lf 15033630744) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565532897460) (lf 1130500272888872972) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 8707691939896383438856) (lf 14832804045) (lf 14832804045))) (node (node (lf 79790579942186610048679940) (lf 918841536836894748) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351843) (lf 7527046288075924013086) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 91269867290656) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 828740400520101902) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 14227767363) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318390243469) (lf 864786797509853228) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 138004280049720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 1062977065341255700) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 100065222246416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 7305541231908302716936) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3424537) (lf 8707655926492527198244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 1108013066178445400) (lf 2483101701)) (node (lf 101715094446217) (lf 918820090991149084) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 747682759824424974) (lf 1564851) (lf 1564851)) (node (lf 123709890961617) (lf 639588115048153100) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476770955) (lf 10603749406) (lf 11476770955) (lf 11476770955)) (node (lf 1026915284114751620) (lf 139650862923806) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 47833655336967) (lf 747687708499165220) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908966) (lf 7674728318260832927758) (lf 1908966) (lf 1908966))) (node (node (lf 26940249612303) (lf 1008889889078575120) (lf 26940249612303) (lf 26940249612303)) (node (lf 61026049777679) (lf 112161729380396) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074081079438) (lf 1130533261996294212) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974905) (lf 1044949472826228758) (lf 974905) (lf 974905))) (node (node (lf 117108525670533) (lf 116557896908816) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 14362001480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8191327264458147414166) (lf 9076437670186895654920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 1044936279760240678) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 85835946946058649289785356) (lf 7822239228152575868956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 1130538755930636302) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 792710503452639244) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 13087637548) (lf 95117487743115) (lf 95117487743115)) (node (lf 31338833174565) (lf 11543085096) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852041) (lf 972868789379727398) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307430383788) (lf 1108013061212389390) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 79724190736521) (lf 864777999537651728) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959783715651726) (lf 918829986596061230) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 1130522267685158992) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 828759092217905184) (lf 3187075) (lf 3187075))) (node (node (lf 87421443301523) (lf 864778000074522648) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 1130481580922486792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 8707538817509052563464) (lf 119311441764505) (lf 119311441764505)) (node (lf 3359023) (lf 1044942877501194288) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 107212584583192) (lf 11208351879) (lf 11208351879)) (node (lf 86441664369572614550798358) (lf 116558702215196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 1071941933398343700) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 7969885229540465754124) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 1572931) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 12885491752) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1130522265537675312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 663601) (lf 1044926382947483668) (lf 663601) (lf 663601))) (node (node (lf 1204243) (lf 7822194185559232315408) (lf 1204243) (lf 1204243)) (node (lf 106114751783057) (lf 7822338320538517733428) (lf 106114751783057) (lf 106114751783057)) (node (lf 134704738771141) (lf 130857454231662) (lf 134704738771141) (lf 134704738771141)) (node (lf 3244301) (lf 1062957271447273504) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551489900690) (lf 1008905282778464280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 1130522262853320712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 7231871349203642138632) (lf 1827027) (lf 1827027)) (node (lf 3350935) (lf 1062977067757174840) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1062977068696698950) (lf 1138823)) (node (lf 31338296188937) (lf 6346391615862070296604) (lf 31338296188937) (lf 31338296188937)) (node (lf 516157) (lf 1130512367516958732) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 9002893888271801679880) (lf 6376054815) (lf 6376054815))) (node (node (lf 79791760605869320014209030) (lf 10940022812) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1351717) (lf 1008901984646184990) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 107762541953056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 127552878542862) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 1835171) (lf 10671480967) (lf 10671480967)) (node (lf 130304812884133) (lf 7527082324569524437036) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027415695) (lf 1130534360702631992) (lf 14027415695) (lf 14027415695)) (node (lf 140204310323415) (lf 891795194289324054) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86321931657363) (lf 954868683783176208) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 15033958472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415315) (lf 8707493781512778776584) (lf 135804250415315) (lf 135804250415315)) (node (lf 3391773) (lf 1044942876695887908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 1099008067020685420) (lf 4630618117)) (node (lf 828746454143238280) (lf 774704902646890524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 882790748645785614) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 8707502790911056789516) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7453250302387237781643) (lf 95668450738216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 30239724216359) (lf 116558836432926) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503909063) (lf 127554355945508) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 9002893891570336563214) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175837705) (lf 6346382602065745772560) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 7852466233) (lf 1099005862494502934) (lf 7852466233) (lf 7852466233))) (node (node (lf 7822230218758660702340) (lf 17046831120) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 116561923440716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 6789068426640514777096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162407) (lf 1044943976341749798) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 107212047712272) (lf 1543577607) (lf 1543577607)) (node (lf 85837127663780156267462668) (lf 105563585839132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 747682760227078164) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 127552744325132) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743109) (lf 954870335063883822) (lf 95117487743109) (lf 95117487743109)) (node (lf 31338833174537) (lf 918829986595848232) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679563) (lf 138004279902246) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 1044917586854330388) (lf 16040911023) (lf 16040911023))) (node (node (lf 114908697059465) (lf 774698303698042896) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365801) (lf 117659421818926) (lf 26941189365801) (lf 26941189365801)) (node (lf 8929188018558074372242) (lf 1071971070926241872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3260675) (lf 127555160375328) (lf 3260675) (lf 3260675))) (node (node (lf 100615985504407) (lf 810731499300388888) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 1130485978969063432) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647448) (lf 792708304429383688) (lf 119311374647448) (lf 119311374647448)) (node (lf 3506479) (lf 9002947953457562779696) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 954846689523949592) (lf 13356032135) (lf 13356032135)) (node (lf 999886538786652302) (lf 1144031963565965340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 869299194305118384) (lf 738675561106538518) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 8707800028486463782924) (lf 16443613413) (lf 16443613413))) (node (node (lf 81604190059559036492267526) (lf 112155286896707) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926672416781) (lf 17047224360) (lf 59926672416781) (lf 59926672416781)) (node (lf 112713566560397) (lf 1130533260654116912) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662547) (lf 7969822183543728963604) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 864786795630805008) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 117659824472116) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 135255500742774) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 1107994367903711264) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 3825655849) (lf 1130533257969762312) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 6789194527430081380360) (lf 1728715) (lf 1728715)) (node (lf 3227973) (lf 7969885260326791331908) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 8707800059272789360708) (lf 90119)) (node (lf 18143619768329) (lf 123155503448088) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825541145) (lf 698136016963354636) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956932425629850) (lf 1044931879700398088) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40133315338247) (lf 878296495806578716) (lf 40133315338247) (lf 40133315338247)) (node (lf 18144022470673) (lf 783713199668396062) (lf 18144022470673) (lf 18144022470673)) (node (lf 1597507) (lf 1130512368188047382) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 666610812324053006) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387275) (lf 17046241347) (lf 96216999387275) (lf 96216999387275)) (node (lf 90673421238059478307651596) (lf 13690830888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306960629957) (lf 882806692436803640) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 7674737328758622568468) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 98965710602256) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691421747) (lf 954868686333313078) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1130538762775740532) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3440913) (lf 130857453862944) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335435) (lf 3408215) (lf 1071984268622544976) (lf 1335435)) (node (lf 84628054252200188107194376) (lf 1008893188418813980) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 417835) (lf 138004279689228) (lf 417835) (lf 417835)) (node (lf 1827031) (lf 8707800026287440527368) (lf 1827031) (lf 1827031))) (node (node (lf 684626317392527492) (lf 105563720015902) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88255274414894044026257412) (lf 1008906382692761630) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276964839618) (lf 15570526240) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781959) (lf 6494001589552452780046) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 2080835) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 105564659580972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681671) (lf 936856485035114564) (lf 16040681671) (lf 16040681671)) (node (lf 1144050111280234678) (lf 1098960780235374614) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86321931657349) (lf 963849490866438160) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 14362869846) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 6789041405042750504968) (lf 119311441649815) (lf 119311441649815)) (node (lf 3440927) (lf 1099005863434027044) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 237595) (lf 7822203199355556839452) (lf 237595) (lf 237595)) (node (lf 2056347) (lf 972862741193359374) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 7969660049559096819724) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 1335336) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005875364007) (lf 17046945822) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 828753601303609382) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 7969930266636251168782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26940249612297) (lf 7822122127965194256400) (lf 26940249612297) (lf 26940249612297)) (node (lf 131403519221903) (lf 864791195690647598) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206733) (lf 1062958374113345606) (lf 15101206733) (lf 15101206733)) (node (lf 2056427) (lf 972867685371379744) (lf 2056427) (lf 2056427))) (node (node (lf 47830836387863) (lf 864776900562878488) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 15034122324) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 1044916486537379848) (lf 5973401673) (lf 5973401673)) (node (lf 3326247) (lf 1062977066549215270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 107212047974416) (lf 4764852231) (lf 4764852231)) (node (lf 990895282651873420) (lf 139650862907420) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 1130512368053829652) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (node (lf 10920724719606218145800) (lf 954862082686615592) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535388921925) (lf 828759098861748272) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976881) (lf 891794094777696276) (lf 7449976881) (lf 7449976881))) (node (node (lf 114910844559497) (lf 954842291477217296) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288719377) (lf 7527091336166825705524) (lf 3288719377) (lf 3288719377)) (node (lf 102762089264516544363790356) (lf 127557845606488) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3178761) (lf 972878680487821344) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 7527046284777389129752) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 1130494775062216712) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 972852292208558088) (lf 680011) (lf 680011)) (node (lf 3522869) (lf 1099005864239333424) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3408201) (lf 1062977068562481220) (lf 286739)) (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 738675560435449868) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 7674674271766769500168) (lf 15101305045) (lf 15101305045))) (node (node (lf 40133852274697) (lf 107215269888028) (lf 40133852274697) (lf 40133852274697)) (node (lf 1297054836638023696) (lf 123155905839134) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 680003) (lf 1062934734277804054) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 9076473702282449567758) (lf 7449927751) (lf 7449927751))) (node (node (lf 9731956871) (lf 139651667558467) (lf 9731956871) (lf 9731956871)) (node (lf 130304007577771) (lf 139652338729000) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 1130517868027969592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134706416484532) (lf 9002947938064399990804) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 46731190542357) (lf 7822239221555506102288) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 963870381587365942) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 6124949611188743929864) (lf 65426915254295) (lf 65426915254295)) (node (lf 3162391) (lf 1044926384021225508) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1062977069904658520) (lf 1089541)) (node (lf 101715094462601) (lf 810733698323644444) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548459) (lf 1098963530625744908) (lf 1548459) (lf 1548459)) (node (lf 1826975) (lf 1071984263790706696) (lf 1826975) (lf 1826975))) (node (node (lf 83572548509828) (lf 954849988058832926) (lf 83572548509828) (lf 83572548509828)) (node (lf 125906229436549) (lf 954868684722700318) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 138004682096672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638249700) (lf 7969786151448175050766) (lf 15638249700) (lf 15638249700))) (node (node (lf 18143082831881) (lf 6641512492847125954576) (lf 18143082831881) (lf 18143082831881)) (node (lf 26941189316623) (lf 918828887084433452) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040648847) (lf 127556503429188) (lf 16040648847) (lf 16040648847)) (node (lf 7986913369) (lf 1044942875756363798) (lf 7986913369) (lf 7986913369))) (node (node (lf 117108257235077) (lf 112159850332176) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 2080960) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1044913188002447368) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178785) (lf 1044931881713664038) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 1269907) (lf 1008905283046899740) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1062934733740933134) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 9076473701182937939980) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 918841537910636588) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 94562832187432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 891803996086911014) (lf 48933703852101) (lf 48933703852101)) (node (lf 1067481769849749676) (lf 1062977064938602510) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 82209907429036952849072140) (lf 711647908646338576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7010555477762724118670) (lf 105564793798702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123159329734800) (lf 1130537660177088582) (lf 123159329734800) (lf 123159329734800)) (node (lf 1148555359906676926) (lf 891803990382395424) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 84023517546408279848181778) (lf 85772107743256) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 93696104730989123407855638) (lf 2080992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 6789077433839769534472) (lf 5973385241) (lf 5973385241)) (node (lf 3391789) (lf 7969822198936891752496) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 9664225296) (lf 11208302727) (lf 11208302727)) (node (lf 52228882882575) (lf 139648446300188) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 127553751908372) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 7305793435686459179020) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 15033958563) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 100060390408232) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 1130512369932877872) (lf 59928820162573) (lf 59928820162573)) (node (lf 893009) (lf 1062930883167911956) (lf 893009) (lf 893009))) (node (node (lf 936845489248256140) (lf 864785696119160848) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288670225) (lf 918833285130944564) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319301) (lf 1130538760896692312) (lf 134704470319301) (lf 134704470319301)) (node (lf 3326217) (lf 891820483057057824) (lf 3326217) (lf 3326217))) (node (node (lf 118209782210711) (lf 95667712540696) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 882790748243132424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1044925282630533128) (lf 1810635) (lf 1810635)) (node (lf 3277113) (lf 1044943977549709368) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 8707800060372300988486) (lf 1204357)) (node (lf 31337759285257) (lf 139653010358296) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040857240) (lf 882790748511567884) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832803997) (lf 9076626821371245559816) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760533807327459983364) (lf 954848888547205148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 96767425511456) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 891790796242812942) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671480971) (lf 14228676692) (lf 10671480971) (lf 10671480971)) (node (lf 130304007577765) (lf 7822203208151649861676) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1062950677531951160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986667575) (lf 1099005862360285204) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 1144014370574352400) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151126) (lf 7674476113383164837896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3473689) (lf 1044936279626022948) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9003074076237361938520) (lf 4630585349)) (node (lf 119307280490633) (lf 954848888546983964) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564843) (lf 792718756098211854) (lf 1564843) (lf 1564843)) (node (lf 1013431976714764496) (lf 6493893502061884063756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 139648580476958) (lf 13624254603) (lf 13624254603)) (node (lf 1026919682161262724) (lf 10603790366) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027664485213765386246) (lf 792723704772952100) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1908964) (lf 7969876223440722624526) (lf 1908964) (lf 1908964))) (node (node (lf 44532435656719) (lf 83572547584016) (lf 44532435656719) (lf 44532435656719)) (node (lf 91276186993368266130636814) (lf 1144026467081486380) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978771065159822) (lf 1071964473856475204) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986683961) (lf 1044953870872805398) (lf 7986683961) (lf 7986683961))) (node (node (lf 117110136348821) (lf 117657408552976) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 139652338729032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 5534689829625983565832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227941) (lf 8707691956389057855526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 107212852977692) (lf 13221798021) (lf 13221798021)) (node (lf 85837127537679366701088780) (lf 1008906382558543900) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685058221) (lf 698140415546802196) (lf 12685058221) (lf 12685058221)) (node (lf 1892547) (lf 828739301008474124) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 139651064365100) (lf 112709673787531) (lf 112709673787531)) (node (lf 22542605918217) (lf 819750793317302312) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095364) (lf 1130522264866586662) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1957999) (lf 675621310113693716) (lf 1957999) (lf 1957999))) (node (node (lf 97316511015053) (lf 7526983229984559317008) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715618958) (lf 11677532206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 127557308735568) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 891809487940616224) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 1008893188150378520) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 698139315229851656) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509721) (lf 9002686722688942260232) (lf 123709622509721) (lf 123709622509721)) (node (lf 3408175) (lf 1044943977012838448) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 105563317362712) (lf 13355835527) (lf 13355835527)) (node (lf 86441664369572614550798350) (lf 1144030864054321180) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115691389105) (lf 1098963531162615828) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 1044943974596919308) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 1597632) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1417261) (lf 112163071557672) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 127555161251888) (lf 114912724082885) (lf 114912724082885)) (node (lf 1657385143260282928) (lf 6789194534027151147028) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 1008900884195016720) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 112162266251316) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 138004683096174) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 936857579513495584) (lf 3260685) (lf 3260685))) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 127553751810056) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 7674593206973476683784) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 1099005864776204344) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1099005865715728454) (lf 1204359)) (node (lf 48930482233353) (lf 6420178592157042720796) (lf 48930482233353) (lf 48930482233353)) (node (lf 499755) (lf 936833944040112140) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 1044943974328483848) (lf 15101321431) (lf 15101321431))) (node (node (lf 79791760605869320014209028) (lf 10469531676) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 29140078370853) (lf 95668115193886) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 108862053597216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1062927584633028622) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 1835075) (lf 11745222791) (lf 11745222791)) (node (lf 130303739076749) (lf 7822230229749414133804) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966988999) (lf 1130537659237564472) (lf 14966988999) (lf 14966988999)) (node (lf 140204310323383) (lf 936831191234117654) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516071190675) (lf 123158188392464) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 1572936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 639585916024897544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440925) (lf 1044943976207532068) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1108015266275442796) (lf 2483200005)) (node (lf 972861642219094152) (lf 7527046286976412385308) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466523) (lf 1130511268139532302) (lf 1466523) (lf 1466523)) (node (lf 123709958062288) (lf 666609712812425228) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1155085) (lf 107214061027368) (lf 1155085) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 1008923974879068190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430036103) (lf 138004279885860) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 7674737325460087685134) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 6641530507245635469328) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122137102) (lf 15033794604) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448841) (lf 972886381565771846) (lf 5436448841) (lf 5436448841)) (node (lf 729145) (lf 1108013061749260310) (lf 729145) (lf 729145))) (node (node (lf 7822230220957683957892) (lf 5829873772398985314328) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 117661435084876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 7231790284410349322248) (lf 1777753) (lf 1777753)) (node (lf 3211559) (lf 1044949473899970598) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 774698305241579536) (lf 2617319431) (lf 2617319431)) (node (lf 103914386137229) (lf 918839887569453084) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 792718756500865044) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1062926485121400844) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787525) (lf 123156980588590) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339370061861) (lf 963865983540641832) (lf 31339370061861) (lf 31339370061861)) (node (lf 13758980235) (lf 1062940781927301158) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 8707538824106122330132) (lf 17114718383) (lf 17114718383))) (node (node (lf 114910844559503) (lf 783705503087001616) (lf 114910844559503) (lf 114910844559503)) (node (lf 26941189365777) (lf 1144031964773924910) (lf 26941189365777) (lf 26941189365777)) (node (lf 1744981) (lf 1098992668690514000) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 1062946276330831904) (lf 3293443) (lf 3293443))) (node (node (lf 118208171548823) (lf 105563317141528) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505339063) (lf 85221278220296) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 828737101985218568) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244337) (lf 1044953872617635888) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 963853888912908312) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 999903581552459926) (lf 15033663516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624304824) (lf 747682760361295894) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 1044953870201716748) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961376916589078724614) (lf 112163272884296) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 59926403915789) (lf 112155286896680) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 1071953478740197424) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880275) (lf 1044936278552281108) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 7822203192758487072784) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 15033860148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134704470204565) (lf 138005219967094) (lf 134704470204565) (lf 134704470204565)) (node (lf 3244303) (lf 127557308121120) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 105563317403672) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655833) (lf 1071941932593037320) (lf 3825655833) (lf 3825655833)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403)) (node (lf 3260741) (lf 1044943978355015748) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p26599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202c8ad82be8d27122c349858b0975458e11d80aca2c311d4318827ea2bf15dc0dc431986320c34224515d8e4e1ca43508f4ea2b720d43e251598cb61b822d1c5a30b3e181a8abc331057d455632d870a8b7712243378561094116e62dc85f50b75454e2aa85b6a2a31a0c2ba90dea0b7124482d514f8d26164425d476d906a1db28a6c231229701b405543f38d4e01c426043f187e210d41f9514985260cbc15f80fd108f1f043bfc8470efd1eee33086550f75451e00b801303e1451600981f2a28707443e183bf907e1e421ddc3bf085a0eea8a0c60f0c3e18e2414c07d105144fe310863ca12711cc849513d8cf21ab27b3c1f91dca08647b341f9842e088c77541f583f2007c0fa513b9bd23d241718f68a2730a5402782b08e27101c4f8470f89ba14ca36ac7130c9a1c3a368c6d50c961b423e9c8450fa544de3848ba4a26b0bb419e42b98d0e0ae22b8c5710c0d44ce05980eca2631bec386512f8df61a0c3864281886210ac3128280a25b045c016512b8c9244a632586e0a24f17e4299512588ce11fa151c29100760bfc151511982f206f2888d111223238e40a08eaca24702cc09151218c4e181a395c0b301e11c9e39386550e55447e2338480a0db0934836860685a31aa41684f1f88ca3c7a513c5eb0bde14c2320c4910c1e1844257463f8c8217ac31f47eb90961faa4e6ca27139a0a1c4eb4a2785120a2c513509588e2425288ec7250e460fa42da511b87ca16d2133c24b04cd275688d89c7050e275288dc2890516288a88cc1350252399a88bc0b301dd4456128824b01dd444e2958606a22304dc0a1814d1c6d0bc614c82f10059439e03090e6a21f0f14160510d821e05c2885c0210cc9442634b84b9891612e2883c48b00d212ea882c3890891440e1de841a8293052409d8e7aa20308c474b50ff8e621cbc7f950fd8862110c19050fb80aa06e287cc2970d4a199287bc7bd0ecd43d60c0859f0ab943ce3108532a1e31a9403782cca1df01ac83b50ed930e1c244da50eb81321ed63da90e990a21da23efc8470fbd439e24584b901322016402884f0ecd4396177834ea1c701ac299481f9096207a870c6df024614ca86fc491009612b286ec6650e8a1bfc30350db87fe2e0a24fc489093d43664278804a1af17cc302850ea1ab0f1457750d385220a8a868c06d014d433e09d8149028e399a76cc211040e087476c50cd80d601c42994c57994e31bc10881ff17ee01b46454bdb98ae2f6c0ff8bd698af08441038c56a1971a6435650c980fa14ca863c4dd0a1d43161878448a12f188431c507785de02e40914f579eae05140958e989eaf38d409c8e5881ef18c423a874e81e703cc00a80f683bb11b40ee4f518e8618a4390874c84ff093413f4f4f8c46280278fc2ef06e60d52500c74308d21d3a139c61d04920a240e382730ec7165c242c7630f4d0706500828b14c506ee0dd80170381120e14a80490d0a0ebc15b40af890a10ac24140ad815e004c0564e9780da02b23acc05509511d5e00887590ead3a4605b84f901e13a261b990768f2b212c3ca457b88e61d42043c679094d021633d86b08107017c030805b00b204ec09e80831d2e3d5c7a7834321823dea041c13b027e017402d80831e3e148c7444083827a04ec09f805f00b601640418f591d323d441a190c11efd020e09e813b027e0214041808700be018402d8059212e3a442bd852321823a72859c2972165430e24987ba8af70a5c35583431d3a15ec85c50b387c20b3a2bdd0b3059d15be2b7857b0c0d430614b869f059942fe1f490a6a17b19dc35750bb8df60f9439443918722112285cc4930d3a13027e5cfc30e6e3f2a85bc38907d942d60bc81f6a16707944f047518e861d423f7c83f0fdd3a462918e90a163124425650af89220a5402b802ca15b155430345ad8c2a181a28fc5190a3e16b43034c5198a6314430350ab8d0e015c2554801906a2002854c8510f69429e37d87288f77169c26047618ec21eea05ec2510179429635186ab06a1428e30884dd0a8e143a850c5230a420d5284fc6a9059d427614b82d0a09b184c826509b88b6099284cc1a1035e00b2132c61704c9425e7ac8e930a463d5a84ac62f049a0484140508984964222849c7430c5a1b7c3a75091852e1aac168508f88aa1202846c7fd0eeb211c3ba50878496421a3c6c83f0f191f9e37d870a8ecb1d943f3508b90a21fea414c6ab059d209642a88248f9f214c3e747638ec620a2844c619210f11541335085900220d43dc508388a641c2827c619209d42063f1884b0f3d1d2e3a1874aa0ff0a7c7c9507d85de0d4283dc69b0d5941e632487248d6f3da439e8f808d6b1ad432486b6a0ef114c23d507588224142839c29905361122838c2ef064d41be398872f1ecd1e76429879ca0db060413f506b892a125c30350698b86154c2b450678aa6165a832c38920c70bbc22b8448a0c311640d49046a0bf099c13184590379417619e8427079d077612681dd04fd416e34184ac90731ecc3dec84f0f791d563aa88390c8d1f6e42287da8fab21543ea505982f200b282bc24d050141562aa85848f4b21543d247ab906e1eaa829c42d07d94146228847aa09f092c075904d88b6099a825c2470186096c0a790498f3a214c3c24265849606ac132504784960992360c6c10886181a270c4e10a61) (q (ReplayFast.packedGroup 6 0x11ea8d3c067231a0ccc8d3522187120ed290fc6a905991e46081879103a548762fd86050a65486e32986ca816b1afc05a82f48207018c081508d8cd602c401e82fd019e423424f484b88ce212a90cc46f08910f661ec81f6a42f119423f4b018c1e160a546c66f094127864f08b01038e2a3290ac32f057d484e33c84aaa4230cbc406520f809601c4055520d88aa411a905c46704f5269e236827a931b26340e589a6a4130e2c0c152078d3242f28a4d1491f2d481633a90ca851b1ec41465203868a43c282dc62504f915fe2bf905aa40301c485c51ff8c620a0a8fec62f04f91d7e3af87c4a3d713b424f51b18d461302405c80b22d9459e03391668f8f1f1c88451a581a600b28b3d1090d2e0cbc3e351658c4a415a8a7c61304c5211e308863c901b040442382be8f8f20343e382bea2933e4c16c8f8ea23b1a6489e505f868a412e35282cc90ab094c73145df8bba177c307913e90a7188438748518c5e11d482b40118f1a0042427c1f303ee11b4425c62f20ad211635584c0907f1aa488e483d80ca452241bc24b20bd20d6227904a8d1f1a3c8b24195842a0652360c7470d811ade35b8f88906712448fe483180d647aa417c05f22cd1fde245914e8feb01a48d841f9843a07e212cc24704b109c6124827084ef092413b42a785220a9a150c29105410a9614882a484b7091c12d425d848e097212ac24704a9095e1238256893b122424e44a38912128a13cc24904f109d6124827485870a4c16144bb891612ea15fc293057d1eb63fb87ac8f471fdc3d14799906e1e623b7c7f50edd1d7e41a875e8ef320d43bc4819908a2062409c84510251f3642287cc8f1321143c44811909620423f1c84b0fc51f2e42587ca8ebb214c3ae481590a620523f9c8550fe51fa642a87e88f6320fc3d8477390a21dca3a9c84f0ea5191e41e86468bd320cc2f447f3905e17a23aec8310bd110a63f9842880231d74008475b8eb600423a9c75300211d7e3af8010a323092c8d2518d80ce46428a0c5d322811eee03d87baa2db01a48b643f389260fca87ac4cd23190ae614a82b8a1e30a5c87842a38cda0a8a24bc49721e9442603491088eb312443ac4e8988ca3a22043c491010d42ce03c90b2a18701ec861504d849641320c1c24f03051c163a2870485eb0a6417a47498e861d223a6c7430e991d3e3a1874e859b0a5c16642cb852e0b2a130c24b04c1098e125826284d3092c13442b7852a0ada159c29505650ad614a82b485930a5c16444a9892212a2257c491095d130624984c087270a6c1c9455d892e1572158c295056109f6126827c85070934141427b849a09ea255c4910955129e24884a687d301e41f4457b8c5a15ea8e4c6a7239145ae03c916aa32b01d48ca4f5188de3d4207bc74301ed424603e9090a157124485551fd8a0612aa8fdc43d086e0fb28fcc41708a210628fbc02d0cae0b328fac5550b6547ce0ea802c9d2f08bc74b51f18c2e06f28f7c06f052e0d0c166432b89c6181a192c325085e0caa8f6c5ef0a6d1e463c8883f0f0147ae0ad80a4a3d302c408051e7892616941f951e58d761b2a8f1c5eb0bde14ca285c67f0a15418e1c09063070541962359064a3c301bc16747c78fea1f1a1ebc3d70891477e26e8512a13f012c8a643e9852e0fa484f51dd8bfa16f28edc32d0201476614b83e30d520b2a40ec4dd0a610b3e14b82ce8afb214c40e45718afa15c28ebc293066a0afa250c48909410b0614982c0a3ab0d1416851658526464419a9164a3a7049c04c42d180f20a5c1f482d08007000c04c4829852e20a208cc1190059455e149915690530f8441451d1816e181a8e7c45109010b3e35482cea39b1af4303457b8dbe15ea8e1c2352385472e87b8094a32f01ec8cb456d8ada181a296c52d0c0d4726249807b0b6213022fbc6150b09002e0058100820709b4081453989ba181a29ac5350bee14e28e3c1010ef7213c3bd514380c208040bb9142a33b08cc8ce5143879216448a1916ca38b08dc8e1c04701554706311863ca37f002c0e651bd822602b23f8c8550fe210a28ddc469090146e60bb82050ac601040cc51b788ae0ef28b3c29305b6459a8dac69b236912de25b8096a36b460439451b38cea027225bc76f0fea203424584b6a3630f0c8b651af846e011c05351ad852e20a28d5c22901551a4e0348692a353114c1904195807a05dc2b182530329469e080877f1011469630b8262a34719dc83d5183887a0d3a3fdc7fb10a201a48c151a18d3e44f23c7c84f0f1d467e2fe85b28a171244285519d8b520f940fa519b87ca10621d5c3ab074e1122349c6931016027e149809e87bf0f6c1ef8318a33305dc0e851978d3a430a8cac3432181456e32b86590059202e8ad880a8a17014428584aa89fb142427e8606a32716a40fb51918d1e12e28c7c22b082d46360308692a317190c87351898bee18f28c3c69d0d6520ee428883b0c8d461634e913ca307201c88451818c9a1aba887c02501e9027e34a910e813b1aec3674001813a000404f42cf87c60b3a8bfc69d22fb19d4356517b845642d28bcc69721cd45568aa86caa2ef19d48bac69f0d5d3e8635a8fa0a2e7044c0b851718a5e05c2874d0e90ff545be12f81be8b7700dc2dd516d85261a5c160516b8d3e42ca8b4c297059d12b624886790959459e19782bea2cb) (ReplayFast.packedGroup 6 0x233e15a82950c9e00b2466c24f04a22334467802c996b32d427784eb182d32d660f84f11a4d2f9665a82d305c22f9265accb505b62f8a990ccbd05a6336298cc43108860c9c98e824f04a230a466f9319005a0a5466082f905a622e298cc43108860c9c98e8cdf185218142f98491092614546998d47007a1a5c034931919820be433982d3119e434c27687b31ab61ef490a8525189d4c7e0ae8122a63b093c1288297005a1bc432786a50d6235c2465c24f04a2232c464802ca6370bec60753198c9e0ad298bc3af05654c56064825aa62719fc33e8580a6230a6414b834ea61f185c05d80b30c0e10cc133530d83d207b4016530b89221254286530986d202340a9530788da18ac0f7827e8e2319543248710a60b18ac0ef827c861318ac0ef827e860b0c2420f8304835717540d551dd8c4e477429d5303a00a38942639014a603167430345698aa617142b445e78c5a1d32273c549218d0d5e2f384e70acd0d4e1ab843706a506a622c81a882f705ec5cf52ff8c2618f20d5c1ab0b054bf68fd8350a5f711cc3a750618c264182131c0e304c54be63848bb2a5d311a421452c9881e02ba95ac6a9059505ee0bd8bb8935b11941be417b82f626b455b8bbb074e4ad294ec4550f51336e2a38638874f184c22a904708d2188c964847e82f726b455b817b074e2cc2214c451082211fa1d3cbb904920e9c3d4929d0d6a2d5c230836105da2e445818bbb057a11a47a7929108fe1b5c96292e90822336c2148b72a5ef01d416452f586c20bb436292c381920c1a77cd1c9108a0fb2734cf3904da3b3a1d3c45117721ad473483a717763a462ec92c29cd31ad4228845508f229b45818b7306d63a44158913900a639a41298ef8a5e711a423f43a388960a7c20183a2a5e3138c05e52ef88ca0dd423d52e9889e29b20d4c1a904c1456634082b4935b4ba40bd8ab714120a244d6507f8caa4562748c36b20fd0b161628416935b11541258bb90c26421c823804d25ce26b43a184690c46470431d874d1d22181c2b6859d25db05f437f855ca523184c94891c0a5d71c0493d52e9956e28241428a6ca5cf184c95652e58c5a2802971c07905911f7634082b28f571eac3ee528f8c1e4a3a844c0e321114b861768361060d4b7e26e850ca5bb154c2e18596909b187c31e47658eca2132911c46324454b6e089834e82f705ec55b52d986ee120296bc411015d05ee0bd8b9ea5ab056c05e40dd8a9a184431c40d581ba035401652d38cfe42c2968c76510454b3e0728172a59b184c95252cb8c4618ea964c2390c754b1e34184aaa58b1a9416552c38c464a4a944c45b25114b0616b8faea57f0b14086834ea57b208c3b283a2a5771e8c41152898c264a220bdc45302f60ddc8dd8bbaa5730ddc05752b78d020ada0bdcbb9177605ec95aca6d050e26aa0bdc4532376092c843861302f6411a94dc45306e64a6a959c5550b694ac615e83cca55f152c31f52ad8a9644fa955c61f2553175c31d52a78bae425a952c6210c750e9e36a8b7317662c0c20187091fed05ee229874308d2188c18c874d08fe1c040bd83a707be0e4a951c7db0fd932461d886d49807300c1038c90a54318940ee4429870e0af421487db06714a7e0c682588bcb10dc19144f58bca13d20dbc1b7208d4a761ba929b88ca120294cc61324194a3e30f928ea52f112c30480c9252b064c12e52938c1e18ea948c4690c261154133816509014a3e2e9863aa51b1a7c165528b9d963e041368f36a5130384133505188c6102c828528780a60ac2942c67b0565421e3099086a5070acc158864900260b32940c61304cd1ea6231840f08fd1e263c487a8807719cc01d527f8cf6012415a527d80b604c404a505980e6416215fc697057d43ae01d813d21d549ee0bd8392a4f31afc224434b80ea0d2a041c62b04fd000604d8083000149de19e87db085149d6311874c951b159454652738d0e20ca2b9c0750ae548f601984d3247949c63438057056949be02782b4a4db1a1c930525d80a64972935c67b219545be026916ea37f09b48df526980a212a2257c68700ae12ba933c2f912b91afe35f82f4a4cb18b4931c46f0e9949661a19258a3a700c402d91d28767014c1d9924aa4c3015c85845a18a32166e2d0859b0c0d497e2bb87588aff01542bf483380a220ca296c5290a59455e3489156a4bb19ec92dc3ad056d47ae33991eaa4b3057c1be4aef87862bba92bc69d2179495687b82bea4a705941c151c7a38e1d9a928c6ab059946361858448900b016c8c68805012d493e29e84ed0a222b42868c23121a12bfe2768afe807700ec17c90d2a49b01248a645e9903e17a2925c685056d492634f90bca48f17ac2db52458cf6461a921c67b056944862aa9120851b09b405882f90076094c065828d0eed46fe031877b0f1e46fc07e52418bea18e291fc22f229548f62b184a0a47701140545239808a489291bd169059a0adc83282b4a46b1a1c15b523388a611ec21b83268eb71dd43ad523184da255a917c06f008a0584054522d862a0ad2915c049056146e6020848902ee00448dc503f8d6a40fa914c0710151489e317827ea44b01ac054504b809602a228bc0470151144628885ef0a2d1f1e34b806906621f1a1a5c34b0d4a42722b9c34b209515b62b9856c839b05dc10181cca17f1aa485f5223881e))) (q (q (ReplayFast.packedGroup 6 0x11c6398d81011210e42f986012402493c6ad85232142313c3368333019e160c24d8b168cdb169c6478cab08130504146c1ff05190bf622185fb0872180416982df19be345c6b8869f10520b348f0920106aa16dc11d91bc811309340bd8caa8003061c2188443064e232c1508d33185200bc0008cc100a635c46398d330002330409e82fd0112131c26884d31a8e356c6b5869d0a42148c8618d81189e323c058833300b6471c51f42fd8cf60b6c8ba8cde811334cc0008cc10cf631cc04487690ece1dac84590d90fde2a346c292451a8e442466f869f05664c5c8b483951a2e0f0410b8408811304f43608a3f013235ac6478061232e351a000c13d05c200ec3dc876d0002351c03084c70131000600082e100761ee4400876d0f661dec04491d323d60bf46274089827a13440448d5b0a42148c6c08c4f01620ccc080400185c200ec3dc876d000249f426384d10cd90a86614802f00ae012c02a931919822fec63982e1027a0a843608d6b1ae200bc51f8c8f232e351c0308095042232aa51fc05d04020252360c219000249f426684d50cdb313c6a382fd8a46356a150c2e10ed242a486982a10ce20e546b88d850cda35ac17e92571a8d19b62ba86d485fb133456740cf816204ac06741878862110c19388cb0d82061c33682fd0c0a17cc51f8b1f0a262fcc277814518e92c7e0c3843108860c9c46586c10cda0bf430285f3163e12642788515086210e42408b28963f10c4221832711961b040c38a3f0cda0bf41258bef00aa2f5c5ef814104a62c7c49e4b338d6a2fda58fc52502d128fe33682fd0496012c0238a3f17c6318464e814104a624f40518a2b13860b4c16f81ff1996341c697916b190928fe2f986050096145402382fd09e21d844f3c6b518dd1d861258a3f04a62c7c65344a3849628fc1298b1f0092092c51f802f15a24c842b98b3313ce06340c784a310061d841538cbc9667028c7ab8972963f012c0248047240e092c51f84310be610fc30083bd0b0e2c740c98b328cdb2f440258049008e4c646128699217a30246078c17086217cc21f8601185e0ef42c38b1e830f1b040c3866d18361484991466d830e1b044658bff180e309434c8cff0cda131c89e8c168cdb00bc0988c2500c202643b4908b2152346c607866d1855346e017824f04a242bc0298c1718122a3485e8c2e99ff30941708085181d2ffe0178bff0a4a307c2658d1b05b633fa68dd0e70d2e33fe2b98c1098574c648698c0e97ff052c2928c1e830f1b0446586b5185633840c385251895061e030848b027a0bf401780b117fe34bc02b8055197a31bc14882e105461ecc3db87b90ea61dd43b680cb030e02525ffc13d098e2ffa670c5211a85330e2978d4299731ee43b68000985718142f985130d6a04f417e80810862110c1938c2b18eb05cc4b94c2b89de355a5ffc4f12119235e21f8601059e30aa360c8cb0032006c2188443064e18142fd84390be610fc30086c111ae0d4465c8bff05c20b943738cc31aea346c33d869f059e31d265ac253194d31d63328c2ba62e1c125ffc8cb0862110c19386e717fd2c7e2b2839b163d2ffe302824b0be630ac5ff82fd0096011c28a8d3718ea13c465a4cb98886232c218832719c21b9c67f4be39972015c0258be299732fbc0248cb899ff18142f98c2b17fe0bf402590c099c3110c21c88d706a20d54465802f19fe338433686e70de635d46158d5d0d3e148c6a5806121d6131c89e8d3699ff110c21883270c0a093c2f98251215e1454128824f215e1b9c67f51f787c2451a67fcc2b1a6e0bf467f4ce18dce330a656c251049a4c7a46bc8cb0862110c1938ce10dce4c6430285f31856330c6568bff0096145469b84f115a20b4c46b4cad9856181412585f305c228ac6568c7500aa430628a8d3719ff13c45684cad995a30aa670c8cb0862110c1938605049e092c2f98251215e014c28a86e71a6e30ac63a84f105fa32d651f8cad84a632b246bcce1218235d2466c5a507dd232e2188443064e233c65a843108860c9c12785fb0872094467f92432632232c1a88297005a1d3c46b48cba632093c12888cb263623346c0833119be0a5c8fb48cd919a13c41278251264a00b432884ab26394c96248931d8dce34da98dcc290dce30aa98cd319263630a2921ccff196a10c422183270c0a093c21c85f304a2144c28a8491005a0a5c1a8924318a2232c98c932518514c6617c82fd198131466288333065e3382628c6050bf617cc3008c3506623142921c251049a490a67fccb50862110c1938605049e10e42f98251049a33ec6098cff196e4c6417f85130a2a1244016829706a233144658335186e490e2a48122996b10c422183270c0a093c2f98251196a33ec609924326321454248802d0cb219443588cf6a63332dc17f824f04a22334278932719d1490e2188443064e233a65ac43108860c9c46784390862110c193931d196a0d3c98c8605049e17cc128932505fa490c465802d0922145446684f119960cbc61e53259822301c607832f05f6232a921d31905fa10c42218327263232d421c931d069e22e498e924305fa0d9446548cf849e09444674cb5a63210c422183270c0a17cc29285131969490e60882d3181e490c6124cb58a4a093c128932505fa233465a9327892200b432884aaa64b1494991c6f3183d) (ReplayFast.packedGroup 6 0x94460d84930a6e05b4016804b0d8105b60b6843908860d3c3368c11180e04e4197816f10c11b0628786c08ee310c4221849d064205b404e866d000218142f98771013e1de4287885f10eb130c697485fa64209340bd8aff193920064d28943019225c20c4d32103111de6990804b031332f417c81888ee312c43b846c1a366309224ec16d04a2093c85786050be6143c14a809d009200b424e80010d8209441278295009200b424987718c0a17ec298875ba40a3092360c251049e0a54024802d019a42bc34086c10d5a34ba360c4ed098623fa24ec493013a10c41258439049a306c69184ed112a22b464f8253050a319443d88eb046a11ea0c5c295009200b20b6ccd3183e0274336824f049617cc300825102da0b4c16c8d571f42343414a90af00924974241802d1a4e31a46af85870aca22641298ca282db0274000824f049610e4128824d194605b414a8681009200b415b8885114a0a1443a9075118105b660f809d0cda110c21883211f420be40b68189849e094445c88bb005905b6125804718d2094c51540c185b645e204ec09d0cda05b406080010c0a17ec04440c18c0a093c12585f304a209346128bf71aae350c01887710996122c03086c103120be465e8295215e143c6978a6911f623fc060802d00a631bc0c587690132025c16d82e503fa080466c88011a25062e8458757031612720c4cc2517ee355c6a187710d82018426580310c0a093c12585f304a2062465e8295215e143c6978a69165e23fc0168053055231bc5b7818d0326025c874849c83130184265803103111b0603084cb0062093c12884ed1a5e42bc65e818985c2462c875416d813a19b451f8d5702da1bb46ba416d8cda027451f8bf70ee2355c6128251049e124c0c48297005a00bc302824b0be61d6c2878d2f09da1b0465e805318de15cc0b68cb512891b0626886c10ef11d6e00086bb147e3094128824f0926062414b802d013a19b422184310cfe42bc1908cbd05220be4369805518de2fdc3b88c25005e092c27284a50a5e05b46258975127a217c02d80b1019e062c3ad4a3f8312000433a86ab0d5928f683d85b693d3026487b91569197017c8e591568d8342148f541898d821a740c446c1813a19b4221824f086209446128bf71aae336409e82db0dda35d44658d2f215e0c8465e82f90d822572465c6ed1aea017c16d813d006213b426880990ed21d9c84587bd093e190c41788ca9387148c62549bf82d2257a04ec6b50cda02743758d7491af0b946894801a3ee322a3dccc9d098e327a04ec001240a02723dac0350062303a3bcc2e10075027600087b5013a19b46128bf71a5e00c44008779197a00ec33987b90eda25cc87591d300c2235a4b9c4c719c1235e6a188cb8a5e312a400c6bb05b60b841728cd9197a344c14b86a50d02233c46b801b0cc91ed6000844308620c843da87798d021de43fec24d0fdf05ec65347b58d320004218844306421a04357477984a2093c85785210ef2432c5fb47798ef2131c8658d428ef3432c697409d8cfe02723bac575094d1dc60a5813d183d1dae30285fb0a611d86058812b234d1b06297816c813b140404e466d8d6a33da17ec26d137d0abe127824d0b4e07ca151c67f054314042554189a2fa0002066c24f04a2456a04fc067000102268be86990a61019e33a86b30c0a17ec34c869d0a61001e1278439087e09340f981fb04660fb2000c8cb0002001c6748057009632dc5f4806705ae33dc8d08cc480cf10c422183271196000467d8c13000e33a40338cf700ae32dc67d8c1305461ee43b687b30f7a015462f804b17d200bc12680cd011244f4676869f0d3601846628d0522da450c04f83c11902339c1199146819b304c67d8cb705fe317c2188443064e18142f9843f0a2633c404384ef0aea340c1de839b163902268cb8523190230dc0938a3e80cf015462f804b17d2015c65b802f088610e4679821900ce133426a8ced19e233dc291869d214230dc02d812701120a8c3da809481130b5c1668cc480cf012c5f4805518be33cc10c8057196e0bfc017824b0bf6180404482e305ae019c67b8ce7198a0b3c8b5869f1a0a16dc64091690b1e29044f48b3903261034590408999720a8a033c04b17d2015c65b80550be618042c28acf05ae0622003c001182633ec465843108860c9c33584f101120bfc65b8007250a33da003c04917d20abc00384c719ee461c676400780a6317c0248be9005e127c3fe88030eea1dbc15080070276325a003c097000e019c06642a180a6317c0248be90422325a0c4ccf7249233120c3c685262d02262f98605093214540008c1319f613c42188443064e2cd2033c253192d0006465843108860c9c30285f3030e30a415085151a6600045fd80492632022403340cb828a13b44b940679a8e011c0248067189e032c6ad84ed09862cba065c24b02ba032c4b88a3d018a2cba065cc73198210c421f84c51ad6458c68b83b505be0e5c56540679a8e012466086730522011c6398489005e092c058812b00ce32ac129893d0196028c3b8877913861d4c3dc8189054d02260c3843108860c9c46582a11a6600045fd8049008e31cc98c85f30c0a145461480890a42356c27687608113061c6b88187119600045fd8049198210c42218327054234cc61482fd00761edc3ba802f2632)) (q (ReplayFast.packedGroup 6 0x180449e818b0cea28f4900418b90ba24f4249818b00ce08ec11a8443087217cc3008ca705fa359c45885831a5e25d44ac88ad0a4614841ac8d7519b231bc6128c4b066a158c094897e92b3359c126895892eb09340b3895982f6133c6ab48b190ba019c117823b0bf617cc04e804b0ef218e4054815b049a322c625826d116124f642e8067047624f44a186b5194e0934054817b009606224a1c15502b6000249ec6b500ce08bc11d8235194e487404e86010be6160c2fd85b51896359c1268d4318de34bc645856304da163455d485d849a01ac038893d194e05ec033806b00e224f4050885d243924f62fd86051285019e30285fb00ce256449e800112e30114055449d863e127249ec93d00ce18142fd895980d601c40368c8b1287481429d493d9262019c2fd86010d6a24f44a18c8b07ca25642d9909f049a02b40bd816710eb355c43a8d4292b3019c49886b5191609341578d67015a02ac0bd81670096355c2678d2e929318142fd80ad02ce14da4a1c24f049a07c4645493d849e09340f98c8a92631ad465348ff8092237246dc9d51261019e03388db0d76004c022800111d6004c02280010c0a17ec056815b0a6d236e03388db0c0a012c2f980450026000447588fb8a1e1b42475c1670159236e056806700260114000804b0c0a17cc0b383770a1e019c0238049086210fc365867d220505b6127825102d9019e03380ab119f18142fd90cc80cf02b40b18167000201bc4678681056e0eb403348cf8d6a0bf69908cf680cf02b40b18167000201c4037815d013a0fdc2f986010d02120c15b858700ce279c0e1824b0bf6180412685dd0b7a41ec65381ff184a312c12982fc80cf10e4221834f000201640e1824b0bf618042da88db0526019c6358cf3188e3084652832f04a607fc4e24067872a019c6208d2318ca306c05891b880cf09340338c6118b213140bd40678b1a092c10288cf00ce272a46ec31722b1236e30085f30b0617ec0e185b519aa333c6658c5d119f16342b182051419232614582891451230633d90cb0a7522fe16a83c3151122f635a8d708eeb1a0c3ba48bb9072434a45cc4430862092c12880ef01e6013c19144b9898e12e2456c163247522961278251052e01f40164899a0be14da445c605049617cc12880f301da01442864887868601d482f88868317093c128818a901b0cd4348880c9113132c66148878c0a17ec3b5853090bf2564142894890bb027403880ad047606223b8ccd9066a35d23b5c07d24a11d6e127824b22bd128e66c82db19ed06661f582d907862b5a008c01103310a8625182a08d832a9407d8b48894700042518c13027604a45f4806b186d128e0a38141026a2f440358c068543000464b8c0d025604f4619806b17bd0a360bd81899a5e1b046a1416d8c9e1944016409f80ca484204ec67f00960a82033cc171a0e327412983ad18c1000604e80670ef20002033c09f184a19b42218431052a006414b83210311000604f8d2f184a019c04e866d0002110c1278431049609440b685251896128c653875b0ed60c8465e828d05f231bc443804700591dae221824f049610e4128868100920adc066802d06ca222c447834f20a245a2146c12b264232f435282df051a344c8598c8a8eb7093c128825318de011c01684931a86011c69780ab049a08dc0bd86c1898a359a251c09f184a19b404e80670a4a312c095875b194e092c12685210a96350c0bd84c51ace47146378253147105b604f8c25013a19b4000816d0d82128a3adc09f184a02743368443049e10c4128885d005a012419092671979128e221843906aa128a360c067013a0574054809d00ce057404f8c250cda110c2188049008e0c8465e8c6f05f21b040a08ca68d83092c65a893c8947019c04e86050bf632b4928853a82db35d46978443049e10e42f9860104a233641a8833102da4c8416c868100920adc689802d09060eb46bc858718de159446e416d849e092c1288a2d117e00b40238ca704a631ba04fc067013a000430284430bf610e433a86b10d321a7c34e8351195a14ea033c001013e019c9028d5680cf000403386050be6027414b87790a1e027c90285730cda05b4221824f0862094469784ed243a124c0168049008e0c8465e8c6f05f219cc251416d813e1d6c00040cb805a124c299409f813e355c04e8067052e181412785fb04a2032c02486c0819719b404e8067013e05b430285f3052e1de42878443086210e4190876b24a20d546128d2f0226032a360c02d092614c20b6c2f702da127602488ce82db217c6124067813a19b40008443086210e4128824d093a0c840b686c10ee20d443b581230926222403393209113093c1288ac9111222f401648898c0a092c2f9824d0096028c2878a87145a2b744ed80c9050a30323b8c16d0ee2027c66146c182da0004336877100ce330c66c83311ae905b62188443093a0c84336800102da3144360886198960cbc66c46c18c0a17ec8d990d7230a14ca0b6c66d02da10e4221834f0ee210c424e832104961b04464888905f2032465d88db21ae461465e46c18cda05b421c8443069e10c424e8321013a000430285f30ef2143c36093211592217e17c8cbc8d8318142fd86c08ef3093c1288491009600b2360d1b30a6d05b6221877108621274190809d0002181412785fb0be6) (ReplayFast.packedGroup 6 0x131c6a18037088610e4009804d01fe25cc6378d750a46312c1aa805b03160254465876719b21e3c35588452122430c2c483c12332322a0c5c1fd04020abc6454169852a013c01640ff829604c44e18d5680ff04940a588b11aad018600588bd0002018403f807501fe0a340008059054233dc6128cd91aea00c44f440ff80fe1494000807f00ea018415080ff19ee350c6128cd9018300c406040ff9112355a03fc0611a86000402c80130542002c45e8cf7184a312c018818b01321d9c3de807f191601e466c8697105d01fe45e8cf718963094000801303161d846ba86bb05420164005803101321d9c3bd90d9016205a43408061004602040e187f700fe35f435290f903920cb435d86050bf61b8436585330e361c642a4898d01fd072645e801303160164005803101321d9c3bd91e882d3018400080590542002c45e84430872093487e87b5051a02643b4876721b2350c2458169069e01e467b8cbd184a312c645829121d60be405887570c862a140e484ba851b00040098d430317062c2658d568317131c1518d2e82d333dc04082a1001626fc87e82a1010205a41b0895c80c3018467b41378a0242aa030c00100ee01f4005886100c1033e669832f1889018621c800100ee110c03e834f054202044df400b917a002c35a885d0946022c044800100fa1ad442e808b01120004251807500c1022e67b82e11979018642e86050bf614ec35d86b5087e180425186a5011642cc33682e11a86312c6458cbd091601840988681011200046128023002600c405890f9056e0ad41d683af05ee31bc382817723b20cb4080877d0efe1dcc3ab8809019e191425c84e5215634ba045c8d719ed0226027849c80cf2f946628cb705ae2fa2005c6b5001500be02b88dc801722f404480670116002c34088dd062e014c0279317005e015c159839517ee359c6378c251af234bc10c85630cde48f43ff878d196a066a005c06717ee019c3b8800b002601d46258137024a049c1468c24826f022404580670ee204dc6458d67001601f46a1858d099a32f401a820f00ba12da005c0890116019c3b88137191632f401a8d67041e01742fd8601059e35f42db818b00161d9c04b84cd108a350a005c58f041e017486c877b0f1e43d46a1876b235a0cb41a183c11896002c0e8418b80ce1dc412581251152312c0938133184a355c18d850501e504de12785fb0c02093403c83e907c220a42d981fa8117019c04581371a25022e033808b0112237418b804f002600bc02b905f031649645fb80670116312c6ba805b1ace344c6128d2f09a6088c0588127012e20143b38d430ef6476c3b5418b8116004c82f87908117062c5fb40898116019c30285fb1132221c33a8088913318142f988dd062e013c02b88fa910f18142fd8771110e22642fd860521921dc2146c24b04a20a32044d18701111e462fd8605110e14da3adc0550eb51dc64a98bf6811725fc42e893d02be059409289a50d02237418b80530d6a329c126817b0126022c128824f215e110c12584390be618046978c2518de312c4b984c704a6350c4ba8d13262e1e442c38d790ee20d642b28a46934b25fc42e893d02be049403386050bf6093435a813712a6329c689905f02f6022c04987910a7525fe42e801311ba0a8c35a824d12a6329c03e894902f5062e0c58d12927b24f44984959825e04ec603495399b20b5c65e493d92a624f48bf806717ed24f64a9917f049a05ec048809312ea24f44ac4975887210fc1fb82dd19b21aac8d6807d218623342604959849a05ec0498091011645fc22184391a2634bc3c88cd905ae32f418b837d12e6148c1ac479190521dac35591ad00fa322c196834309820f04625858904da1e424a9c24d02f621740488093127a1ad44a4cd43098e34ba49ec5010cfe129c2a785d9126d21760338b3283170b7466c413797ee0b8c65e40678c0a17ec126818b026e05ec42e829700de480c3bc917700ce1aac43a8167115214ea447c26d1915019e09b806710ba01bc0c5824d02f645dc49e92030c0a17ec8f791690a7601bc21c843f111e211249ec29700de1de49018189092649448d68845114a0d0c023894910c70794120485d90c604dc47f86b510b922a6128824d0686048a447c5a71199218e03386b51a250bf611480a4851b0c6c07641378316019c2218439049a0a3417e806b00de0d3c43180a1026e320c6738c3b198e04d4136832f12a504de17e88630142019c21c828d00de01ac009818b086211ec454888f049a09b44aa82a1026e04d44588cf090c70bf4038806b0c0a17ec431853a911f30d416c8c3690c74814431818b00ce0bf412680ad0a9601bc035828d1896344c454826d0412275a431c8cf05f91276340831f05690bf6000804502da033424e824f04a2218c01682970d620bf2431c001031610e4033843108f618142fd8493111e218c4a181630a65223e125824d111d0a360c5824f04a201b40008045093a24f417e82970ef200b4249914b049a08c4146493d80da0004022816d019a1ac20c5cca7031645dc64a418b80ce326c16c82d5031522a663f82d905aa320447f8c7c90bb32f416a8cd88317324c47f8c9680cf17ec300824d00ce08ec117885d03160a5c16787790b6e45dc42281890fdd223e4548287111d22c628291148317019c117823b0bf6)))) (q (q (ReplayFast.packedGroup 6 0x115c1d28315075a2012418c06b024600544184b1d8d5e432c34d874a962f01ac054801502452bfe2ae860695971b5c9724a87950e0b8c16e8f40950f376c16a8dd8927f3d4c16e8de887170e2c22448cf8dae1d3a3e9c06d03ed1f265d587d30822102c50a8b11011a1f2449f8465119d24fe5d587d30822102c3e4893e947b0114190493f88ae1202467cb6103360d8c49f47c9962228540468b9907ee0d6c1b9847716c2066c22e82e70f921e943ea87e9119e2a1c5e747d39756115c3e9846308fd1f4e5658ac50fa62eac7448b9916222d840cd80fb06c60ff451e47d395962e645888bab06e60ff43e94adfa58a4ad43a54acb95962eaa56ec01703ed2b6e1aa834f0d4a2b3e03791689597119c22b847e957717148334aa580f24772546c0130591233e50a8b61158a233c5cc419b83362e62543c63101ee1df413f90570dae1c540e180f920b92a16390875094d310d41c5811d20ad291e0ef82409153115c45483b494831a643324a3f8ae610822bdc57b13c21aa41a847d396c22b140cd80fb0fa5066e58882bd16c1065e0358073047d00160cd8005032d0bce3a382f308910f560ed91f284d303ac134411d823a44b219bc46104ed046608f811882370cdc21383d4822b046c08a4a3d9d564bdc7d548d781f6118446b47d39d2a4bdc7a647a18fa61e82516c0f908412836316874e93d31c2c1dc4115822a00b24f3c19f0059236613f906d03ed09a630c82688e3f1c7c46c49e186a2276c1aa49d7a08e275c13349db80ea45a24ebc04d01e1272e1339047009a1caa4e2cb5115f20d8c74989c395f22d445c492f7134d26fe8bd83bc934f0af41b18f4a934b3d5c72a8f59025a3a4a4c6c13f1ca925fe1c6844892eb1934324872892e722a41de43a588ae0e948c6495d804a07da4acc6ff0cc9254e3168748928701ac210493f9bba3d2c49ec06f059124be2138338925702e417a48fb874a112246fc63108ea1d4246cc71b0cc9235e30e8276919f03ec0e28270919711b422448b1809e48b20dbc459036d22a621e832890eb1164823467190c221d22f0c24b261d0d5e2f08356819f19c406741ab8aaa06aa452c44d253d0f660bf83d89147019490a4899889e2172447c6210fed1d863088760857f01a415f45bb89a616ea444c041151906de30b81b6910f16a485f484588ce4592132c45504c92036317880c80fb01f442242b980ae0ae243ac63101ee1df40ee86a10e512186233830890bb183498a4835a156142c190482f8c46498a322c60d0c8920362388121050516ae35385ab0981202607081a8900b17c413447ff9846308430347fd83de269a3fbc61119b51d8e3b182748f1305ec23a877282a309dc3c48150802302c401c80108fdf18740e382748f6b0db441a47918c5e1e3e08890568efb18c423a874c8ee7415c0bd47698b163a323b0c4dd0a8e144a382c543029d1a3e2348b9e8cfb151c31e46438c8614da336c0550ae24b4a322c0c504b5190e89180770a61141e5a783671331108623a91fe87a713ec283860687a30f4c21083d08977013412f910f22dd12e630a84dd224112de0368179045207da1cdcda305a63682157cea51d4e0b5c6d24169849e09440b442a58b4a1c9a146c67d22a907264ac8c0d024e30ca067c39b0549001e03d85a7000d033603981fa80ff29a40618b2e80c3018459980cd00fe032e035894280ff01fc45e80cb055e01c4067849903920622067c8bd00fe032c15780710c0a17ec0678d2b013a14ca067c439088622f403f80cd01960abc037834f014201b403881250016033c04e8ce9187a332c642828d065e082c4ed40cf8bf6180403f85b50872110c1a7800b117a12dc28584b91a76033c644858d15bd12e602c800b117a13246208c1b199e350c0589205101a352a157c49d0886093c2fd84390be6094400082af0a1618e425b8493114a00b41a784b90c8633a461e84bb1995190e21c8443069e133c6798c4719aa12ee19788de897310e4221834f019e237a25bc4b71a7e34ec2678d22896f12dc69584c91a4d12de26284c31aa50a3664e8ca5098a327a065c0cd093a01fc00588bd0c0a093c2fd8251051a000415780cb049a05ec64b8c3308720a5c98888d9065e3252146c4430bf610e4300824d00e201bc03680a1069e16d456d89e1096e3202066c28d19ee002c0668001054210e4037844300d60d3c4af828d10c112de63f832f18610a360668001117a072690280710519033624e80a9093a22f415788ce80ff072403f849d00e202a403f81c900e2124c24e8251049e00b400088bd055e033426085a70c0a17ec0aa8537240a329c625888f00160934451407f8392018403f8bf683931ad4030800b117a33dc5fb8d43093a12dc15781c9194e0004612806f00d601b466c8c4b19161a5c058826d107912de35a806117ee22f430285fb21c60934000850b10ea1fba24ec013008a0002167c0690d1d033e0678cf0855f058c4584291808619cc869428d8c0a17ec035853a80c31ad403041c9824a22c4150418b8046442a07fc5fb08721d3a04ac095125e063c49f409583260644495407f8d3a45f445e40618ffa018445e850b19ee002c221824b087209346978037098e13446a18d5709260254452807f116233640ac834f10c2329c2908a2d150e35d414288ca812b134c6b384d11aae) (q (ReplayFast.packedGroup 6 0x11fc318827f07ca03dc3a1824d10a2120451f929b079e105c18c86710a5619342928b1d0292066c6fb81431b1d0e4e1c98baa8fa739546ee81271d2514ae117827e87270e4c1748c9d179d12e663587d287272f3c09287eb05d212e4185837308a62f3c2348b111062179c5e7846915be1d0c2958393089114ae0cd8c9487271afc3808393003e005c09280a9154e066c6ed44b9979e11a42f387d716220ba41b98c17188e1f5c5888831179e0ba41b9846915be305c22987430c5a280435085250db214ac35a8ca70d7e04944ac8301218a12e24acc025003e048a25ccb111efe04945c489c3097225625c4c125065243bc6f4813f171239424acd12306321c040c54509a0d6256430344b99efe1afc092864d0e5212e436a86891986142419490ef1bd204fc72e4cc38c0e477c2ad8393063120c658882e906e61f5c60b8831188f1ad46328e9c90631f5c17483731622103c60b812510621ad45b78de8982f2f3c23486bf0efa18c413f83e5082e08bc35a8de9154f02445dc47d7979e04943eb87ea947f475451f47eba1260e023ecc62d0a4228023ebcbcf05d2114c97943cf82fe0c02174c2e917550c06380839285d30ba45e7846908522dfc5e7846905d22a9c2148a7f167e305c1b68287158a1df407b863110a21c5436b81dd04fe03e45cc81c304ba2d846428b110ce20a7c3268b1d05663e4a12ec387089a091c176845d067a49dc3eb87d90bc61e743e787eb04ba0c041cb83ce954f1afc5bf8b1106de1afc59f8c17053e2a9c72a91391e852a9e5e78125154d2ac6642837c954f424c1be42e997562f3c5539093139a1afc092837d015e0fdc5bf8b1106de2cfc60b829f05d12a9e5e784690c6209fc3be8ab1188e321455380ae95632f3c234863104fe1df4092837d015e1204553c3e523f12a86226860b252924be15e83fd125e4ac249ec2c9127a01e411e4a6394c60a1c5584a5794ae0a1c5534a4f95420a1c5274a9d94720a1c5474a49953a0a1c5244cc1942a0a2456249ed94920a2c4f649fb94ae0a2c4fd426988b609a2138c1c504e1312e84a837c935b119c913415181f605423e8c6af18351f2e9438c4a884726b423f42e9962228545b782e8860b071c5e542e988460c143e887cb05d1108e37782e908464c2265ec29f1e8532ee72b91391e89307e08e8c1f005932e635390dc996f115488f4cb5802a00940de4cad97821b1459f4cab8a4a2142652c6810d9531be2268c6f04b1328e3848bc6993b11a464447e3889a06343f188a4992f18b4332871f0db61d42381c7030ab60e4a649c5eb23d9323e18487268e0b009400b80ee83a7126c26b41cf86ce1c12004c1d30012073a637c19318dd322e02280ee9913114c24042bb89160aea642c0f7068e214261bc6fb0e492a162378a848743064c38483a090bb1a74332475f8c5e10ac82b43cba5c21e8442e42bb80d21d7c15f427188be1fa43d283cb04e20aec07c834e869330dc3cf40b9869202e2641c04d22650cfe340833e99030bbc8388323009e31fe33d82b688471f2c3c3433f80920ada19dc33f08460cea63ec67b064927d6201840713e9276e34f89da84b31134305819304b131d6324870c98e7015c91a47e38f3e1f8c1ce4c6fa1020e82635c017003e0292632cb6101f62b12630c5a31eb531760998ddc98a3063c6dc4add989e2b7407846bd8d7a14ea627c01d002603c2623c85108e2311c2404c4b8c2a14542fe8586988f0d1c07b49a7934e01241da46bf8d7e424c5e74c4588a2102c23f46778cee1c2c32a86ae985711942144c298cf619dc1dd4bd18cb6194c3944ae186d22be24d3c3b518660ad24bfc6810d9907ae0f581e700591f261aa8079069d1b763a2897e86ab1b741aa46bf8f9230ac57081250d7e102c1bc8c99192e10341c48bad08de2dbc6ee89a716c211642248bd7003a01bc03582f50db22f424d3c1251852305c72a46bf98561afc4d384189883185485646bf8f9204941be8bcf08d2473a05cc0b90d7d30a658f8045003a03b25b7cc291429269e3e4812506f2269a096c12d16de049c0998e66978b173c5e249439286029a61ec6fb20f21c2a61dc7a7186f1e541124c35986649bc1da4c33876a1a141dc4c318da23d7a615cc2b175529a63178a68985f138c07848cb8712232a3b1c61d0b8a1d8a615c0af024a1f241be4c29811a2c42612c04703710c1e3d0830683e301cc0f84c2380a244ca467c6a70e49186e31781dc84ef11843d287d504ee0cf430d88ce8b2f1c5c2a985c30396165a610c7a10601305e59f80c314fd2c662ff85f10b0524fe49f8f6895c32b841af836315a52b86570836916312ca634c8b2897130b5c7294b51a092054a4e2c60b182d270e8918013222d269e5c48af916a2270c4e289a701f60b245588c1f83b647f260dcf932582381a60bc18f04b1304e035806f069d1b7636e9169069d30460c78568981f115c1548a3c8d4b1a943704c0d886a11fa604c01d0591301e34d91810e492ffe062825697f70b9416d8fb497e70b646fa4bef823a47f23b1c5530ec52fa61c483ea928701b44a14be584fe01cc82b4be388ae06cc073826097af029458f804704c12f467a58e93066a3d825b7cda51c6e04fc7564b398bd617bc29d412d9b4a36440968e02965f01b40f84b298d361d42590c43d06412c7e02280a6900b) (ReplayFast.packedGroup 6 0xf044058d0c90bb1d1c3a2849310b900ce027831502ae1caa018c0310066302a6a3c4f1093d25fe3a3831712fd2d261e485911691350e2da872696930cc45a44a6394c6267a5a3ccf919ba111421d83511aee0cc4219843b08f62d1a69fc7470e8a0a5424886870cc9228e6a28d31098e2fe2148c69705a6228c41c829094af01bc52b4d3b8c6a166a69bc6c5135d34ce22a82609a5f063c1a489c49a5709fc0bd4d278c4a119c13f4d23a35a1dac943846b1e3e106c1f745ad89ba16b2004c58d0011346e03680472355345e0bb80109a270c54938409980be0b6c04c4d0d8d2e441a153cf451e9a0b5c6ef404380860a9a683c2d51bed341689280af08a60df2681c61f256533fe1e5851699f733ec6f88e1505aa37ea67dccfb05c60b747c84cfb9f320b5c7db4cf7a44a14ea679c167015d33c62288c6b08fd33b63628ad499d3183c2e9905499cf4c4c365874723992ffe15882b3002619248b445978c3a165a4d2c60d17fd09e688889a4819f117c13c403f807e033a670c44300c21b0c218832699bf01ec77c4cdb8c9e1aca66ac2d31f7d334e0888170837306e407a457f876e15fc1da41b9804a06e2667c44f1659332e00e801301e92fce5f98fb105b638325f9c2e517e5331e6ff8fad05ba3f3219bc575077104e607d8336825704b4098812b0272365a662c6270b6905160a581451b1125762fa895c998701ec2604cc1803a004c0764a9b8d5619923e9c7d31536367c09e8e3495970fa42d94a4f949e2b2c6cf814b1d3132de16b8fbe85d30ba42544ca397f638aa58ecb1d0b0d325632484c098df42541bc4c6b886a10ac1db4c65a33e14ea62ec025002e03c2623c17d03712f8e14a8be297132e2467c4c178bf2180c29848cb849a232a5c4cbf905ca34521e7cb89079d2fee80584c720352f8e14c832293d31b0c03042fb85f60be473e43bba156129c3ac8683077526360c7822492e7118c232909085d3015c4b94143931a0ba48678143029a36424c6c9e913192e265fd8df905b2384a168c2d10b652c7685583ba943b031450e4ae981be00b256fc38908de0faa454c04911512b2e52781310272379255fc0150026048a558c62d11be11d48e4827e954f19fc2534a9d886a10ac1de49e7808e279c0554a9b826204ac6c64a7991720002534c07114af01240544a4f9d2631747ac4a25818e030c51248fb809248921d4c3a911f529263a18389243128fe4ba87e693f727ec51f82d505c637e251fcfb505ae384a4fdcf971f1e0b746f749f59f4638ac16b8fc293db1a0c385497388ae014402a897293d327a472c813d1bc927a60a2814b1b1926fe21e842f077926367ac898d1bb90f3e7d78e0705ba3f421b4c4c10caa15721aec369079e0d745664369962a2b641b4897c86670ccc1978fc492df1954324870a86bf255454d836315150d761ae835f12c525762fe853a90630ee437d87ed986627a23f5c3ff13150f6e00e895c879f0d8c1ae896e879b044498243cb803e004c0df42798c3a072c13c438f88da1e4219cc11110a10bd606486c5079502d605a8b7e833711a43f540b5979e11a43ed87eb179e424c5b08b1106ca02d45e790930c5a11a43a68a010dae1f6c0a48b1108061c54562846117322cfc0cd838705da0ce495183cc816b2f3c849862d14021b643ed84690e9a1d0c1e7824b08aa423c3d4847f06ee0f6c1c78449016a0bd41308267002a47c21e7cbcf0fb611a43f583ce8bcf11843f743cf9622100c5e790930fb605245888f51079e103c53f8b3f053e179c3f6928522724a1c402ce6d04a63bfa3f6c6b51f2d179e7a292851ed10f3e2f38ac50fda0f3c2308b608fdb29fc1428a14879f29fc1e78a148fd7114c96c47cd86ba1f323edc0b913711f5e1938053256d1f3617683388f1f105c0574511a4e21f7489c85108ce3432c34c912887bf1c2463743cf97960634182c5c9038e30ec3f741498c5e119c3c740b9975602e45e7846902921afc2148cc0835744e4943826082932f3c234814908aa12045e7846921260c1456f81490c5a1d3450080b9024a0df41e7904f082e09940d583e7033631945e08ea90a8614947e04305979e052422a846909022f3c3168f510e86052422a846904961d3484980b9024a0df41e7840f07ca0f7c133861719821b5405c83e71e4e2b141828a148bcf27d4574840513c514ae23485e6835706ac29546318d0a1c32295c6fb0e1a192485343e799462dfa0d5c6d5225e185c0d543cf979e052422a92f2819b2564066438f804a0e3c93c40b9829202e465b8baa85cf069c13040b981720b9a1c9c3e7079d02e65e7877d01ee1a8423a86310292092c3a1812508aa41cc892885117ca09fc05c8ab1100a2f8c08b892107ca4c3453490a7137d02e63be8455224a11d4318827f07ca214407b824b0e860f3c22480b90632463c130414982922eaa174d0cf1b2e050470142e7979e0494642838082930e4c1748bcf08d2114c23f929b09020fdc1ad81491492273454e87a90852295c527838708ba0af429582e70fda0f3438a87170e9a18a455f828714f10b9e3e687db05ce04bc19d452b95962f3a0a4cbcf07260ba4229846908fe4a6c240835b07ee1df407b863110a209fc38a86d701f2070c1f28b110a5610a40a4452b93f627b415e833b25460f420a4cbcf05d20e4c3be845308d2))) (q (q (ReplayFast.packedGroup 6 0x9415b8681056210ec008806b0bf201b414186030be2059c18a85151a6235cc6268c8d184e13c40e88ca88013004403585f9001a180c004853280b3111c8554009801a0044035806f00da0024056816302ce008c3a386030e8a17e414a809d00b2323204ec5f90e8e180c3a28295013a016466e409d813a10ec222834f0e8e1d142fc84410bfe0a540cc8c4d187219ec332869b0d320fd42de8c551692314a0ccc7470e8a0a540e6826d03320cbc19a8cf91a0219ec52041cd8bf21d1c3018745052a01646544199887611141a781cd033233e20e6c43b0bf20a0c2f8843304ce287c0cc8c2702ea32a412983ad18e106662fc87470c061d1414a8058813b17c42198267087611141a785f90506310c6688c87183a33bc650832f04da287c4e982530412319c685925d1a890026008806b0bf2008c00687470c061d1414a80091a8a016633d82ab0cc9002600880a1087601ac2fc806d050601bc02c800d0be202740cc8c4d19ba323415d832d001234548b183ad082221d4654863b14c5002634b81fd07860b0c3e183bf195209b400481cd1ad208dc63842bb991a3374626843b0bf20a0c3a38743088217fc15d86e107021a8420883f51afe16f468a8591078a1b044c842bb8bf2180c29d4199802201ac00686030bf2230204ec011014201ac2fc806d00de0034301809d03320aae34c853a833310ec222834f0bf20a0c6268cf919ba32341978175082232a4136835e82eb323466e843b0882066468a409d88761114008806b00de0d3c05080230e8e1d1414a86650cf60aac67c907506b90046024800d015602a400884910c9e195c15a82b7101202743588d691a8a1314698409d815610ec05484910cae02740b3907502ba22b42198441229a47141e390bd0bf210ec82b8c71195232346138c4d04da094c511409d886611043e283c7217a3514012cd3109863562008c049015202ac222860308661104008809d004a23fc3238c72804b180c22280490152004404e8025015600342198441052a1f148e2823b02ea035461a82b082eb0124055800d0c0611140548011013a1f1411d91c50e8e10cc2f88441017a143c0ad877f134e30cc3658326813b22b40ae80bc8023012405581fd015200343a384450c061d1421985f9087617c422085ff052a00b40ba868d105223fc456815d0efe0e544f38183045e075c4d38c3306aa0c9c332893d013a00446a08d6919ea1ffc6968c491a22335c34c8333007a02c416c82930575004654c8cd1183a310c6928c6705260194244856300212a662628c19187e33346758c631a1200e40588293065e0b6415d48ff801a1ad46b48d5909923512414c00d0c0617c447f816702c2144c85587c58f8a20a46a084c31aa920a626784c51a791f166928d29099234b23bfc44508660ac415b8681064d1a368a691c50305191e8a883c681cb29a402e8445086634c49388d3f21561a8c0728d770c8e33e4193809d1aa5191e0b38446863f017418f9270888f180c2f8802f1a26144a006c05d001a34c42fc8493052a17c43a38603088e1a1c65c8d7f18e6191c6b4868d0e5e35ea346c3af0cdf1cd468a464780ba00346988687052a17e424985f10e8e180c2238cb924da15d46bd872d1afd0f1e8e2823b077107460949230801b01740068bf9009229a40e886810d0a35cc6bd83c70a42059c6bb86e719f10f1e6b98071015612643018433087617c42208d590a1a133c2758d69229a471411d91e7191a0fbc6388c331a2a35fc1e3839916cd074602e800d17f201c402480ab14d2124c3a384450c061d1422385f9087617c422085ff052a2a6c65c8665056a0adc66e8d7f0d46040c6ac84cf1ad245348e2823b191a0fbc0c18d15078e00b406a92d5168d040e1498395015607f424484450c0611042ff815d02c6313461380bd00ca00b44f38175030631c4008914d0ac635a202ec2950cf62172006c4d309a2122424c8d591ad22b5c04f8d7b0cde1f040068c8d0f8a35fc8d68cdd079211142fc843b0a42148c6bb8359189a0a0c19a8a9904da32a2006c7c5087611041e083f500fa148c2908589189a0034007c12f195100366bb829515361a046b986b90f8a35fc3468c4d0ed60cb4646809f1af61be400686470efe040a006cc4d0ed60cb4646805d0882003400781010f020efc0e881fd040231c41d68d228f831f146bf809f1af61be4337848900f6430c2d3882923621a2c2918cdd1aee3134149805f066a302c1e082c30f7e1f0441d877f0d7235cc0448c27024e47a2605c2330bf210ec82b81f495af0204222843b088234544668c0b00f6430c2d38d7f23621aac66f85231aee33741ac8c4d05ba0f1419a8ad6919b345421d8743088232344668cdd07d60b741e18af2919b46b4466807c9aaf34ac6544a9b8e8e1d142498a9a866f49b42bb83369a971d143a186a90e451f163a287430f89233e3a28743119d1f1635385a50e451db602b84450866355a04fc745013d18c603990b4813f0ebc318400380be352c6a285210a4635dc626869122ae04c43e2809f0eda000a6a5c7c722ce352c6bb4103820632a26abd27305460c9a18fcd3f19f21a8c6bb8d57184e0c7c3738d729aaf34fc3518d7719f2111421980bf064e04dc6a9c6ed1ab1352e2928c4c98174724451409b81360874654480b8e8a1d0c39187250b12) (ReplayFast.packedGroup 6 0x12007c00f004a14f40018d3f18e6015c004926d00b200dc017853d0c0617e402d81b10061016e21984410772454435a8d1519f235a402d8cdd0d521cdc6bf405b85b21a4c3e38d7f0d4235da01bc53d000649b4855800f004a1a1c02b86030bf217fc24181c10bee08ec018d0e301550096001849901c9003e012800f000634fc18f802f9a8a33bc34c86ed1a9900960078025000600bc6a4805d1ae5003e00784b10a7a1d1c00184910e8a1a1c0c580031a7e00c45f586ed17f21a646004031804a002402d80850dda025c6c18ce3006202240608036812f000c69f80090d3235cc66e80890182309a042c0031a7e33e434c86e91a01016e012814b027e33f40448c14806f30543e38c2c8067017415840319a020b6c6714025800634fc00786f30dca33e434c8d00801f14f402c8002801b17e42f8863c8007000c29e800d00620a54007867b00ba34940128d4909d6305c3a387450d3219943a18910801f00c40078d44804b000c29e800d0331003e0078493000614f400680090e8e11143a2843b052a35cc69880890d020b3c6138a9b0cca33e42768cdd0d4635dc1a8833116a9003e004800f1aee17e421d852f0ee632a2007c6e5000700c401980990d86000c0078d4517f2040c3738334801f19ec02e8bf124fe432c01282bb1a99000e0198099006200243a387450be217fc14a80031a4a3514244866b0cf6003c92e809f18ce161c6a788890aca1fe401b89170cc900de34586990d361a7c6a68d5119a21ae437c82930ea9003e0188009010a342c21d84410d361a7c6a882ab19a1000e02e8d31000607441a28d1505ba3374355809b00ba1dac1a18c4d00b60a5454d86851af6345401b8009044616ec401876f001e025a1a2c03300ba34c404f8d7b068a1ce46b4434580ba00242fc843b0f82355a0e8c0090e862c1204dcd6921862332001c05d00660024222843b03a2026c67c800319b9074602e8cf905b6074466e42fd80da0bf219ac0090bf210ec534852102ba1dcc65742bb80921b5c30185f919ed040e00485f9087629a418b82ba813300c404c86b51a89026600487470e8a0a54249805d1a6235cc044868112fe309c54d866519f200f466e868b0d4635dc198809917f201240388a6902060ada04cc2db027a017c92a8098862f059c53442bb82ba1dcc64c41d1888a10ec04dd0a10ed500ce0188d3d00ba3562018c0310066356401884b124d6305a019c33524d60cd415d8031001a06646b980330de633e2019c1991ae619ac00481d119ba0c5c0198c270ff6026a15dc031001a1d1c698867b057634c40188d2909621d1c30185f90e861b943798d3919d61a6437083470a650cd62588031182d0c5e2588603224d0b3e3a38681062e1b4a15dc6cb1a690ac634c8c1683331d1c652418ba1f2305a04dc03d1a8d00c635a8d31013616fc00485f10bfe00c42c08d7b25f21cf42b0872f16e234546bf83ad06bd05d600485f908760ac204dc1750d6a35fc6b480090e8a17e421d87430136192439185a91aad026e0ba86b51afe0cd46b48d31068a00243a38745052a0e6404d86a90cca062c46182bb12fe417c6b986e31aed026e68a80090876110466e809b17f249340cc8c8d07d60aec577409b80d200dc16e880b0d4235dc1678c4d07661d9c04d43b38f7a43643fa916d1a1a32341e08589045a18c21cccd151a621c1c3a38745086617c422085ff052a0ee42c38c71056e0e642b2801b00922b9c3328bf90d520b7466e4345866a05d435a80090e8a10ec3a184411a6235a468a8d7b1afe1a141d98c710e1601042af84471ae619ac25087f921b20f1c15d835b068a337416e8d0d17f216241df43458d0a1d1438580090e8e0a543548d4b068a19942ea821710f10f1e35a83351ad235ec34284471ae634c400486030be21d0c1e38cf91162309c28a84f116110f1e1ad843308760f1a223c009086610ec4bf82bb078f11f457a43bf8e4e49341f5434587661a1400487470e8a0a541a28c0517b2221c354870b1a962f7433285d5040621e21a2c0090bf210ec9268a571a56059c64c43358d6a027c6bd81750d6a35fc19a80090d6a0d141afcd3118e222243fc90d906be1aa48848cdc86bf1d143a187230e4a16241f18d0d19b90d1635a80090e8a1d0c0e083ad04724a1c33386490d02105c39183e30b120d146988bf91ae6337401b880b1a1a0b6c4038cf921160c5424f84f1184d0d1601280ac866b05d425880090e8a17e43a185ff1a5a35bc04f8d6d066a31b40e086490e46446c392433589621d142ff87430bf220fc66b87fb11110cce11985dc80631a1401842bb801217e421d8b89056349346ab42ab87da0b7486a41d18e8e1d0c1a286a4839b057447d41c180a6496a0bac6b502ea027c3374199846e23aa0bac72d1af50346397903e80631d141d98030804b1114219802480632c6438540098d6a0022006c6030be2143c044850c8013002400688a317f235149388c73215649b426684cb05ee0e54272855f1ad235649398577184e31c40188005995204ec129821101a200143c68776813b273442f8934802307044cf4009801a01240048c7f00223512012c16302ce0c9a008c00918e6012463f801100d601b40378025013a1dfc0b180ad1a6210ec222834f098a33e46268cdd1ad20cbc11d8174813b0024639804918fe)) (q (ReplayFast.packedGroup 6 0x17c42ff870d0daa1a0c2c144098daa44bc2c143eb96ee1b1459143dd8e8e19d436543d7808e01b40bc81f7228206f21e3c69f159d0efe1698cdc85fb011c17e43b98c921c8a1d7d2f916e5098e309824b0e86038c1d78262876715542e9858084af063c12b43af89ba152431683998a2619b48634371887a10bc1da40d7800a035c574435f800a036c8d2435786ae3c6c6ef82011dc90d5e76c8dbd03fe373a02cc9df080a2b9202bc05900ad05a6002816900010cde00b9144864f3d746f482db1ea50c6e2c88f7885ff207c40b42f98c461d22002c00511ed0a9e237874e83bb102c85b41c988ca0dcc83e41a981c20c82002c0051241065622789c4826f452409b82df05a63ed209bcfd105aa3eba076c423015d0296234874a81370bfc17c8fda810b1114193402ba0561ba48214005800a3d3c494402985c20b4c6fc402389da3a0a00dc553031e0d5c3f94005924224a401180050a7a195c327801b0dde1abc7c24023800a14f44948921026e188c00d809b004611d43c881dd005221c4145854310f500a60ca8894804714f400d809b02f614fc486401b8cba193c36186cb0c2206a40308084800b24a40028023039224843a186570c9e04dc31186ad0036184431a802b2049006e00d8029014a18f4076854d01e90726011865d0c9e1b32052c65d0c9e1b3424a849120d6145445e802b91aa1b1448640239252008c09b89208047008c494819b11ed008e49480050dbe248447b83370cc2114c31684690e9a0d14011801b005211fc01580a51a4e0a9c09186350a8e0214077831b17be072443343378c5a11a43a684530c9e198423f907b066e0d162eb87a922b90cde31684690e9a124c011801b092200a401580a51a4e0a9c09186350f120c7c042433588a60dcc8dd43318a7e4092193c00306450c6e249849106350c7e4a48bf685eb113c17a406986e601a2153c62d0926008c24a802921c214c20eec77d03ba0a9a18dc7b917bd08960c6822482a311840a842cf8c5a1b8429a42bb8c161c2483442b18b9a024c11342ab89363dc2015c02b00460f948c942a78cae19843948725052311d418442638c32098a0e8c3890816118c1f541b1950e0a9a0d4c65d0c9e1254248850d0a1e0c6c3664199857a3ee20cac54310b5062e2fd863a82eb04a40978d9c82bb36c409d8e3c827f149431f41378496184c042409f86e6420a002c0051209025e0178f2080c70b4c7e1403d8c3e16d2002c0230036027c0558097026e001401e84c500c6027c327801b09223dcc09f816702ba058c6798fd51d7239c4117823508223cbc78282b708123e7209fc01b004602a404f413791e20014952860f0b9623b201ec0970922124c01e8ffe80d31194872403d892600f40348fee807b0014031809f0926008c00d80a902ce3f5c2498f7b02ba058c01e8ec280d31cfc0024063800a124c04b8069098a133c80a403d892639dc058803d0c9e121c011801b015648fc8e18f331e160654031817704a610243c58f9f0ea60adc0d488568207189407ec6130c7501a624984911ffe1324802403b8b223932002c6570c9e1acc248900b013e006c01180a90922040c07e815d115a0014001864f0cae124c0c49237007602ac15a82b710120e540fe8125090e3f0c73f8ecb052601a434b813705b23fcc1178483075a3cdc8198f110aca345a09bcecb01623e04442883d04a64a2c1148f108207124c80d403b8036008c04f80a90926124404b803b2035001632b864f09260014359901a800b006c011809f015212440028097007703f40b38fde800b195c32786b30036008c04f80a9024a124407e88ad02ba001432b80230922402c7d18e7f1d960be401d82910f6e3f0c3ef82cd065a0dc2002c09f0036008c054849101fa057445681250156195c7d18e7f05a60b7c7e18ff3059a08bc196800481fb408c261900a813f1244249809f012e03965fd84cd09a63ffa060c4c51c31027e3278657013e1ab4715409f8c9e195c24980c1098a027a060c4910cae193c3568e18813f1ab470f409b8c224c2a04cc6210c0d025e32b8cda81130dd482840858e86188c835405d97e6331a02dc3dd07ad01660c8818d146d015e5738a2f031e277201ccf471eb60b846f34033806600dc6f381311d3500de0a381351b5900ce7578e05025e3d6a018d2a1191d00be0178f1d0b1e3df2017c58d0b163ca2012c583258e1612007c60f0c7100267f882df1fb100160fe8ecb01623e049458f3700c603f43c087b1051d000e002800f001235540018d3f18e600bc68783af1ac21cbc012402f8e6e00966b2869b1ab100260018c7300120ebc01286b50e7e3452012c009000631cc00283af1a2234fc39a8d6f0d3635a2004c003000a002434381c10be217fc2c292608013000c9368005004a000c639843308820ee40d89271026e11143438833064e23ac0028d3f0d16002402e86990d361a7c0178bed1a1634646888d1d1a42332424586b921ea0a4c4038d1f0cd21be441d402f888210ec34d869f07da1d0c018802f160900c62fc85ff0b662f9c6028bf117ea0f142c58b8e805f1a7c34d82dd19ae1cdc67240259af6345439e8d68800b000c639843308820cdc00780031a7e49c4002876d00663562002c6b5000631cc9388d130d0e07041ca82f718e2309c0ba8039215649b45fc84e50abe) (ReplayFast.packedGroup 6 0x1c343ae4777850e22d2148c88d11f20a2c14388770522229a3b7d2af10dd16562ca88a08ebb1224245901b1ffa19e459486ac8e5f21442978ab08e1f187c3b744a5825a008425285828e1b172c44b449588b6413406c904701ce1252370c715105d1366244848b011e136235ec4a9094e004c64a45e98bd2159a35dc53f0a862192357c61308b6413428290468d5317b466246a5a576271234cc57d0acd198e412881a8b2b0a2c44144258c3a165441687ad0afa0924244848f0cc6109448a88f50fde159c14281852532227a2cac48f0916071c2ca469788a2441201ac3c90069018e0318fa28d17013c0104663891a123c3ae46618a8e214a32fc6b51f0119761ff83f913e1196603b90b885f731ac5f4409b85f6026a328c19d06bd07ae31281eb04fd14062808aa68c83116c13346298c42151c40e45f78bee18a44e48193140918a60c6819114d517de52689f3031e2dc22b4c6bb0d7914ce11983e5082d143e0aa8b1e803300643974509803218a2282c0190bed139600c865c89430064287449f803214ca02fc01900bd125600c8660800b00640024493803215a21afc01906bd035e00c80d68923006442e4487803214220f5c01903d50f5600c84e4877f00641ea439b8032128214dc019093d046600c8118823b006408e41158032045214cc01909290a5e00c8778852b0064249412d8032124206ac01901a900b600c8486804300b400cc019025a23cc34c88c7077e0082013c39b05b60b847514021918e0d944704019825a23cc057812d11e61a6422988c717c61b0c005829b053219643288297052a009c00c89230fa208d411d92990c7e14140b18c8a803304b446382970032008414a86a90156306a2d5c56d0bb9152631292fe859f183c9564299825a0a6414a91a90d3105867d28fc705ae38b2096c68b0cbe1944096870f0d9904b632088ef025a198c370412d8c8223bc49184690c5a1d343a1868b06ea04b414b8021052a152434b91df02c2055c16791850b5613f43b888c48d2f1a94320c12d0d16194400c8641255904b634b868b025a152432b92df0d4b23cc49185f30536198e22880b4825b1a5c34588f306ee1b843528451016a19643288663255a1c3430786af025a40f2370c7770d16197c32c8297052a0dd41bb86a5117a0a6c3708923001a4ab48398c9308ee056c67d88c68eef1a2c0b3854b11de0ddc3bb86a5117a0a6c49147778cb2194414b829508f21ac44fd88c48d2f1a2c34b870f86ee23ca167c65f0cb20b3c38740e381c6186431781110b991dce20187128d1723cc345886d0eee227414388b3049a42541be84530ee51dde12584550ee70a6c492468b8d16231a3b7c5550ba616da3b6d1ad15951d9e96292b50e911d8e35a8f8a8bd7012c91445bb881e1c9a13dc27d04f617ac2dd4755895642c427fc4ff09ee1d4e2b586068e97005c00981f68e5f093c06a8ce08e47277c5458285146500260048fa08137026c733431180060c4212bc60b04ad0aee0c982ba8183133406045318ba614c20eec46303b90ece30783b2808719cc02140858866021238fcbe511b1193e22e892e8237117408d43db87b62b72174caa705d1128623784a0874b000c1d243a980060ea2314c6290c9e1d3238ec42b0f211be62eb92ae85370a6414d874308d211220d4c45b03510aae29f82aa8da7399c3778e6a8d8315ac24b46938bae291a1dfc453052e07241b9846517c61a4c90283be831717cc0c546b98b9e34ba359c0c304a90efe67c8297052a0efc65f46a58d4a2342354c6590ca21aba352c6c512111a6634c88c711a20dac32c8651052e0a543e84699815e1a64352823b255e2472352c019004202aa34cc019004202a234bc65f0ca21b32349c2990536114c5f189e90891195e30886568d1b084c6db41f983f2085410f82211b7907e60fc8e11042637120fcc1f904223bf2105c20b0d1a081c1088eda8d1b082c6e281ff1ba1082e10a821f041636da345c6590ca20a5c00c8021052a02a435886879bd23d4c16b8f4882eb147c632415d82ea0572342c53f09364012340c5210b7105160a286811e0e13447804681898e132c78141459b8236fc2618dc2825b23943848912825704b409581451b5604f471c467d818e0314522466f80e601ec8f1466d9a6e25e2335d1ad039119a600e801301dd197600e80130cb9199e23891648ccb04448fe466188e2001232ec62507aa042c13e46578c4219f22b4c4550c264a042b490468c9f1c7438c84868ad3349c2fb8844858315a416087ee8c8f188c234874c8c7318a43a443dd810a0f7465440058c4a4594002827e84eb30ec13a46318c264b2a18ec1c70ec50b0640f87a680bf1b6c36c8486806b00d416b805f11760b02188c311063a11222fbc0b3009a00122e6d0570b7710ac133458788363d522b0c5d9111d1536177907d08560c8a299c6bb0d46121a298c61f23e9144e308854d0c79143e0eb81e101ad14363948a490e450016002905883d700140f544e5800a307a1eac00507a912860028c96893f00145f74119800a046208ec005023904560028114892b001438f4493800a4c32248c0052131035600280d485e300141784487800a1992016c0050059120e4ff8999051629721f7c06f04620fba23ec04b09510fbe90f83ef0591111e2fc87430bfe233c6a144238e8a))))) (q (q (q (ReplayFast.packedGroup 6 0xea419047b98cea31f23dbc64d20f11ec63fe8a8d050515662ac8724814f15543d687a7014d1eb602580470b051e9e036807125651a063138a850e421a023d1cea11ec604c46f6478d8c4e09fc0f4811c80c7018c7ef40858e8a1b1c04242e39f420b8c70782d71f650b8e1718d068f173da47a482d51ea508361068db884373d9c6dc8ddf0436379a3c4c64924351c0e30087028cd714bc335478185de304c054804914791dfe7ec90250dcf1b9c81347799386050a3bbd09125ee4b1416492b515491dbe2d391e2897f448c03984be87230e4436347038bfe1c0c224475d970e2e1424d8b8285d3129c34182e88d2b15542d9807b22a5141e2838f548ce7149c2cd426988560c8204ac095128e24cc0c6898281d703ac134439988b6411a075c24b0c3203ac26e8398806b1a5433980348cbb19744fc840516c91d5e89b8b6c8ea70ffc576470d8bda491a364c55519891b1e36486c700591606639924b0b0102f62f780bc8dff078c37f43df81b20f7a380c43717ca0bc225fc4bf0b711bfe0ec80208d3301dc01041bd803e004c0de4645978a2842304cc2325bd123e00f84c087bf039c01043a78dfe06042ae425d84ba1a644db433b870e0fe41ef425d979a2e9c19d8b3d136e0e9c53d8bcb091e1914061870104ba2b0414386090cae2efa12ed2e916fa191c38a8f4f0dae349c95081c304ba2e5a1d3cbcb091e2e9c1d38bcc8e0303e407d885115810cee4db848f17962e9c5e684530e8611a47a786470916327494d87a912ea4ad453d8b5d161a432c5cb915d057a1c0432b8cd906322efc0628e648237012c122400f8bb2003a052c2bd0676046c36b8715014912e618583130891123e25c8657091d12e625c8ba68dbb1524312847519561d3a25cca13091e26dc36e84b90d331a645ae909317991a661b18b0c89732efc24789b709722b043868b5d08ca2f34245869914f51c365e6860988d2122c3048a7a897342545e68b5d136e2efc247849314f603144228d2700e6119c12684b905ea2cf225cc48f0c8e1d0c50989b708a6327423f83e507b22c3425c8319011a363236ec28b051229ec2498ac08d331824322d09316b9182606280fb04ef073c07d87830f0a09dc3ce841f0c89170605689fa8b5b07dc1ed8179229d0e463a283908b33060c01044958c26125209fc13f0ead164e22d8488827303141438138823315ac2d640e981d204622b3c76125a6428a2adc0ad09eb1ad46f4414fa4d21d648a7413981f6053c3c187850f4a205427a81388a1b116424444f38daa3e0a26bc6dd0a19123e05c89b6891b4bdc16480792415122e94c861304961d0c3118f4f0c8e4704318851b09e64bb430344898c264a04823804d03d711b40f580b322c90b9e1af82e6884b1a0c25342838c560a5414143d18c56155430b824b04fa415c2e682950876474209fc13f123d09ee2ad81e903464822085c27b020b042c082802085ff01c48d84291857a0f4209fc425027e1c3447a8609052222843099087241a02fc0c287530912123c24682fe852323d4304855f0522122c26b83a70bb9135e09f889e891704fc318889e884b04fc30485bf084a170448386311121109609f8291123618c444d413f8c120a4409f89010b9604fc148891b091618243058489091e1a64212448b91ea1824148818f032621fc97488e2884b04fc14889010e1a1224245880f09ad04fe09f8599124e1874304860b11ea157c244848f0916191c38a8593104e15f421288810ace4ba40c988e68b33170c304413f91ea1d7448388ab1e9e21142cc85bf027d1d7630485c1116a166649388f5108a18242458d27038618943058489091e3d3c323872f0e2a1664413857d0ace149438686090abe1224245863d1eee3fec308825324d239ca386c9030a7a44fc308853f1215182647a8609122a1c3449347538cae243a386c60f0c4618ec2ec88810c1e188c31e863b0e1a3d3c3a1854b0fb2146c3a98285051221623a9c48909163dbc64f87528e1b3d3c45a86bb8a4a2112304c2910c1224641d385dd0c61182630992a50c2644fc49384f38c66184c906824b0e863d3c28d856c89b3118c622429191ea0a440a484d8852313cc14885d70c121c3414885d30d75182614885d30c121aee45789190522174c2eb887d09e60a1447a848b0c8e3d442d485a511d2071478e460989e6182430682910bae16fc244848f0ace208c3d18881116a23d426c84f3050a0654469819b124d136626c886e8c131364437861f0a26242a279c61f0c121aec2798513112513ce279853d0c3e4bfa35dc60909e614f426c861f108e21a2304c4f30a7a187c97f84f30a7e2242279c6bb113e136447a82910ba616fc244848f091a184c843920d017e0614973886b05ff182427982ff0acd1aee26c861f0d76224c28988588d7723d426c890b211221ba26cc65712160a442e9891511ea0a442df8489091e182426c88210ace061494c875d113d136648186bb11ea0a442eb85bf09121234409881909b213cc05f80c5210e21ca35dc657024a151435d88fc8ebb182c14885d70b7e122424785670e1b063c4404595a2c216a43be429191ea249c32387191e9e0a4431f848909161f6402f8f6f0cf23dea148c61f01fa1dbc148870d114216541438861116d1c363b7861f1e9e11a4947863f0fb2149442887890eee) (q (ReplayFast.packedGroup 6 0x1154232929908fe08e4966438790522eba132c6570da103b63fc883d107620b422a826501da02e41fb8993136625a44bb8387053e112c38b87090b860e7c3b28740907b0dfc94d882c90774a744164829a1260dfe1bf87db20c220ec41480fd168920ee1bf87db105220ec94e8265092641845518b69107a2de241dc7db20c20dfc4c348298fb641841bf8b6c8ff302e44c246dda0b609fc2b0c42b13950dfe1bf856109262ebc1bf86dd0ac302e41bf89b9092626821bfc82906fe158432b8bce8ac3413c22a846903b50dfe414839517562684827835d06fe2e7c2a285610eae1b542a38fdc8c871fe432148299076115413287a9105220fc5638b63179220f45cd483f84ca03f45628b61178e2e6441ec0fb019d20ee1ca8bab156626845a98baf1746184c07d86230c6218f42ec9137174a1b545cf814f019e126c5c58ebd08de20d62928a0c905b02e44cf4829937a03f44dc4827885609fa2bdc6df08e615ea1c8c2ef06e6114c04f8ce10721208e3318a7c90430d9c1b6836f1591207e03681f2903b1c5c5c6481b877e09f226fc06d02e1129626f84a4841f082c1074645889a191219ad2690669206623592fc8ffb182c60847cb8b7e1ff225cc003097106a62a58cd281c303840d443dd88aa4bba15cc43307b9026e04d8fa0830f0ae40c387dd22721f2a1eac3d504891e86201829f1f364a147fb461586ea45ca278d025200a13c473d44df84a2137a271d2970f42138a26fc6150c0e137c25247f585ce26c21a5c34b144d198e38b8a5a87f3198c15d4331870e0fe419846e78dce289454a40e586d6258a060cca301ca030470f45b58996406a106c2e51ed1080e101820c8ab315642da4307889e0c1a29cc7430c5a14e21eac50504850d7e3368c30855f195463a41db86fa12020eac717132d02f6088862f0f22199421581d503b60d7c15780bd07a91f8e3938763169a1c5c5af412d8baa04b2252c6150949109e225860d0fea109c3f148179b360b6c7324599814608d42cc42e385c61bbc67d4815816a2eaa407c33917590b5e16b8fa690171ff47154809802e004c0fd48078c920aca16bcfc905ae38c2401cff51f4a0b547e347ff9fea3f1c16e8e2c8ffb09dc26784d51c31083e7758ed7041e36e23f7c07b03e51eae0bc90fa896f12dc33247118d4200b221ec1fd08790cd6553833483c307840eb80d48db7278c5478285147119160c98709257a0aea271c44f25e90e8e384819304b242041d14485838a0ffc35c4291838a0a4221ec5c90c890cc615d92d106610fd63d591348507138c14143a1a3060fd2067c597090a033a0b2c29f1f2d055e0ab816519250cc622683a0861b2a8495d82ba835b1c4485e419f833e06b401040a5814a28545018331061a10f44228d271432135e7a786470a4a16a431f443d887a200a186ca0b061a10f44018a19108a183c7a78525238110f607e8a18861b1ffc310880308ce2114693909517ca1ff42f98937141e28644e78543018a3d3c32386db0a4a0c340c2819313ee114426b91bb08fe0df421e830b0fdd0c36323880708a2135c8dd847f06fa0c34205917b1c89201e50786d5037627dc3848f0e900724dc4ec8287139d1ffe30987fd8c42177431d4697925a270414389d08663280c50a80a502921ff450586d10d2e152c0bd86b506611ff60cd8a188ff71994088866f192646c48f147f9a0fe15722c2c60f0b091fd60648c2111311d4614c87508ee70e241de45e9a27e18ec28e85a289173e1c3758f5c88bb152c088816e866b12bc1944277a00a408c2698e2480b31dcc02c41398c1a04e2052ca1514062864505845d126e03f44e780c5014a03cc36886971cbd0296505845d126e03f44e780c50c8e11a4229833513de0d9c13b89d9108a349c07c81c308fe073c1f2878313ca27f43ea87e9014903f632386231e9e1d0c1258613091603f48e0851b260109de07d8367018a09da22ed291139e066c4f582f5212627ba123c1c7048d0a4614892a308b9091e12388a489db06340c78b7486930d243cd41b9809a06e2274c4ed09d217a21a4c8251575006e3cd801b0f3d091e0c683488037207c123801a8fe7102c91047efa1760ef23efc6a109ad1f5e38b8aa88fa30dac65e4303853e0c0a3e6c36b053e3e52389c93901922542083c107021a00821d4c05908021c4a0d4c37505de06a2070c0e10751117622e82bd0f991f161be8e6a860f226406483068353115407081a90fae34ca148c3fb05211b9e0638a1c8d2f1b144f5467d8d8a2a5a112c40504490b9e33e894d019225ea157c01705cd009e01382ae893f41fc24f421b8de61b9a0fcc1f90435189e23186968a1f01ac28743ef824a1f121d4ce8905de11941b98ce108a60ea20bac62702e90f5e11483d684f708ec1f7405783fa015a130c3651515042e315827b0216036c0698105052a09f2085c62b04f609840858295020a02f23e3cf511759098622c81b304c11f0e1b3836d162902f682b8437017a173224fd12b093d1dde03087c319c10b4684882d1198916e697b85b886e301240238371181d16f63bb86270ed647641f085bc8f631f1c7d045b98ffa30243d842d1a1220b42163d0ab106a0c8a042c2ef058e021402d45598ab216e23e3ccd51fb1142623485088f8b018415087c38d8622e23e0c709157904b609682448753) (ReplayFast.packedGroup 6 0x390472384c5099e390c2918e448c0b21841e6c3cd105918061c5882c86070dac18145fb94be29843428a5c85bb1ffc3778e251f7e0b747f845db8bb638aa153c2a70ecd17867d08cb71c49176e2cc85b50992387a2dac4d50b6917163a18bae8b33389481184cd2029165e2f692408b13115c3b9420b8d0e082c4fa457d8aee1eaa2b2cef504a63992237c46f0ea114de2c5858d1e7d13be7928deb04023bba275cf2304023bb2272cb0f09471c5c57942ff82b6478c17f8c92893f166c1b442198ed6417c513420f877a0e2420c420b842a087c6e342058416083c102820104323c82102cde7040a37321bbc37700351276981849d09a2130c70f449d9c32132c7ff44938bde46221fac4ef09d639c21c5c149101d069e7038fd7099a3f7a06ec81d1751033e5dc80dd019d041627286250c2619440d381050b990d1e8e7878e81bb152c06e863e863f0dcc8498b40842f2d841ba87da822b09341a0838b022907c694187dd250a48ac3ff418989ba151c3108661093e14da0b4c5470c2218243b0415982ba37ac72f81271d3d047e30892de820f118407d83f511ad03fe1ab80ff0d1a373207fc2171db23b5a065c2e7018629ca04ecb410d8a2f0a010c67d1571002e0058021049e10c4125824d08ca0274083810d0196000423d804d00a2035c0ac80a501d207cc07f81f108160f840338057049617cc300824d0b06174c36d893081ff018462f86f318d103a65ed8c5917be080463d409d8016093c04e877701d2338204ec00b00c21b0c010824b049a03fc000855f1172148c2928629013903fe00584430496119403a806b19820d4459982a100c21b0c30285f30cda145488e84a312d5002e0108375068e002c07f409d813a24c2005c00b0d6a1b8c6ba40ff8d6a329c07f824b049a1a5c045ca93051225b2010c5650822008405a406780ce124c0098168804324c42fd85f30042148c31e4021823e159435a824d02f60624045824f04a200840288001068e3d3c5894189831208ec18f408b8d6a093c128857d00ea0d0c0108169093a022c5fb457d8aca1ad420784110316175c11d87710afa19ac03b8807098115f63b88c73063d159621892168abf00040b484430862018436183231115124e0338c7f09462fda1dac44100060ed221ec4670f2210f424989b889e73bec7af82111c1113a66dd85651bfd10f624980b887cf176c21e83e709e500468278010882b1cd43b1415186ce054216ccfed1f760b647ea440d9756103495c434f8f1245f2034c2ef022601a41a7846b0829103620688148437086c3bf86ed2075138660d80291f1e0b6c6f7440d88222eaa17dc42d16410aee11785988563113c35942ab8ba6223a14cc27f13a9017e311805f0c7d09ee8498bae83a702cc0aa8c8a821319a445640f9803626845d58289050e280c1bf8a648037006c5d740dd8c3e1994088876f0c79006e5cf8bab09d2006c5d385d3174a175c501855f14ca063c19c8ab3050a03743cf879501f103765d584e900362e9c2eb8a030ba62e7c2af8a65050a2e940c78747017e037457d86b501263bb40238de881f30ac457d40dd975613a400d8ba70ba6152c2b382aa80372eac2c4801b1566033e312854b0ff618f202fc5dd0c1e18f200dc58909d22eac00d85d90a960aec02f80cf081a195c5cf8ba509d22e8c1dd853f09363fec802807d232e1a74356867b217a0bea067c05f175618845cf84e9003617645d285bf1716165c41588130a262e8c29f81d280bf13a45d5801b0bb22e942a584b1175e017c5c580cf01f2478c89f405f80360aec20683891756152c3108b9f09d217645d2846f0afa1c6c084805f0a2603745d183bb15be14fc24d822d04f504262068bab0a9618845cf84e90bb22e94314853509c22e8c1dd8109021e0a6429f849b033e09ee614900481bb2eac2a5862109d217645d28b9f0a2618f48498ba30776478c13d853f01ba4654981457d905e2eaa15dc4e91756006c2ec855f14ca2e945b6875705760cc42be8b8b175e212437084e90b7e1d042018afa8037280c5cf8bab0a960b3c32b92e7174a2e8c532801b0a7e126c14287591ee10ac620382b085572e8c5d584e90ba612a45d584e90ba62e941558b9e8aa71d6402a856689d34abc5d5401b850a063c7748c5b00350b0631185128037063c30585c50aa61874124801b09d21d1a13ac61d038e171418e82c10e6209d22afd2e71755066631291650bc2001206ec1111566044c5a9855f01ba2bec36a87570d6a0d947f340dd95f62e7c0898b53175605cc07c80dd0bae2e9c0678b8b0d6a10341b283cf1fb2381c3b584cb1fad037608780b3033e2bec5cf811316a62eac310855f01ba0f5411f8ba324d2103424d8b8b25c6172c0cc4747850a095a016c7450e8e00b21fdc3fb131520fe41f8a2b018e28d241fc0c3018a2b4241ec071098120a6414883c8ac314a42cd431b8c2621d2017c02f06361d8a184c0ed04ba4c142b083088f831f04551483d9c163ac409787a29017202c8198ff70e6e4112405d0ff206a1cf47fc47cb8a0649a213bc80b0f9609dc268900a8ff32cac570899e873f03b412e839f0ff120ee585870915d520a60a381351b651fe605a83868ecb3cec768826d1f0d0e7e30f861325510e1e416837f8c2603b4955825c81db03b41bf8c2b070d03b6076837f070e))) (q (q (ReplayFast.packedGroup 6 0x2cc405f8bb11776191c7a787150d420c745da87190389072e26c81cb0662091a0e5cbb9059e191c5c88ab7020e4a3c8da825d03ea072c79141c58d8e1d8209cc367027106161d082630f361e940c28bbb17722adc8498b570bce0baa0c2c3a104c606143cf8795177611a45b98bb308a213642e7847f17220fdc0758a6d156e2ecc0e2898c87432ee45dd88451a4e135c19dcf4f020e1aec02f4185830a1e7c3ca82259772041c0758a6d14122ed42e482250386071c6938ab6830b2ee41ca810701d60cc40c281bb0d6a3bb2198d28f1771098e5dc8341020f041c9748bba820f041c430817b17724a3c198410797762ee408392a102f6098c1ca8e9106631b541d782738d6a3e22083c263177203ac5368b9117763a44083833b1765041e0758a6d02f6041c1988bb284c709cc0bd826316e509ce233842916e5098e26c92e9048d092606789b8820f033c12e40eb81d6041c07e8bba820f03ac1399089049103ae0758273173a098c5d040eb93322e741398619049618842a382c502f62aac4478ba10e86424c347853901d62d3c3e18a0d24ea2c9c36b859d020e0972139c27317710e4e58186b5015a02346f44273a5ce2eec30992a50b7e092c3a180fd0c461a3c4cc863d0e9e1d341bf86df0a4a146c38a80a5169e21443038aab0aa2167407d827304b90e1e244836b8826377a1abc381092a0e0a1a0c65701490cd619a87390e5a40d219ad0450e6640ca175d28f17690b465ab8b9f003226aa162c5470a9104e62a18138830b061494c85f684131b9c3898956840b371c78284d11e19080e10280a481ff0d5c07f820904050aee57c840116d5045608a834111961d2a15cd26d0afd0a0e944838684e310f430042478e4e091c3b14249817226a2123cbb70e2e2e4a0c3c37308a632049028675030d085605c840d1371082e22887f283df175c11f41eda2c201cc42841e788be09243f882eb04e1072605d856c835711b4465827f03ce1c020c3d1750391047605082ba80b716642da85da80330dd42328481085e006423283750226152c56d8614803311941ba8019015e12041f1805a81c31f0414280cb8e1229d204acee1040e372a044c2071b91021632683b880b710bc96d401981120dd404a8b7f1622006453f908908aa03840d586d1195a1f3459f4019812a0524562811d081e28540448375050a021459f845305de032c00c805a810b2c445bf83f705ee0dac14f83a3084e2f1c5e081870fa101a63968ef080b701a417780850572016a0f4cfe30dca3f92086c11306ea152c0b74095823a103c1ba81130a9605bc0b8897106ea043426f809483b70a1412341a7866e02aa04ac11d081e02241ba82c5021a025208ec375015d026630884dd0131045e6768b06819711ac95f409588d60e82041c2f701961fd203fc69123ad014e029847508ce2eba029c0530f1a014c31582830a75014e19c86510672014c07b879103da077c31480830cca029421e845108a606ec2fb86d101e6025408b81e900fd045e0d38e3e812b03cc33688011c91020e9838013212a045c84e824d0672014c219862b04fe459428e86050f2207b40ef8629014a199421e845108a606ec04190ab010e012c105809500ae04746dc40838daa1ad40414117849a0ce402984330c5609fc8b2851d0c0a03dc3c881ed03be07bc08b85e882432ec43628b30822f18a432484a7014a17b430985b30d362ebc22884530376020c2fb81db1dd9020e07981bb014a04840418117018e13b453841ef849a0ce402984330c5609fc8b2851d0c0a03dc98381ed03de17b461e85b283df0ce402984330cf907b602984330672093417891650a3a4502090c1211e1507a6063880082433c442628f0480a703dc029411d823a371204ac08f012a04842668f1082433b9c10f8f08823b08546e34117812a43b478b40839cba182410a8e7e80a70ce4168854b010607a40f78121088a077c31480a5049a02b435a81170832105c422843d212a123408e851d0c0a014c15481ed01820ba4178c60f224107b635a8b050d0e076e4d581a7851629ba029c6b5125603cc1be865b0c96194c3928531094e1c2c0608b05064e014c40b81411001014e19386d118363f9c02984f30cda023414584e914d5045e19c82d10d6a152c0ef80ad010607bc09084450c52029412681ed212a45941be81170a3a19ec23d81db0c0a0d740d341ed86720b4404181ed03d20484222862905de0bc40f785b906721ad42a581df015a029412691650a3a18140fc805500a603042e08b0485a3020c09084450a6a289c2f441db88f6436c241850682430ce4314862b03b6180c60b853b067204842a5874303be0294315827f175e4a3c240847f1d2e1ad41be8743066a228c4d58b05011a2fe20edc3390c5203dc33281db0ca20ce48b2862b04fe1e4484a824d03be029428e86050bd218ac13f9307049a11242f6860f0b660b4419a848108fe0e4c74b83a507561ad4060820b1609076e3c88665212a076a33ed1650c5609fc2f4c3390c5609342f4467b8c261abc4eb466581ee2eba328ca27227d181631a85a2879b174c29883932565031e06280c714850ce605c838b133e02d405c89b906720f340a48bac879b26ec41681df087a1afc540828b142d077e43081df0bae0f320efc6050c7e181498281df0a4633142f692aa8c13) (ReplayFast.packedGroup 6 0x39f20afc0b502ce195c35a814915220ddc58386d1022e08140ca815f2049059e13280b505fe191c07e815b0a961ad41bb80b50c42144c368863f0c7a0e743078093014a175c0b581070eb2129c11e840f12e9056e05a816702b618fc24991e721e50bfe35a8377016a0dd431085130da20524895854b25ce0b3c956863f094e0bfc2eb834101260e740ad86d1158e02740ca439d9c4a1bbc71642ff816a152c1bb82ff089d09960a480b506ee3d3c35a84c902be409c132839c89931ad43b28ac6898f101c35a80931c2513167189029074e407a14fc403053d130e32b80b4853f0a7c322444f820e05ae351852f0982332c0b5439d8dd21bbc81d430d812638aa0edc4b30b7e02d41ba837709862c6c0a48a9f16c60b0432380fd16b2292c36280c90c1a113c1ce8b5d03b627bc97485d916860c345ad41db96ba2b8c203828503b63dac7c28b43081646d21cec5d31ea2175c5ad8b4b073a27ba261c0b506ee0992259d2af01691276142894a891703ac55e4485889e4b0a241c6a31985118632d892a836306c4946913a8813159416a880487031bec388423588a61ea2117d16101ee1df442883812225064e08e8411046a02d494c822f1a4e08ec35a8461090610240c98a53090a0f8c5bd44858daa3e04788903304a61f0473f928b008a05549124193816a047435a8461082208d411d822f08121b542419299032629dc38483e32065064e05a811d0d6a11842088235047608bc20484831792064c1f18f108813183c674855508121c3a241cf4f0c7e4b2c29085ed0079118605a823b111e08ec05a92af047602d408e86b5082208d411792a50c1e1b5424192a50c1e1b542f68485253218fc084825d0d6a349c58b8461085e0eac765848b21da40ca245c1291cfd120e84985bb0669118636a86b507e60cd222ac70d25550be63ef874e823b047405a823b0c42223c949847c823b1ad422a811d016a08ec217807107e646c417c8bae88ab047405a822f04761ad431f92ab0bda00f45d7852121260c14245442f9ef63e041d08f72823b118422a842f023a08ec11a84830212127423e86b5096612d416880eb096f26741438aae85a30b444cd44b59e0a094c73844b38966402c53080eb05a22512259c3e314c112961438962893b02d411d82350c1e127424d8582893b02d43078455047608d40258025093717d431d44878b1e392a242c04b004a12a2241c23b08db18fc05a40258c1e0092235cfa31f3e0e847ce4461816a08ec9574455816a08ec447444d850e0dbc519444b9faa3f5c1d08fde823b02d41bf82350c26411c216914f0476058c069859702390d96222896306ca25f2222c36f06ce2b62217c22f22c22eba169cfd71f7a0b4c7cf406380c61ec418884279f763f541698f9c813f136c04f440d89a6027a048c091013d10062a0809e87c7172c04f43cd8ba2027a1dcc545013d0ed6268809e875f135404f43ab8b8e027a1d4c4cd013d0e9e265809e874b132404f43a3898e027a1d0c4c5013d0e7e261809e85d712d404f42e78966027a10dc5d505d5025e04b821a81070b9c04142ff82ce0bfa181c44b06050e761428484833306d40cc42a7824a1fe2131d2fb054d06760fe83a8820b0674082407f83fa098a032c06500fd08b6116857c872704941bf4391824a0e7a1c2c01b13410e062d783a686f710cc1da43498cf2437a19dc88f01690cc61ca87a0805b00b4243431d8c26453c02388368623133c04f430586f60ddc1c042eb8aaa1a548a981d909490b46556828714bd0ac635f89b8812f14dc79b8591206900be0178096855702942ec8086853b0bbc22984650891086e799901b0b1e40820aec6d1022e20fc0ae8e5e811f023c04f41e9843607a43bf4291826a293a041c083166d09de2b084c084c7092c126825993aa25541428940834f01b40d341f9848a07e40524203847e080a12ac017003e02aa124c5cf1dd5091e355869f020d08961bb92ce842f09dc04f42058a7e027a0f3cff10dea3f42050c0a12219051604f8205217205120e5c38f096e06a20e2c67f21bd02d65d580b5179e11a48e780b913720ddc59f8217162211a42148a1507162b14972862d0dae1d3438a84d905222e620cace691f0906161b6836f15a505ee0ea89b68243048420383fd13f104863a989de8127024c04f405b80b6027a083c49d013d0306060809e81d7126c04f40bb81761a62067c3491389027e5cf80cf013e05ec0758a6d020e281c1458248819f033c04f817b06762eea067c0cf013e0ce40bd40cf813e05ec233862b1a56093406787f70242167c04c40cf813e05ec08380eb14da029414580cf135504863a18bba813f041c04f80cf13560e4c504409f84c6048455b8185177203ac5368195089a229412c818d080a178c3068bb304aa2ec405f81cb05622cc422981c516ae11941b982ef013e0a84190829d06220e141ce87e10fca079c3cc8b91044a0e4430f90a507990716131818501d629b40ca88a50c1a2ec412c8bb3080a063455b81c51771072e131818501d629b40ca88a50c1a2ec412c8bb3080a063455b8bb905a2071623082ab060a2ed20cacb73024306545dc8107177607140cd8120838b152c02f41219772065435a861f0a261b440908f84832b072c55b81851772041c0758a6d141226ac5d989c5031e06543a3841d134a)) (q (ReplayFast.packedGroup 6 0xe4c0c2812506b600dc09a813105ba11140cb809702ea06540194197806e0d6c14841959bc60e846f040378172002c1c98185006e052c092835b05ba11140ca8ec7081a0ea475a8ebf230a3b220cac097032a3adc1d181751d81065620683a902ea3aca01bc0371b3d05d68d6852106a5025e1778503058e19a42158354806f02e400583930329002e01b81a1001605340a08135028e02e40c2888f024a1ad46d78ec9021238ea01bc0370342002c0a68141028e02e41ad818505da04940cb8621111e0fbc35a8097037e39ec73f904b0a4605d204bc19703a6445c4e183d501e61c145fc823f10121194208845320ee0a743358703060216ca01bc1a1001605040a380b9030a049401b8097035e145c0dfc6b51b3506be026888f222d025e01b80970015056e0c980ae812f04d40a381250a2e1ad46d7403783420d6c00f8013035e00dc96b81be806f0684005814d028204d40a380b9030a049404b807117a636246d5803717aa19a427c815b03b30eac12e4097830a02e430792cb001604d40a381d90e4e0d8c04b806d006e36a42c58db4812f1ad404b41d983c6340a0d7c1a1001605040a380b9030a0494035807300ee090c20883cb035e0bfc6c58d950b1a340c12e41af911e19a20d0c3930171061e73f81759cee0e8473840bb92de202a005c00b030a061c3b181a102ea06bc01c8677017506be1ad818505da049420881930daa076c6f687a3027a12fc73041a18172061c323800b05c60d8a0bac00b104202e484d860f08a6061c323835b030a049410c861f0e1e15540ec81a108f610dc21c843b0c0e086c0ba41a181720d6c0c386470432450429885230aaa1c3c3078185032608ac3e983310b061a0c4194187801602e41ad8185104232743db8c07030e1f9c35b841103b63e220c3cc9d251e1c9a0bac45319ce48cc19180b70cd21a2a005c35b001602ba05dd06f1eda1cdc7c140398ec63da439b8f80801708541ad80b908ca41d40c281930072114c64e82ef030e086430f870301761b54005823f0eda0c9c41d8f888017114c17784650e0608ac1e585b706aa4bac223800b053902ee01c845305de0d6c05c846520ea327410c8703032608540c281250c1e45040ba822b035e02ec2c0827282eb0bbc11f8b010f9231cc13283208073064c1ad80b908ca41d40c281a1047e00e430792cb0662108c1578c370432187c8a085310436148c29083ef02e90cc6307849b0b0900e60c9821506b6119483a86d5066200e441d8bff250a0c9a198c0b9030a04946f6813d1cc2223c07941a1832608541ad846520ea0494115928704e602ec36a8ded0f4604f46418e60817708ac0c9835b0172119483a81850c1e06840d792cb0432187c38787b7088e44c465880bb0f4509ce0c9835b017211940c287070072183c96582190c3e450438783b325661edc41985230fa50866092825d0e4e1d8c1b784a28073064c1ad9075030a20ec39c8038842b0d6c23290750721076e1b7883a830b076c10a818483b7076c1ad80af024a175c076833103b60bb41ad840f047608647a786472376188c13986a112ea2f4421886350a3600b210cc40f06c616ec10c876286c7049412e40ed81da0972198c1db06b60cc411d80ae8663053409a81470d6a36bc71286eb0a4a38ba0f8c1f11bd10a86711839f1c5109960288503222d076e0ed826484e7188c0928143149e18f430890931385099657d8265012213d2132c12506b608dc11d80b90bae0e4c139837b03b60b741b880a9244a01c413286610cd109961ad82a1088a115c092835b20ca1e04239826484e7076c05c85d90daa1d5c1394157a3ce055a183d0350742404a176c2ed0607425422242ff85fe379c09e8e5a85ff051c0a08d988177183c2aa92b30176181a176d0951042119c1ad8c8885c71f8c3b1836309450b761b7836d15990a7e83e92050649046e21780550235099639380dd0ec5086638b8b9a83e33dcc1d18f7a83b706541c98baa832b04941b2909502d711340afc36f1515056e30f8c4082af01f41f8400f898605ac1bb8b3502b6027423480b50c8e057c00781570292152c167863f177a46742d4847f177e114414f83ea82d702d40ad8377013a191c38a846902be05ac0ab81c302921b142a582cf0c7e2cec8ce85a908fe2cf4228861d25ba0fe41f5415b82be05ac00781db016a0ddc1ad815b1082210c3ea87e9104a1f3c0ca86471e9e1c5436b864f03e20bb42428303172a13645bb41f1816a191c38a815703860ddc59282cf1ea22cec59e861d25b906565a08bc305da12120adc15f02d6003c1bb86d102ae076c05a835b02b62d045e182ed060e0a141a080b50d6a0dd42a5913f0cde18fc10c823304620b720adc00f06ee1b440ab8149016a0dd41ad86471e9e11a41f486d70dee14f431f919d08fe11440f8815b05c505ae0af81570292076c05a8377152e2ae42a58ac70c8e11a431f82cf233a2af423f84e308a22a8a0b3d2e70169057e1bb80b502be290c07e8b4082bf02d4007815702920ddc9738a830c8e11a42a582cf0c7e29d48ce847f08a21b5452887090661003e0a481db016a0ddc1ad8a9115aa2c1c08b854b001e4b9c51d400f8c420bb4183828513ca003c58584e315d64ba45894157816a0ddc0af86d71e9e2d042a592e70cae4ab454186d1013a2f0c0ab80c90dd2) (ReplayFast.packedGroup 6 0x10f40b180e7083606d421e8c6f1ea9058e4dc82950c2602041108005014a10f40f5841302c6313c081872b0b5a0a041e89119208d058e4dc843d072212541fd81b1062a3d52040c221000a10f40b18081137207dc4b1420d86ba1cac33341f7817e10f417082e503ee039c17141f785ca0b840f58413041a31fc7a2408182c602041ad81a904e1058e110800503ee09c406d843d0c2607ac0b184130cba377a0fbc005087a26e414a81f708b6164c32e838683ef10f40fb4221887a088412f904d03ee09f412f904d0442001421e838306bd09f612f904d04420a5400280a5087a0c0c13cc3830da237747af808d022d097e052800504be190430b833907cd097e21e822118de10f411089b90606029415d80050b0d0886177838a843f3d541c7841282c7143c0b1828120b60f5c823400584fa036421e800503ef42541ae41c985f20c82002c0d9027a040c0e480050c26272c12f8295014a10f420d813d01b210f413c92530a91072606c813d02060a543098625014a10f414086670b9a122482389d706f2313c62e841303ee32d42e9821c836b10f40ce41038c26189436e4053820604f2002c377027a184c312863b229e05e400280530b99001694084330856189430985cd229e093400281c9106d014e30986250c7606d4292852300a6177210ec21d1f9e087c6fe421d843a088470243778a9204f214ac29500da0bf458f914e852b189482d827f00d610ac5eb427d827a184c38e84892502411c13e81630a1e0f5c82d427d827a003c0d4427984f208741098dba84f337f41088ef681b302d4944845b09120e4c21e904f0506029406c83fb06ee413430990470c4a09f424a83050832024c6fe40d987260ddc21e8283209e0294046904d01b2039c22d8613208e001423a9289087a0a0c312827d092a12248278419024237f418a8103073a385c06e82950ba6416c6e7925f25ee383413c8df2873b4ad43db907b13f50e4e82680d901ce116c3099047000a11d421e8afc87234a2421e896286ef4a2421e849506c90dd621e841884fb143c17e827c86e319a438281f28047403c011902486d7003c0b9414d829a40ba1b1c1d1050e00821aad0ed01f61f021a9c51f19850c061808f7086a310ac2f2434d84620cdc86843218642401a198c5190b4216aa192c4b714c10c8680b83a31c4d0c066f283a31eed0bfe6f083a71edd0be617c839f074e386a17cd001076a3882169c427073e0b4a179cee90dea3b8a177c00f08b90b8e20d8cba859f08fc043902e841f083c20d42af855e37a2163cff11fda0ed470942b185623dfc27583a70b4e3dea158c211040e3c3476e83a70b4e3c2a157c081020e169c1538207053d0a9e79a83b51e5d0a8679c82071f090a7e7b983b51efd0a7616780b4851f09b48df87af051d059620181648437086c80c8e290746402214cd025201e0e7c80e4291a04a0ed4716427987921d72065c0cb14a100f630f91ad0eda00f2139ce2d205e0ea480e42699c5a403c206902e847f0ed41d7900c83f307e43ac8216829b0534807421b8436400c1d38e1c84370ed41504219816a08562eb863e83bb1c9c3b1868709c9076e2a580b483a3290c3628a70801f003c00d408989de022410881ff1ba902260448ede839b0be43a641bf831e0644510418d94ea06340d7cb79031e29420cbc4d91ea22eba0cad26908fa05ca0c2c1d1239207720bacf7f1ee60e7c7bd416b8c2602d20afc62f0e3d05361d0901c829720a43d141478cb649ec179413d81720e2c4dc412b868202d204bc0ad012d03be29791c90841018e73883a11cfd00ce01980630b1e164476040638ed23a2a019cec51d9a163474740118066018c0958011014a023c077813d0066106209ec1471bbd03be019841901dd04c60758de081df04f40198011014a023c09580631bbe04d409882891b4e0b74222815f0c4a02cc052808f1bbe0a2c0928471092a0a64077826514be1d2c2828e0d03f203ac2e98a60827b0044092854e802304ac0318033024a04f45b782a700220ac41b5413d8256018c01984190a8e04f40a3c147029a383a09ecf650296377a098c1470282364a095c0330241018e09280ad006702e4005839305da05ac019405b88022bda019c131006606141ad8063025604f48d689db00b504f61ad8185006604c400582dd00c604ac09e844505de0d442398bae827b14bc02d87b92195018e005844505ba04c401980b9030a04941ad813d032e018c1a6827880c70d6c09282dd088a04f41778adb244a23ec2bd804b053e018c57e413d94ae2b3c03783250152012c851878882630d6c01980b900160614098813d05ba11140ba8195085d065e177835306a223ec134419585de0f1c3dc90cb06a60d440e68268827b061405c800b006604c41ad8445027a10bc0bac52302e904f616e818506b61ee4358869d05fe065409e840d075239ba098c35b0a8e04c416e84450cfe0bbc163842b0f1247944f0413186b61d84855832505b9025e35a81f0806702e40058393030a0bb40928033012e445c02881310a4605ac0cb834f085d065e176800b006604c409280b90726025c4e1835b01e605ac2928523222e014402792390a9a276c0f841318172061431f409781720614447403381720e4c0928033008a02a433480710cc100de7658ec307423ae2019c0b90016)))) (q (q (q (ReplayFast.packedGroup 6 0x29a08fc311023d0dde00792010cb205c212cc25911b50dd62528a8a86c708140fb81ca86bf1b54876903c86af1b44104883f05a2200a1a4c3751e210cae7f983a11fd90c964d18ab5050e299a128c25106550b8e7c28e690916403a168c66d050e074208dc32505a20d5c075900a81cf0d8c33640d9841a0cea037c953175d011e073832480730834023803908d9011e106822100da01c466285ed039500e603780d9032608342598349008a011c171803902361ad477f411b82361ad47f6411b8d6a099c7f78ff31ed214842b18805064a4b9453b4039841a064c1a4804704820b8c022826701b6012403780d90966046c8d685b10d6a0ddc1bc837f00723f2c16a8a31146e0f142b19034807300e4204878a807300e41af82530ac639fa1bfc2671ee6404c25a8fbb078a29621bccf191dda3bd41e282d512c22a241438a3086ef099c7318ef31f960ddc1298f4886ef3e8c7ce85631f520f1452a411b8d6a046a1afcabd050e259a08dc193008e011413380db00de0364106811b1ffe406c7858e770ac6094c51b83fd14a90d2610684b301510366110820d096607dc2aa87a70f5a02a2037c221041a12cc03787a7209501be9368349041a12cc2f58f9f041a12cc2f58499032603641a48221041a12cc2f5804b1ef6036c00e922501521bfc40d8ec300de3ccc13688bf1f790b0e4c780eb03ce26ba09fc13f0f7e0b0a188c35f074a0c447ff435f86be401200ec015003a02a21bacf0507423c2a07cc0f915650d7e1d090148673155419c435d8e7a402a1adc5b110150d5e1f18324868b003c1c140bb8d4e02ea08fd00b20460e7c80d40b5823e02d20f7c1ef016900f601e80b48023004405a407980f202d21a0c4550169009601280b486732c0405a432fa59602d2190c37f01690aae15580b4863b0c7405a418b831602d218dc45d01690b0616080b485e30bc405a4099813202d2086c10d0169006600c80b482d305a405a4309909a02d20c4c18901690c0e95580b480bf017c05a42f98aa602d20d4c1a90169053e0a780b481fb03f405a42ef8ace02d2172c66101690b8e34980b485bb18c405a42db8a2602d2018c03101690b1694c80b4857734ec05a4295a0c202d2141d2a701690a068e080b484ff4ab405a427da51e02d213cd2a5016909c694480b484cf453c05a425fa2ba02d2111d0970169088630f80b4843f18cc05a421d8ba602d210ac5d9016908362eb80b4840b188405a41f78c1e02d20f5c6230169079e2a380b483cb18f405a41cb8c7602d20dec637016906d631a80b48367184405a41b1824210640f341a5816a184427381550cc1068e27b856e8343404c71983b5205506763b080b4833302d42f885f9009a18ea0cbc1d1051619b2026c43b009a171423f8481001e458c35a8bf8809b02d40268745087617c43a181972556176436a85c509020d143d4800f03320244876817b1b0d066636a8743107613946c341978e86286404780930b8a10ec3a18481001e25b2085c28b1045013635a804d08761d0c2e284810852003c50c8197021625b20cbc09317f1042e0478bf8809b10ec02691c502160dea026c04d0006110400f819706f60edc11b85791849065e21d810b847623ac24085c4809b02d40cb810b20c2013409541978876003c84785c4809b1d0c5d7804d087611fc8b186b5195232341038bf8809b02d408581b720c217c41339047009a177486885a7021606dc2f882670f960672085c0b50be2411c21d85ff03b60dfc0858199034a174c2bb812b032e207c3f7819d8d6a2fe469883a31a89065e05a810b03b6174c12e85f1208e10ec2ff81990e861ad456381c71919042e05a85f104ce411c02681db06fe44640de91af016a0d0436a85f9087609fc08590ed0f82023c1448be0801b003405a4163a27e02d20a9c3b9040a26ba09ed2cd0169042e6018cb2820b11441de410388c6414c91140f1a172004c90940d3801e012c06940e3811e0ee40a940b98172068407e843d158e0d0414481250ab602d4092808f06fe0d0206dc0db251e038a073c0eb05a1038e0cb80db0bae038c0f280e70486218c1bf8cfe81cf036c2eb81e5081e039c3408bae81cb0b74072897881cf085406d40e38df2036e3ed87c7001e4b2206ccfef06923faa069c05102e503264b280eb12cd02f64d7894b019225e205bc2590149020600780ae805300a479540798c1e15dc2b58575163900462ec83ba800b001407187db058a001621e800500220a0c3128613061204148a7904701b6034c1df88268023001405c80bd1371001609e800506360204002831b0366068c2868459250202940d880e701b202dc1ef829b092a0a5421e850500f203c400887eb1d2a3d34197895f05b6377a078c43d02423d5205bc0d901ce06c414a8005063606cc28684592502184c052843d0496083408180f107b63d5464c8ddd016e088c63040d981ce06c414a8005063606cc28684592502184c052843d049603641068103139603c41ed821d22ca02dc21d85a281cf001428683748103003c08581ca800b0014052843d0102049418180e702c6104c0d8819d1ea906c621e835682c70294040800501ce049414a843d0606164c13c40e7817202061108005014a10f404080e7001e058c15d821e82c7036c007843d03d6104c32e8f5481cf02041108005014a) (ReplayFast.packedGroup 6 0x5610e829d0aea017c12e8577058a0854095856b015a07dc85580b701ca03fc00a840b08a204144df843f071a067435a83bf04be08b408581d4802b0a7410a805f043a15d42bb80b7009a087c2b581f70d6a060404582a30cfe1e24368801500261b2c94d8123098215a2045c181015a42ac07280a302560b1407f803f032e114c0454181849a212c28e81d0811702b401f8197011603a40e8851b0e9e2b1c144849c811742ac05683e507c20cdc1b8926509560ca4324844306a608b4045872d05ad03fe23f84530da2065c01f40e58256118c2338a9d082e07d407f40b7853a085409586b5015a37a4049808f12d5027604e803e814704ac0568417068e11fc07f8453189607d203cc08f1bd1017e2bb856b0aea085414e81f700be087c02680a3014a42ac03c841b0832083c0db8a9d07121624218818103a210c4056906301ca14746ee875f016d028e02f804d043e085414e80ad09fe1ad40d28bf680f3017c10f829d0ad608540fb80a500f201640e680a303a1073603f8c9a81470a742bb8215015a029407f821d0a3a028c00b8013109d028e35a82150aee028c05241a595f6024c095419d83d6073202fc21d042a017c5d741818126023c4b140a181423fc2069c00f01a60e420b7c1db001e05c40b7807112e1055e17f839f076a378a069cfd5073e3f5a051cf691dfe08440ff8e1322963cb2050cfed073e3fba02ec6b5042a017405180a125a604ca050c0a1001e1bd47ea405d82ae07a405081db041a003c0b880d3020e017403b91b109821a9c4a940d3842a076c06992d30339017639381db001e041c0d0807d00ba13920abc6b503d202040ab82150301055e30d83c103d2028410a820d03fa076c007812503c208dc11881571faa05d4101815504ce12d40d285fa84073cbc75c826d04c20a3a0f0c20d03b6003c1b58171020e01f403b805d09821a9c1f884a103c21e2408b803e83d3085400781db0986065411d8171041a1ad4083807709821e240ce41c9842a003c0ed819502e2083435a810700ee13043c48132814308340e480a1073e12640ed800f0d6a0a643798fd68143076c0078377014246c40f441c989860ed424c820d03b6003c111820306ee1bd40e44223841a0d3c11187891079088e007839f0dea3f5a101c00f0dea381a100c1db02d607920e4c1c9073e0ed470041c99bfe0e9c7e9419d807e1bcc0ed800f03d2381c1d391711fad06060ed800f09860652099c13303021ad40ac418182661ad40bec00f0dea3f8a0acc1db204904ce37786b502271bc41c8408780e219cc8d84065822619c201fc065026600fc0e48159010e12b4028819c82b307dc03281628267019401f8e2d204a0e9c80e4065807e22f40ed81330d6a09cc1c3821f036a06040f38775014a083410a87cb094e12a432680170aba074428e8159042a40f4876801108220e1202ac04d036a087c92f80550aee140c27b875503a21934032817d041a15720c0cf85036a087c45e81fd04223c5492f85770a0613dc03281d082c3079c25341338d6a38b208cc1b5043e181c1c586c10c9a129a068c51d15fd019602a817d106e311a01fc03f0d6a126413480d100ca38b2078c1b501e101960da88bd1ae60194078c07b07520efc0fe818080cb3e14032812f0a463b3a032c2a103b612640328523135e02948fe821505c5034635a8291007d01960d981e725bd00fe45e8065007e0cec05ac1e7016a137410281b30232166c1db403f807e01966b98d350cf2124201fc8bd00ca146409983c7007e0bc415d8087205e080c068903c807f22f41e390ab0a46148403e86bd01e205841e2803e82671ad4807406580ca0f24803823f201e465c10083c9200e403c32c8ebb026642e4009801f047e465c7988f7505360ddc136895a840308341d280a480cb08141e488bd00ca08041788759010e40941d782cf05620eca100c8bd0d7a03c40fb90250c0e0ebc2b5902e80cb42ac1e485290a4e080403e86bd01e240940b083af205e15d492f803f9f4a3b3c81d8fc7207a3c540328839007d08062f783c9097a088c861821d24be0ecc0438f1504023ce21e4c8bd1c3638b45fe86790792129c25581f7002642e4890821d0a32088a1e4c67917fa22f40ce809900a242c42b5833a878f109410285190add080e0f3851923920bc43ac8202878b081428c8570877f081428c81d0877b085410683b7833a026402890b10c9a1924247855c8767029410a820d0d790ea60da821f0f7614640f381d1014a085424b4387870e403a1d2cf311eea081c70d439d9e160e7c7824393896602b2116c3cd03fa40d481083931c660e8c1d39013205606d43b1820704223cfc78c822d0aee01540bc87cb106d0e4e8108393073a076c815839f2026012c14e92d2873b07f4056439383fa02b41c9902b207e003c3798fe8872707f40ed80ac8723076c0078fd8871f07dc0d99268871707dc10f856b03a10e1e80e83a31c590e0e1c383831fc50e1e1c186eb20750e0e37186f11fc9074630381cb009b10cc026406180c210e483a8067022d0086010828503a109de13b84bd0a5a155c2ee40dd81da037430d832486eb08440ff8dd684ef01dc13b418183020dd21bfc32b1fdd0de67ea8fdf081a381a1bac5230a3e213a183c46b06ea0c1c81043758cc61024272431186ea28ca053c22103ee)) (q (ReplayFast.packedGroup 6 0x18e042880a807b050c04d8978803b01fc81b400b8d6a0834259832101b6002c0c98113015e002c01e8219032600e425880d9041a12cc4308109085e018c00e8129006e23ec58b8e8906860d5a00ec00b03260834259803d0072036410c81090656048c00e811906ba03241fe82c2803b4ba4106800b0966007401e8193007212c406c822112de0a342ac814d0dfe346c454866c82471b548768119a0220e84819403d81b211f2005c20d02461044207800b18e604640a2800f060609f42f686d521da00f416b896a828b046410c81db024610440058c73081e08344b5813b0aaa00f4270413b8daa43b47d38fe705c238c2097c0cb050e1f0208cc1230822002c639840f041a218405c830304fa17b401e81190f8220ec06582870d0d0466091841104fa1b54106846d017204940058f891c6204ec0978e8504ca3b4a005c123028a07bc13e8c9102ae04640058f888233055c0a281ef02460834060840f01b2104413e8c91042e076c8d6811902b2327409687b712da070416b411982ae05140f78123041a030420780d9082209f4648821703b646b408c847908ee062c1a092eb0892051c0acc6d10cda40f20a3c30f0616051c34482d70a1225b2005c157028a07bc091820d0182103c06c841104fa324410b81db235a0464190800b08ee062c1a092eb0a46056418c8e8502523b4a0acc0f3250e0b5c0ae400b841a048c207800b06f1055e091820d082209f410b81db10c21f04876883b02ae0a1c19080ca82af05140f78123081e083406091ad08220c9c3438477250e062c1a092eb09710516091820d0182104411585b1067204b636a83348247036410682450486078c091819f25d2044c14a84b3077607e40608429015e148c21b897325e203cc18a89fb1625048e1068243048a036409186d50eb20d6c0604123841a090c0f18119044207dc2aa8251025904662f8810d0505044e10a8362818f059c12e40bd817a044c06380c314e1044e05e80c7166904362198198814f0874053403b821a044c01d8e748227162c243410d9c9e3a042c68e78821704a401b4105852a12cc08d4103867212cc36482fd018103fe126822e81d303a47bf40a182ae0c02039c0730e76131202dc0a103fe016a074cde9074e3dea022c1b3076e0f4c9698045002e004c24f40e5853e37a2070c51903ce076c00b801306d213040e886490ca629e43bb86ce81bb1d6c02a40a19e6a028479740d381a61bbc0be40d38226056205bc04d0a3a0462050c39f1e65022e0d783950322063203fc5c3136901ee3e080e1050a2942039ce131fde0e9c7f84057a05638cc1d39020808b13ec553400989ca4112003c007213e00141b580512162193424b9269001e05c4006807302da0262003c009020e169c66186530c92120c102804508de001403e91c9000e003c2ee823302062eba022c009020e169c03e91c90342001c00781a9040a120c0fa8233079e1d242724009800e003c118914b008a0c6c118807f22960124003800f008a346c12a8005034e2cbc2d3859f01a6002468d805b04aa2cbc8a58049008a05d418e807a8013016c052800f058a0434105817500ae084c00482d30b7a028203fc231229601140d990c680f71c8c03d80098f6247dc004407b80f602841f082d280f7084c16f8855138d016e1ce8f0c800f440400281070b4e47243dd807d000e125c02d800d0131016e0a981070b4e120c8e4805b11be06840028e250bba186c03d809102f501ee30d84e480f300142ee405b800a041c2d38333000a041c3dd84970b4e01f48e4800700f6330c006809900b6054c03c81fb030a25bc8148e2521da024441d4079820e169c00287bb092e01f48e48007001a026402d81531efe097429582c7034201ec0bc8145042602940eb84e503aa0244712405b820e169c661864900fa1eec002808b00b6005c0bc817f00f201fc4fd82b7056a0c4c3f640a39926058a02dc1070b4e00143dd849700fa4724003800d0132330c329864900f61fbc0fd80ed07360c947bf893f00b625b2045c1070b4e00143dd849700fa4724003800d0132330c32986490342120c1e7807f0736206403c87ef01da03744b68779149d01fe08385a723920684241895309c901e62d3800503ae177202cc2a71ba5005627287270341001610a829d015a022c00286b5002a0164428916101ee1df42b9807f233601e203fcc85060901e61e7896280b3005410a829d0d6a016405b4015842a0a7405686b5002a01e408380b7000a022c0f5874302564b9429580fd01ca01fc04984070a362fdc709856d233a371c0ff8dd280ff253c142893a80f3022c0fb80790fb20a0203cc29d01161cbc05b86b5042a01660568259036e106c02c81a51c25001635a8215053a02b40028079000a085405286b50772079c7bf4005842a04ac0458215053a087414480a300fe0014559407f80fe0a2c047874304b228cc176847503da458405686b5098e381c20d83d920c5028e04581f7050203f423480a311910396045846903ee0a04051c8351095022e14e89bd042a022c50c828b05122a0c00280b91569022e14e82150116028c0478a18814725b40498a188117085414e855a80bf07dc12591910732181c0288c2e802b00540fb8162802b085410e812b0aee0a74056821f009a005427f86b5049a093c0748c5703e5) (ReplayFast.packedGroup 6 0x474120802500120474190801d00160c4400a81b303ee0c1487886b5026e49b408d400b802a06cc0fb801d0016007c23680270a421ad423e842e804f002c00e8015003e002408e8241004b145c58b80711671007e0d981f7036a11f40124015803a005435a801f00120c141b28f5c803f07ac0e58237042a079435a8009060a04741908311003e43c401882d903ce011a00fc31103d6098c3a4874f070604dc21a842b10620cfa00ed161002b00245d7401382a60c8400480470d6a4012005c20d00720c0c25886a88013002c00e802f002a004c00f8009004e08c44d68025804e1ad458b8175107a1a8c0514009801202bc0098015005e007400581b5043e1ad47b48025046a0df2012c02525ca14ac97986d90d42146c4ba8431005900963938414803f00740fe801f09860aaa00fc01d003e009412689ad1096079c05b4025803a085400f85010012009401d86d5002a00cc3e5926d002601ac01e843108a6015411e803502d202da01ec01d042a007c004802500761b5400a80330f9649b4009802f001611fc3d4843900aa08f406680348077114415c40359bd23e246788e5d1d3a049c8764033803a085400f803183ce11f200fc01d042a004c0fe84c3003d009e35a80e4803f0aac23e83b301d1004e017801300120054682401380120054035801d042a004c0f592e90d6a4bcc36a803108a6007c0f386d101ce40f200fc1e50366054c36880e72059004e0098009002a00bc1be80ae802708d4005801d0e4e01ac00a801f001200bc10a802712b22afc10286b51afe3fe46be803302a640ac0da851d0026181c37e873b208900ce102809909ba079c32182ee804f1ad4005801d0e4e01ac00a801f042a35fc6be8ed5004e40ac2618ac704da3cfc11880f1101238cc25490210746404a013c015005e00740a982e5031202d200fc17b10460a1c3eb8ac28027256410280d102c5002600e8233135a1ad4208801500d6085436a80090066130c0a940098822007410a802f002a007c1be806b081e064c11989ad008a002c013852b002644ac36a86b500c61ad40049041055a2374371803e8027087c0da810d0daa1ad40f384a700761464009806300120adc00b83691af2181a004c6b50011004e35a81e7094e1b5417b8013056e018c7189011208a3cf47e480351f4d009e00e8233135a1ad40c9840f082200540358215001616ec4ba81e70fb2129c01d401f803a0854017806b002a10442078193046626b4022800b007a06d410f801f0b762f4412f897525ca327432a851b03ce0184016401f8a56007401e8233135a1ad40c98411002a01ac0178215004e44ac00f803b0a020e0a00fc0270c92193400a800b003a00f410f81b5021a0854017806b0822103c0c98233135a011429184c100ba146400f806715fd009e00a800b003a00f410f81b5042a00bc0358411081e064c11989ad008a1ad402b803b0a46009c07082b6804f017435a81dd004e306c09a813a80bb1b544b6883b0295015e01e801d042a0582022c6b50ed60b2c1648649002642c401d403d808a064c2078411002a01ac00585bb17a225d41408c9d0d9a0acc0d9815301e600f2022c6b50326103c00a800b0a5601140bd84e501220ee47124045803a003435a8193042a002c0fe81a100ae0ecc6be820500890056017801d042a002c00781db00ba00340408411081e064c0e486b502e605c4160822501be144497b85bb0bc2139400a8d6300ae4b4c1de406b803a002c07682c5211208dc0e4402f803a002c01780ed058a08e41ee400985ae002201dc6d503e200c401d4063a1da032c41d87c101220a1c6f4403ba03e40441d18e30805f130c01740339efe40a4018c12f21d900be00c929b0da2424c04e801d08ca10a4017823b0d6a48ac057801d042a119421486d50da200c41f5811702ca0c7a018cf8d0e763daa017c01d08ca085484a929b0da2039c01f823b08521b5435a903d0e763fd200ec01d08d900962168c0c803b1ad419d84b30016097406480ed003a009401780310da21c9c30d83ab04123e04168902e8063026c03f84b306e62c5c2338030805f01fc259852300d6002c076809b021203240c9808306e6412c28b88fb162e10bc30d848d060d009603f84b3003a1474291806b001603b40848205019204340c98187009611f414b84ab0ade018a00ec10b00fe12cc00580ed0136042412e80c9003a009406c83f300e20c5c03e883d0f12212c04d807f032612cc00580a90a2e0904404846323f60fb41ac842d06520df2012c01d00fe002c025847d09561924042883d12ba0094114803b005e04a4019410b80fe12cc2928521001603b4084801d0d6a09e40fb847d01b300dc2178129030d032600e800b00fe12cc076819325ca0cbc97985210d6a07dc0d9845301e611f421781870a4a042a00ec01d001601fc259819306760324972852b065e4ba497986d90d6a25d40fb84530d9a19b41af40c9803a002c25989b70e4e05ec1d580bb8d6a40d200ec00b00fe12cc4db8193003a13641d5896d0d6a3fcc2018988803b002c25989b7065e4ba411a81f703661b5487686d10cda007204dc15b00ff081403f81cb00160cec35a81f70d7a085c29092e50136090c05d8cc281371ad400584110b7604b203fc00b06761ad4060827903ee0e3c21284a705f2091420789750669))) (q (q (ReplayFast.packedGroup 6 0xa24541822f145100ae00a839501161b5400481bb0e120a2c7784015872a022c5de8a7516160a2c0468014804703dc655846c802f00442ee4013800208740fe808f079a029c007c6b51c55001e30e81c70b92063c3058275083a00d46978731019d00060038023001e076c0b8807702e600342598013002e06cc000827701ad005e13f800f03b605c408880230a5e05cc259801303ee177400b85a50c722eba011c6b503b6008c00381068047003c26181db053a0652003c4b30026076c0958031000a095435a8221000e0804612803d01020b6c015847d004a00bc0b78155004500f600980310d6a076c0078baf1ea206c2015c4b3000a07140098255006208841008c2503b61ad4003812b001e0b6c017828d0da200f4038802b01aa0bec8db403d8026003c20d841708c6120422986d0804713c41fa8022807700240954039887a16545d740378096250a00dc1eb0e86479c04387488017002c13e803700220cec39d873f006e002400887350016006c05d87190d6a40cc4f686d503be04147c040378256002c00d8f51006d006e00d8bae8017002c5d7800b0037002409584071625002e00d800b001204ac01bc40707fe2bc2005c01b0242006c39f873b0e6a00dc00881eb0e8640d46b3903317a225d451f86fb070207dc3949031037a1a9c01c81a3001500e600886cb0dc640ba01bc01103d646d43a492072071006e00d92650e7e1cec01b80110026424c18283651fc2468c7ef4037803604ac2038afa806b1a943fe401b801204ac20284d9003500ce00f80110bba171414e825d0066008412c8a031566071c791834d1bd2023c1c2402da322092c27e805e8043087c0ed85770ad6092c27f805e803f00a4005c03503b6097421783ab005a007c788812b004200d40ed80ed006e030401a81db001203b4005806d007100de0608135028200dc0c381e703a500e64a08253115a061a016c0c103fa00c200fc01f0181008601a803900520304016837f0042007e00f8030805b064c4754021806a076c01d825d005200e41fb8349007a406c80582eb05ce0084235803f0f661dec3de8029006a076c01d825d20360bac0608039060a0cb4016922f0686061c01b80b101b20402016d01b005a0afc7e14021a01601040608a5700923f0c182834511f60084149832d062a00dc036818701623cdc0bb83c3027d00fe1cb804305ee0d1201ec03503b6076201dc029007200d4060800911d500e6014844a806b047c019c0110bbd00c60148392805f016c0ba402d86fe11ac16a8fc31f7a0e847dd402b80e201240104029802201e2010c0ab002602a2000c24f0002035c2af401b805629440148019001227dc35a83cd000a3e0200cc02b001227dc0dd808b14a21b540148ef1001206ec4fb808b0032294401486d5003626b403487630e7614cc772401b803600240dd89f701162944014802106aa3a1c5c08469106a130c0a98ee880431b540108ef08053002401489f6803300244fb808b03762de436a802d0b9e0064789402d801227dc04581bb04922de2015c0fd170100a6142828b154605244c3402183b6003c00489f7004206ec00c808b05e5008684482710da204ca00dcb4321262e0200cc0cb00f60a2c0a490ec802f058c0b58019002e10b421a8481001e03cc94d89c28033020405780f306e6270a00bc16302d6074c0fb846d00120294059801908a211e422984bb0daa332c07a801700a2006c01681f28037058c0fb86d502d60024052802905e6058c0fb816b0012022c05240198032058c0b581d303ee0024059801b01e603d40dc800f009e12043688020805301ec1ba8094804300242319147014a0224007816303ee05ac20b8a9d12de008408b90bd064d006e00c816302d6074c0fb929b1386003c08780d5090210dc00d850b095e0c8a00dc00f0902118c0cd81630bda11b400480a5082e00c429782a50066060c1d68351069e00d40ee802f040e006c015802909c900d623682af00b2081c01740338b4e07d2018c163144e0194083402d8b4e086c03d80a08033058c0b581d30be600340598075005a006422983190901006607980f50032014412382cc805b118c4b9834a804b1ad45d18009014a009400789af160e0234016828b1bd2003c00480ac805b2e8c012800f135e02e45384025974600944d786b51786034c0cd86d0804b2e8c0128c9d178500963688125004a00b459a80f306da02f4369402f9c0e1bd4712401d803a00965d18009014a076c4d7802d14e20a2c5e181eb004a072c0fb8bbd0b9e197a012cbc3002202945d181b5043e013401681db135e14f4972852b14e20a2c012845325364bcc5ac86b5000a2c1c07f808d0a4a467455c81511e4609bc74e4025804a00b65d180fd1785009e08681db01ba0cc404b402583b603cc01286b51cb900960ed80bc803f08a4005401d802211b200dcfd90dd23f92008c01d046600242e2801f042a009c00881b5043e2ebc35a80ff003607c4936913b15f5004600e80270466007c10a84c30d6a041c0088024804f007410680090906472403740258daa01ca00ec6b5003a007c0048de9070a024457d401d803a006a00fc2310015006e00480f8802b0dbc2a180c516a22692005c00b001209ea005c00b0027002400d400b803a00540fb81b30016007c0da847d0025007e004801d002a) (ReplayFast.packedGroup 5 0x2992009c0091565002e0048ab30002002c532400388ae000c154805e801700e4029400180122acc02581fd00c22ebc35a80f70efa002c077801f000237a2005c0090096006c55983cd00c22ebc3be80f70d42002c03180130e322e940c780150f261e5c3ce881300b2095c04f8025017e126436384dd0061006e004801b00962acc5d78b2d01ee1df4028804700c60f3403080650d6a03bc3c3803d102200fa00dc009199e012c596801b00162acc5d280250d720bd40e1880d16a5006e0d9801b0a7a058a00dc009199e012c0058ab3174a2ebc35c8b2d0c16070c5168056802b0f3402140098986002400880a500aa004403980a48013005400e833b003602940048a648037018402a81fd00e10056013813d006a09ac10e801b00aa005401085770d6a0b14019920f00dd006e01a812a802b0054125816b00ce1ad45d7801b00790056261821d018e00d413580a500aa01840e38067043a00d46e68015175d009e0b5813d002e011401d830900aa009a022c0350256130c5d28055004a053c02080610261010e0308226803b130c0368077079a0eac052805d01b609ec00e804d0c1a01245c58b5308be013c021804500b61e0c3c286e30faa1e7419e841f04b501de2618077014a004435a80491f0101de024807583fa01ce03080718d6a01046f4406d809201b400480a500c213d2037c06100c63792036c009008100de21e80fd158d009e0da80110496009c162401583ea1ad493291c90065001e00a80068027004c0034027840a009a000c001006d01ae102818080d3232400340678172001a032c0e3000d018e1dc800680c3023c003405f840a06aa02ec00104b9016e0e7800680b3269400340578f6a001a02ac289000d01460618006809f03ec003404d818a001a025c28b000d01261438006808f0db4003404586ce001a021c139000d010600080ac800f00044de800109860e1400480a50a56010439089b70b9203f4849804308a6252c4b58045136a001c4ad89ad07ca4bca022c001000a1ad4056830c808700041c280fd12f2000426180f30da219b4021404180020e1407e84c3008225e433686d101e6424c021c981017a0d843e24041808207dc002832e8083081400083852126114c500852b0d42130c00489af132a4bcc16584170d6a0ba44da898112d603ac15e8fba807300e400b403d807a007a01fc499013d001e1428006807b08740814021809a0082006c10d001900d60008320806306cc28a402f88e20452016c205000215ac2bb802c805708140f2846d03ee005a00ac205072a00240dd86d5011600540158a710196150c63c8c770b9e3c3c78981b51de2)) (q (ReplayFast.packedGroup 3 0x130c003800a8007000400c9307135a212c126801503fa1144205820b07120dec8288627005e000c23087ec8033002455e8001002a0b140098019003600745108a1b0e12024c6e581ad1b8d007600d80150026012c0308db8803700240008015058a06fa00cc4d90001005600a81fd003206ec002c1f7000a09e200cc009006e000200ac009000200dc00a8029001d0056004800108a2004c03080150762131c89286b51436012c6f44015801e018400986b51c621ad4030801300021cb471985a9135a01a46f4400f80c20f34007801383fa0102005c0190003002c0098baf00020b743a1802d0d6a1cbc01e40018002) (ReplayFast.packedGroup 2 0x280010046000c5d740058012000c5594001800200440954003807600060008005001e00340038017000600ac0fb806a800f00040078005135a16a4295821d00c20054162801315062f240258c50800b000400a82c500d201d2001c1f70002119c00181fd0bfa15540af4003800a000c0008015058a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26599 : (runProg 6 (evenMask 217) (s26599,get4 s26599 0) p26599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h80 h84 h100 h103 h120 h124 h126
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s26599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z7736,(R u1 Z3 1)⟩,⟨Z567,(R (R Z5007 u32 32) u48 48),Z567,Z567⟩,⟨Z1427,Z6016,Z1427,Z1427⟩,⟨(R u109 Z2324 109),Z6820,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z141,(R (R Z4115 u62 62) u126 126),Z141,Z141⟩,⟨(R Z774 u80 80),(R (R Z5186 u48 48) u63 63),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6246,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),Z7020,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4567 u100 100),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1116,(R (R Z5376 u84 84) u100 100),Z1116,Z1116⟩,⟨Z1962,Z6480,Z1962,Z1962⟩,⟨(R u113 Z2934 113),Z7248,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4824 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5652 u62 62) u63 63) u126 126),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2183,Z6674,Z2183,Z2183⟩,⟨Z3386,(R (R Z7468 u52 52) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3712,(R Z7785 u52 52),(R u65 Z26 65)⟩,⟨Z584,Z5060,Z584,Z584⟩,⟨(R u29 Z1473 29),Z6074,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6851,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z172,(R Z4187 u63 63),Z172,Z172⟩,⟨Z904,(R Z5242 u48 48),Z904,Z904⟩,⟨Z1736,(R Z6316 u80 80),Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R Z7079 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4704 u48 48) u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1142,Z5437,Z1142,Z1142⟩,⟨(R u103 Z2009 103),Z6528,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z3044,(R Z7300 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z489,(R (R (R Z4857 u32 32) u62 62) u126 126),Z489,Z489⟩,⟨Z1330,(R (R (R Z5716 u32 32) u63 63) u100 100),Z1330,Z1330⟩,⟨Z2220,Z6734,Z2220,Z2220⟩,⟨Z3455,(R Z7540 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,(R Z7837 u52 52),(R u1 Z44 1)⟩,⟨(R Z614 u80 80),Z5096,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1495 93),Z6134,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6907,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z255,(R (R Z4272 u32 32) u84 84),Z255,Z255⟩,⟨Z960,(R (R Z5301 u62 62) u126 126),Z960,Z960⟩,⟨(R Z1815 u100 100),Z6382,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2731,Z7138,Z2731,Z2731⟩⟩,⟨⟨Z367,(R Z4757 u32 32),Z367,Z367⟩,⟨Z1177,(R (R (R Z5508 u62 62) u63 63) u126 126),Z1177,Z1177⟩,⟨Z2043,Z6576,Z2043,Z2043⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7398 u80 80),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z511,(R Z4905 u84 84),Z511,Z511⟩,⟨Z1360,(R (R (R Z5809 u48 48) u62 62) u126 126),Z1360,Z1360⟩,⟨Z2244,Z6755,Z2244,Z2244⟩,⟨Z3501,Z7609,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3994,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z718 u80 80),(R Z5141 u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z6194,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),(R Z6943 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z287,(R (R Z4414 u62 62) u126 126),Z287,Z287⟩,⟨Z1001,(R (R Z5335 u48 48) u84 84),Z1001,Z1001⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6434,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2835 u120 120),Z7185,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z391,(R Z4787 u84 84),Z391,Z391⟩,⟨(R u56 Z1205 56),(R (R (R Z5579 u48 48) u62 62) u126 126),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2150,Z6620,Z2150,Z2150⟩,⟨Z3328,(R Z7430 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z546,(R (R Z4942 u84 84) u100 100),Z546,Z546⟩,⟨Z1394,(R Z5972 u80 80),Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z6783 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3563,Z7670,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7745,(R u1 Z9 1)⟩,⟨Z571,(R (R (R Z5019 u62 62) u100 100) u126 126),Z571,Z571⟩,⟨(R Z1434 u32 32),Z6034,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2334 45),Z6824,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z150,Z4134,Z150,Z150⟩,⟨Z782,(R Z5196 u84 84),Z782,Z782⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R Z7053 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4614 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1121,(R (R Z5389 u63 63) u84 84),Z1121,Z1121⟩,⟨Z1968,Z6496,Z1968,Z1968⟩,⟨(R u60 Z2962 60),Z7258,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z462,(R Z4837 u63 63),Z462,Z462⟩,⟨(R u93 Z1281 93),(R (R Z5658 u32 32) u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨Z3395,(R (R Z7476 u52 52) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R Z7805 u52 52),(R u65 Z30 65)⟩,⟨Z593,(R (R Z5071 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1483 29),Z6082,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2420 109),Z6860,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4212 u32 32),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z926,(R Z5257 u63 63),Z926,Z926⟩,⟨(R Z1760 u100 100),(R (R Z6328 u52 52) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2616 113),Z7104,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z355,(R (R (R Z4732 u62 62) u63 63) u126 126),Z355,Z355⟩,⟨Z1146,(R Z5455 u32 32),Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z6540,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3049 u124 124),(R Z7305 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z497,(R (R Z4863 u48 48) u100 100),Z497,Z497⟩,⟨Z1344,(R (R Z5742 u32 32) u63 63),Z1344,Z1344⟩,⟨Z2225,Z6739,Z2225,Z2225⟩,⟨Z3464,(R Z7555 u52 52),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z5110 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1499 93),Z6144,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6912,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z4314,Z267,Z267⟩,⟨(R Z983 u84 84),(R Z5313 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1823,Z6408,Z1823,Z1823⟩,⟨Z2779,(R Z7146 u52 52),Z2779,Z2779⟩⟩,⟨⟨Z371,(R Z4763 u48 48),Z371,Z371⟩,⟨Z1190,Z5526,Z1190,Z1190⟩,⟨(R u103 Z2060 103),Z6584,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z3258 u128 128),(R (R Z7405 u52 52) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z525,(R Z4911 u100 100),Z525,Z525⟩,⟨Z1380,(R (R (R Z5852 u62 62) u63 63) u126 126),Z1380,Z1380⟩,⟨(R u60 Z2252 60),Z6759,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3508,(R Z7620 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4015,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z722,(R Z5148 u100 100),Z722,Z722⟩,⟨(R u93 Z1583 93),Z6202,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2527 49),(R Z6976 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z4487,Z292,Z292⟩,⟨(R Z1015 u52 52),(R (R Z5347 u48 48) u84 84),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1928,Z6454,Z1928,Z1928⟩,⟨(R u64 (R u56 Z2848 56) 64),(R Z7194 u80 80),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4794 u48 48) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1213,(R (R Z5596 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2159,(R Z6632 u52 52),Z2159,Z2159⟩,⟨Z3352,(R (R Z7438 u52 52) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z551,Z4960,Z551,Z551⟩,⟨Z1406,Z5982,Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R (R Z6787 u52 52) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3572,(R Z7676 u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R Z7756 u52 52),(R u1 Z18 1)⟩,⟨Z576,(R Z5042 u48 48),Z576,Z576⟩,⟨Z1451,Z6050,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6832,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z160,(R Z4151 u100 100),Z160,Z160⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5206 u62 62) u84 84) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7069 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4620 u63 63),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1128,(R (R (R (R Z5410 u48 48) u62 62) u84 84) u126 126),Z1128,Z1128⟩,⟨Z1973,Z6508,Z1973,Z1973⟩,⟨(R Z2996 u124 124),(R Z7272 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z475,Z4843,Z475,Z475⟩,⟨(R u93 Z1293 93),(R (R (R Z5670 u62 62) u100 100) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6719,Z2209,Z2209⟩,⟨Z3427,Z7496,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7819 u52 52),(R u1 Z36 1)⟩,⟨Z600,(R Z5076 u84 84),Z600,Z600⟩,⟨(R u93 Z1487 93),Z6106,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R Z6871 u52 52),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4234 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z930 u84 84),(R (R Z5263 u32 32) u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,(R Z6338 u80 80),Z1765,Z1765⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z7115,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z359,(R Z4740 u32 32),Z359,Z359⟩,⟨Z1155,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1155,Z1155⟩,⟨(R u103 Z2024 103),(R Z6548 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u60 Z3056 60),Z7357,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z501,(R Z4875 u63 63),Z501,Z501⟩,⟨Z1349,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1349,Z1349⟩,⟨Z2235,Z6743,Z2235,Z2235⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5125 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6154,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R Z6932 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z273,(R (R Z4362 u62 62) u126 126),Z273,Z273⟩,⟨Z988,(R Z5318 u84 84),Z988,Z988⟩,⟨Z1831,Z6416,Z1831,Z1831⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7159 u52 52),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z378,Z4769,Z378,Z378⟩,⟨Z1196,(R (R Z5537 u32 32) u48 48),Z1196,Z1196⟩,⟨Z2083,Z6596,Z2083,Z2083⟩,⟨Z3263,(R Z7415 u80 80),Z3263,Z3263⟩⟩,⟨⟨Z536,(R Z4921 u84 84),Z536,Z536⟩,⟨Z1384,Z5954,Z1384,Z1384⟩,⟨(R u60 Z2262 60),Z6772,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3530,(R Z7637 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4044 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z745,(R (R Z5163 u62 62) u126 126),Z745,Z745⟩,⟨(R u93 Z1593 93),(R Z6212 u52 52),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2531 49),(R Z6995 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,(R (R Z4536 u32 32) u48 48),Z296,Z296⟩,⟨(R u93 Z1076 93),(R (R (R Z5361 u62 62) u84 84) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z6462,Z1943,Z1943⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7199 u80 80),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4803 u100 100),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1222 u32 32),(R Z5610 u100 100),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2171,(R Z6654 u52 52),Z2171,Z2171⟩,⟨Z3372,(R Z7445 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z559,(R Z4980 u32 32),Z559,Z559⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3589,(R Z7706 u52 52),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7773,(R u65 Z22 65)⟩,⟨Z580,(R (R (R Z5056 u62 62) u63 63) u126 126),Z580,Z580⟩,⟨(R (R Z1464 u84 84) u124 124),Z6064,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2364 109),(R Z6842 u52 52),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z164,Z4164,Z164,Z164⟩,⟨(R u113 (R u65 Z875 65) 113),Z5223,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z6304 u80 80),Z1712,Z1712⟩,⟨(R u113 Z2602 113),(R Z7074 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4671 u63 63),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1135,(R Z5426 u48 48),Z1135,Z1135⟩,⟨(R u103 Z2004 103),Z6516,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3037,(R Z7281 u52 52),Z3037,Z3037⟩⟩,⟨⟨Z483,(R (R Z4849 u32 32) u100 100),Z483,Z483⟩,⟨Z1323,(R (R (R Z5700 u48 48) u62 62) u126 126),Z1323,Z1323⟩,⟨Z2213,Z6724,Z2213,Z2213⟩,⟨Z3437,Z7517,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,Z7830,(R u1 Z40 1)⟩,⟨Z607,(R (R Z5083 u48 48) u84 84),Z607,Z607⟩,⟨(R u93 Z1491 93),Z6124,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2483 u80 80),Z6893,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4254 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z934,(R (R Z5283 u62 62) u126 126),Z934,Z934⟩,⟨(R Z1788 u39 39),Z6362,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2682 49),(R Z7131 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z4751,Z363,Z363⟩,⟨Z1170,Z5488,Z1170,Z1170⟩,⟨(R u103 Z2028 103),Z6556,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7383 u52 52),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z507,(R (R (R Z4896 u48 48) u62 62) u126 126),Z507,Z507⟩,⟨Z1356,(R (R (R (R Z5781 u48 48) u62 62) u100 100) u126 126),Z1356,Z1356⟩,⟨Z2239,(R Z6749 u80 80),Z2239,Z2239⟩,⟨Z3495,Z7590,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3979,Z88,Z88⟩,⟨Z694,(R (R Z5136 u62 62) u126 126),Z694,Z694⟩,⟨(R u93 Z1532 93),(R Z6174 u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2514 113),(R Z6938 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,(R Z4382 u100 100),Z281,Z281⟩,⟨Z994,(R (R Z5329 u32 32) u84 84),Z994,Z994⟩,⟨Z1840,(R Z6426 u52 52),Z1840,Z1840⟩,⟨(R u103 Z2827 103),Z7177,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z383,(R Z4779 u48 48),Z383,Z383⟩,⟨Z1200,(R (R Z5557 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z2121 109),(R Z6608 u52 52),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3320,(R Z7426 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z542,(R (R Z4935 u62 62) u126 126),Z542,Z542⟩,⟨Z1389,Z5964,Z1389,Z1389⟩,⟨Z2281,(R Z6779 u80 80),Z2281,Z2281⟩,⟨Z3539,(R Z7661 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4084 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z750,(R Z5178 u48 48),Z750,Z750⟩,⟨Z1643,Z6224,Z1643,Z1643⟩,⟨(R u113 Z2551 113),Z7007,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,(R (R Z4551 u32 32) u63 63),Z300,Z300⟩,⟨Z1107,(R (R (R Z5368 u32 32) u48 48) u84 84),Z1107,Z1107⟩,⟨Z1954,(R Z6472 u52 52),Z1954,Z1954⟩,⟨(R u49 Z2895 49),(R Z7232 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4811 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1248 u84 84),(R (R Z5636 u62 62) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2178,(R Z6662 u52 52),Z2178,Z2178⟩,⟨Z3378,(R Z7454 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z563,(R Z4991 u32 32),Z563,Z563⟩,⟨(R u60 Z1417 60),(R Z6008 u52 52),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2320 109),(R Z6812 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3632,(R Z7721 u52 52),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7738,(R u1 Z4 1)⟩,⟨Z568,(R (R (R Z5010 u32 32) u62 62) u126 126),Z568,Z568⟩,⟨(R u60 Z1428 60),Z6020,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),Z6821,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z146,(R Z4119 u63 63),Z146,Z146⟩,⟨Z776,(R (R (R Z5192 u62 62) u63 63) u126 126),Z776,Z776⟩,⟨(R (R Z1657 u80 80) u128 128),Z6250,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7022 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R (R Z4583 u62 62) u100 100) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1117,(R (R (R (R Z5380 u62 62) u84 84) u100 100) u126 126),Z1117,Z1117⟩,⟨Z1963,Z6482,Z1963,Z1963⟩,⟨(R u113 Z2939 113),Z7249,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,Z4831,Z455,Z455⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5653 u32 32) u100 100),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2184,Z6676,Z2184,Z2184⟩,⟨Z3392,(R Z7471 u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,(R Z7797 u52 52),(R u65 Z27 65)⟩,⟨Z585,(R Z5062 u32 32),Z585,Z585⟩,⟨(R u29 Z1474 29),Z6076,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2411 109),Z6853,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z178,(R Z4190 u84 84),Z178,Z178⟩,⟨Z906,(R (R Z5245 u62 62) u126 126),Z906,Z906⟩,⟨Z1737,(R Z6318 u80 80),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z7082,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,(R (R Z4706 u48 48) u63 63),Z347,Z347⟩,⟨Z1143,(R (R Z5441 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u103 Z2010 103),Z6534,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z3046 u124 124),(R (R Z7301 u52 52) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z491,(R (R Z4858 u32 32) u63 63),Z491,Z491⟩,⟨Z1333,(R (R (R Z5723 u32 32) u62 62) u126 126),Z1333,Z1333⟩,⟨Z2222,Z6735,Z2222,Z2222⟩,⟨Z3458,(R Z7546 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7838 u52 52),(R u1 Z45 1)⟩,⟨(R Z616 u80 80),(R (R Z5100 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),Z6136,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6908,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z261,(R (R Z4276 u84 84) u100 100),Z261,Z261⟩,⟨Z962,(R Z5302 u63 63),Z962,Z962⟩,⟨Z1819,Z6386,Z1819,Z1819⟩,⟨Z2734,(R Z7139 u52 52),Z2734,Z2734⟩⟩,⟨⟨Z368,(R Z4758 u100 100),Z368,Z368⟩,⟨Z1180,(R (R Z5519 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u56 Z2046 56),(R Z6578 u52 52),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7399 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z4906,Z512,Z512⟩,⟨Z1368,(R (R (R Z5816 u62 62) u63 63) u126 126),Z1368,Z1368⟩,⟨(R u60 Z2245 60),Z6756,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3503,(R Z7612 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4008 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z719 u80 80),(R (R Z5143 u32 32) u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),Z6196,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6953 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z288,Z4447,Z288,Z288⟩,⟨Z1003,(R (R (R Z5338 u62 62) u84 84) u126 126),Z1003,Z1003⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6436,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7190 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z392,(R (R Z4788 u32 32) u84 84),Z392,Z392⟩,⟨Z1207,(R (R (R Z5586 u62 62) u63 63) u126 126),Z1207,Z1207⟩,⟨Z2151,Z6622,Z2151,Z2151⟩,⟨Z3333,(R Z7431 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z547,(R (R Z4947 u48 48) u84 84),Z547,Z547⟩,⟨Z1395,Z5974,Z1395,Z1395⟩,⟨(R u45 Z2300 45),(R Z6784 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3566,(R Z7673 u52 52),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7748 u52 52),(R u1 Z12 1)⟩,⟨Z572,(R (R Z5027 u62 62) u126 126),Z572,Z572⟩,⟨Z1440,Z6036,Z1440,Z1440⟩,⟨(R u45 Z2336 45),Z6826,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z151,Z4136,Z151,Z151⟩,⟨Z788,(R (R Z5197 u32 32) u84 84),Z788,Z788⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6270 u52 52),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z7059,Z2575,Z2575⟩⟩,⟨⟨Z331,(R (R Z4615 u62 62) u126 126),Z331,Z331⟩,⟨Z1122,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1122,Z1122⟩,⟨Z1969,Z6500,Z1969,Z1969⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7259 u52 52),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z466,(R Z4838 u32 32),Z466,Z466⟩,⟨(R u93 Z1286 93),(R (R (R Z5661 u32 32) u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,Z6715,Z2197,Z2197⟩,⟨Z3412,(R (R Z7477 u52 52) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7806 u52 52),(R u65 Z32 65)⟩,⟨Z594,(R Z5073 u84 84),Z594,Z594⟩,⟨(R u93 Z1484 93),Z6086,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z6863 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4215 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z927,(R (R Z5258 u32 32) u100 100),Z927,Z927⟩,⟨(R Z1761 u100 100),(R Z6330 u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),Z7107,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z356,Z4733,Z356,Z356⟩,⟨Z1147,(R (R Z5459 u32 32) u48 48),Z1147,Z1147⟩,⟨(R u103 Z2019 103),Z6542,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z3050 u124 124),(R Z7314 u52 52),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z498,(R (R (R Z4866 u62 62) u100 100) u126 126),Z498,Z498⟩,⟨Z1345,(R (R (R (R Z5745 u32 32) u48 48) u62 62) u126 126),Z1345,Z1345⟩,⟨Z2229,Z6740,Z2229,Z2229⟩,⟨Z3465,Z7567,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z5113 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z6146 u52 52),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6923,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z4316,Z268,Z268⟩,⟨(R Z984 u84 84),(R Z5314 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z6410,Z1825,Z1825⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7152 u52 52),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z372,(R (R Z4766 u62 62) u126 126),Z372,Z372⟩,⟨Z1193,(R (R Z5530 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2065 103),Z6586,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z3259 u128 128),(R Z7411 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z531,Z4915,Z531,Z531⟩,⟨Z1381,(R (R (R Z5855 u48 48) u62 62) u126 126),Z1381,Z1381⟩,⟨(R u60 Z2256 60),Z6761,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3510,(R Z7621 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4023,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z724,(R Z5150 u100 100),Z724,Z724⟩,⟨(R u93 Z1590 93),Z6206,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2528 49),Z6977,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,(R Z4520 u32 32),Z293,Z293⟩,⟨Z1042,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1042,Z1042⟩,⟨Z1936,Z6456,Z1936,Z1936⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7195 u80 80),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1214 56),(R (R Z5603 u32 32) u48 48),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2164,Z6634,Z2164,Z2164⟩,⟨Z3355,(R Z7439 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z555,(R (R Z4964 u62 62) u126 126),Z555,Z555⟩,⟨Z1407,Z5984,Z1407,Z1407⟩,⟨(R u109 Z2313 109),(R Z6788 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3575,Z7688,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7757 u52 52),(R u65 Z19 65)⟩,⟨Z577,(R (R Z5045 u62 62) u126 126),Z577,Z577⟩,⟨(R Z1460 u84 84),Z6054,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2359 109),(R Z6833 u52 52),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z161,Z4155,Z161,Z161⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5207 u63 63) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6294 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7070 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4666 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1132,(R (R (R (R Z5417 u62 62) u63 63) u84 84) u126 126),Z1132,Z1132⟩,⟨Z1974,(R Z6510 u52 52),Z1974,Z1974⟩,⟨(R (R Z2998 u124 124) u126 126),Z7275,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z478,(R Z4844 u48 48),Z478,Z478⟩,⟨Z1304,(R (R Z5671 u63 63) u100 100),Z1304,Z1304⟩,⟨Z2210,Z6720,Z2210,Z2210⟩,⟨Z3433,(R Z7506 u52 52),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7820 u52 52),(R u1 Z37 1)⟩,⟨Z601,(R (R Z5077 u32 32) u84 84),Z601,Z601⟩,⟨(R u93 Z1488 93),(R Z6110 u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2466,(R Z6872 u52 52),Z2466,Z2466⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4246 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5266 u32 32) u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1773,(R Z6340 u80 80),Z1773,Z1773⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7128,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z360,Z4744,Z360,Z360⟩,⟨Z1158,Z5474,Z1158,Z1158⟩,⟨(R u103 Z2025 103),Z6550,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7364 u52 52),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z502,(R Z4884 u48 48),Z502,Z502⟩,⟨Z1353,(R (R (R Z5772 u62 62) u100 100) u126 126),Z1353,Z1353⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z3488,Z7580,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z682,(R Z5126 u63 63),Z682,Z682⟩,⟨(R u93 Z1528 93),Z6156,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R Z6933 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,(R (R Z4363 u62 62) u126 126),Z275,Z275⟩,⟨Z990,(R (R Z5322 u48 48) u84 84),Z990,Z990⟩,⟨Z1833,Z6418,Z1833,Z1833⟩,⟨(R Z2785 u126 126),(R Z7160 u52 52),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z379,Z4770,Z379,Z379⟩,⟨Z1197,(R (R (R Z5540 u32 32) u62 62) u126 126),Z1197,Z1197⟩,⟨(R u45 Z2084 45),Z6602,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3317,(R (R Z7417 u52 52) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z537,Z4923,Z537,Z537⟩,⟨Z1385,Z5958,Z1385,Z1385⟩,⟨Z2269,(R Z6773 u52 52),Z2269,Z2269⟩,⟨Z3531,Z7643,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z746,(R Z5164 u63 63),Z746,Z746⟩,⟨(R u93 Z1594 93),Z6214,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z7001,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,(R (R (R Z4546 u32 32) u62 62) u126 126),Z297,Z297⟩,⟨(R u93 Z1077 93),(R (R Z5362 u63 63) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6466,Z1946,Z1946⟩,⟨(R u56 Z2856 56),(R Z7209 u52 52),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4804,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1229,Z1229⟩,⟨Z2175,(R Z6656 u52 52),Z2175,Z2175⟩,⟨Z3373,(R (R Z7447 u52 52) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z560,(R Z4981 u100 100),Z560,Z560⟩,⟨Z1411,Z5998,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3594,(R Z7712 u52 52),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R Z7776 u52 52),(R u65 Z23 65)⟩,⟨Z581,(R Z5057 u84 84),Z581,Z581⟩,⟨(R (R Z1465 u84 84) u124 124),Z6066,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2382,Z6843,Z2382,Z2382⟩⟩,⟨⟨Z165,Z4167,Z165,Z165⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5224 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z6306 u80 80),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z7075 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,(R Z4691 u63 63),Z343,Z343⟩,⟨Z1137,(R (R Z5429 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u103 Z2006 103),Z6518,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3038,(R Z7296 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z485,(R Z4850 u32 32),Z485,Z485⟩,⟨Z1327,(R (R (R Z5707 u62 62) u63 63) u126 126),Z1327,Z1327⟩,⟨Z2217,(R Z6725 u52 52),Z2217,Z2217⟩,⟨Z3451,Z7519,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R Z7833 u52 52),(R u1 Z41 1)⟩,⟨Z611,(R (R (R Z5086 u62 62) u84 84) u126 126),Z611,Z611⟩,⟨(R u93 Z1492 93),Z6126,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6895 u52 52),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4256 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z936,Z5292,Z936,Z936⟩,⟨Z1789,Z6366,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z7132,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z364,(R Z4752 u84 84),Z364,Z364⟩,⟨Z1171,(R (R Z5492 u62 62) u126 126),Z1171,Z1171⟩,⟨(R u103 Z2029 103),Z6570,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7384 u52 52),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z508,(R (R Z4897 u48 48) u63 63),Z508,Z508⟩,⟨Z1357,(R (R (R (R Z5788 u62 62) u63 63) u100 100) u126 126),Z1357,Z1357⟩,⟨Z2240,Z6752,Z2240,Z2240⟩,⟨Z3496,(R Z7591 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z695,(R Z5137 u63 63),Z695,Z695⟩,⟨(R u93 Z1534 93),(R Z6175 u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),(R Z6939 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z4386,Z284,Z284⟩,⟨Z995,(R (R Z5330 u84 84) u100 100),Z995,Z995⟩,⟨(R Z1844 u52 52),(R Z6427 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u103 Z2830 103),Z7181,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z385,(R (R Z4782 u62 62) u126 126),Z385,Z385⟩,⟨Z1201,(R (R Z5570 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6610,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3321,(R Z7427 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z543,(R Z4938 u84 84),Z543,Z543⟩,⟨Z1390,Z5966,Z1390,Z1390⟩,⟨(R Z2291 u124 124),(R Z6780 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3540,Z7662,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4088,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z771 u80 80),(R (R Z5181 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),(R Z6234 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2552 113),(R Z7010 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z308,(R Z4553 u100 100),Z308,Z308⟩,⟨Z1108,(R (R (R (R Z5371 u32 32) u62 62) u84 84) u126 126),Z1108,Z1108⟩,⟨Z1956,Z6474,Z1956,Z1956⟩,⟨(R u113 Z2921 113),Z7233,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4812 u63 63),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5637 u63 63),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2179,(R Z6664 u52 52),Z2179,Z2179⟩,⟨Z3382,(R (R Z7455 u52 52) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z564,(R Z4997 u48 48),Z564,Z564⟩,⟨Z1421,Z6010,Z1421,Z1421⟩,⟨(R u109 Z2321 109),Z6813,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3633,Z7733,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R Z7742 u52 52),(R u1 Z5 1)⟩,⟨Z569,(R Z5014 u100 100),Z569,Z569⟩,⟨(R u60 Z1429 60),Z6024,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2326 109),Z6822,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z147,(R Z4128 u84 84),Z147,Z147⟩,⟨Z778,(R Z5193 u84 84),Z778,Z778⟩,⟨(R (R Z1658 u80 80) u128 128),Z6254,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),(R Z7024 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z328,(R (R (R Z4584 u62 62) u100 100) u126 126),Z328,Z328⟩,⟨Z1118,(R (R (R Z5381 u63 63) u84 84) u100 100),Z1118,Z1118⟩,⟨Z1966,Z6486,Z1966,Z1966⟩,⟨Z2942,(R Z7251 u52 52),Z2942,Z2942⟩⟩,⟨⟨Z459,(R Z4833 u48 48),Z459,Z459⟩,⟨Z1254,(R Z5654 u32 32),Z1254,Z1254⟩,⟨Z2185,Z6678,Z2185,Z2185⟩,⟨Z3393,(R (R Z7474 u52 52) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7803 u52 52),(R u65 Z28 65)⟩,⟨Z588,Z5064,Z588,Z588⟩,⟨(R u29 Z1476 29),(R Z6078 u52 52),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2412 109),(R Z6857 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4192 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z907,Z5252,Z907,Z907⟩,⟨Z1756,(R Z6322 u80 80),Z1756,Z1756⟩,⟨(R u113 Z2614 113),Z7083,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,(R (R (R Z4730 u62 62) u63 63) u126 126),Z353,Z353⟩,⟨Z1144,(R (R Z5452 u62 62) u126 126),Z1144,Z1144⟩,⟨(R u103 Z2013 103),Z6536,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z3047 u124 124),(R Z7302 u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z492,(R Z4859 u100 100),Z492,Z492⟩,⟨Z1335,(R (R (R Z5736 u32 32) u62 62) u126 126),Z1335,Z1335⟩,⟨Z2223,Z6736,Z2223,Z2223⟩,⟨Z3460,(R Z7552 u52 52),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R Z7840 u52 52),(R u65 Z62 65)⟩,⟨(R Z617 u80 80),(R Z5101 u63 63),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1497 93),Z6138,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z6909,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z262,(R (R Z4294 u48 48) u84 84),Z262,Z262⟩,⟨Z979,(R (R (R Z5305 u48 48) u62 62) u126 126),Z979,Z979⟩,⟨Z1820,Z6402,Z1820,Z1820⟩,⟨(R u56 Z2750 56),Z7143,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z369,Z4759,Z369,Z369⟩,⟨Z1181,(R Z5520 u63 63),Z1181,Z1181⟩,⟨(R u56 Z2049 56),(R Z6580 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7400 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z518,Z4907,Z518,Z518⟩,⟨Z1369,(R Z5838 u48 48),Z1369,Z1369⟩,⟨Z2246,Z6757,Z2246,Z2246⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4011 u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z720 u80 80),(R (R (R Z5146 u32 32) u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),Z6198,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),(R Z6965 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,(R (R Z4462 u62 62) u126 126),Z289,Z289⟩,⟨Z1006,(R (R Z5341 u32 32) u84 84),Z1006,Z1006⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,⟨(R u56 Z2843 56),(R Z7191 u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z395,(R Z4790 u84 84),Z395,Z395⟩,⟨(R u56 Z1208 56),(R Z5587 u32 32),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2156,Z6624,Z2156,Z2156⟩,⟨Z3339,(R Z7436 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z548,(R (R (R Z4950 u62 62) u84 84) u126 126),Z548,Z548⟩,⟨Z1396,Z5978,Z1396,Z1396⟩,⟨(R u45 Z2303 45),(R Z6785 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3569,(R Z7674 u52 52),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7749,(R u1 Z13 1)⟩,⟨Z573,Z5036,Z573,Z573⟩,⟨Z1442,(R Z6042 u80 80),Z1442,Z1442⟩,⟨(R u45 Z2338 45),Z6829,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z158,(R Z4147 u32 32),Z158,Z158⟩,⟨(R Z799 u48 48),(R (R Z5198 u84 84) u100 100),(R Z799 u48 48),(R Z799 u48 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6272 u52 52),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2586 49),Z7061,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z332,(R (R Z4616 u62 62) u126 126),Z332,Z332⟩,⟨Z1124,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1124,Z1124⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7266 u52 52),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z471,(R Z4839 u100 100),Z471,Z471⟩,⟨(R u93 Z1287 93),(R (R Z5662 u32 32) u63 63),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z6716 u80 80),Z2198,Z2198⟩,⟨Z3417,(R Z7480 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,Z7809,(R u65 Z34 65)⟩,⟨Z595,(R Z5074 u84 84),Z595,Z595⟩,⟨(R u93 Z1485 93),Z6088,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6869 u52 52),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4220,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z928,(R Z5259 u32 32),Z928,Z928⟩,⟨(R Z1762 u100 100),(R Z6334 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7110,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z357,(R Z4735 u84 84),Z357,Z357⟩,⟨Z1148,(R (R (R Z5462 u32 32) u62 62) u126 126),Z1148,Z1148⟩,⟨(R u103 Z2021 103),Z6544,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7347 u52 52),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z499,(R (R Z4867 u63 63) u100 100),Z499,Z499⟩,⟨Z1347,(R (R (R Z5746 u32 32) u48 48) u63 63),Z1347,Z1347⟩,⟨Z2230,Z6741,Z2230,Z2230⟩,⟨Z3467,Z7568,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z5117 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z6148 u52 52),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6925,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z269,Z4334,Z269,Z269⟩,⟨(R Z985 u84 84),(R (R Z5316 u32 32) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1827,Z6412,Z1827,Z1827⟩,⟨(R (R Z2782 u120 120) u126 126),Z7156,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z373,(R Z4767 u63 63),Z373,Z373⟩,⟨Z1194,(R Z5531 u63 63),Z1194,Z1194⟩,⟨Z2071,Z6588,Z2071,Z2071⟩,⟨(R Z3260 u128 128),(R Z7412 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z533,(R Z4916 u48 48),Z533,Z533⟩,⟨Z1382,(R (R (R Z5862 u62 62) u63 63) u126 126),Z1382,Z1382⟩,⟨Z2257,(R Z6764 u80 80),Z2257,Z2257⟩,⟨Z3512,Z7633,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4042 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z729,(R (R (R Z5155 u62 62) u100 100) u126 126),Z729,Z729⟩,⟨(R u93 Z1591 93),Z6208,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2529 49),(R Z6986 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,(R Z4528 u32 32),Z294,Z294⟩,⟨(R u29 Z1044 29),(R (R Z5352 u32 32) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6458,Z1937,Z1937⟩,⟨(R u56 Z2850 56),(R (R Z7196 u52 52) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z402,(R (R Z4798 u63 63) u84 84),Z402,Z402⟩,⟨(R u56 Z1217 56),(R (R (R Z5606 u32 32) u62 62) u126 126),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2166,Z6644,Z2166,Z2166⟩,⟨Z3357,(R Z7441 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z556,(R Z4974 u48 48),Z556,Z556⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u109 Z2314 109),(R Z6790 u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3577,(R Z7691 u52 52),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7770 u52 52),(R u65 Z20 65)⟩,⟨Z578,(R (R (R Z5049 u48 48) u62 62) u126 126),Z578,Z578⟩,⟨(R (R Z1461 u84 84) u124 124),Z6056,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2360 109),Z6834,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z162,Z4156,Z162,Z162⟩,⟨(R u113 (R u65 Z866 65) 113),Z5213,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6298 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7071 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,(R (R Z4667 u62 62) u126 126),Z340,Z340⟩,⟨Z1133,(R Z5420 u32 32),Z1133,Z1133⟩,⟨Z1975,(R Z6512 u52 52),Z1975,Z1975⟩,⟨Z2999,(R Z7278 u52 52),Z2999,Z2999⟩⟩,⟨⟨Z481,(R (R Z4847 u62 62) u126 126),Z481,Z481⟩,⟨Z1307,(R (R Z5678 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2211,Z6722,Z2211,Z2211⟩,⟨Z3434,Z7507,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7821 u52 52),(R u1 Z38 1)⟩,⟨Z605,(R Z5079 u84 84),Z605,Z605⟩,⟨(R u93 Z1489 93),Z6118,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2472,(R Z6886 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4247 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z932 u84 84),(R (R Z5267 u32 32) u63 63),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1774,Z6350,Z1774,Z1774⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7129,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z361,(R Z4746 u48 48),Z361,Z361⟩,⟨Z1167,(R (R Z5479 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u103 Z2026 103),Z6552,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7371 u52 52),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z503,(R (R Z4887 u62 62) u126 126),Z503,Z503⟩,⟨Z1354,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1354,Z1354⟩,⟨Z2237,Z6746,Z2237,Z2237⟩,⟨Z3489,(R Z7582 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z692,Z5131,Z692,Z692⟩,⟨(R u93 Z1529 93),Z6164,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),(R Z6934 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,(R (R Z4364 u62 62) u126 126),Z276,Z276⟩,⟨Z991,(R (R (R Z5325 u62 62) u84 84) u126 126),Z991,Z991⟩,⟨Z1836,Z6422,Z1836,Z1836⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7161 u52 52),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z380,(R Z4773 u32 32),Z380,Z380⟩,⟨Z1198,(R Z5542 u100 100),Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z6604,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3318,(R Z7423 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z539,(R Z4926 u32 32),Z539,Z539⟩,⟨Z1386,Z5960,Z1386,Z1386⟩,⟨Z2272,Z6774,Z2272,Z2272⟩,⟨Z3536,(R Z7646 u52 52),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z747,(R (R Z5176 u62 62) u126 126),Z747,Z747⟩,⟨(R u93 Z1595 93),Z6218,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),Z7002,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,(R (R (R Z4547 u32 32) u62 62) u126 126),Z298,Z298⟩,⟨Z1091,(R (R (R Z5363 u32 32) u84 84) u100 100),Z1091,Z1091⟩,⟨Z1948,Z6468,Z1948,Z1948⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7221 u52 52),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z406,Z4806,Z406,Z406⟩,⟨Z1235,Z5618,Z1235,Z1235⟩,⟨Z2176,(R Z6658 u52 52),Z2176,Z2176⟩,⟨Z3375,(R Z7448 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z4986 u48 48),Z561,Z561⟩,⟨Z1412,Z6004,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6808,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3613,(R Z7718 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7782 u52 52),(R u65 Z24 65)⟩,⟨Z582,Z5058,Z582,Z582⟩,⟨(R u29 Z1468 29),Z6068,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z6845,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z166,(R (R Z4182 u62 62) u126 126),Z166,Z166⟩,⟨Z883,(R Z5230 u48 48),Z883,Z883⟩,⟨Z1734,(R Z6310 u80 80),Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R (R Z7076 u52 52) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4702 u48 48) u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1139,Z5434,Z1139,Z1139⟩,⟨(R u103 Z2007 103),Z6520,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z3042,(R Z7298 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z486,(R Z4852 u32 32),Z486,Z486⟩,⟨Z1328,(R (R (R Z5712 u32 32) u48 48) u100 100),Z1328,Z1328⟩,⟨Z2218,Z6726,Z2218,Z2218⟩,⟨Z3452,(R Z7525 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7834 u52 52),(R u1 Z42 1)⟩,⟨(R Z612 u80 80),(R Z5092 u100 100),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),Z6130,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6896,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z244,(R Z4258 u84 84),Z244,Z244⟩,⟨Z941,(R (R Z5296 u62 62) u126 126),Z941,Z941⟩,⟨(R u103 Z1808 103),(R Z6378 u52 52),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2713 113),Z7134,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z365,Z4753,Z365,Z365⟩,⟨Z1172,(R (R Z5497 u62 62) u126 126),Z1172,Z1172⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u60 Z3068 60),(R Z7385 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z509,(R (R (R Z4903 u62 62) u63 63) u126 126),Z509,Z509⟩,⟨Z1358,(R (R Z5800 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,⟨Z3498,(R Z7599 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3988 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z696,(R (R Z5138 u32 32) u100 100),Z696,Z696⟩,⟨(R u29 Z1564 29),Z6182,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R (R Z6940 u52 52) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z285,Z4396,Z285,Z285⟩,⟨Z997,(R Z5331 u84 84),Z997,Z997⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6428 u52 52),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7182 u52 52),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z386,(R Z4784 u84 84),Z386,Z386⟩,⟨Z1202,(R (R Z5575 u62 62) u126 126),Z1202,Z1202⟩,⟨Z2133,Z6614,Z2133,Z2133⟩,⟨Z3323,(R (R Z7428 u52 52) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z544,(R Z4939 u84 84),Z544,Z544⟩,⟨Z1391,Z5968,Z1391,Z1391⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6781 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3542,Z7664,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4095,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z772 u80 80),(R Z5182 u63 63),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1654 u128 128),Z6238,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2553 113),Z7011,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z321,(R Z4555 u100 100),Z321,Z321⟩,⟨Z1111,(R (R (R Z5372 u32 32) u63 63) u84 84),Z1111,Z1111⟩,⟨Z1957,Z6476,Z1957,Z1957⟩,⟨(R u113 Z2927 113),Z7241,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4815 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1250 u84 84) u120 120),(R (R Z5641 u62 62) u126 126),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2180,(R Z6666 u52 52),Z2180,Z2180⟩,⟨Z3384,(R Z7459 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z565,(R (R Z5000 u62 62) u126 126),Z565,Z565⟩,⟨(R u60 Z1422 60),Z6012,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),Z6818,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3635,Z7734,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z7743,(R u1 Z8 1)⟩,⟨Z570,(R (R Z5016 u48 48) u100 100),Z570,Z570⟩,⟨(R u60 Z1433 60),Z6030,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2328 109),(R Z6823 u52 52),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z148,Z4132,Z148,Z148⟩,⟨Z779,(R Z5194 u84 84),Z779,Z779⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,⟨(R u113 Z2558 113),(R Z7038 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z329,(R (R Z4587 u63 63) u100 100),Z329,Z329⟩,⟨Z1119,(R (R (R Z5388 u62 62) u84 84) u126 126),Z1119,Z1119⟩,⟨Z1967,Z6494,Z1967,Z1967⟩,⟨Z2946,Z7257,Z2946,Z2946⟩⟩,⟨⟨Z460,(R (R Z4836 u62 62) u126 126),Z460,Z460⟩,⟨(R u29 Z1255 29),(R Z5656 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z6704,Z2187,Z2187⟩,⟨Z3394,(R (R Z7475 u52 52) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7804 u52 52),(R u65 Z29 65)⟩,⟨Z591,(R Z5068 u48 48),Z591,Z591⟩,⟨(R u29 Z1477 29),(R Z6080 u52 52),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6858,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4211 u32 32),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z908,(R Z5253 u48 48),Z908,Z908⟩,⟨(R Z1759 u100 100),(R (R Z6326 u52 52) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2615 113),Z7095,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,(R (R (R Z4731 u62 62) u63 63) u126 126),Z354,Z354⟩,⟨Z1145,(R (R Z5454 u32 32) u100 100),Z1145,Z1145⟩,⟨(R u103 Z2015 103),Z6538,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z3048 u124 124),(R Z7304 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z496,(R Z4862 u100 100),Z496,Z496⟩,⟨Z1336,(R (R (R Z5741 u32 32) u62 62) u126 126),Z1336,Z1336⟩,⟨Z2224,Z6737,Z2224,Z2224⟩,⟨Z3463,(R Z7554 u52 52),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5108,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1498 93),Z6142,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z6910,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,(R (R (R Z4306 u62 62) u84 84) u126 126),Z263,Z263⟩,⟨Z980,(R (R (R Z5312 u62 62) u63 63) u126 126),Z980,Z980⟩,⟨Z1822,Z6406,Z1822,Z1822⟩,⟨Z2770,Z7145,Z2770,Z2770⟩⟩,⟨⟨Z370,Z4761,Z370,Z370⟩,⟨Z1184,(R Z5521 u32 32),Z1184,Z1184⟩,⟨(R u103 Z2058 103),Z6582,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7404 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z519,(R Z4910 u32 32),Z519,Z519⟩,⟨Z1370,(R (R (R Z5845 u48 48) u62 62) u126 126),Z1370,Z1370⟩,⟨(R u60 Z2250 60),(R Z6758 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3506,(R Z7618 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4012 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z721 u80 80),(R (R Z5147 u32 32) u63 63),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),Z6200,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6974,Z2522,Z2522⟩⟩,⟨⟨Z290,(R (R Z4463 u62 62) u126 126),Z290,Z290⟩,⟨(R Z1014 u52 52),(R Z5345 u84 84),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1925,Z6450,Z1925,Z1925⟩,⟨(R u56 Z2844 56),(R Z7193 u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z398,(R Z4792 u84 84),Z398,Z398⟩,⟨(R u56 Z1211 56),Z5589,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2158,(R Z6630 u52 52),Z2158,Z2158⟩,⟨Z3351,(R Z7437 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z550,Z4957,Z550,Z550⟩,⟨Z1402,Z5980,Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R Z6786 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3570,(R Z7675 u52 52),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R Z7754 u52 52),(R u1 Z15 1)⟩,⟨Z574,(R (R Z5040 u62 62) u126 126),Z574,Z574⟩,⟨Z1445,Z6046,Z1445,Z1445⟩,⟨(R u109 Z2356 109),Z6831,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z159,(R Z4148 u32 32),Z159,Z159⟩,⟨(R (R Z802 u32 32) u48 48),(R (R Z5203 u48 48) u84 84),(R (R Z802 u32 32) u48 48),(R (R Z802 u32 32) u48 48)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6274,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2587 49),Z7066,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4619 u63 63),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1125,(R (R Z5407 u63 63) u84 84),Z1125,Z1125⟩,⟨Z1972,Z6504,Z1972,Z1972⟩,⟨(R (R Z2995 u124 124) u126 126),Z7269,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z472,Z4842,Z472,Z472⟩,⟨(R u93 Z1292 93),(R Z5666 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6718,Z2199,Z2199⟩,⟨Z3422,(R Z7495 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7818 u52 52),Z35⟩,⟨Z599,(R Z5075 u84 84),Z599,Z599⟩,⟨(R u93 Z1486 93),Z6090,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6870 u52 52),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4227,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z929,(R Z5261 u32 32),Z929,Z929⟩,⟨Z1763,(R Z6336 u80 80),Z1763,Z1763⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7111,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z358,Z4738,Z358,Z358⟩,⟨Z1154,(R Z5464 u100 100),Z1154,Z1154⟩,⟨(R u103 Z2022 103),(R Z6546 u52 52),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z3055 60),(R Z7356 u52 52),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z500,(R (R Z4874 u62 62) u126 126),Z500,Z500⟩,⟨Z1348,(R (R (R (R Z5752 u32 32) u62 62) u63 63) u126 126),Z1348,Z1348⟩,⟨Z2231,(R Z6742 u52 52),Z2231,Z2231⟩,⟨Z3469,(R Z7572 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z5122 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z6150,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2509 113),Z6930,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z4336,Z270,Z270⟩,⟨(R Z986 u84 84),(R (R Z5317 u84 84) u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1829,Z6414,Z1829,Z1829⟩,⟨(R Z2783 u120 120),(R Z7158 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z377,(R Z4768 u84 84),Z377,Z377⟩,⟨Z1195,(R (R Z5532 u32 32) u100 100),Z1195,Z1195⟩,⟨(R (R Z2082 u100 100) u120 120),Z6592,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z3261 u128 128),(R Z7414 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z535,(R (R Z4919 u62 62) u126 126),Z535,Z535⟩,⟨Z1383,(R (R (R (R Z5868 u48 48) u62 62) u63 63) u126 126),Z1383,Z1383⟩,⟨(R u60 Z2258 60),Z6768,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3528,Z7636,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4043 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z742,(R (R Z5156 u63 63) u100 100),Z742,Z742⟩,⟨(R u93 Z1592 93),(R Z6210 u52 52),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z6992,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,(R (R Z4534 u32 32) u48 48),Z295,Z295⟩,⟨(R u93 Z1070 93),(R (R Z5353 u84 84) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,Z6460,Z1940,Z1940⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7197 u80 80),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4802 u32 32),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u56 Z1220 56),(R Z5608 u100 100),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2170,Z6648,Z2170,Z2170⟩,⟨Z3359,(R Z7444 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z557,(R (R Z4977 u62 62) u126 126),Z557,Z557⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z6800 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3585,(R Z7699 u52 52),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7771,(R u65 Z21 65)⟩,⟨Z579,(R (R Z5050 u48 48) u63 63),Z579,Z579⟩,⟨(R (R Z1463 u84 84) u124 124),Z6062,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2362 109),Z6837,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z163,Z4163,Z163,Z163⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5220 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6302 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7073 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4668 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1134,Z5424,Z1134,Z1134⟩,⟨Z1976,Z6514,Z1976,Z1976⟩,⟨(R u60 Z3009 60),(R Z7280 u52 52),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z482,(R Z4848 u63 63),Z482,Z482⟩,⟨Z1321,(R (R Z5696 u62 62) u126 126),Z1321,Z1321⟩,⟨Z2212,Z6723,Z2212,Z2212⟩,⟨Z3436,(R Z7516 u52 52),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7824,(R u1 Z39 1)⟩,⟨Z606,(R Z5081 u84 84),Z606,Z606⟩,⟨(R u93 Z1490 93),Z6122,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u128 128),Z6889,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4251 u63 63),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z933 u84 84),(R (R (R Z5275 u62 62) u100 100) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1787 u39 39),Z6354,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7130,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z362,(R (R Z4749 u62 62) u126 126),Z362,Z362⟩,⟨Z1169,(R Z5480 u63 63),Z1169,Z1169⟩,⟨(R u103 Z2027 103),Z6554,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u60 Z3062 60),(R Z7377 u52 52),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z504,(R (R Z4892 u62 62) u126 126),Z504,Z504⟩,⟨Z1355,(R (R Z5778 u63 63) u100 100),Z1355,Z1355⟩,⟨Z2238,Z6748,Z2238,Z2238⟩,⟨Z3491,Z7583,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z693,(R Z5133 u48 48),Z693,Z693⟩,⟨(R u93 Z1531 93),Z6170,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2513 113),(R Z6935 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,(R Z4368 u63 63),Z277,Z277⟩,⟨Z992,(R Z5328 u84 84),Z992,Z992⟩,⟨(R Z1839 u52 52),Z6424,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2787,(R Z7173 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z382,Z4775,Z382,Z382⟩,⟨Z1199,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1199,Z1199⟩,⟨(R u109 Z2116 109),(R Z6606 u52 52),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3319,(R Z7425 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z541,(R Z4932 u48 48),Z541,Z541⟩,⟨Z1388,Z5962,Z1388,Z1388⟩,⟨Z2275,Z6776,Z2275,Z2275⟩,⟨Z3538,(R Z7654 u52 52),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z748,(R Z5177 u63 63),Z748,Z748⟩,⟨Z1637,Z6222,Z1637,Z1637⟩,⟨(R u113 Z2550 113),(R Z7003 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,(R (R (R Z4548 u32 32) u62 62) u126 126),Z299,Z299⟩,⟨Z1095,(R (R Z5364 u32 32) u84 84),Z1095,Z1095⟩,⟨Z1951,(R Z6470 u52 52),Z1951,Z1951⟩,⟨(R u56 (R Z2863 u52 52) 56),Z7227,(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4808 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1241,(R (R Z5623 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2177,(R Z6660 u52 52),Z2177,Z2177⟩,⟨Z3376,(R Z7453 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z562,(R (R Z4989 u62 62) u126 126),Z562,Z562⟩,⟨Z1413,(R Z6006 u52 52),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6810,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3620,(R Z7720 u52 52),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7784 u52 52),(R u65 Z25 65)⟩,⟨Z583,Z5059,Z583,Z583⟩,⟨(R u29 Z1470 29),Z6070,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),(R Z6850 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z167,(R (R Z4183 u62 62) u126 126),Z167,Z167⟩,⟨Z894,(R (R Z5233 u62 62) u126 126),Z894,Z894⟩,⟨Z1735,(R Z6314 u80 80),Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z7077 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4703 u48 48) u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1140,Z5436,Z1140,Z1140⟩,⟨(R u103 Z2008 103),Z6524,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z3043,(R Z7299 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z488,(R (R Z4854 u32 32) u48 48),Z488,Z488⟩,⟨Z1329,(R (R (R (R Z5715 u32 32) u62 62) u100 100) u126 126),Z1329,Z1329⟩,⟨Z2219,(R Z6733 u80 80),Z2219,Z2219⟩,⟨Z3454,(R Z7533 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7835 u52 52),(R u1 Z43 1)⟩,⟨(R Z613 u80 80),Z5093,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1494 93),Z6132,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6902 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z247,(R Z4260 u84 84),Z247,Z247⟩,⟨Z959,(R Z5298 u48 48),Z959,Z959⟩,⟨(R u103 Z1809 103),(R Z6380 u52 52),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2720 113),Z7137,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,Z4755,Z366,Z366⟩,⟨Z1173,(R (R (R Z5501 u48 48) u62 62) u126 126),Z1173,Z1173⟩,⟨(R u56 Z2042 56),Z6574,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z7386 u52 52),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z510,Z4904,Z510,Z510⟩,⟨Z1359,(R (R Z5805 u62 62) u126 126),Z1359,Z1359⟩,⟨Z2242,Z6754,Z2242,Z2242⟩,⟨Z3500,(R Z7606 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z714,(R Z5139 u32 32),Z714,Z714⟩,⟨(R u29 Z1565 29),Z6186,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z6941 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z286,(R Z4402 u48 48),Z286,Z286⟩,⟨Z1000,(R Z5334 u84 84),Z1000,Z1000⟩,⟨(R u109 Z1906 109),Z6430,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2833 103),Z7183,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z389,(R Z4785 u84 84),Z389,Z389⟩,⟨Z1204,(R Z5576 u63 63),Z1204,Z1204⟩,⟨Z2136,Z6618,Z2136,Z2136⟩,⟨Z3325,(R Z7429 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z545,(R (R Z4941 u32 32) u84 84),Z545,Z545⟩,⟨Z1393,(R Z5970 u80 80),Z1393,Z1393⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6782 u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3547,(R Z7667 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,⟨(R Z773 u80 80),(R (R (R Z5185 u48 48) u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6242,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2554 113),(R Z7016 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4556 u100 100),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1114,(R (R Z5373 u84 84) u100 100),Z1114,Z1114⟩,⟨Z1961,Z6478,Z1961,Z1961⟩,⟨(R u113 Z2933 113),(R Z7242 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4819,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1251 u120 120),(R (R (R Z5645 u48 48) u62 62) u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2182,(R Z6668 u52 52),Z2182,Z2182⟩,⟨Z3385,(R (R Z7462 u52 52) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z566,(R (R Z5002 u32 32) u100 100),Z566,Z566⟩,⟨(R u60 Z1423 60),Z6014,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2323 109),Z6819,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3637,(R Z7735 u52 52),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26599 ok26599)
