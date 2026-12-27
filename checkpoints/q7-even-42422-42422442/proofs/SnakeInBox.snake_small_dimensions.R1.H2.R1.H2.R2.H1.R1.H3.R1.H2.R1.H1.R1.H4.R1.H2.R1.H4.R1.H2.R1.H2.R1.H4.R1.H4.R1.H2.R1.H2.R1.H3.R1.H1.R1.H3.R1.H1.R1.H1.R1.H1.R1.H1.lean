import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19928 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 7305577260705321746440) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 103916265447589) (lf 130857453863016) (lf 103916265447589) (lf 103916265447589)) (lf 1761367) (lf 140204310192311)) (node (node (lf 95667109314694) (lf 6789194529629104635916) (lf 95667109314694) (lf 95667109314694)) (lf 516157) (lf 1585320401457348688) (lf 3326245)) (node (node (lf 98967590576260) (lf 107762206408726) (lf 98967590576260) (lf 98967590576260)) (lf 125908377215173) (lf 62129722466349) (lf 3359103)) (node (node (lf 8707709976289488486564) (lf 8560181059691454447664) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112713566560397) (lf 132507057856689) (lf 131954818023496))) (node (node (node (lf 10000375941) (lf 7674593206973476683784) (lf 10000375941) (lf 10000375941)) (lf 93696104730989123407855654) (lf 9076798001593970114710) (lf 136905775554745)) (node (node (lf 99516339626131) (lf 82472901722126) (lf 99516339626131) (lf 99516339626131)) (lf 4094074925) (lf 15906709733) (lf 3473729)) (node (node (lf 3825524773) (lf 8781442902787499622436) (lf 3825524773) (lf 3825524773)) (lf 126457260597382) (lf 139104127590573) (lf 1409068)) (node (node (lf 131403519221927) (lf 108863999754296) (lf 131403519221927) (lf 131403519221927)) (lf 7449665551) (lf 2007157) (lf 116558702215196))) (node (node (node (lf 13356032135) (lf 8707691939896383438856) (lf 13356032135) (lf 13356032135)) (lf 105015642742935) (lf 8389402717) (lf 139104597409980)) (node (node (lf 100065692762246) (lf 6051207677487115059220) (lf 100065692762246) (lf 100065692762246)) (lf 4362592311) (lf 16040911047) (lf 3424597)) (node (node (lf 7046897713) (lf 8781695104366632828964) (lf 7046897713) (lf 7046897713)) (lf 128106595147973) (lf 140203907735783) (lf 100067101294636)) (node (node (lf 7583703087) (lf 134152767569976) (lf 7583703087) (lf 7583703087)) (lf 132506252353737) (lf 136905641074869) (lf 109963377180726))) (node (node (node (lf 42334217805837) (lf 114358336749576) (lf 42334217805837) (lf 42334217805837)) (lf 8120639543) (lf 14832738461) (lf 3416479)) (node (node (lf 10478164998020038557708) (lf 8560226080294565445652) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1441187619047702576) (lf 136904835899593) (lf 3375473)) (node (node (lf 90673421184014633310388236) (lf 114360350015526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 15772262603) (lf 62129856716849) (lf 136351522422836)) (node (node (lf 11289920813158069854226) (lf 130855172161606) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 12544200348022960848916) (lf 69826975162455) (lf 138555109113976)))) (node (node (node (node (lf 1138823) (lf 82472499068936) (lf 1138823) (lf 1138823)) (node (lf 134702591025301) (lf 135256305746036) (lf 134702591025301) (lf 134702591025301)) (lf 135804116164807) (lf 9150697582724241866934)) (node (node (lf 3422724115) (lf 101164465455116) (lf 3422724115) (lf 3422724115)) (lf 1414164371881738282) (lf 123709958095056) (lf 3359023)) (node (node (lf 1026919682631049348) (lf 1228822) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1026932878649892996) (lf 132507057873101) (lf 3506559)) (node (node (lf 8707709976289488437388) (lf 127555160834096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130306155323533) (lf 1085498367919587504) (lf 139651667968076))) (node (node (node (lf 13221666949) (lf 91268592222216) (lf 13221666949) (lf 13221666949)) (lf 101717107957927) (lf 680011) (lf 1121531563521933496)) (node (node (lf 117108525670533) (lf 91268994875406) (lf 117108525670533) (lf 117108525670533)) (lf 8389107757) (lf 16443613413) (lf 3227973)) (node (node (lf 3288653833) (lf 101166076067876) (lf 3288653833) (lf 3288653833)) (lf 44535120453701) (lf 9298240007368016167084) (lf 1572928)) (node (node (lf 131403384971431) (lf 108863999754296) (lf 131403384971431) (lf 131403384971431)) (lf 5436448841) (lf 68727329169461) (lf 139648446742556))) (node (node (node (lf 9195012228) (lf 7674728314962298044424) (lf 9195012228) (lf 9195012228)) (lf 7010591510958326464662) (lf 6241820701) (lf 2089087)) (node (node (lf 117659959222406) (lf 8559964871516177481748) (lf 117659959222406) (lf 117659959222406)) (lf 8523341879) (lf 15503777959) (lf 3359067)) (node (node (lf 11745468587) (lf 7674638259462424887334) (lf 11745468587) (lf 11745468587)) (lf 128106595147913) (lf 140203773452463) (lf 138550008840236)) (node (node (lf 62126769446957) (lf 114362363281476) (lf 62126769446957) (lf 62126769446957)) (lf 1080987069898653896) (lf 134705544077493) (lf 138550679928886))) (node (node (node (lf 95118293049477) (lf 8781695088973470040072) (lf 95118293049477) (lf 95118293049477)) (lf 8120639541) (lf 794719) (lf 3547567)) (node (node (lf 14832345229) (lf 1212436) (lf 14832345229) (lf 14832345229)) (lf 12953575601) (lf 1117020816129425608) (lf 3252619)) (node (node (lf 97318390292621) (lf 127554489745446) (lf 97318390292621) (lf 97318390292621)) (lf 1679437) (lf 13577312605488510992464) (lf 116560447045686)) (node (node (lf 12282388627) (lf 127557308317776) (lf 12282388627) (lf 12282388627)) (lf 134704470319301) (lf 136905775538359) (lf 8855337970971087274030)))) (node (node (node (node (lf 1089541) (lf 6789140484234552836104) (lf 1089541) (lf 1089541)) (lf 9002857885867424759972) (lf 122609976533143) (lf 66528440393785)) (node (node (lf 12013723795) (lf 114358605185036) (lf 12013723795) (lf 12013723795)) (lf 1564851) (lf 1990885) (lf 3522869)) (node (node (lf 127005875364007) (lf 6789149506826970382372) (lf 127005875364007) (lf 127005875364007)) (lf 5839069255) (lf 130307900154029) (lf 98966515908636)) (node (node (lf 61026049777679) (lf 1441840) (lf 61026049777679) (lf 61026049777679)) (lf 8117504253868195217548) (lf 1085497268139327664) (lf 139652204838996))) (node (node (node (lf 10134560903) (lf 96766150443016) (lf 10134560903) (lf 10134560903)) (lf 105015777091735) (lf 1810635) (lf 136905574121656)) (node (node (lf 954862087519248530) (lf 7674674275065304383502) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953559197) (lf 16443547813) (lf 3408201)) (node (node (lf 7046750217) (lf 101166076067876) (lf 7046750217) (lf 7046750217)) (lf 44535120453641) (lf 8523751535) (lf 1753174)) (node (node (lf 8781505959783715651726) (lf 114361557975096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7584096337) (lf 139104664576213) (lf 100067101294636))) (node (node (node (lf 1006739467) (lf 7674737322161552801800) (lf 1006739467) (lf 1006739467)) (lf 9076653869361651826838) (lf 15101305045) (lf 14093884494345342271550)) (node (node (lf 3825377289) (lf 101165002326036) (lf 3825377289) (lf 3825377289)) (lf 17114341567) (lf 8121098345) (lf 3408225)) (node (node (lf 15772016811) (lf 96768163708966) (lf 15772016811) (lf 15772016811)) (lf 128107132035209) (lf 1144046262788374702) (lf 112161863598126)) (node (node (lf 132504104607919) (lf 129755526299716) (lf 132504104607919) (lf 132504104607919)) (lf 16309199059) (lf 9150688575524852891828) (lf 138552156323916))) (node (node (node (lf 774704907278172292) (lf 78074720927756) (lf 774704907278172292) (lf 774704907278172292)) (lf 106115288719541) (lf 1040479) (lf 3424537)) (node (node (lf 1835164) (lf 91269531746326) (lf 1835164) (lf 1835164)) (lf 869299194305118384) (lf 15906726091) (lf 3187075)) (node (node (lf 103915728511141) (lf 135251071254566) (lf 103915728511141) (lf 103915728511141)) (lf 59928551661581) (lf 13577312604388730732592) (lf 139650191573046)) (node (node (lf 93089501971846011145191444) (lf 1704016) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 121510330671253) (lf 136905775440087) (lf 7822320306140008218676)))) (node (node (node (node (lf 9463472261) (lf 8781388844198808289288) (lf 9463472261) (lf 9463472261)) (lf 9002857885867424645268) (lf 999917328870719638) (lf 13872496543863466164280)) (node (node (lf 3557007381) (lf 1146892) (lf 3557007381) (lf 3557007381)) (lf 4362575925) (lf 133056612319460) (lf 3506491)) (node (node (lf 126455515504774) (lf 6789194542823244169252) (lf 126455515504774) (lf 126455515504774)) (lf 127007083520135) (lf 139104396091597) (lf 116558702215196)) (node (node (lf 97318524510351) (lf 134152230699056) (lf 97318524510351) (lf 97318524510351)) (lf 8707854109071898083468) (lf 16577880275) (lf 139654620758136))) (node (node (node (lf 11208351879) (lf 96766150443016) (lf 11208351879) (lf 11208351879)) (lf 135802102669463) (lf 122060556353738) (lf 1711436585662906428)) (node (node (lf 5838659591) (lf 130851414065166) (lf 5838659591) (lf 5838659591)) (lf 16980091061) (lf 16577798375) (lf 3359055)) (node (node (lf 3825508361) (lf 127554355527716) (lf 3825508361) (lf 3825508361)) (lf 57729259970569) (lf 8523735143) (lf 2064508)) (node (node (lf 3288719405) (lf 1507384) (lf 3288719405) (lf 3288719405)) (lf 12396716473473078755400) (lf 139104933028053) (lf 131953073193006))) (node (node (node (lf 11476787339) (lf 114358336749576) (lf 11476787339) (lf 11476787339)) (lf 4362543159) (lf 14832804045) (lf 140203706269886)) (node (node (lf 1286173) (lf 8560172037099036901396) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 132506789404873) (lf 3514795)) (node (node (lf 59926672416805) (lf 8781478932684030279718) (lf 59926672416805) (lf 59926672416805)) (lf 1044945627757707400) (lf 62129856946257) (lf 138550143057966)) (node (node (lf 131954281685166) (lf 114362497499206) (lf 131954281685166) (lf 131954281685166)) (lf 1089988771796639890) (lf 69827109511255) (lf 139652204838996))) (node (node (node (lf 918828892453707908) (lf 6493929530858903093260) (lf 918828892453707908) (lf 918828892453707908)) (lf 105565532897460) (lf 1843297) (lf 3473693)) (node (node (lf 10773348927599370608644) (lf 101165136543766) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 11953940565910847266820) (lf 1071986469458493610) (lf 3441021)) (node (node (lf 130304812916909) (lf 8560118009296671146032) (lf 130304812916909) (lf 130304812916909)) (lf 100344827939107644646129676) (lf 132507192074449) (lf 136352327729216)) (node (node (lf 134702591025331) (lf 1900648) (lf 134702591025331) (lf 134702591025331)) (lf 1098999269653364884) (lf 140204310421687) (lf 9150666030031676768320))))) (node (node (node (node (node (lf 1106053) (lf 7674512142180183867400) (lf 1106053) (lf 1106053)) (node (lf 103916265447573) (lf 134155988795496) (lf 103916265447573) (lf 103916265447573)) (lf 65426781003847) (lf 9372063017957968363734)) (node (node (lf 11678113930) (lf 96766418878476) (lf 11678113930) (lf 11678113930)) (lf 499755) (lf 193520556818512) (lf 3391789)) (node (node (lf 125356406571173) (lf 108861718052886) (lf 125356406571173) (lf 125356406571173)) (lf 125908377247941) (lf 68726792429613) (lf 3383707)) (node (node (lf 8707655931444491223180) (lf 114361021104176) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130305886871693) (lf 132507057660081) (lf 116561923440716))) (node (node (node (lf 11074117765) (lf 91268592222216) (lf 11074117765) (lf 11074117765)) (lf 93696104730989123407855638) (lf 778333) (lf 136905775456441)) (node (node (lf 117108525670547) (lf 7305649321597894688782) (lf 117108525670547) (lf 117108525670547)) (lf 4094074909) (lf 16443580645) (lf 3522881)) (node (node (lf 2617548809) (lf 96768029491236) (lf 2617548809) (lf 2617548809)) (lf 1035945575462789254) (lf 130307497500845) (lf 1425454)) (node (node (lf 105015240155279) (lf 8560181064089500958776) (lf 105015240155279) (lf 105015240155279)) (lf 12322920488879407054918) (lf 68727597867093) (lf 131951865233436))) (node (node (node (lf 7305658333200028598407) (lf 8781478916191355863048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 135802505322663) (lf 6510321693) (lf 139104597278908)) (node (node (lf 117657878806662) (lf 7305586274501646270484) (lf 117657878806662) (lf 117657878806662)) (lf 4362592303) (lf 16040911015) (lf 3539285)) (node (node (lf 7046832137) (lf 127554355527716) (lf 7046832137) (lf 7046832137)) (lf 110514274869385) (lf 132507192058031) (lf 105564659515436)) (node (node (lf 62126769446959) (lf 7674737355146901635140) (lf 62126769446959) (lf 62126769446959)) (lf 131955422757064) (lf 139104664461525) (lf 116560447045686))) (node (node (node (lf 95118293049483) (lf 127552476479496) (lf 95118293049483) (lf 95118293049483)) (lf 4362543157) (lf 16980353181) (lf 3449251)) (node (node (lf 10537312397) (lf 114359142055956) (lf 10537312397) (lf 10537312397)) (lf 1441187619047669808) (lf 136905372803273) (lf 3408241)) (node (node (lf 90673421238059478307651596) (lf 8560226090190170095654) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 13758980235) (lf 62129722695729) (lf 138550545711156)) (node (node (lf 12282405043) (lf 135253218738246) (lf 12282405043) (lf 12282405043)) (lf 12544308438262509879316) (lf 69826975031351) (lf 139654620758136)))) (node (node (node (node (lf 1204359) (lf 82472499068936) (lf 1204359) (lf 1204359)) (lf 103915996881045) (lf 118211661586583) (lf 9372063017957162926262)) (node (node (lf 10134659219) (lf 107761535320076) (lf 10134659219) (lf 10134659219)) (lf 1564861) (lf 1594336947366314084) (lf 3277107)) (node (node (lf 1368103) (lf 127553416003606) (lf 1368103) (lf 1368103)) (lf 1026937276696404100) (lf 132507057873069) (lf 3539327)) (node (node (lf 26941189316623) (lf 129754184122416) (lf 26941189316623) (lf 26941189316623)) (lf 130306960629957) (lf 8892402629997261095088) (lf 131955623329876))) (node (node (node (lf 13221798021) (lf 6789194527430081380360) (lf 13221798021) (lf 13221798021)) (lf 101717107957911) (lf 1558297154291384394) (lf 136905708437688)) (node (node (lf 117110136348821) (lf 8781397854696597929998) (lf 117110136348821) (lf 117110136348821)) (lf 8389107741) (lf 15906676933) (lf 3293509)) (node (node (lf 7046832167) (lf 8560118002699601379364) (lf 7046832167) (lf 7046832167)) (lf 57729259987013) (lf 8855504637150434525356) (lf 1638472)) (node (node (lf 7010555477762724118670) (lf 114361557975096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 6510223437) (lf 139104933028083) (lf 7379508363183486566428))) (node (node (node (lf 109960357789828) (lf 107761266884616) (lf 109960357789828) (lf 109960357789828)) (lf 9076653869361651925158) (lf 8389369933) (lf 1720444884563640414)) (node (node (lf 1543675913) (lf 90169885884436) (lf 1543675913) (lf 1543675913)) (lf 8523341871) (lf 9076870068535266164902) (lf 3440987)) (node (node (lf 11611234443) (lf 96768163708966) (lf 11611234443) (lf 11611234443)) (lf 128107132035269) (lf 1144046262788374758) (lf 139649520484396)) (node (node (lf 7583834161) (lf 8560226106682844512324) (lf 7583834161) (lf 7583834161)) (lf 1728595) (lf 9298276040563618513108) (lf 139650191573046))) (node (node (node (lf 112710479093893) (lf 127552476479496) (lf 112710479093893) (lf 112710479093893)) (lf 532537) (lf 8523620447) (lf 3383707)) (node (node (lf 990895282651824268) (lf 134150351650836) (lf 990895282651824268) (lf 990895282651824268)) (lf 12953559225) (lf 1117024664621465800) (lf 3424633)) (node (node (lf 95119232770189) (lf 130853024677926) (lf 95119232770189) (lf 95119232770189)) (lf 59928820162629) (lf 111225344864161882050265136) (lf 131953610063926)) (node (node (lf 16308953267) (lf 129756331606096) (lf 16308953267) (lf 16308953267)) (lf 117112149942421) (lf 140204444672231) (lf 9371846805035894243374)))) (node (node (node (node (lf 4630585349) (lf 90169080578056) (lf 4630585349) (lf 4630585349)) (lf 9002857885867424759956) (lf 135804653068439) (lf 66528440295481)) (node (node (lf 14161207443) (lf 8560226075896518934540) (lf 14161207443) (lf 14161207443)) (lf 1564843) (lf 1925351) (lf 3359031)) (node (node (lf 127005338427527) (lf 91270471270436) (lf 127005338427527) (lf 127005338427527)) (lf 12027736550504451858438) (lf 139104396091621) (lf 100066027552796)) (node (node (lf 91276186993368266130636814) (lf 8781695110963702595632) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 8707800064226900869260) (lf 16577896691) (lf 136355548954736))) (node (node (node (lf 11208302727) (lf 8560081958509419560968) (lf 11208302727) (lf 11208302727)) (lf 135802505339063) (lf 1827027) (lf 2072701)) (node (node (lf 954862087049461892) (lf 8781478919489890746382) (lf 954862087049461892) (lf 954862087049461892)) (lf 16980123837) (lf 15369543845) (lf 3391821)) (node (node (lf 3825606693) (lf 108862657576996) (lf 3825606693) (lf 3825606693)) (lf 57729259986953) (lf 69826572574767) (lf 1835104)) (node (node (lf 8781505959783715618958) (lf 127555697705016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53331750395977) (lf 139104664576181) (lf 116559775957036))) (node (node (node (lf 9597722763) (lf 108860778528776) (lf 9597722763) (lf 9597722763)) (lf 9076653868811560468630) (lf 15101305037) (lf 140204243271902)) (node (node (lf 1261038683465875464) (lf 7305793440084505690132) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 12819292335) (lf 7584161865) (lf 3440993)) (node (node (lf 1053937981860438154) (lf 7305739406784581795878) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1044949476249747652) (lf 1144046262788341934) (lf 116559910174766)) (node (node (lf 132504104607917) (lf 135253084520516) (lf 132504104607917) (lf 132504104607917)) (lf 14295916691) (lf 9298262528114529304756) (lf 131955623329876))) (node (node (node (lf 918820095354028164) (lf 5534689831825006821388) (lf 918820095354028164) (lf 918820095354028164)) (lf 136901614297269) (lf 15101321431) (lf 3375389)) (node (node (lf 15033958556) (lf 7305703369191469744150) (lf 15033958556) (lf 15033958556)) (lf 1613893) (lf 15906726059) (lf 3375485)) (node (node (lf 97318390243469) (lf 7305739412282139934768) (lf 97318390243469) (lf 97318390243469)) (lf 100344827939109294114947140) (lf 132507192107241) (lf 112163071557696)) (node (node (lf 93091568025198314593337364) (lf 8781695128555888640080) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 134704470204565) (lf 136905775440055) (lf 9150449851752004452406)))) (node (node (node (node (lf 10000343173) (lf 90169080578056) (lf 10000343173) (lf 10000343173)) (lf 1499191) (lf 1108007568553951382) (lf 1693419988264484920)) (node (node (lf 5704491029) (lf 130851279847436) (lf 5704491029) (lf 5704491029)) (lf 4362575917) (lf 7047258181) (lf 3522875)) (node (node (lf 126456052375686) (lf 96768029491236) (lf 126456052375686) (lf 126456052375686)) (lf 127008023044231) (lf 139104396091565) (lf 136349911810076)) (node (node (lf 131403519221931) (lf 107764488110136) (lf 131403519221931) (lf 131403519221931)) (lf 7449747527) (lf 16577880243) (lf 139654889193596))) (node (node (node (lf 13355835527) (lf 7305739390291907379208) (lf 13355835527) (lf 13355835527)) (lf 100617327796375) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 5838921751) (lf 135249460641806) (lf 5838921751) (lf 5838921751)) (lf 12684992669) (lf 15638257863) (lf 3244369)) (node (node (lf 7046897701) (lf 129753378816036) (lf 7046897701) (lf 7046897701)) (lf 57729796874249) (lf 8523735087) (lf 2080894)) (node (node (lf 35737416622125) (lf 8781695115361749106744) (lf 35737416622125) (lf 35737416622125)) (lf 123709085556937) (lf 139104933028021) (lf 139649654702126))) (node (node (node (lf 909820592747806859) (lf 8560226073697495678984) (lf 909820592747806859) (lf 909820592747806859)) (lf 4362543159) (lf 16980353237) (lf 1148553160883421374)) (node (node (lf 1279072873654419468) (lf 7674737328758622568468) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 11806208975238779568176) (lf 136904835915977) (lf 3539297)) (node (node (lf 59926672416781) (lf 101166210285606) (lf 59926672416781) (lf 59926672416781)) (lf 1044949476249747592) (lf 62129856946225) (lf 139649654702126)) (node (node (lf 131954281685164) (lf 8560226107782356140102) (lf 131954281685164) (lf 131954281685164)) (lf 1744981) (lf 69827109511223) (lf 136355548954736))) (node (node (node (lf 1215997189164187654) (lf 8559964867118130970636) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 136351858475188) (lf 1585320401457348688) (lf 3490077)) (node (node (lf 99517413499013) (lf 8781478923887937257494) (lf 99517413499013) (lf 99517413499013)) (lf 117111747322053) (lf 1941613) (lf 3473789)) (node (node (lf 130304007577741) (lf 8707691961886615994416) (lf 130304007577741) (lf 130304007577741)) (lf 114912724082885) (lf 132507192074417) (lf 138551351017536)) (node (node (lf 99517816152213) (lf 1949806) (lf 99517816152213) (lf 99517816152213)) (lf 1098995421161226388) (lf 135805995245751) (lf 9372026963314640552008))))) (node (node (node (node (node (lf 1138821) (lf 81372987424776) (lf 1138821) (lf 1138821)) (node (lf 101716973625493) (lf 135255500439656) (lf 101716973625493) (lf 101716973625493)) (lf 65426780905495) (lf 9372063017957968363702)) (node (node (lf 11678113926) (lf 101164465455116) (lf 11678113926) (lf 11678113926)) (lf 516147) (lf 193520556802128) (lf 3457325)) (node (node (lf 125355869642884) (lf 114359276273686) (lf 125355869642884) (lf 125355869642884)) (lf 1026937276964864197) (lf 68726792233005) (lf 3408255)) (node (node (lf 8707709976289488486540) (lf 8560226095687728234544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 130306155323589) (lf 132506789224625) (lf 131955086458956))) (node (node (node (lf 13221601413) (lf 8560036922513145774088) (lf 13221601413) (lf 13221601413)) (lf 93696104703966975552176150) (lf 761939) (lf 136905641238713)) (node (node (lf 117110136283283) (lf 8781388847497343172622) (lf 117110136283283) (lf 117110136283283)) (lf 8389107765) (lf 15638241477) (lf 3547567)) (node (node (lf 7046750245) (lf 7231952429390097743908) (lf 7046750245) (lf 7046750245)) (lf 126458200121478) (lf 139104127393965) (lf 1474612)) (node (node (lf 131404458762415) (lf 8707755016679445807160) (lf 131404458762415) (lf 131404458762415)) (lf 12322920488879407054862) (lf 68727597867061) (lf 136349911810076))) (node (node (node (lf 1122313) (lf 101164197019656) (lf 1122313) (lf 1122313)) (lf 135802505322647) (lf 6241820749) (lf 139104060407996)) (node (node (lf 117659959222418) (lf 7674521155976508391444) (lf 117659959222418) (lf 117659959222418)) (lf 8523358271) (lf 16577781959) (lf 3359063)) (node (node (lf 7046897673) (lf 6789194543922755797030) (lf 7046897673) (lf 7046897673)) (lf 128107132035271) (lf 140203907735727) (lf 109962706092076)) (node (node (lf 4362477613) (lf 108864805060676) (lf 4362477613) (lf 4362477613)) (lf 131956429430988) (lf 139104664461493) (lf 131953610063926))) (node (node (node (lf 112710479093899) (lf 129751499767816) (lf 112710479093899) (lf 112710479093899)) (lf 4362543157) (lf 1826911) (lf 3482023)) (node (node (lf 12684861589) (lf 127553281785876) (lf 12684861589) (lf 12684861589)) (lf 1441187618913452080) (lf 1117024664621465828) (lf 3457393)) (node (node (lf 90673421238059478307602444) (lf 8781587019075087368230) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15772246155) (lf 62129722499121) (lf 139650057355316)) (node (node (lf 12148170899) (lf 1622086) (lf 12148170899) (lf 12148170899)) (lf 12544308434414017740820) (lf 140204444672243) (lf 139654889193596)))) (node (node (node (node (lf 1204363) (lf 6125057697579801018376) (lf 1204363) (lf 1204363)) (lf 134702322458773) (lf 135804116164759) (lf 9372058511608756486326)) (node (node (lf 12013707411) (lf 7674737324360576057356) (lf 12013707411) (lf 12013707411)) (lf 1548467) (lf 1892581) (lf 3391797)) (node (node (lf 3691372583) (lf 135249997512726) (lf 3691372583) (lf 3691372583)) (lf 1026937276964839556) (lf 139104127639757) (lf 1277980)) (node (node (lf 61026184060967) (lf 130853695766576) (lf 61026184060967) (lf 61026184060967)) (lf 130305886822541) (lf 1085498367919390896) (lf 136353669906516))) (node (node (node (lf 4764852231) (lf 7305703361494888349704) (lf 4764852231) (lf 4764852231)) (lf 135802102669491) (lf 1827037) (lf 1121531563521933496)) (node (node (lf 810733704834072708) (lf 96766553096206) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559221) (lf 15906676901) (lf 3342661)) (node (node (lf 3825524745) (lf 8707691955289546227748) (lf 3825524745) (lf 3825524745)) (lf 40136939708425) (lf 9298226494919463764140) (lf 1671244)) (node (node (lf 8781505959783715651750) (lf 8560226100085774745656) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7583965261) (lf 136905641320661) (lf 7822320292945868685340))) (node (node (node (lf 13422895238) (lf 8560172030501967134728) (lf 13422895238) (lf 13422895238)) (lf 9076653869361651925142) (lf 6241755165) (lf 1720444884563509310)) (node (node (lf 3825393685) (lf 96766955749396) (lf 3825393685) (lf 3825393685)) (lf 12953575607) (lf 1908841) (lf 3318163)) (node (node (lf 15772000427) (lf 8560081975002093977638) (lf 15772000427) (lf 15772000427)) (lf 114912455598217) (lf 9372026984762366017710) (lf 100067235512366)) (node (node (lf 106114751783085) (lf 114362363281476) (lf 106114751783085) (lf 106114751783085)) (lf 5839167571) (lf 9298276040563618513076) (lf 117661166649416))) (node (node (node (lf 112711552835717) (lf 130851011411976) (lf 112711552835717) (lf 112711552835717)) (lf 8120705081) (lf 778327) (lf 3244303)) (node (node (lf 15101075613) (lf 90170020102166) (lf 15101075613) (lf 15101075613)) (lf 12953559217) (lf 1117024664621449416) (lf 3449251)) (node (node (lf 130303739125925) (lf 1359910) (lf 130303739125925) (lf 130303739125925)) (lf 44535388872717) (lf 13577312605488510795824) (lf 136351656640566)) (node (node (lf 1089971177462849682) (lf 130855843250256) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 134704470319253) (lf 140204444672215) (lf 7084369478396991160372)))) (node (node (node (node (lf 4630618117) (lf 8560027915313891016712) (lf 4630618117) (lf 4630618117)) (lf 9002839869819446395028) (lf 135804116066455) (lf 66528306077753)) (node (node (lf 945853788350218387) (lf 129751768203276) (lf 945853788350218387) (lf 945853788350218387)) (lf 1466539) (lf 1990887) (lf 3359035)) (node (node (lf 100067236438150) (lf 8560036937906308562980) (lf 100067236438150) (lf 100067236438150)) (lf 127008023060679) (lf 132507057823949) (lf 105563585773596)) (node (node (lf 91277957943850287122169894) (lf 127555160834096) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854109071898132620) (lf 16443662547) (lf 139654083887216))) (node (node (node (lf 13355786375) (lf 8707655911099364409352) (lf 13355786375) (lf 13355786375)) (lf 101717107859607) (lf 1827019) (lf 1711436585663037532)) (node (node (lf 954862087519248516) (lf 101164599672846) (lf 954862087519248516) (lf 954862087519248516)) (lf 12685058221) (lf 7986798663) (lf 3457357)) (node (node (lf 3288637449) (lf 8781541981979301953572) (lf 3288637449) (lf 3288637449)) (lf 57729796874309) (lf 7584210991) (lf 1966192)) (node (node (lf 8781505959233624260750) (lf 130854232637496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 62128917192781) (lf 134706483601589) (lf 136350985551916))) (node (node (node (lf 11476770955) (lf 8560181037701221892104) (lf 11476770955) (lf 11476770955)) (lf 1515577) (lf 16980386013) (lf 140204243271870)) (node (node (lf 153935386165268) (lf 7674728321559367811092) (lf 153935386165268) (lf 153935386165268)) (lf 17114325175) (lf 8121032777) (lf 3473761)) (node (node (lf 1417261) (lf 7674674288259443916838) (lf 1417261) (lf 1417261)) (lf 936859236700815496) (lf 1144045712696983726) (lf 131953073193006)) (node (node (lf 105564995961004) (lf 1605700) (lf 105564995961004) (lf 105564995961004)) (lf 16309215443) (lf 9298276040562678857908) (lf 136353669906516))) (node (node (node (lf 918828891447050372) (lf 81373255860236) (lf 918828891447050372) (lf 918828891447050372)) (lf 136902151184567) (lf 17114603743) (lf 3391773)) (node (node (lf 1835200) (lf 96767089967126) (lf 1835200) (lf 1835200)) (lf 46734412161093) (lf 16040943819) (lf 3391869)) (node (node (lf 130304007577765) (lf 7674674293757002055728) (lf 130304007577765) (lf 130304007577765)) (lf 100344237589254090412032012) (lf 132507192107217) (lf 116561118134336)) (node (node (lf 101716973740197) (lf 127557308317776) (lf 101716973740197) (lf 101716973740197)) (lf 1098999269653364932) (lf 136905775308983) (lf 9150666024534118629430)))) (node (node (node (node (lf 11074084997) (lf 6494001586253917896712) (lf 11074084997) (lf 11074084997)) (lf 65424767508531) (lf 1108003719927611542) (lf 1693419988130267192)) (node (node (lf 5704687637) (lf 5534689832924518449166) (lf 5704687637) (lf 5704687637)) (lf 4362575901) (lf 7315693637) (lf 3375425)) (node (node (lf 1035927981531652230) (lf 8560081973902582349860) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 126458200129735) (lf 132507057627309) (lf 138548935098396)) (node (node (lf 105015240155303) (lf 107764488110136) (lf 105015240155303) (lf 105015240155303)) (lf 5436399631) (lf 16309182643) (lf 94568469331996))) (node (node (node (lf 11208417415) (lf 7674674271766769500168) (lf 11208417415) (lf 11208417415)) (lf 135801968418983) (lf 6510321749) (lf 14020088509751603462204)) (node (node (lf 118209782145171) (lf 1163278) (lf 118209782145171) (lf 118209782145171)) (lf 16980091053) (lf 15638257831) (lf 3375445)) (node (node (lf 7046733833) (lf 135250937036836) (lf 7046733833) (lf 7046733833)) (lf 12101532530700077006856) (lf 140203907735787) (lf 95669054717996)) (node (node (lf 62125695688749) (lf 127555697705016) (lf 62125695688749) (lf 62125695688749)) (lf 132505178579145) (lf 136905641205973) (lf 105565196386356))) (node (node (node (lf 1155085) (lf 8707800026287440527368) (lf 1155085) (lf 1155085)) (lf 466999) (lf 14832803997) (lf 3162371)) (node (node (lf 1279072875734867988) (lf 108861583835156) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 11806208975238779568176) (lf 136905372803301) (lf 3260771)) (node (node (lf 59926403915789) (lf 108862791794726) (lf 59926403915789) (lf 59926403915789)) (lf 1044949476249731208) (lf 62129856913489) (lf 100067638165556)) (node (node (lf 1466419) (lf 114362497499206) (lf 1466419) (lf 1466419)) (lf 64327135158341) (lf 66528440148023) (lf 138554572243056))) (node (node (node (lf 95667109314694) (lf 6789140486433576091660) (lf 95667109314694) (lf 95667109314694)) (lf 136352328261814) (lf 1585320401457348688) (lf 3522845)) (node (node (lf 125906229502117) (lf 9076626829067826954262) (lf 125906229502117) (lf 125906229502117)) (lf 125907840344261) (lf 68727060930637) (lf 3506557)) (node (node (lf 130303739076749) (lf 8781478938181588418608) (lf 130303739076749) (lf 130303739076749)) (lf 130306155323595) (lf 132507191877809) (lf 139650862661696)) (node (node (lf 134702322573477) (lf 1998964) (lf 134702322573477) (lf 134702322573477)) (lf 9003002017000365523092) (lf 140204310323415) (lf 78074452492296))))) (node (node (node (node (node (lf 1204357) (lf 8559955857719852957704) (lf 1204357) (lf 1204357)) (node (lf 134702591025317) (lf 134156391448686) (lf 134702591025317) (lf 134702591025317)) (lf 12618104422856248672278) (lf 9372063017957968232630)) (node (node (lf 1543675923) (lf 8707691942095406694412) (lf 1543675923) (lf 1543675923)) (lf 417835) (lf 15101321425) (lf 3506477)) (node (node (lf 125356406513796) (lf 114359276273686) (lf 125356406513796) (lf 125356406513796)) (lf 954875284611965060) (lf 139104396091627) (lf 3441023)) (node (node (lf 8707709974640019669132) (lf 114361021104176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 114912724033677) (lf 1085498367919587536) (lf 138552156323916))) (node (node (node (lf 11074183301) (lf 8781397851398063046664) (lf 11074183301) (lf 11074183301)) (lf 93696104730989123407757334) (lf 778323) (lf 136905708437736)) (node (node (lf 99516339626117) (lf 7674593210272011567118) (lf 99516339626117) (lf 99516339626117)) (lf 4094009373) (lf 15638241445) (lf 3178821)) (node (node (lf 3825606695) (lf 7305739405685070168100) (lf 3825606695) (lf 3825606695)) (lf 1646665) (lf 9298240007368016167116) (lf 1490998)) (node (node (lf 131403519221903) (lf 8781541992974418231352) (lf 131403519221903) (lf 131403519221903)) (lf 1712209) (lf 66528305913909) (lf 138548935098396))) (node (node (node (lf 598025) (lf 7305793433487435923464) (lf 598025) (lf 598025)) (lf 135801968320663) (lf 8389369941) (lf 1139544861982818492)) (node (node (lf 963870385950048390) (lf 82473304375316) (lf 963870385950048390) (lf 963870385950048390)) (lf 4228309039) (lf 16577781927) (lf 3490135)) (node (node (lf 3154485291) (lf 7305703377987562766374) (lf 3154485291) (lf 3154485291)) (lf 114912455614601) (lf 140203773485231) (lf 116559775957036)) (node (node (lf 7583703085) (lf 8560181070686570725444) (lf 7583703085) (lf 7583703085)) (lf 131956429430984) (lf 139104664330421) (lf 136351656640566))) (node (node (node (lf 112711552835723) (lf 1114120) (lf 112711552835723) (lf 112711552835723)) (lf 466997) (lf 6510338135) (lf 3514795)) (node (node (lf 12684861581) (lf 130851816718356) (lf 12684861581) (lf 12684861581)) (lf 12953575609) (lf 1080992019110461640) (lf 3482023)) (node (node (lf 97318390292645) (lf 114360350015526) (lf 97318390292645) (lf 97318390292645)) (lf 128656552321162) (lf 62129454063665) (lf 105565330604086)) (node (node (lf 16308936883) (lf 127556637229126) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509764628) (lf 136905775538391) (lf 9150404810258172526636)))) (node (node (node (node (lf 80273610948740) (lf 6493992579054663139336) (lf 80273610948740) (lf 80273610948740)) (lf 6936804533563976614036) (lf 135804653068487) (lf 66528440393833)) (node (node (lf 14161191059) (lf 108861046964236) (lf 14161191059) (lf 14161191059)) (lf 1548459) (lf 1925349) (lf 3424565)) (node (node (lf 100617059360903) (lf 6494001601647080685604) (lf 100617059360903) (lf 100617059360903)) (lf 1630279) (lf 139104127639725) (lf 95667980976156)) (node (node (lf 61026184060943) (lf 135251742343216) (lf 61026184060943) (lf 61026184060943)) (lf 8707854109071898132676) (lf 1085498367650955440) (lf 138552693194836))) (node (node (node (lf 9597689991) (lf 7674638242969750470664) (lf 9597689991) (lf 9597689991)) (lf 105015777091751) (lf 1810643) (lf 136905708339384)) (node (node (lf 954848892909928580) (lf 7305739393590442262542) (lf 954848892909928580) (lf 954848892909928580)) (lf 12953559213) (lf 16443547845) (lf 3227975)) (node (node (lf 7046897703) (lf 8781478931584518651940) (lf 7046897703) (lf 7046897703)) (lf 57729796874311) (lf 1957999) (lf 1736788)) (node (node (lf 8781442908838841073806) (lf 8781587028970692018232) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 6510223433) (lf 136905641320629) (lf 98967589650476))) (node (node (node (lf 13422895236) (lf 107761266884616) (lf 13422895236) (lf 13422895236)) (lf 9076626847213796245654) (lf 8389369885) (lf 1720444884026638398)) (node (node (lf 3825393673) (lf 96766955749396) (lf 3825393673) (lf 3825393673)) (lf 12953575599) (lf 66528037642313) (lf 3375457)) (node (node (lf 11745452171) (lf 8781442903887011250214) (lf 11745452171) (lf 11745452171)) (lf 128106595131529) (lf 1080995317913796782) (lf 105564793733166)) (node (node (lf 132503030849709) (lf 127556503011396) (lf 132503030849709) (lf 132503030849709)) (lf 14430150867) (lf 9298276040563618382004) (lf 123158724870216))) (node (node (node (lf 112711552966797) (lf 135249057988616) (lf 112711552966797) (lf 112711552966797)) (lf 991289) (lf 8523604055) (lf 3408153)) (node (node (lf 1573020) (lf 6789149499130388987926) (lf 1573020) (lf 1573020)) (lf 12953526449) (lf 16040960235) (lf 3539321)) (node (node (lf 130303739125901) (lf 127554489745446) (lf 130303739125901) (lf 130303739125901)) (lf 59928820162573) (lf 13577312605488242360368) (lf 138550679928886)) (node (node (lf 1482805) (lf 135253889826896) (lf 1482805) (lf 1482805)) (lf 134705007206597) (lf 140204444672183) (lf 9150449850652492824628)))) (node (node (node (node (lf 4630814725) (lf 8707601867903835865096) (lf 4630814725) (lf 4630814725)) (lf 9002857884217955877012) (lf 1108007568553951430) (lf 1693419988264583224)) (node (node (lf 1220629) (lf 135249326424076) (lf 1220629) (lf 1220629)) (lf 104466222563498) (lf 1990891) (lf 3391803)) (node (node (lf 126456052433063) (lf 91270471270436) (lf 126456052433063) (lf 126456052433063)) (lf 118210990497927) (lf 132507057823917) (lf 109961632350236)) (node (node (lf 97318524510375) (lf 130853695766576) (lf 97318524510375) (lf 97318524510375)) (lf 8707854107422429315212) (lf 16443662515) (lf 138555109113976))) (node (node (node (lf 10134610055) (lf 8781442887394336833544) (lf 10134610055) (lf 10134610055)) (lf 135802102669479) (lf 1728715) (lf 1711436585663037500)) (node (node (lf 1237015) (lf 108861181181966) (lf 1237015) (lf 1237015)) (lf 12685058205) (lf 16040927463) (lf 3490125)) (node (node (lf 7046832165) (lf 114360215797796) (lf 7046832165) (lf 7046832165)) (lf 44535120437257) (lf 69826438324271) (lf 2031736)) (node (node (lf 1450033) (lf 135252279214136) (lf 1450033) (lf 1450033)) (lf 62128917192777) (lf 139104933028069) (lf 139649520484396))) (node (node (node (lf 13624254603) (lf 108860778528776) (lf 13624254603) (lf 13624254603)) (lf 3825655861) (lf 15101304989) (lf 140204243140798)) (node (node (lf 153935386148872) (lf 107762072190996) (lf 153935386148872) (lf 153935386148872)) (lf 17114325167) (lf 136905372803303) (lf 3490145)) (node (node (lf 26941055082509) (lf 8560118003799113007142) (lf 26941055082509) (lf 26941055082509)) (lf 8560226109437932765320) (lf 62129856946281) (lf 136351119769646)) (node (node (lf 131953275027628) (lf 127556503011396) (lf 131953275027628) (lf 131953275027628)) (lf 14430134419) (lf 2023543) (lf 138552693194836))) (node (node (node (lf 918828892453707914) (lf 6124994649384040972300) (lf 918828892453707914) (lf 918828892453707914)) (lf 136902151184565) (lf 17114587351) (lf 3440925)) (node (node (lf 3557138469) (lf 96767089967126) (lf 3557138469) (lf 3557138469)) (lf 11953940561512800755716) (lf 16040943787) (lf 3416479)) (node (node (lf 103915728511117) (lf 101166881374256) (lf 103915728511117) (lf 103915728511117)) (lf 100344827939109294114947084) (lf 132507192107185) (lf 131954281152576)) (node (node (lf 101716973740181) (lf 130855843250256) (lf 101716973740181) (lf 101716973740181)) (lf 990909030104334484) (lf 140204310421719) (lf 9298276005921082507318)))) (node (node (node (node (lf 13221568645) (lf 6789149491433807593480) (lf 13221568645) (lf 13221568645)) (lf 93694038668630720082395158) (lf 1108007568553853078) (lf 136905775554793)) (node (node (lf 46732801187861) (lf 81373390077966) (lf 46732801187861) (lf 46732801187861)) (lf 8389140541) (lf 6778560549) (lf 3408193)) (node (node (lf 3288653861) (lf 8707655926492527198244) (lf 3288653861) (lf 3288653861)) (lf 117661167575174) (lf 139104127590605) (lf 139648446742556)) (node (node (lf 97318524477583) (lf 7674737348549831868472) (lf 97318524477583) (lf 97318524477583)) (lf 7449747471) (lf 1108019665060905138) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 8560117987306438590472) (lf 13355901063) (lf 13355901063)) (lf 135801968418967) (lf 6510321741) (lf 139104597410012)) (node (node (lf 118209782145159) (lf 134149948997646) (lf 118209782145159) (lf 118209782145159)) (lf 16980091037) (lf 16577847527) (lf 3391829)) (node (node (lf 3825606665) (lf 1343524) (lf 3825606665) (lf 3825606665)) (lf 114912455614661) (lf 132507192090799) (lf 98967589650476)) (node (node (lf 4362477615) (lf 130854232637496) (lf 4362477615) (lf 4362477615)) (lf 132506252353741) (lf 136905641205941) (lf 131953475846196))) (node (node (node (lf 42333143932939) (lf 8781587002582412951560) (lf 42333143932939) (lf 42333143932939)) (lf 8120639543) (lf 16980353229) (lf 3350935)) (node (node (lf 1279072875734867980) (lf 114359142055956) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1441187619047702584) (lf 132506789388489) (lf 3285391)) (node (node (lf 90673421238059478307651620) (lf 108862791794726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 630859) (lf 62129856913457) (lf 116560312827956)) (node (node (lf 3691421747) (lf 127556637229126) (lf 3691421747) (lf 3691421747)) (lf 12544308438262509879364) (lf 69826975260759) (lf 139654083887216))) (node (node (node (lf 9597698182) (lf 90169349013516) (lf 9597698182) (lf 9597698182)) (lf 136352328261812) (lf 193520556818524) (lf 3309861)) (node (node (lf 125905692565637) (lf 101165136543766) (lf 125905692565637) (lf 125905692565637)) (lf 112713432342661) (lf 68727060930605) (lf 3539325)) (node (node (lf 6936768500368374268044) (lf 108863462883376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 130305886871749) (lf 132507057856721) (lf 112163608428616)) (node (node (lf 134702322573461) (lf 2015350) (lf 134702322573461) (lf 134702322573461)) (lf 1098999269653250196) (lf 140204310323383) (lf 7231790284410349322248))))))
set_option maxRecDepth 524288 in
private def p19928 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90e25082428d772a9c55146a588de2aaa33ec6a50cf91ade36c86d68d6b1b6435b46b38dce1ad2347c6ed0d1d197637b865c8d331bdc359468b8e061a2a349c7030d25078636f81e08d2f1ba435d40018de20002245c6dd091510ae365842a8d171b2421542898d320a2232ec6970511078634581e0800319740004b5989820c725abc03116312a1e01e8a868aa70aac2a94247807a091a599c4c516652be601e8af895630b54558411d80820472515c45f14552d5614a829304952d4e1e78416831300cc0cf81188307060c147818896a300340384b4f89820c825a6c4ef0a4d2d2e0198048848b09140604b49806201225a3c1d903b628561698a14968b00cc5814b4386c60e525a0c229052d298602480050101091e1238a60944f289c0244b3f898e045a59ec6d10d7f1bdc35f4b3b943e0b6a1f8c17b03b50fae1f883ea967311442444b37846a291259ac03b06492bde57b86be9607131c5814a5189e210e2207c04114a110262078408966700fc20a8322952711ac5494b31963e139a597c2d901dd1a56381869505112cb617781da965701bc0574b298b26180a593c4a109de15cc2954b25892e153a591c4bb06920c821ffc5f5049d0fee1fd842f07fd2c862fa841c8d5f006c024466d8cda1aba58fc48f0a9d2c7625c84e4963710dc21a8416963300640244b17851e06aa58ac23901892c4e104827e83ef080c0fb82969623038c0774409881210e2587c0e3004201ca586c5e50931090e2c084e4847b08f4121829696170d042734b09845608c414b4b0789760d0425284e8960b13bc2954b03846e046a580c4ef0a9d2bfe2b984b70a9d2bf62b98a6495f7054414b4af9897a2a1a57bc6f70da211f257ac17702d20a5a579c6070c1212fc5514af1886a0e3a577c4bf0c1a125c2aa441f8c0a151c24c441d883a10cc20f4a638082298a576c3cf08352b262c984af0931094601080e31591093e127829104a12bae2e581e70b9d19b6374866c95d3001c00180c095cf000c0614ae5892a067c01c811895c700ec19042198bda17bc062421584320a3410a4a4580822912064c2d50cad0316064800b01892b862f783ee95bf008c08047ef84de09ac3f745d5811602b22e7c5d50922173a56ec3bb08a60e62342c6e70d092b6e259810887d70fac21c4ad980a601c256bc593095e173256ac233045a0a5a569c2d304912b4604580c28a9b123c2a64acf811602ca566c0ab0425182e02980748c0f181c24a860a95430b3c550469b85121a9434d4acb830206240a580729593014c0394ac787a2167a562c05300fd2b0e0a5800e8c2b18544db4ac183c60a5a55fc4c309312af655e87630b461d7a55ec5a50b4e1e3a55dc14903551b0637686c08deb12dc27246618dea1984368847e8dd71be430b86638cc61baa31bc29f0c6d2ae6018804a8937126c19a82f6956f153c2cac149052d01f62ca843880b3052402c807c956b171c3214079811602ba03bc077000a01e2559c45905f60e42558c4770c02195a557c4e3077a1642556c5c30b621262555c5d90c952aa615485050c752a9e16884750cae12fc1598455154b191427780b0954711d454e4aa1829207340d84a9f889613f43714a9d85a2196205ac45f0c8902c632186450b2612a424c404f8162001c05a404d809e000c0264a9b80520c1a54cc00d001601fa54bc4f506cd2a3601f8a8c952b179432b84330b3d2a4e2408a918c9e2a3e33d86ce8ce31bb43384a8d882a2952545c4a506092a2625384e6950f08d408d43ef85aa19521f4c3e907de10e2542c4bd02312a0e25184e4950303d422b80ee94ff07ac14b4a7d868a29ee25d832294f3078c1254a77805202ca53ac3cf08710e2e255838b0619102e205843894e712cc015830894e316140ec4a6f89760c82340c08d052d197e32f868094db06740cb829694d70c941ac4a69898213240d64a6780fe00340604a6589de152a531c4c906412986263811a94bf02440604a5d8116030252dc0a90146003a52cc1490361295e22c83f694ab13141924a538d8e1202528c4c906490476264811c949f114c1dd8390949b14bc2b64a4b879e0ff235cc7030d7129262c985ca8d23114c1c846698cd21a42523c45505721912522c4c902351b1638186c48d9b19d436846838dee1a0a363c69d0da11aae36c86c68cff1aac366867e94870abc5174a418d1e1bb433b4a3f8b4a0a9431c46e18dc215b251ec68f0dda1be251dc4bf0a9513b60a481ac89d713ac24684ec9473125424b854a8e031234247854a8dcb0b9437e46e18e021c0c37046658cca1b9251bc67b0de528d623885310c95288e1518a229467094c518c295036928be0a48184945b0d8c21c4a2b857a14943234a2989a215ba513c00500fd289601b807e9447113c2d286389443283c16f4a1f8d3e19d637b86748d1b1bdc3464a1d879a0f8a50dc3cd080d284e0fa8a129433025c2d083f8942f130401f8320942b078c509c149056a0a5a508c44f01b9283e34e869e8cd719ac36284068aa7113c31c4551895e0c2a042c5510926154a041c0830012021216ec70b05ba1a8e33486a28d131c0c3444a0d879e0fe2371c56d0c761b8c34ec6f70de919ee38187008ccf1c04381869c85cb199c33d42e388d21202140c2e505020b8a242c361071d120e24284230905282e12d82c105c5) (ReplayFast.packedGroup 6 0x2e2e0158b8a988f0acc6234c5988c63162555c34f15551b5e02086d695b700ac56d4c69889a31a265bc0a901d531f60f180ab18f9301e155844f0cea1a7406e8c070aa532d6223809b055603725f5c46f17d532ce2f485f318cd032623a80c89963114c1df8488995f02ac656c5c107f132ae01781ae951f119c221847e8c9b11fc547864c980716ec3204053835a06c40298c0299530a7c5f84ca7889e037a652c5250169328e16b85450ca92c362f58b0c844f12a463a4225844e0a141124ca1811a2eea5bcc02916f1327e05d87c6993b000c1904c9b85f60d7264cc0391589325e04e809b0e213256529863a991f008c6474c938056321a648c581097a2bfa647c4ad02fa041258ec623163932362c084a10a55322e2c084a11741322625f854e990f05d461d4bad89622eb25c6c4a71719069e0d3808285ef1a5c17b4c85889e0aac31d4b9d80822e7257fc4a109cd1d162778afe8e2f1dfc38b80610e89320e2d5859e990316ac3214c7f8c4a139263ec273042531ee030873c98f3125c2964c778052175263ac4ef157d31ce2dc864298e309d40774c6f892614b2636c57907852ad622d82b9156931ae2648041172531a603080de98cf142428a849898cb12ac25483f498c70afc2318c590c8a16ac62e44f589ea10e2630c44317f1317e0a781b098bb144c283849897cf16cc2e28498850711ac1418a8f08fd276e24a848d0ba1275e1ae835509760c92141c2c917cd059603580ea82c3059414181609397272c42d832d13b5273619b833510d5213e4e6884f0676275a62dc45d0b72316230ec26f0c39316615f8642952f2a5c21c4c3188c630c262bc4970ba5315616b8c538bda06ce23b8656835f06cc14981ae98a315146254c4f96aa06b2626c47518970b5c32c4c498cce1932623c4550c8931162208a3e812b0f5c04a4c4385661912620c42f083530fe01c81148df301840b146c18d821be230ec4d10c3930f623b8a9c987712b40824c07812e301a61cc44b0c7530de2cd8bc68e0f185c383864c986712b408140e198661b940704c35896212b43234be788d62f9a619c505089618f2618c2bf0c892aa62258aa8985f15145704c2d86be0dda615c5bb0c852c162548b048d831b041f14c29821e2b4a285c5170a161262607c46f181d309e162864c982311c46084bef8dfe2fba612c2a50b5218e2611c6ab080d300615e8c00936713444d94c218a66193a60fc43507292f86223861717c218e260eca0f0c75306e22a864286e70d7c1b94c0188aa300260cc4af0611305e2618116982b048c4a64c138cfa1b0a377c6a30ddd3046298864e981f17643264c0d82fe302e256810698130f3c20c4c078b42084a110c10d04410e961af83a4980b025c10a4c038072003a370c5330dc118d627e86349803146c32246e18dc2193a5ffc4bf0c052ff6262831c97f714ec3274bf98132037251eca3d03e52fde10b829503012fd61e783f497e70a4c0c04bf1888e168c31c4be988e22fa25f7c5a30aa52c9657984bf16491c1e331870697db0b3c0d84beb8bc619325f4c2c917cf176c3264be58e022f8e25b84e697c3198c37c40d38cde034a5efc37717bb1acc33c46ab8d561c225edc4b102052f6637c86630c392f5e1b3843897ab1414554806117a71bec35983768cdf19d43374bd187f20fd45e7c0290dd12f3601381009797129c0814bc9807e0c7a585c4a516152f1e04681ec975f2ebc14b4bc5806e030a5e1c4750cad2f0601d8b4e977f12545924bbd804604125d5c4b317552eee2cb81ec972712cc0158b929773046450a811a976f009c258820d020d2ed60128306882310441924bb3896600ac1864a9780ae2a5a5d8c1ed0922041a5d7c4f702a52eb61038106975700ac18549418052250256cc0e315b12ea61028106974f00fc5374ba5893e0bda571c4bb15c52e8e1b084f8974312ec2734b9f83c60932571c34515c52e76264811888571b042154b9b8962041a5ccc42d08352e5e2538104972b28dc3274b93823604640838a1502092e462598106971f0a4c0c24b8d8b0a139a5c5c4b302092e260b98104964700d4591401d803a040249ec01d00910e6600680b287270e4c218839891db24f44764b878b5612620b7c16f09e601525c2c2cd05e124862b3855d12412e0e0f1820e97030d4c00f8b4a96ff131c08c4b7d82a212625bdc23501892de61f9830c96ef124c2934b7589ee015602a81528dcf12fc3734b738b820fd25b8c7010de92dbe25b84a10ae613925b6c4a109c92dae13e8b4704fd2da60bd858696cf15ec37a4b65894612e430f84e48def00c437b4b6385aa0a5a5b0c47901e12d7e22a863e96bb11e407a4b5b89820c9237bc6f700911f3622883f68937114c1c740a5814a025200ac01509351f063e680bb0f812ae614582529557007c553c4a5061113a625c862309d1299e00f8035009524f6202893c946712e430f8b288dbb1b74495891102562462354c3f7086e0e4234bc6970d5125061f98550926b00d418f48a586c6016a451c2d314651c0e0188ab90def001c06146f18ace15844a0449b86da126a376c6310b2618ba374c4ab06111b7e36f88a3073e24d2373ca390c051b7e1ce839b11491b7636e891d024e245236ec12f0282243a36cc4c302311b5e2648322883f12fc20f46cb806e299a364c02f0091)) (q (ReplayFast.packedGroup 6 0x1abc00d800b0165381e1598ddf859a377a702c2b318e5380e013817e947b28f46fe4e018bce17c42854dff813a2872664c51d199137f6152863c83e7025c0f94dfb84ae07ca1ccc005073137e603480ea994b0af46524c81857a32026fbc2bd052d37be22c83971bde0e526fac17f09de12b42934081801a002c0404df38bda2bb26f8c4f5191137be17d83c68447095c11143fd88b210e41c083fc948329045fc468f854602643478bf88b3b16741eb81ec9bdb146c6db86409bd7025c0f84de983d6092a6f3c2d309d936861628da0920f218447180cb120d379600680729ba7165c6e94d9788de365a6f1c2a518713786542862e9bbf09d41784c7388b631ca6eec3d10c19376622f8dd89bb70acc3214dd98a3e375e2db863e970f117c05a86430a1a147c5c34dd58b7218fa6e9c45b0ba135fe6bf86769ba308ec0d54dcf829228bc6e6c1810046372e25381069b9307ac2d68ac696ab065c5aa4dc7827a25e26e2c4a309ca12542e64dc3894e060a6e0ca57086e2aca6dfc44f17f136f61518449013e03725c8c02b17211a3e33b868f03e134f60e88d3c9b771bf41728bf89b73001c00580488b7b16f424c4d57889e0aac6ab8ca09b6f06140c08023173533461628c108a8f151c6684db5800602ba6d9c0e31af536c6004800300e92e961938ba497b313445ec8bf099eb12fc67a800e905304bc4144bd98b462f626d7c31506b536b60a78065114936ae03a80ea980b16846024da9894e128c10a4da7879e295e17d8a569b4b312c32a8477098e18226d1c03d035d3686665864e9b3f06b40a7807e923311dc32d488192f624640ae88809b3b0adc66a80ab1af532660d88c990359366e1078d79020936660178ac49b2f178c3284cbf83c616fc2d78cbe9b2b0f3c6c9c45905f60fd26c8c4a109ca14a624985289b1f0b3c15682f09b1b06c40d58d8b8986046a6c4c2b9185529d622c8a749b0f2c6400c800900e1059623082b702c936163578b1901d5360e1eb84389b030a6c1704d7f8ce20352566c5c1159935f62e08d7788ba35da6bdcd79177a083a6bcc20f0962084a6bbc0ab141935d610884ad19f91a16271862e82c71a140b14d73858a0b826b8c5ef049935be27186309adb283c1704d6b89ee0a5a5f7c09b17dd35a616882f09acb04ec4a64d578cfa355a406c81f101a04ec4124d358a3630c250fca1f05bd19be33780d6982b11246b2490f9632006469a480f901e247460a8832901f203c098813d121d359e224829d1acb026c06e4d63805e00cc0d54bf397e60bc20fac83912a2048c491416d856a07d40b6480f901e049440e4d61859e07341784d49897a1392302c4b91a9218126afc13f028604a44ab4a11855628426aec4d70c5d33fe1ea85e70b5e33fa6adc86b026e206a6acc4ef19b1214619588509a8720a441c812b10d523de02e8d42919f20e446780cb11ed3476155844f1a39355e37f863c82db05b414b4d5580620302661c45d1985354e27286f5097219525f7c2ab142219f45f7456f899e15ba6a8c3d90871353e4de8d4d9a8a04bc096886a9a970b2c6074d4989221392069c2ab01a628426a3c1fb052d35164ad88290272245a6a1c2e51941029e15a80fb014e083a530c02f14c135064dc8909019e219a69fc1e30bde092a02cc03700b134f616782f09a77305c59f86549a7306c40d584c31a6f00cc08d4d35801201ca66fc83919be2542699c46f184134c65748b489973145c65c4cd588ba335208ecb3f023a045401e841c9a5f0a5410b4d2d853e18e2695c5bb18b134a628d8c029a4f12fc3064cbd856a32f41074d258a3a060a691c293030d348628c80b497f711c45fd4ccb99961c2a68fc1cf02920b5c2a28ca319da131c2764d1d8c761b946504d1b885a307a68cc14d052d345e15a80fd0b7e0842667c06f199d345634e863a952f113c1558a9701b92f862d18be082cb029c0b24a978dca154a342c6850cf103a6074806f152d344e01e81189a23172c1094d0f8142029c0074d0d8b42185a685ca1f05c1342622c8cda959b0adc5664d0789de060258fc48d163d341605d80d4965700845954d0385fa3382680c295051e084267fc1e70b3d33f61088213004e041267dc2c105c133e60f2800e995700cc6554ccf88c203aa2ffc5ff199d33de6708003003e0c941ad4ced835a33b40d84cf5829e06d22fcc2d70bfe17e46784cf3804a0d72678cb7d052d33be0118b9699db00e408d4ceb943e0a02674c4e30b1d339e0f3829699cb1244246860899b30ad466c4ce3804a0c322ccc599093133861ae8353006a0c9266fc0330229284e0a482b5142605fa66ec2870329336e17d838e99b3060466bc1f5052d335605580ea99a70ad4230806f01d608140c14cd18a921262667c5f9093133360a68ba299971a8c16f4cc9857601bc0c24cc78a8e2e8a662c14d09f12e260118b8899870ad4055806f01d530e627e8c38998309ac1404cbf89321ad4088824a997b0a540c34cbb8306061c0a481d88d6b17a42f984988d0f1ad43434cb9856a073c07e8149030132be29f8543093131f62e08c7c98430b2c6104ca788ba32ba63fc4bd18fd2fe61518bf898d30a9c6344beb85922faa601c2b9180532861558ca6974b005c5d24c25888e3092585c4bb161510462608410848712f412141ff83fe32825bcc4af16f1) (q (ReplayFast.packedGroup 6 0x26f2307c60f0c29184e4e08a090c26280a66cccd905e115b62b68482939b27344274ebf85660bc255dc1cd1575231e06888c69d770a7c61c4c15855a3aea3bfc1e31b350ece1d983b50efd212619988488cdf305404d866e9d7b0b645ae4a5394a628fa75dc27705e135fe05d8d7e9d3b09c474e4bd3875a0d7c5e94eb98a3230c275bc2bd0a361902609cdbd18260f8a132c26505bd30b61d68c2c9d6b116c759c51b18853ac615f80ea970b09c45c24eaf855a3aba6c4c45f1b1135c60f182d51ae13abe0f1827104253ab60f18271059a0922663c4e30b212596165819091570b5466348a791560e841cd88a6915725941ce88aa9d57311c0774ea988aa32a623a8488948707345214a37946e32a24b4c137023e25a24c7c98f12fd3a9e239841895770b3c55d4ea588aa3a8e23984889d43055c44a4e9f88ee10e274ec2ad1ad13a6e243843890a30ce44284e959d2a2842554caa918d12f1e1568bc69d3319942b44e97838228a274ac6e51909173631285cc99e700646794e93897e15dc580498f931e101447a4b4186a21614275422f845e2d02295c48d092614aa748c2a909fe110431d4c1987ee30641fc40f38c8a30c422a80f28dc307043704e8f88aa376a510c2ab14423212746c34312693a2e01a893c88570f342158a1c9753009c5d447fb8a6a14ec3fd47eb95322f123f4c7eb0a621fa224ecbab07762eca17bc36b093a0bdc1dc4e89877e01dc44c487f82b221fa743c4af1cb52f1e13b8d3c95230ed427e8a9083f707ec5e34dd1852a37426bfc09b1afe3052742c533152530ae15c845518553a0e04d8a110d9b1b345474e8185a2195a73ece7d13c939fe43389e5066227c26a2c86701a223a240dcd45025a048440d4e7d90ce0cb44ea4e7b86c20e5273cc34f009939de0b98b8a9ceb05cc67740f9802e03e2665c3a1137d3126162846f189230fa613cccb184d39ce31189b89ce30a2c1468b330dae0922737c121104139b61e389f0886f10dc21883f49cd711441fa8e69886612221d9c78107661e1271bc2ad1c6e0bc2733c13f0272247a732c45907e91dfe1db877e9cc7129c2708623009a26e449f813910cd36d60058db497e70abc5f94bf588a22fd2730c45315e2122272fc2b30c812bde21e846715ee287272ec45701d5396e2288a0c98cb3194528ca510a4d36060e48d809cb31bac696456d8ada395e33286d49cab14646ea4e5385663482728c2d70ca9393e25d831c9c9b14345d14e4b88ce11fa360cc250b521b02708c2a301b934fe01c8a8499f30b2c3264cc784e634fa64ac2bd1c2131fe0a88cc697f70b2c5fd4c7d856e31f2630c4a318fd2fbe1518c60882300fc2084a918882325250fc2b71a1e33e410b4813853a287a0fac81303e9252e5f787d8915317d420b419188d62a4423f418d84222504107418b831622a445c818d1159062e0c581911295392615486389c8f050409f813310293916145824c9a2b0a7c68a4e43898a183250fca1f01bd2526417812312913906257830c9c7f11ac39d4aa98dca2aa271ec03d15a138ee004800300e12d8e1c68b629c67091c20b4963827a048c4b149cf939e212c7198862904738b4431812b104538e621b843107f107160e2874a9c6f0a4414582109c6b003400380749ae7047c09a882099ab118c3234b7f80722dfa48dc2b719a9207e409891a814b0f4c05245b583ce16d240ec81f1039273e6b989cf065a277a719c32b10a535ce19983391389246e4bb88310272246a61fc29f1ae52dfe61f8b7f173d1e0e21f843d0f05389671287209c6320bc09689489c5f128c25382109c5b04a40a189689adb12941854d5f858a35b26a7c2b917ce191a326c46b0c99207e6af8d4f0256050440f4d4f9abe2094093883e98f3124463c4d4d8a2614641864913856e33e468782129027244c411811f1025244e09a812912250796390870d18d21cb2052c1e5014931be2468c6e841b29cc1064d2f8e42071439445b58b6a2b1a106c3f7041a0fd2671cc650a592fde15a8bf699af12ac1824b638956338a565c20119ad24460f18b62901b353c6a68911024a04f44064911902204c4488493992722b2c092813d10452b2e4098131122524e649c8863024625a24a6c4af0b9520765658945129a051440e4acb959620cc097882a959704c4096897892d7129c2518acb030606040108d2e8fa3110421f87d0837706ec4b54e2b99f20a5a710ca0f050125ae710874e8317063c0c5896a832306444c64e29892a12342e54d6d853e35b46964e278e4606fc394488399520a7c51041bb8e4206ec391415d9106057448d4e2595521ce2711c977106203444664d119af23442710c1b90e8516f62d685bc9bab116c6ea4b0598b22c146184e1f895214aa70ec0f7038e248a6d5c45b155a190a2a6c6f5096e15320f9c5a103e508a614b822903552b6e25084a90c510e3e56d8109095a0e3a5d7c00d000e36aa513c00d03d22eba048c23f012100be0178a269c372e6c08384ad0c813866002800300fd385e2538d529c2b11dc32c45998b3210e2709c1ed052d384629085b70c8133765ed8c330c7d097e16882b31aa6128c2508640812302442cd81ec8443043412f8cdd0441383e25485d2999f0aec6674e0d8262254265bc45d057601a465b4a5f807a297a705c12510b5365e1648d969c13) (ReplayFast.packedGroup 6 0x1b1e5f886c71ccd3c060a482d70a8a073c65184ed1932166c263850b0dd52f6e0808bdb1e013cde0518a56926303dc70e82ef12613cd60e98dde9e672a9475f84169e630acc6d54f2f89be164231fc45b155a18fa796c5c11d5d0de61bc86789e5717c42f38498958f116c321863f051a147c28685ff07de2b1c2a34f298a7a10c2793c46f1b413c9625c8f239e3e139250ccd651862130415f8d65170e318c2778a189e43307477b8e1f05ae13042a7406b80ca01ac0074f1f894612845f74f1d886e0e420e4c4ff039117f66188c590a0e2ab42a085fc8b8f118c1e785c701560fe278dc5411ac93b8e2208ee3147d13c615f846309e2336c0148b79061a12ac5f74f19839a184a78bc5a301c13c562398aec9e270c7418f848d00060c22788c30917e93c3618e8bfd1e193c3e2288489086616e46ea8e6b179e0fe2786c541170901f622b847318b230c42548507183a2e142a08c5d17ce01f402b83670732336a54fc1c3053e0eb429a8a9e86f31acc1bc4449857e112276dc0d901dd380e71d89d69b6f394c69082bf01dd342e01a8b188aa716842a94bbd88a63b6a54bc4fd19090f9e1568ac087cb0f9421283e692d3038c70180b28c2325a430849bd923602ac15b8d9d02d6083a4b7c1e3177a085a435c9bd10d604b44b748f782920a340f481810dd6008c00746a98292073c6db455388b22a5c2a980970dfa23dc35446c189c60ef41ae4427984a1b0437e84270d6e399a323c4550c8d00860108de5015d037e68580de9da30b44159845f1da13a660138dca94630a4451847f19d321bea3d6c121127d1eae3d58099013a1eb23d5c7ab01361fc2015c02b17593c2e23983248dc713fc3714f09821a23c2371c3b108821b8a4e6c92f1086048c4ac484f909e27344fa833910c1206e40d895b1262048c4224f07824225ba782c9bd12b604944984f0388e632c260fc451183d0b8627e844b058a0b82780cb8b1dff009c1fd4e33948a38ca77ec2b3170d3bee60b8b3f0ca530462c784ef0b210b761628c1103960b72120c24104760a5a04ac1e901293be62598ba89c4317a40f5824c99ab116c2dc8dd50a26141c3218627051a135c56384988dd7073c51745a5888216943758a3e97df0afc66a40c7800e000c06341c985520724710863a8d9b1b345f74cbf84e632fa4bdc45912f52d8e2308b6281c3113407045cd89461732428c33510a137461488dd09d4711447514d7180362d226b0c2af1ac1255e1668956870709cc6b840f9893e03e202bc38300ad33362888ccc8407080c072804e84530b4c1144221858e088267ac4c719e936ce15b8db29b4b0b5c6d24cbf85a632fa682c2611a093bde23b8c1d0cad3bd623b82b305a23b422cfc1eb0b3d3b467688a9c9de70afc515852500de333c5db8cba9de30b446294eef82923322776c44b1a2a1a7a775c2d7052d28861628a209dd30b4c1294c419882122204fc3cd013d3b9e23a8cb09dcb11d46284ee38d8e392a770c5dd0c2d3b7e4338909019623a2327c46b0c9d1bbe30b86ef05013b761df85909d630adc72e4dbb923603ba66dc4631d6125ee1de8cda925b04344774887925a25ec0ab88868c7b113c6dd863c91b70f0467442238bc6088a469c0bb121109961628265184920064008edd11b60cdc4694edd865a0cc446a480190021ffc19488029db70eec2444c1f87821222499c45519620efc28c8c1e91db23b44994ed998b23a3c07742658dfe1a8c1324df388ee37ca3c0c28b0491088e0ef82228863141c2188659085a10d4322828f09f110c614582930c8a10c427c43ef8bfe0fba2fec5fd1c3d0e961d683a4875f0ebc1d88780952711045494c75836231d40d54ed787561cb2039c009000601ca76ac1e3185110a61ba842907c139360a88e4c9da7128c5244ed1954a195a767c4671ccd30762fe85f709310b8614f8c1d05c13b3614b85970c853a0623a8e8098ef0fe463b83f49c3f11dc3294a1988c630c462c8ec51c3d284633a869d1422286431c4c138572190a224c47508aa195c5528658813f112404f8c129d9712e42cd84989d9311d40424ec7875a2a7a762c2bd19023254322850f8a1e1262552c4bf15493b0e2f780c89d8300ec18f4ebf89de130424c4e8589c6189a733c43d08fd2d8e17f806b07212d4e2398b528c131824488860289e300945b1830d095e191a02bc4f100ae0d9a305c17b0c1535ce190849306cd0fc62c083f09acb11dc2f686529abf357c45c839d13c1357e1cd839f116d2526220846b12912b660108ad88d83111c3604d37803e0c1a573c5a11abd204e25e8d368ff7113c40947e98ff61fa24f5c48d0c052466168891881c30aac03080e093a313ac25c888b9cc6139a0b0c0f702c10dc60038ae686df164c6f4436b93a20dbc448836b11150dbe1b78371139127464f5889506da2742132c29904c92e1623a8652941314c44fd46dd859a1b724abc27114f1247e2358c2090830b2c742483585a23afa40bc2cf039a13b236ec271173d185630a891f125a04fc40b46158c2a210409a897a8c2b399c0998834823f1b7430a8133026e047c4ab46158c2a04846b24a0385a219524e0c133126d2526330863a908f0cbc19d8846928b24dc6b98948904b04d408f8137104918564a2812512f1184e1568b848c23250c09589168c1f184c3078a050c22)))) (q (q (ReplayFast.packedGroup 6 0x1e147c94f979bd21e1442049fd8bee173c4fe4f93908210fc3964de98f0638143e848418e6a1c8c420873a8bf717ec6f44ef78be2132a514ccaf193228a24a1c143026a250a70dc0f11753333c0378ba89c2f05246b181491f2e3e626e9c53d1f4d370e55889190262385c40d4cd982623e8440d40cb819623fa1e4c65707921962320cf93130d0946128890681ff0abc0ba816719b2310c320829701fe03ec6e94cd982ea059c66c8e1a96032c042724cd99f4a19025fbc2af19b125ae15782d11ad214f477b8dc3094e128c13d8bf701c625aa6accd31083906ce157808505a20bc40d9827b029a35627d3c2d11ded3de62608abe9a0f053468341b3810a32240d948f7821e0a5c0f5811111ed2d9620e84c716ca3de2783cb650839370e2508dc296030c5425c841c95e310b4578495596022552515c52514562edc0c14e6f86b60d5425286f4819f033c4824e31973a04747c5841c983b05040a2882e80970f3c60e80bd0095307600f801b07ed255660e854e817b00c401a8c08812b320407180bd01292546574807312a9184630889509bcb123c0834dcd9b9a06123b0c5ad023d19a63b08e31027e19a24adc86b0c6125566f280c092a325444ca8125124521ae1a9886b06b516b631785ad0c61165e4aa893683fb165c0fe85d292ab256c41e812312a9256e09c8e6e911717c4445486b803e3902414cf051e0e04bc09d8916826321ac41488450262256a7d2c1fd052d3e8e6ca8ccd0b793e8674c81671a8d259e49b89b10242259a7cfcd4513713e764b687ad13713c1e78389429cff39fc3f44f9b839a05241578c0d14853e6649e817e96ef12345bb4ba19742107219fccb708ba0f3c18b8315067e0fd41fb85bd01460d927b1c4e306b60c5455f4f59879e138c5a48049006a107470086211ec6164255fc58f182215524bbc99110ce04a44b648f5919a25dc06688f48cd3049c41045ad89623caa1b7c2cf055e2a8455d8f5914721c0457d8abe817f17d41b7862b0c5e32dc2d68f711a3207a41b280bf062e2c821b2c14d001e0d943344f59859e05246c68aa100163d625d4c17f1f2a2ea21b7c5f506dd3e5e6b18b189f2b0614256817e86df18ac31784a30ba612541b78d131c413e4e4b3812910c137ee09689668b3b167414b4669801e320402d447d83be02646fd41f1813a11f40f886690db5285e2de8a1696e70f3c5b94f9186a6007c1ad4f8f88ee31427c6c58f0b1a135c2854f8b817e02f464b4f898b7e13743184f8785820b0c3a64f8595d201e27bdc479156d3dae26284b906b5387e1e78417007e2bb250bc5ed0c4e138c50b4d4f88be353a6f9c601049d285e1e784770bda37cc70f8a17082d1e3655e8f7b0f190ece23c83b29dd70a7c14e871c91c726c447180d110c1325e7b58067001d1d7e64b871901321d7a3c2c3b107561e12736c35b06aa12941864c1d829a0612131c1491dd5096613182590eb91d8641e8955025225d22fbc7970f1a109c3b043c98bee0f240f68d1918392ade1d78e6c87931234248848f03da2ada1d9c3c9076627c27c1cc890cb13e0605f80bd001d3dfe0f68495023530963978c250e493df615d82971a3205242aa49fd957a27f25ccc42f17313dee3cb85a90ec1094e0f182528a47148c28884989ef32b241ac4f6b9ed6003a021c04d00853dde220843d0f1d0e5e60583969eeb0d8c52d4f739b96272e5c88358905320a443543e38b460f8a3f4c0850fd227da4e1c627041218ba424c9cb10a221244e14f7189b6138424c4427813a109a5cdcb9117360fd27b7cd7308713db624685d29ed72b0c4524bc194c62f042764f698036336a7b3c0b3001e018c66d4bd7801a0f5c5eb4f65800a02cc66d4ef38a723bca640c0631901174629085d09caf07a46fb4a298292073c0bf421f821a087a48ccc17167e246223dc44108d214d423d8e571451294e52987389ec70d341fa4961825e25827b0c22f14fe32bc0d64f5f8bfe328a7aec00b000602ca586cb0d0a82280a065c0cb11a107fe23181fe9eb7075c7034ee9995e163275bc1111dd133ae6758d6699e30eec17d83549147228c0888cf09baf043c45146a9857a146c3548eb6886315142188c51085a328c2f585e5192a31746eb40df853a037a64acb0d1ca13206034800e83ff320416b82bf1a56325462c8c310b5616dc295854719e22b840ff81ed1c6a336a64ac2bf18b237645c385ab1eb5320664a8ec519023d6e2a385eb1ca13cde2f2854687a70f4c79b450f8a42143a7acca3903d9274631589d10c613d5e0398ac49c2728e4709439797220e5a414c145105105c60b38171052d3d56026880c9ea711c46d04f51804e041a0fdc0ef057601bc667829703f6061a333c66717f53d3e1e08ca896a32d440614aaf83a62aba79ac2af1e6937f622385a91bf93d360e98d689e970f046634f4988a60eec6544f478a3a01bc68d4eef86a6131467046c19c2e27e2325c2fb0d8114e60e78eee896b14e432584b5074534960378d2486eb0fec02e82f306e91b8e15486e28b4b09a42d24f4599ce182265ecb190d5e32f2548c2a515213d0e0e98c149e8301bc5214aaf8a3a2aba2b8c4d10ae13cfe6d6800e9e7b1b7471e895691ef142c47b4f3b88c63aca2b7c5eb17090ede1db856e9e730abc48882710bfe03f46804bf184fe093a330c661147d) (ReplayFast.packedGroup 6 0x1c3403087208e9b38fc3a6459d8a8616723acc74d090611ac1da87de8eab37ac66d41f1854203dc133815f050e07c2295c463186214ac0d9474d887e11fa371c2670fdd15c60e385708dc305247ca8f608d5314d40de86e28cb3360c007416398d201840b1464188c63bd2307c2a90d8d116e39683ab08b517ee13a868488b7116c02984830bef1b4434e8e248b7f301c3d440cb819621122d6c2ef1035167626c858e88b73b5c22d873b0e4610fc23584810a4f1b3c258c67b17f511f663d870e88f71c7c030874a88bb14c43dd445b96ba3bd42318b6088630aec5d443e7911613aa151c2a308f9082e1058d4683ff10c40ff43c989262c321d9c29513790dbe16683e683db0b240f6423b8476297a19fc34314cd0a0e30f8ed284a307346c7422385961b820f6c0bb044506561308ee0831f063c6b24193832a0e7c0c941b385722f9c321418f9e3614f450b418b839633020c0c14b029a0d9a0b6ca731dfd04260df8cc081ff33fc2df849881fb0424013802319b5016600c8f6880a711e45ae805900a602f60e682af059e0bc40a48e1a80a72d7402c81cd055e05240298f8f017a3cd43098ded01fd02f602c805316ba073415782cf05e2052405e8cb91596339c51440bd81fa016405e8b5c81fb01640298b5d178e03f43658a991c323e6c562803b02da380420e416d859e07340a482af03022ec414b40fd80b2014c5ae8bc70d5237a415781cd059e0bc40a48aa1157636342a180090016000c0b68f9b085a119458782971776283407e405396ba016423c81cd055e0b3c178814900a6385c1e28785045e1902029cb5d00b211e40e682af059e0bc40a483c50f0a014c365818b1596385c128817e83172d740c5805880a72d7402c847900a60f140e682af059e0bc40a48aa11576130c0c58acb17ee339c70b8b6f148a341c24c84ab06ae0eca0c5c053017b073415782cf04f60bc2029c1cd055e0b3c17881491de209dc1b78a991c3202f47cd80530e0228e427781ed1bee149a0b6c2cf04ee16745438a450831059e0a488f681ff38fc3e887370e4a3b5c52940bd859e07340a482af1486384c64c405996ba016405e8eb503a611e407f861302ce062c1e78477153a03c4074891a82cf35f407840ff96ba016405e8eb501fe059c234816c81ff11e40788b5d017a03fc02c818f1de2074c65b845d09c6020c0d98f590ec2379441441b389c63d8c19f85ac831f2d7402c81d301fe01344bb418b8e72110409e873a82db11fc368869d0239059e2208738823b1cdc3928c450e7102f605e8b5d00b211e40788f3b023903f623f86d10d3a03f209ec73705061c9a08ecf771c7e11fc367867b0e4604665fd873a81fb309439c40bd80b22d7423b8a9d1ba6145c55881d3055e35a47788479017a09ec07e80f11a4a25ac30840bd88ee2ac477d405996ba016465280bd08b63bd47c940bd80b232943c280bd0f060474558884080b3020c5ae80bd00b204745ce80ff1562046404284791f26365466680f1196e2d2c7c58b64823311e4275804d075e0f1c3f4811793ba218419989f481ff2e7408e8b210bea09d401e8de080b32d741578f7700b203fc55882cd022e0bc40db84690e4611fc367867b0e6a247c39c8799076211ea08bc08505de09c42e785f7157a266450380830e46063c45f40ff96ba01647bb80bd167e246408b876b1c5212f407f860f0eae042e299879881ff02f408b84bd16ba2464085847905de0b9c13d80f11f261c8c66981c102da337c4ca80bf827a248a02cc0bd16ba0abc08c8167059a377c2fa80bf007234fc02c80fe817f059c2fa8b5d059a046477880bd055e11e407889651f2e02fc0b28e3082cf047405e411996ba02f413a811c80b32dfc02c824081ff2b9408c8f6d0c5102f65ae8167017a03fc6528f9305a206ca07fc0bd16ba0abc1e480ff02ce02f45ae82e7036602142fd84b114c2062c3aa8a090eb512c61e789cb14ae36541048bb71b8a24e20d9c477156206cc32c43c985e20b44042808305d3062c39140ff82ce02f47bb8b5d13fa264430981b3187a27ec3c985310ed502f60b3847916ba0ba417780bd194a03fc1e2878512cd02f623c816716ba0ba43a682ef055e12c402683c90eb205d40b9893d017a10d46f78f928eb30f3c4148b41069e0d244b3878514ae39946b88f06879336e423b8ab10cae196405e83c91d2624f465e44b196ba370c258474d82ce2d741778f7b0e9a1d647ce896d137224f40978031160227e23acc86712da04b44dc474d93fa25b44dc80fd0f59059e5ae8ef102ce1d347028a2a8e9b2d747788085055e377c4bb8a6103161d543a6875b0eb20b241d885311525272e23c83c50f0a19022fdc479009a0ebc1e386408b5b272c49c416796ba3bc40b38ca51f2d059e5ae8ef1010a0bbc17481670962013477b8fa31f2d12c65ae82af08f2206c0988cd9094e12c46d383c50f0a21846fd89b0896311e41d783c709ce12ec73f416796ba3bc404282ef05d20abc0b3804d096213841a8834903fa33347b88f2b0bf635620fec78513e1059e5ae82af103604c466c8167094e0a5c0fe862b1a8a39ca258c631105216b425881fd1a3128ae23c80f114561e143c188409457333c0378a2a9def0c5426d8ef692cb3ddc1d788408f271d6c0e087948a6714cc4b2476b8ed61e5414187929f27)) (q (ReplayFast.packedGroup 6 0x3fc24c84dd0c4d0ec622084430f4d0e0e1d8873484830e0c45585df0481153e16a854f0ca91b6e729811c8573175c315411f85723482065cd450195007608f801d10391a561d8853508d2399c36a86651d2d0a1e143821e8adb137c68141bd876214d40de856c8bbb0f34203c0bb0bba101a335c0bb0bba19ac3674537877a3cba0fec1fd09ee0dba293ca8d0c5d140e220852683c317642f1876c81bb3bbc31340898596051c1538443151e064467c89490d9e1b4436d85370bc6140c34a867503c2022406e48a58296229247dc5e91b9123be47d8c1711dd26761468ab8933300a4184496b807e030a4b3cbbf163e174a45cc4a918ae14b2355c9e111720e744f646358c6a1aac6cb45d5897e1262063c0c70ba91a6e00180ac8b87335c34d45218a42170c5f7463588de18d23c0c28d0f01058e153816292cb09c40f18e2f09ca352425c89568deb3c7c37a492d879e3a7a48fc3cf18ed17fe2ff8ac70a1a147c2d8854707dd18fe0a88a3a8bff31fc563863f0b8615241f7449385ae37642498b87051a17fc2a38e4d093117fe2d58a948927124c2a48c9488c7143428f85fe81fb0afc2318c3501f9037e22680de9233276c5414913875a0dca47bc41d17323afc32248f38a8e312a1f1c3cd07c522fe1628a37181d17ae2a28ca30bd633b2445c31111e508a60e98149059e0abc3708f5704510c3e16484710746365c328830f0e62175c20b488988a20fe2420c4dd0a2e16423f7c2ab14211fa65408ca88f0713ec5ef45fd8b6631722b7c5410add01f62fe807c8a031134280806118d22f7461641f99d1e311c25482b308aa0b3c0e681491ac237dc76680ed03f231d47ab8e191f351a6e5d981868c9b05241698e568bf32674444836d136117862f68b84884b08fc2fc43c59862144c69a84631e520afc16a8425078a1e0a212cf290366123421245df84e217bc6ef8ae116aa13dc0fe44258a820fba1dac46b0592178c1da84250c990ed65f580bb0769149e2938e4a823b047439645bb9a5216ea0f0c2cb19f21a6c2ef85e103c11f461558505028e058a3ddc2af1e99186e393861b0e451eb62bd862e8f0b343c075478387de15045138dab18ba29fc5ba8f6502a509360f182d50bde09cc651824c8c6b02ec2f18a1a8c37097449645f7849607a406145bb857216ec601827303c635d2261c5a91bfd0f167948f5f0a26191208ecebd02390ad62a28ae11a3d07f6644854f0986255a0b0c271170504765ae816103fa04740f887ad056a2d841e285c5818a14ae484843f81761c9a1e2cc590b8a30c415689110c2613cc295857707dd07f608e8b6116ba058421f81f108f21cc415a81fd1862118c6ed84a90b4207c41e28c3108c6376c25483c918c50f16794873108ce11fc36986630da21afc39b8725032a1eec393872f07de150479842b5887e119c2fb847e83ff04d449f411d823a07fc15a8728843f0b1c10f42b582c207c421f82b50e62031439a846708fe1b4c331872701760f1439b85dd04c2134430d43c584ee097447f42b58e620b440628d1f056907fe394811d02c20abc1e287ad16c2098c0ff86350f061cd20ffc1cd03fe09ec41a4783887e119c23f86d10d3a1c946f187388c6b0abc78043c5823a05840f8873105a2031415ac7230e4e34ec05d8f08823b1ca408e82b502c209c43d68f4d16c2029c2d083c5087e119c23f86d10d3a1cd431a8738814f0b5415a81e3052e052c68c8271014e3ce448986dd007a29e208ec11d04ce1c921e2c4790fa104763c1872908f2047479a8275078a1e144d8411d887e07c4398846708fe1b4434e8479023a1f4669a81fd878a07f23c1c1f10f051eee2d38dfe8f0710fc398846708fe1b4433a870d17f21c92245c14f0f0507860f0848a8f5b07c439847598d0202ca0b0cb5d02c21cea10fc25d043d05860b08b608c2f1f0c04e8af682c307c421f816108d611fc3988c590b421b4c33186d10d7e1d6439b85d904de185a3accd2b18b61c946ff872e876b178c611416183e210fc235847f0da21a743ac8e25076a058439a4759887e11ac23f86d10d3a38940f88731087e11ac23f86cf0cf62fac39381f102c211ac21f87390e6a210454887559e321c920b0c731087e11ac23f86cf0cf62fac393843f08d611fc79a86d10d3a1b3c33d8737023a352c78c872282bf0a840e3826701ee05840af805d050e1d520b0c1c702c11d362bb8c308e7f17743e5465d8176327c2ec87ca8ae3375466a85130a0e1ad2126c62f049a092c26b8d128903176467c41f183e21cb222dc4150c4d087610e865c853701845ef429985360a6439f43d5895612bc72f43ab87aa320a0f8c1f108b611e407a847700a6314439a83b509061b4433a869d03ca190471242e39de203d20f8c3ab0ae20b8c39d8053087e11ac24086db0d461b4434e86830cea1cd40f287211c4a14040f88729058a36020f8ce051a561cbc39281c703e115c617187590daa199417180530e6a1c8439b8501076a15c2171c43f0e9a3b5c17147939cce1cba3a6c74d16c2014c22d86d30ce21b4434e84791c4a0afc62d8d2b18c603d469e872f0e4a135c0e88255013a26444fc814301ad1d363a6847901ea2d8422d81d10da21a7421f879308c6310c02987210e7604f43098c330e4a03dc49f479380a638923c1c2d315811dae088827a8ec3) (q (ReplayFast.packedGroup 6 0x25941268a6d06e22d2409841b38142065e0628607022724244ff865d0e6102860f7805503660b3c15684790226078c13880f11b6611840b280eb0142065c12489571f0210342098a2c832f067c0878f3e82272d840b281ef00aa06cc1678113033e06643648289159616b2089cb6103de01546d681b305de07f40d08a450226065c102c3830905065e368869d0a6e09bc12e87e70fea3a443fb4113832e059416782ad022638aa0fec1b305de2d840b281fd0706012401a8d3103de015424186d30ce2011410e80970409087616782ad1b360a540f381b5083a1c0420f420581ae09bc12e87c683fb06cc1778b6102ca0a22089c2cf055a06840cb811303f906ce23c82ad03de015416780f102ca184c17881b30d961b244bb8a4500722c0c20e41fd99ce393410e41b383de015416782ad05e2184c2ee8bed035e054423c80f102ca2d2c0f78055036605940fe8b9703fd07f605f8205020a123454388cf03fa3ddc09e41b382ca118405a8643036630ec63081131b0a02fa2eec2ad03de015416782f10c2617740d48d3915962dc405f45dd88f203c40b28b710e02041430845c797da06bc0898b7c8b7f0cc44ef4537916a332c4d4453595f632fa218c149086114ce24b81430a0721bc42b84051015125e50289e7080a242a0ffc1ff132102fe05f89431ab502fe4ca80bf107112066a18e2d1c1a2652221c96d025a219a203c04d078e0ebc47143b59692012401a824083ff07fc43343b1877a167463385371dd10ae6482840513b103364dc80cd11d10a260988b97103509360f182ad14da3ab2120c90913ca10144ff421f93a61014480421d9a9e147c24c41fd8f2a071c3a541dd917a27941ce89f082331244246860c814f231c40440898c2609c40f182cd055a1b7479e8371014d015608e8b5d0e46046402a8d8904ee0ab420084790112078c0ee81fd057203c463e81651eee366c79e85d719f21cea0fec1dd03c604746c48277055a10040fe8f2d18fa3cf41d885d71c96195467c85bf0da107f60ee81e3023a362413b82ad08023ddc72586550d9e1b44603867b03fa08743d48d330f4508760f182771a2e0b341568ccf1a321ad479e41fd9c961b4434e85030fbe3a443db41dd855a09341204089823a2d74391811900aa362413b82ad080211e40fe8481043e0ae410e840703ba1e7c3d880890f9507762208e4b0d6e1b4416383b50f6e1ea40a382a9180e077414444078b8209dc156891b01562b3410a829103ce0bc45c48cef091a183431442b983a63d0c1498cc901e108762208e4b0da21a7420080c5043a1ec43e58e4919f2168415c421d8882392c36786c50da2119c16383b501761f643db8a1b11fe051c154821c843f12042208e4b0da21a743678693055a101c22185330f9602ec74887b719861ea460381dd043d12063e483b50fc9110e2038f770a661cea0fec401018a015413b82d11a761c9c05d861a814f083c0b88d9a80ab047423c805503fa029c02a847904e2078c6ce80f0814f047402a847903fa029c02a847901e21004062811d1ca602ac39c84411c961c8436882a90d3a18e431d85a109f638e44bd804d1dbd101e3e283b50fbd029e02a80a7080e04746618b60880f110472583e38da21a743908e910e69029e053805483fb330c07840a7956a1ce202ac11d00aa394c7bb8e4b0d9e1b4433d86bf014e07f439b84671a96110c3ec86c707c60aa404b8ccf0f6d07f63f284810fc1029e08e80551ca63ddc72586cf0d8a119c053810b04e21eec0f8410b9c961b4435f86cf0d8a100408e8467018a242405d8c9f0f861b1c1f185dd0552025c6678534814f1f843eb83cd04de101c4dc82710f91015602a872f087a029c08587da814f3b3c367867b1a961cea02ac11d055a119c0fe84411c961b4436986bf0d3a198c24b85c703c609c46038055014e1e8c3d087a50b461872053cccf014e025c2d08a1d0e5d01560f186330f661ed43ce83e308c2025c02a89108b8f110472586cf0d8a100408e80c50b8e177446987c28bbb119c1e68e830f4a101c3cf45c788ce110472586cf0d8a1b4434e84970a6a1b4c33886bf199e025c2e387d51a0a1f0a2e3c44107c6327c48445358f661ed42ee87b0892f3a4415485c683fb0474156853504e207f43ee87e112ca09bc4d9405581d6344424b805483fb117c62181fd08c6280a29ac401023a119c06285351eee1f843eb87c91c960f34335453588be3294621890909f602ec3e281bd0f61046608c873087fb14ec29a87de83e31cdc390872f08d2183a08ccb5d0e4604642ef869503e236241fe846b08fe1b4434e8cf90bae014c13b87211c92168431546959de21cea2efc1f11b121ce21fecf771afa0ec208ccb5d0e4604641fe445998ce1212221c94b0f51046639181f11ca6110c39c844108d211fc367867b0231110e02981f11ca611e416884770cae38542eb8dd308b21c8439b84430e71116622c85c90606292c05580f088870aa41378be10e5d0ff65b0844300a60ff42ef87208cab1f7429987e48bbf11e40f880850bbe02ac6d383af078e27dc29d873a87fb014c3908477088607c42ef83cf123602ac53a83fd06c217247d345df8e720aa423486a90b8f1f6c36387d28887171c397843d0b8e1904234847f0d9e19ec5fd87df0fc61a543ec40ff99fe17b478d8d650a7a) (ReplayFast.packedGroup 6 0x194a0afc15f02cd064622a8ec482cf0b5c5e1415f9e6e31320adc4a709c905661458b8e823b06dc443815902b621f207bc3871769035615d8ac3190205fa052c5731b990156662849880a717a42cf404383c211a201ccb6109f20474230803900aa2d7415880530a72074407b804300d611ec02681fe8087035402180a50e6d03de06a84270e5d03565ae80530db61ce2029cb5d0086047402a8053054a252427d8f4108d611041f1847e80a7014c5ae80d51c0a1ce206ac0d500a6010c01c811d08f21ce439a872107061cdc07e82a1090614c413486cf0da21b5433d868d0cca193c35282850e6203dc1e3872b126e133c1db81590ad103de6d381f31b29014e5ae8043023a015407b8427054a1e2c4a484fb09fe3d0402940f781aa2d74021846b023a118439787390e6a1c847338c430da213ec341868d02bd03565ae8039023a035402a404380861cea06ac2bb0292333c03781cd02fe3e547a840bd80de3bcc2928a42816b05241698a7f195e073c169816708790156391805516c10296220846b0cc10156021873b0596015439c84410a76064202ac11d1d72010c71f87350e461cec61087090d6e0812029c4270e8d010e5ae80390e4a047402a8b610c821cc462c85a100a6124c021873707060ff4241872f0da617fc33181950e4d015608e805308f202f42618ef10e6207bc5b082b1023a118423d80430e6a015422080a480ab1d24133893080a7015439180530566010c08e8039194a02d427d87bf037a1eba02ac053023a117c6ed85a11da211dc652804300aa38143988f5b018a234c1c1861680ab014c08e8ca503de11e407880fd00a60acc05a851f0a1a117c6ed8ca50086097c0eb883504f6118c2a783ef092a089c308405380aa1c9407b80530e620ad439c82a508821b3408e870d199e099c04b8e4b0da21b4c34e86710c7203542d080bb0e4e17bc13a862a856b03dc02984b481ef010c39c87350e421aa4391404385a22d8427683c91de203dc15a8f3503a6020c0628d3b023a2abc6928043063a01345d582899cfa1caa07bcb6109da0ac416883c901ee328c2a281d1185e34f42f585e50c46054424c85890a2a047207bcb6109da0ac41688039023a118423d84431a761c9439180f705121c9a276c6db09d913e601c872489db00e439284c385a212d423b86570bae1ce42d28736896b1cc439c8ee30e6d0f4e63383bd072901ae27183bd0c960bec1e98353006a01ac5598f751b8111ee56f8bcd01d511a639f879888cf1d0c38a87730a021dda22ec031018503de07b872080870f545578ccf14b60c74021444395c209d42f787ad1bbd10f60e784ec8863314c14883ab051617b46b288f7173216dc321428d851a3912180c30119c10ff62338e67087a169c59e8dfe875f0ff41d787b888532ed42e1442585a6313a20fc2ad12c9104e72a8f0e80fb3ae403e440d888e130a203c2b31a790eae2f383aa879312341e4405583de01521eac06711490f467998644876b25a402743b388e212d21d7c3fd08b90bc672983d506090576178815d02b621fa178c93b1d42262a144c10d122d093634c86bf08510876030874083fb11ec3c441f1898a2cd20f3c48d0ad9066e5be84f882cb009468d413d8b0630c2098c0371b4504be70c81b4824333d40a78f44821731bc2c340bf983a261409f885a807311e407a803903de015408e847904a2073421880f0814336c466d403980720472044c2d3021e094a01ccb5d007207bc02a81d10c2600e40f78055178e1cdc5b080bf0156246c0b28089088200e40f7805503a20b3c1568bc7014215147c78d6908d2394464c825508fe175c67282950da604143318d0d042d0286050873a817f022401c81ef00aa2f1c05080bf0fc61edc15487d908d21b1a05fc4411f1e042c39840a18112110401c81ef00aa2f1c09e40898072394c39c403988f203d439a8b61011200e439c844101421cc4052ce4b0da21a74748872081433bc46be87211c7e3a4437e86b70f25022608e8d89007300e408e4065890a152a01cc08903de015423c80f501e20ab448d80ab02ca00e41778d7b03c6079c05080a50512019402640a583423692050c47901e2022448d8165015603d415681ef00aa00e41778d7b03c60ecc05080c508f203d417782cf01962d2c36481b50e022dc45c48828814311e46d38406807311e4078808903de01540558039156e019617d8a5707f610cc1e885c911e500e623c80f50c260224078891b00ca059405580a10e62181c06280a5001e07bc02a82cf0156246c05f8c99052a00e40d786c912ed00e62da8613055a291401c8b4b131e171c2e48217094e14ca05fcb710e0204143088b4b017d028623c8da7078e0ebc02684eb130e27d40a18860811311e4078816503de015409880f5055a02847bd8121025e259412680891692109454682fd06b104be23c80f505de26e439881ef00aa0ab416b819b1ca233946a98105025d066e16b819b034215246738609076a110a097c93f027627e2090c1ef00aa04c423c80f505de028416b8e15034226e44b68121025e1b0449f413188f207bc02a80a101ea03c416b82ad05e23dec09882ad05ae02d43208c590a3e16cc1048d530a8e336c7288389071a3bba0d9c973105a05144c0413183e21ce2050c47901ea028415681ef00aa06cc0f182710c26))))) (q (q (q (ReplayFast.packedGroup 6 0xf2457445a79d460d145a9424d86e209322d2c4db1a2618ac5db8d711035093604580c501da3cf4056420b888a0932075c2b7041603aa2bac4c900823c2a068c0d1137115c649b883d026a25d22afc9bb135a15844bc40cf819e21621aec84f06ba1caa2a4c55f0a9225d22afc5670abe26ba07ec72b01fa29ec4004379889a0de406d45498aba25f223cc6e908f20c222a2c88b0e550c46188872a8a370d145c6451985ee0c32241c0430e6111ae2ce8324808f011c395411786b6045a230c03f16b50d5e1ab846b0e5511064e7872a85eb0bd4395442f88de17643834413856e1e12205c51d077e3982178c26f17b108d628e8edc82df0a7c11a416598b603ba0a9c3050616059465840f5885e39a2053c4731881015e3b0872c803b09a42a2801d014e015c17788da80af09a400e80a71d1e015c6008e530c4a381461582f1009a03d207ec48301fa235419d88d881fb0ce419b88e081eb013c07a875f11ca201419c88d681eb01dc02787ab0e2e21d2053c0ef00af007402b8269185603b413c401d84d2300461580a701ea30c4631813d0afe18bc263801c81eb03bc05380fd00ae09a41e083bf180230ac6238e8f05e2144c283857f0b56013424c862f0be22ff44e780f481fb16e46ea857f0c6103d60278077018a1f043d5871710e5029e02b82691d4a30ac75480c51b6e03d42a48413009a03f4076804f014d03f602b82691d523a946db80f50a92300461580ef01fa318c26b862f098e3d5207ac05704d23a9422a8489018a10cc07a80a716f200a45af8d6f17a2353207acaab067e013431885b912b5029e053843f0e610286133825d0fd9015e07a85a70a26141c35a851b0a3216ec2a2857501da0afc62c8c630b56135c050815319b638d43178ac502de015c2308a310186110202bc57518c6151426b85a70a26141c35a82bf01ea16ec28d815319b618bc0b784cb08aa015c0508d8501da06ec0ea858f11b6233c243840b063d05be088816f045d054e2d385750a26141c63184d70d6a18bc07a85710b76169c28985070aea318c1cc851b014231642d582bf01da1ad42a2807f02a604442308a3115a211020a9c5bb0b4e146c2ba850701ea318c26b80a10ae20e6422a82bf1b0a03f4076815303760754117880e8aeb169c28985070aea1ad4638862e8aeb169c283851b0a3232342d240f58b4e03d413a85130a0e1ad470385810c5d151613485b50aea3a942a28b590b7e045e08b872a8b7f01342a2c5bf0a323b642dc85ab0a8a31722dfcc311d5516d626b857318c63aaa2d9c8c511860e7444e45758aea169e6188eab04d1169670380ee88c30b4c75280ef027a30c40508c630aea04446cf81ae871317b46b280ff0af209e4317408f88ae32a476184751856316462d8c310b560f0c1be83890872336c0478f5d07b20304218418d9756063211ac46f08c1024e11a803d0126046a142c3091d0e0c1a049c5a516f62be411a803d1b5e132426381170182024c20b8473050916960268b3715f22e022d1c7e901e91546024804d006a0d4a257c551095e2b241f483610611064e0e682af1b9e2dbc250819284430aac2d18cb50ce619dc33786890d26198c11081430c31058615681608b3f36f43728dfc8b1300ec5ad447b889e11ea2b6c841195e3e32050c2bf18e63ae47ae80a085472904151432f839e29620c9cd49102d045e08b8193065e214a248c49113d51556490891c8a9f06ac31f81ae86db12045e581f4823b0474440429986da005434b82988a930f0427183530c5e1bb4721454589c60f0426084bf10d63a1229bc4ef18de155229acf1117ea00a472d453380c22252294c5cf009e1d7c28fc78d11d5033606689088a2b190c3228ecd0ba102465a980911811143615d8df889ff1fc464244f998ca061a27ac26b04de1fe2276c4ed01090cbe1978862858f21841ce87fc850f24dc4b18e0b1041064e19d85be821b043416386890d260a1c0c944ed963e2d9c267c15f17c5130e27a8f20896b094c5f844938516348a235c46b1092214442344838ffe200c19a880688ff09ac137825d0fe511ee27e8bd3152d11e6257864688d72124235833706522152235c84d0662271a234cd5506b1119e23a8293029205347c18bc288c70c745fe84c11709118613685d908bf0b146134443879e0f5c059444185a6228a213c45518250ff62e08e5a87df026c78b43e395462c9474043e19856316c05943df8b46111c72c43c9859e0ab40f185350421038604d80e0878f123429440a7814e23e21dcc95f11e210144b8406594ca01921dbc0bb0f890e0e12b81df0b5228f217bc4a50956164215ac4fd1d290ac65bb8afe854324540948814831313240c4429d80361b2201cc33700720bda14cc03907710a1601c87ce84d300e4399425f85560a94388425999c20c5c1a94227807e00c41ab4219858a1fea102c1491bea28ba0ffc9fb0dce27fa0f9cb7d036107862508b4c83830f8460283de832b09ac12e876682bf06542708f4909c6057a0dec29d1676359a0afc15f03823b0c39687390e6a1c9c0868a9f037a1ca20e0c15f0e4506fe0e081bf0eed06f67618aa31d023bc42978623037a1cc20cacec309b613840af8f4909c630ac0c886bb032a06ec233829904b23e1c16d869f0cea07920dec21901760974477419588ea064462c8b050c3e) (ReplayFast.packedGroup 6 0x134e207811687df1b5c1f7420b808e082a050c26b014106fe0df81cb0e69059e25b84eb09ce2f9473181668937272442c832d13b1059e5c28167163d0fae4cc83eb091f123420cc42700120c820e4c4470391105e1e784730a6a2fd4246842700120c8420c84170c022972125ca8d081e092a180c48d09c20c0223bcb5917fa196a227c473148a38cc75341bd84b606f2213c48f06060d9a206c9f9067627c2202c9d513e20cdc43343ef9d5a2ccc4ab43cd98223e2404043c1859633a2178c44d17a90aa615482f08667219c4f2833313f10e4e0a482d3142a1d621bbc1cd059e05241578aa119323864517817f1596302a145c28b162d0cd65e281b485d30e6c1ce88b285970f0413440df858a037a02ac50b00a9004e2b2801285730b4c0a48d62854f11cc4544291997202d2141c2b913dd09c645d88a1080a22da109c0e3019508365718579035d074e03780ee83a317f41d54071829e052403841c18b36180a0b1c02506ad05862398a74828f000c18540f191f2268420289b681c30f04752402384d2074c0e880e100460584078873d0eb62a8c297857d02c6051c3a8416384d2008c0e8816101e23b9c3ad416181c209a40e981d102c203b435d8aa3066a15f477387490e3a09a403b87870752018444984270f2e023c01c8731062222320b0c0230e7503c601180f10e75051e1d48505028d03c6070826903a606dc77380f0828f0134023885f0aee2172011c02301c209a40e981d1028e1c8c3968739075214ec623801d0aee16042c18737084e27ca0a3c723036e03c6134872d0e420ea41af814701e203b438640f18a0a112c153868706ed008e070826903a6074407682ef009a1c8c02380230a7621b2070c26903a607441e080e1086a119423a84730e6203c472980fb041a1cec391872f059614ec31a872702c21af433d8c0f0ca2058c39b416184d21ce4397844708e61cc41e6840d0e4a0dbc138816103823cf468082f305063bba106c3c11a1211dc17d858119e606362a8835c82c7175c2fd40f183a61c840b181d1036e09a439187390e5a051c28280ed01e1058e0e9872104d2311c27d81d1036e1c8c076816281c309a40e981d1036e061407680e1188e13ec390872302c7051c39680f182c61c32070c26905de03b40c28c1f03a6038439c872103a2074c0c6807704d206dc1068aa301e214ec02b889a841b15dc396870d0a0a14ca0c6c7530e1e1d5c3a883ef0e7903866b785a10e5e1c8439c872d01c21c320c2ccb104d105661b88e3b16a1008e1df83350aee05645c580230725056622981591a3612220accd871c761b644064115818a0dc4568877e81f72e2c24d8c8f0d2103c63c4874b0e3e1d6c3e8879a804739dc011849b06c601c2040c6310c5e113c2c7402184d22f1c79a827703a630541488d1705261eec15780ed099e01340408bf302b2008422885c10c6218ac26b80f10a6a377410640f1877e3c0c577858c8043063420580208103013428e8213010217045db802102fd020602682130a3a2f3c318857f1cd60134078818d081600840c2817f01f6084c6da8bb7015e045431880810ae60ba2109c213019616bc26980c48043254401080ca89a738046ae850a899f236c6b78f4b09de113c34244c380922d243648dd6895f1c145f442a7854e1be2154c2ab05521e7223bc3bb15650dde030850506ed11a6026811688c71f3419e8888889f164c2ea433d897e2b22105c2f5067a082c35842bd857a143c65d432788a2306207fc47301fe302210fc21f138906fe0df874e85f30c9c17c4313864e0c4a19ec33d0e5510c6269872a86730ce439543a987521caa19bc3370e550cce199872a86630cc4395432d865a1caa195c32b0e550ca6194872a86770cec395442789aa1caa1fbc5490abd0f463788554877b073c2b643358af613b20f3c3bd03cd09360e7824c812311cc0484299866a0a6201cc08f08c5004e0098038879312ec28d41e18ae607820adc4bd02b50eae2138268871330ac13442e3889e1fba126c2d30dc1085e2d681f4841f24d4727835c831f002c34d40ff88a211cc78a83cf1cb613141fb8321000612ba047c5ed1de203fc1718ec30bc2315410782171dce3d240c78bbf163e023c2e982790c55085e171820f08ae314c145829118aa17847618477049a085c6398c59186210c40478a19075616dc1e884f10e8a0f5c234424d85c611dc107845709123b0c7788388842f0b8c62a85e101fe17b410b872b02be189c0c78966842f0b8c23b820f08ae122419383c2841f3bc4077418f85c631542f084770bda063c2288b53079e2c7c26140ff81fe09a2067c0cf135503fe2f6820f1386057c2f084b701fe3154598420f9de2315407f81d918a60a2c1488c551d8611dc1268217041e189477d8610849b314c145829101fe17842f6824d1af2133c317424d840e189c0af84b7151105c6429812312b9031e6b88527042218c2060c08b018217d4568407980f235c4063817104230d6408b83bb16f105c60458a8d007e18bc13a80c0818f18c413a8277049901e603c84e109c62c7430f80ed018e17d411f8371059a022c05682ad0c2608440b88cfc818f03b406380c51f0a1144751834b16e501e603c827504ee1894126c0ed018f013c0638451123d01e6076824d0b4e01e42d280ed049a169c027862b176e)) (q (ReplayFast.packedGroup 6 0x333c15d8e5d00c6115c28682d302923b0c0608473012a3e042fa841d1c3e0c5c01a84d5007610a40e781b507862f941ae40c184d23b0c15d8007199e39740a482d301da03040b88dcf036e073c39687350e521ce4170873a82e30fc40f081ac818309a415d80071cba115c28680c100920ae40b9803516921cc40a4882915aa04be24b88ed024a0ee2060c14905760b4c0038edf10ce23a414b822b01a101fe1ac844080d307a414b401b835a16240d5400782920b4c15d8a7f03da05c40038003015201a4013801b0052071c0bf81871c1e01fc060812f07b2089431385f304c1089613484570942089412e848704ae294212ec26909120d5421a8391056108966458a7d13ad04be16985f5083a189c25d812e818308ac14b407f8052006c001807f018218aa097c1490a4604ba03fc003000a0b4c0a4824f07fe17cc03f800304c204be0f0812e82e30aec1c981ed02e2052416982bb14fe028c126825d053a071c0c382250a4607840c081b50d922f146a0429d81da2c4212ec1ed02e20934076862f0c6217cc1f983ed0b7a0634588826902920b4c15d8a7f08ae071c0c384870a223192126ce99176e18c2112c26905a617cc127862b0c5e0fb425b84bb054e0cd200bc9291336005c24f82f90d5a197c07c82671e0905c6134814905760b4c14b822b03da0e4c56a822502e203b422b8b11049a0a7412e8433090e0fd4312818c853b2eb474c862684bb09a459c8f150e620aec22b818718ca0fb431382b106a20d1412e426194d60c8c220422582e203b415d81491722089418684ab04c1089613481ed172205c40a482d3057629fc076829715aa08ac78a8731044a0a8c28584ab169a06d414e8b3504b90a8e0a482bb172203b4130cb11030d08965bc82bb091a0c247428b77162232ea0b8c26903da052416982bb14fe14e40378225030e148c2f9839302e20bec4a0837f009a0a5c0b0822b0e62189c585825d8a060ee409188ec82e305241698269057629fc03781870a4617cc22b829704563c5439881710c4a0fb40c6825784d2115c1be8e9a82e309a478a8f1d077601343138e4f0a0623b410f832d02e10896134806f0576115c5d68b91072e10dc1c9407f8292148c03f8221897e06d210dc149181a28ba105ccf104d107b607686e304fe26e20e3c43d195e145c375418184d20aec22b847308862e6c27c40ed81da09a20afc55d132d03f6188890281b30a7c16282df1b421a7c2118d1481a70d745c5880e815b0b2c663409f8e42071c39a409990ce275419c89f880f701ec04d872e80f7017c39a82b50e59017e016805f00f61cec1348aa31d023b9429785d70e4e1cbc3918261044101ee134845100420364396873b08ea2a8c1688e810a8214f460f83a906be0bc439082af015a339457985990b36060414b402d805a09a4155802100be01ec39385db04c22f843978451079e0b8c257407b8e4e1cc43248607090602ec062890c80bf008439b402d805a1cd4011861300421cdc3928a230dfa0b9403d805f0e4501ee01186130e4a1cdc51184b10de5017e06c872d00be1414114872080bf036474a81e501321d52016c72d055630e437d86650d661bcc35c867b09fa11341af83ad0a6211c423d8a3507662fec1d283730d1615a41d1805f0656100c016807b0cda0c4a010c09f01a61cd439680211c0a095c04b80991e5a1c92010c0210e4d027e010872701fa034c39a80d90e5a1d7c04f8e0704ad027e07e80d90ebe09a406987350e5a095c74785a102be1cc4397809f0e49057e134872d01a61cd407e827501b21d7c12b8455188613ec0db8ec3089a17d4752862f074e1334392873b1c2219e433285310ad503f606987350e5a0e24397809b04ad034e010802301a6184c39340d381a6007401080d90e5a1d7c0af80fd0ed21d743b782f50b520f94361867d1b7d03f60af80d304d2008c06c875f1e6a03f40f6859100ae3a220f6c0770e5a1334545816d074e1cbc02b820a82db0dac39640fd81a603643af8f3502be013c00e8cd71172008c6ef8f3504ea18c4315804d164e15fc2fa8e71019603f424d80371abd057e0698023003a008413484e31e9613ec0af82751e6a22e4318415f8ed21d742cf876e81a709a4011801d004211440698c1f0596138c7a584331822338c79a872681a70074010872d0e721c9c1af83a91e6a0bc4390402184d21cb422680d30436008c0af873b06be07b413b85c10042077c71b863102da2e5a0f6c26908e2114406c872517f20a8c33985a10d261a2c0f683cb0e62222463b8473031e2bb46048c1f0be20c8210dc26902be381439a80d304361cb411282770b8218c431584b904ba025c12b425d88a20ff46ee8cac844b1c9404c825682bf1cbc06c872d02be0e2404d822500421cd412bc2b50e71089613b807704ba015c44241df804609dc7c484ce82bf057c134872d089a3a3c2d082a30e49057e392872d089a0a8c2d4873881a71cb4226815f04d21aec39c808f0e6209a474085d70e4a2fe40ef809904ae02ec339868f01a61a4c091822482bf09a435d815f0e72023c39882ab0e5e09746bf415f84ee2a8c23a85c1167218c40af8c6c8103304404042298452358210ec21d0e250d9e3c3871d00c21d22056c4511d022a8c23a83cf1f4e2f5c496846306ce105c00285c9015913560a48bc10355) (q (ReplayFast.packedGroup 6 0x1c82124c607097e180c2cd824883a3074417c421f82e203ba0f7c7390e763124394419d896e2bf2007c36106c6126418d800e82fb00843864155839a0b3c509825081f3107c0f7806909d602f41cb836902aa0ac40e38731018a10d40648b6d020e181425d817d043e24fc5d2867f01f1064e27580bd194a37140c982fb03390e5e07980b28327064c2a68ca51b8a1e341d78a06869f01341a784db0727148c0e3437d96d207621b9ce531d6601da137c26f04d61de2190c0230b1d0c765ac858e805b1cec39c802d0e190c16050806900e50a8e78980f3063a0a140028003064235cc246830507d20a8a1b5c069094a393c53780f300060c2c0b0837b01650c7e0238864863b0fac54d4147863e0c74246814686cb0b4c2a7425384fe094c13e435981d22a9c08b433193e2219c19889e486a30e541b0854a816f02dc053434d86e23b7a19cc3390aae158c4cb43399402156c4ca433795160cca025c33500950c2607982e5950202ca074c3071e260f3c07980e90872123c184899900060b92183ca8b060a34dc183848d193a045a19ac3a90e59012e1968731065203cc19a81171a6e03a4025433580c62a2a196c31113b10cae0348391086a02ca194c04d064f126c193884b0652214a193c49b06620cdc4e241c383861c8a191c69d0c6d066e24c8caf033509a627583e704d22e82172c0e905ca00147b7431389522922069c1bb01a509a62518e630c55077e0ef826882cf059c13442f9948e09a207dc0fb04d10bd6205826881c3038413442f1899e09a2172c32704d105860b08268854f0a9c13442e38aea09a203cc07904d103fe07f826885c33c0c13440c7818e09a215ec69104d10ae6444826885632ef41344235846a09a207ac0f504d1054e0a98268850b0a141344091812209a2151c53504d1029e0538268853b2ce41344039807209a213cc46704d1098e224826884c30f8c134425d8ade09a20fcc1f904d1095e7a78268849f3d24134424d9e1a09a211ecca904d101f603e82688477307c13442379d6209a2112cee504d10886773826884373b0c13442139d0209a2108cb5304d107b6764826883d324cc13441e19cb609a20e3ce6104d10676735826883233a3c1344187893a09a20c0ce5d04d105fe623826882f73004134417395ba09a20b8c6bb04d1046e5518268820f293c13440f388e609a2074c45104d1032623a826881830efc13440bd877609a2059c48904d102a624382688143115c134408b88aa09a2034c45304d1019659a840f035d018e7518268807b09a422984b700c9009e0308714800f09a422b8149057603b4013803d1b0a001c72e8c8100c60b4c034406384f203141094007807a009c00380ed05762b44045827f01522914050806281530aec0a4803d000e08f4076808b04fe009c5688731081e025637180f08117001c076808b04f20aec0a4822e811700f415d800701da052404580a105a629fc088823d0d023204060819f012a09340c3409584d2064456d849906ca02a4707862a8117009c01e8ad105761cc40038149081e03c4263823d0235018e398803700c603c201ec08b01da001c08780a104f200cc01e80410016009c39882bb00fe03c40608c3714d9022e0038033007a03b408782790195009e134800701da0aec22b80271cba14345a5808b021e00f413c807e811709a4640809507ae113a013c269000e009c0018041007a110c753402784d2022c00380ed0576052422b8d85190203040e7819f033a032401380b3192e0f840c0402784d20aec07680070116115c6c28c810182067406480a9004e29b40a48187017a073c7bf81eb047608bc0888b21057a148c707862d19220d1406780d18e6a0eb439640c984fe165411d8d4081830aec0a4821b01520ed205ec24716063502045c007001636e41eb808b017a046c06082371a8103061348473083502f61348473098e1324210407f9622032a031cc3704c5016601a8b5a80870a0c2b38734800f001c0768279014226e201bc731018a181c0784017808610fc47e400784d205241698007017a005c62d819109e200dc02c8e19036a12dc260807e806f09a400b8007032202f462d84f11862193416982bb02920f847b38e5d02f606b453482b9096e01fa00bc269000e193416981491bee03b415d801700c6397464080371ba205ec079406384d20b4c0a480071bee005c11f864d18020aec22b80631e461bd425d81b5178a2d4c28a4063802e001c05e80ed0c9a052416982bb14fe018c65b8521020e09a46b88c0116220af413480c10786306c108831512d50306134835d022e11e46d7896a80c709a415d84570a29005e134800705a60aec0a48457002e14340548514802f09a40038c0101da09fc1278f25057605241698a7f002e0e4c290810700c60af425f81b50d922032031c29d002f09a400380ed04fe093c0a482d30576115c00b86c9154a06d200bc2690576084c72e400784d2001c07680c10dc609fc15d8e5d00c6115c28680d1002e3e046f9401784d20aec0038e5d01da115c2868063018209fc37180d104c607a4640847502920b4c53f81550192032c02686c9057206d40b980e909120f641a6835107b6005a064c269047e0322068c14905a629fc468817102fe2d24068884482ff0b4c12780cb0c061b2411041719f020332060c269000e) (ReplayFast.packedGroup 6 0xe4165809101320b2c531858504190246165828880fb0cbc0d88c5f051e01d40c0405f80be00a403e405f81820b2c02f8f1301b62a9c199407d80be036c1a6405f81820b2c02f8285004a0304165805f050a03bc06d823719b60a8c19b83cf03c203fc1088ae9054e2b5a02fc0a901de028416580c1007203944a08a9b133235dc1e780a3087212342138419163600240a78c090122091414b403980be07f439180390e762fec38586a3021100e639182c305b20304396835f00be0b2c1d380390e6e09b403e873908960a7c44182df0e5e1a7c34c869d147e34b439285a1123602ac1ba407d80be0b2c0bd813d078a01f40dd8731049a031421f85448073023c01c821b0e62031421f80fc80bf03bc060870d0596015c39c802d00be03241688ab10e6211dc188804d008e214a02bc0c10e5a1c34226835f074e05ec0bf80570f06079206dc2cb009903661ae80e9022d035e02680d901ae059c4e88289165a0bbc5388a6315c60f246458149036a074c24940d9813218941348ba70511035e0268098811b2bd40468b2a816f254c4b98129107502b66378c790c0502061cf88ae80e30e6c1d088b080ab0b2c06480b31502008c0b880ed00aa3a74110806b8e72017c386405581da032411d875f019208ec076804f004e05c402a82130626147a02ac0c905960b94064805509be01ac11d82cb0046046c07680b300d201c40b68bb302b901c60348305121e2d6c4eb80251cd901ae16583971502374c08d40598e6e1ce439483df0e5d015616585910046168a013c2cb09c6009c064808f04ba095c14e805505f202b202accf707163382022c2ab0c79009e01380551db6011202ac02304ea02b46b784a905e1011601382cb01ea0114031829d060223ec21a80ef00b235bc74282b9046608b435a805501ca35aa02cc2cb01de01ac01380630e6223ec18084e3003a01646578071196e0634040833d0bae30440db81ee810303bc15d84e3059606345bc8181004e18bc5d6808102d208bc5848edf068604ba040c4e305960c6c08b8b491c4e263a038c01d03aa14dc056405985960a74077806b18fa10d447d80630602138c00e83c10b0e01540408007021601640388cf716f2067c3f5860b133a0602040c1d5196e05e40c6407189c6007416582d3000e042c67b8b7d0986134c0da40558596138c2c383c10be61ad467b805509e607c40ea82d3036a2d2c2694045808a07f438a4045804e011439d801d0e72061423282e10e62138c16580710a5e0f042c381b709f632cc61f8e850d3e168419140718102111c397404589c60074165872d0e7601140db80ad078213ec29780710e3a1c6406c826504aa0f343884071803a01c416580a1072e02cc39884650e7202061628b9504a10116077801d0e5a01c416580a1072e01143984071889611143c74045803a1ce461f8a0f04a1009e271801d0596009c03882e1072e018c21d80a10102011427d80ad0b0e14bc05b87150e3e1c74389825b053e3d4a05bc1b705c21cb405b876701be1dc205bc1b700c6007405b877b0f1e0b040de40b7836e0b8439680f301ea0aac65085050ce619d433d86b90d3e33ec3be8743059211c41af81cf0ca20c3c3a785d7016e0432022c07105c20b2c031839708760284040872d004e007408c80d7008a026c3ba878f0f22096c51040d79a3a1dba022c2cb00e20e5c21d8027003a0b84050872d00c6020408c80db0cee19c4271812b0ef6096c1af837905e6035c022835c82570b2c03883970876009c00e82e101421cb403180810232036c33a869f0ce6355c2d08d6f1d0a04ac3be877508e20d7c34583dd06f104ae12a82ab00e2009c10c82c105b606dc0568e010389046638a871f0e3a1c4c162829f04b63bb416f4081803a008c0ef8021015a1d7c388871d0e261c6427d82a5070501c6165808103fa1cc40c78119004e138c39480c5087e008c19082f1097e349c57782e705d633dc2cd829700e206a443d8877025621e20fec0ed0e51020600e8731031e04642eb82cb09c61ce4040801d0e7207f40db80ad078213ec29780d90e7507f6624873a8103095404081b71892096c3b8418f9d0a1684013801d0e7607f4398846f0e720a7c0c741fd8e5200740768023015a13ec3868d570e71009e39d802701da0b2c05080b30e5200741cb87310e720a7c232818f8e4e178c0c74027804e00740778aaf0059009e0138056831f096c22f4027804e017416582e1030a079c21a810715660314746801f0e6203bc21f802305e20b9c60a875f1c121b242d9402789c60b2c08b801d031e0df4396836703fa0e8c10e844b036e008c398802715ce116a1bec2e10189063e27182cb022e0d741be8731043a01a40c282fb05fe0bf421a80ef087e008c17882e7064230545ad875f071e063c46088c9026e233a10ec01d0e5a0d9c0fe821d0bc60e8c0db80231892009a1d1c4e30596045c1ae801d015a0f0417b8c791d7d0df676f82cb072e0284031804f03be03ba1b4c2cb061107c60f886c9022d042e2a1810a86c7319c0cd405989c60074165835d06a6338401a8059092a161c1de8b1918de061421a81068637138c1658f7907810be60118a8082f3161c1908f4706fa05e45bc818084a3138c14f82cb0c7218ec2d084fb1ade161c12a852f1e4d05760c1815c804f009c3a1415d82ba)))) (q (q (ReplayFast.packedGroup 6 0x1b475c8043009a0244060800f010a3e445a581e7003e29840138ccd0932132c2eb835305f6015c12a805880af357c02b896113d102460428e79012501b6021804d003e0214007806900da0d4c17d87351b72298422e83d9012203bc059811b075e1aaa059c1ed01650246034873101da07640df898f012207b46f840998e6e176439d406d809a39e4042832b0132007c0218b570562032406a8d8703ae01b407680e3163a06fc47a40d59cf20214037834f01de03e40c9406d96ae007c00787311b0e075c076806c813339e404280988127009c26c84df0209019e10a86e2808703cc049401f810a01a41cb801e8063021473c80d50579007e00f804d010a010c73c803101aa019c15e40d587e2071a018ce79003e01340e680670061010e00f8043009a021400783531f222d2c07581cd01a903ae007801f008636e422e8085009a0d4c7c88b4b01ee012417e806903b620a40a48b9117123b5407780eb034a065402b40f7839e03565c588288087007c02682b1086a021417780ef16c61b2400781dc807b229c4f24031820e03b46c3401f81aa007c007803d010a01345a580490d920bf40d78031195e151c07e8731008603dc4c740fd80d20e5a021c1af0e62010c07bc3651a4d010e021849681ab01340078085007a0d4a069c9470736253a01ec0851cf200f2042c0bd009900f6042803d01a606bc40984bd05a607ca069cd99057a10d4049c2b10099021602684a115e20ac201eccaf0a8e00f2036c1bf131d016e0e58728805706bc16981ad052a053c5128eb68033045c05e8332801f003c04282fd0032016c069802b017a01a406a849902320d841ca810909e60cfc17d806d03b603a405e80f7148a08bc54382030126241c39a83d10ace158409a886881ef0cfc086406d817a0ac4171806d101903560078085067e006402d80d3005602f4264880d00da003c042801900b6034c19f802b0992035407b852503b607d207bc0fd01dd03560078019017a035407b40fd821a0aec65d40d5810a0cfc007801900b6034c01584c9101a0c6417f84c505f601a41e380ef0576060406a84131c1e189c13f40d5801a052c1ea839901aa07dc0d1808281a712ec1a0810702e60d847b88b6c80b7006400780bd00b60d04195405b8032003c04282fd01560c54264805a815701a424c836107a5016e00780270216021419f802b101a09fc17d82fd003207a42e582ff017a01a402d8d1b168602ac18c80d280b7003c013810b010a0cfc015880d04fa09fc0f182fb05fa00640f485cb05fe0dfc63384c5063203f4006896b04a63adc149808300b503f6406827f01a7287c0774085801e00640838067886a0ac200ccd0b001e006407f80fd00ce02f404281d506ba0bf41c68caf0b0d021600c80ff01fa019c00780bd06ba0bf41c6858b195e2e740694019801e02f407e802b00ce03fc00c835d070233cc034810d081e01045ce8085158a36b4077410d83b634bc4074019817a0d0c00c818c81ff342c07f406d85de01b2085c0bd00aa0c8401184c107622afa07fc02b001e0ac4171821681fb019c00780bd00d22c8c1a080ff01f90416034849908b2139207fc0ed072e380a07ec00f068212ec033802b017a01a407e8499090a14240ed80ff05c60ac207fcb2303e903f61a080bd013312840e34067801e02f4033809909760e4a04ccd0b00ce003c05e835c80db03fc39a4067867e00ac007834100d201b40338381010a103c49c402b801e01a407e82ff1716042c1c080670056021607983170cb100ae07e8b8b021605ac73b800f021a04140158b9104023be417f82fd18d604ac06b8b35013208d4757827715760984042412b80ce333c18c8e2b05ce03ba08cc0690932148c73d410b81fa003c086833f18d602f407b8c93090103f6007810d017a03f418c893d06b903f600780bd0216043424c84ad02e6096407e410b80d2042a086c0bd00d212ec1a084a70932042e1b08485191e0af2082c00f1d1602f41ae8c6b05fa0bfc40e8b89190e03de68d82b081af12646668104818300e41904099999e03ba007c04d001e02640078a631c9e2c8c25d80f301ee129c060803909d607d401c80d681ef061427340c1801e030464581c681832c8c53181f4801f0dac19f8a631272003c1bd81871722058401c833f17921cc406083ef008e218c4048431076d03061c38dba801f003c03480c101ee12cc5c48d1b016503de19f8a631271030619f8a63192624e2007c00f070a0302007c00f01ee0306531833f018103de19f831f00720ce439a400f94c60cfc00783030966203c07b80ff05ee1cd207bc03901ee060c04f400f969e000c0058b5901e60c2c0078a74821312ac75f40c1904603044c440ff850e203c4128567054103f658c835c81d303a47238923027204ec41940e981d220444918143125503a6074883f026e20aa074c1351b8d037e1aa832681b708144aa4093919e024c71140c190620cec4c140ab80d20c9424c800b06c23542051c495064902464c3815f1329017e01c8069030a0bd41cb8435020e38ec58c89d68053100401c80a10166009c02f83071e8e051c0148039004e11a2014c027009a100402f803909ba35b40a983710052160469788ce80bf009c01c820f0651015e4d589a1073626d201cc03900be03b411280c100ae00b202fc05f01b6) (ReplayFast.packedGroup 6 0xc402380f3007200ec08b8db908ba004408b4031808e03cc00e8539007210d407d803b014215ec018858100b20e5457881e709b2039c583819b00ae019c03081eb14da048c01e4067807209f423f807080c31b7c49b403b80720b9403080391a362b1401d80f30fd61cc400e8539086a03ec57881a703322e8c0cf81a3005e3ae408b84a515b2039c14b8ecb00da009c17d825315d6019c0784061803a067c0d1802f1c3200e42c0818501e61fac0f881171d82009c1298d4080ab00e4396826f0bf1007e0508412803b007400f80870e76009c137801d0e52007471387230cce0a02023c03905c9007e00e8a81007208f200ec01d0192061400e805500720cd400f8731049a0cb200fc01d02e203b4558806a803b007400f80ed05c200b200fc0ed02f6394c0bf80e109f60cd4390872d06be1c34226829b18d1007600f817f0a0e03b404583730566394c00e817b0046020c01c87310e421cb4023870d013201844488897073a02c4262888e808f22b443881b908f9007e0768023003e013401380470145007e0768023014a028c00f804780be00b200fc0390046007c02388531c9e0c72052c02700b5017e17d805e81471cc429486130b89027e39787390e761ca445f87368127246c13f8bdb0dc60062048c181046e09fc3c0408d80b6009c0344087809a00e402c4085840e0eaa040c6e300e302044cf8071135d02061748081134d01be20a8b1480af0b1c42b4051800200bc0ee401580b600047c886c900230774000c05b069227e41a189d5068e27c4042803512121abc0c6893d163223a4008893f1132021c00a80570d4e264439880b90002014445e818900dd021602d8347006a0d2405386af127a27e40668b45127e01be092896c80d303444f840638146003a02dc04d00b50166198840500b21034433405b808e219a02cca6f1c9e000c0318d6c80af159c14c40438812295200fc3110e61006608e8720802701bc08c400f80ae007c00780bd01be045c252805900321cd4034853100b639bc6a48013008609f44cb81bf1bce027a02dc0590e6a006402d8991003e003c02b80bd022e3dc426d805901be1294105801903b2076c6668119034a39d40bb808d010a09540ca826b04ce2e0c3de408580ae02f400f800f022e136c06f84a500b200640ed811900de1cd465280690e523bac16e406980b21cd4042801f001e015c05e811704160064034877d0f22072c135809109b6024c0ce8351014a076c0378ceb0e3d0296042805900321df439a81cb1321024e00f800f00ae02f408b809109b63dc404280190efa09ac02c873504161e4406f82ff094a333406b81db0e9638743b2838903921e6a048c0590e6a0064042877d0396007c0078057017a39bc021897f131a0e6c4c14085849e015a02cc01f001e0164036c0390661016601c8069072e003c01382210032016401bc47f04fa00da02cc027003e003c01c811709b2037c25280ab0416006402c811f129a061401c80ef16220adc7a3896e80b3061400f800f0072037c17f8f730032009c371827f0442045c26c8603094a02ac1c083630e6203bc0788f471a26075440f4019803e003c034801900ae02f406f84a500da009c11084d90046319c0558499072e0ec4398858d0c0603b404184f700b203140ac8613055e0292036c06d00ae007c00780bd01be0bfc00c84a5041603b40428f7109b63bf404880c50126013c76f409384ee3502048c2cd0126305415681e30121024e13a82cd01da3dcc02785d3019618ac123823f103e0bb4048cafb1a32075a042c057001e007c00c80bd0416037c17f806d056203240768085018a107c48c8193032236440ac8d1a810b037c25284e51ed63524042841f022502167b9821680db015c05e80fc80af011c00f88668033007c007801880872dac009c01f00da004c0ec81db0086015c17e808503b20b4c0ed84e5097229e400380ee810b203450a8b9080af007c00780bd01bd010e05e801f001e06840888ccd09320bf406f4013812601b405e801f001e021402180910222043c0578d4902b62db417e86150026248c09c8056802704d409f893700262492057c357172603a2048c2d3103a207c21281ad094e12e45be4085803e02f405786690086024c007808500ae04b40694085827e02dc0488084815f010c036801f001e082c05e80b31a922a140058003015e1b8c0df805792e6015c4ba40af83c636a471782b7015d02ce0218093003e003c05e81bf03661cd41fb8145017e0e6c4c9409380da007c00780bd012639bc27a86e3168e02cc0608669017e20bc0ad89c081830e6c2b0882c816720dc0998141024e2064434815b104d024e00f884480db02f400f800f1cde01b40ed847f017a007c00780931076267c4d387350aba15644d189a502ea090c493812312a5024e23f80bd012626bc174847f00da076c0ec8149003e067c0d189cd02ea07ea049c47f017a0e6c4d84091873619a2042c843028604d409489bb125e056c4ac406d88fe02f400f806d0e6a010c1fb80850cd2056c2b840858ac226fa036c0bd001e25cc4ba804300af0e6c4be4043817a003c737801f808601b43988db908ba007c530804d00aa009c042800f00ae2ffc02cc28304e20e7404c89e280af0134007808500da02447c88b4b06a6007c06080ef00ae2e2c0ea861080af)) (q (ReplayFast.packedGroup 6 0x2439b80f3019217640ff400b800203cc3f580ed01521cd400384330e1a14c402d802100f2295c397809b11be227c473839d08222372004c7350a62001e064873a8003032439d80ef000203cc3988729058a09b421785a118b205bc39c40018e6e001c004800b000202a402d8c9b0119002e004800701e610d4216843309762c8c7278341064a009c1a283f5007e189403f80cf15660342004c00701e6002402d800b09762c8c3128341064a00fc006400b800e002421a842d0016010c5468621006a3502005c0070016000600080f30ded002e00480f30152001c1ae800b06e200fc0318e40801702a4317800901e6001c0468edf04123d74031400980b6001c00480ef01e61cc401480a9001612ec1a08325007e00ec21a842d072201a2006c0f30e6203bc01480a9086a10b403f80cf07220342005c007001202a40798731086a10b4318862706ba01bc021800b12123b7c53b80bb04e61c9a004c0a901e624d45918e8d01b9001e0548007001a001c07987310482001c31180511a81001e07780f30dee002402d80f3018a0dc400880071cda045c17e84db002a189400b8ccf002616bc5674017804e03cc1b88b9703b61cd439481cb103e38f471140158866014c0074007817a001c7208627047218c2008c0a901bd0026054800901e61bdc07980c511f6316c2198ca7085a00441fc80a906b617347cf4011804e082c0688433194e03cc06283711c7a004405480c71b96165a008c02711f610cc6538231045602a4072835b052e3dc40a8814d03b20db2006c015022d0026079870300b1001e1a58a8a800b031429587308007001c1708003003a029411281968007029400180230c26001400180071ca603b42944007800603b400280a500460034309804f0ebe001c2e7851e800f0024002800301da008c00686130ebe013c003872101163374466887502ae232a006c01d000603b4112802d080e000c00e80a5004600e413d81d1010a150c2ce858f009a0cd425e8944800f002400e800301da02940034009803a000c16780ed004601dc03981491ac208a41bb8d8b158a06aa003cd610452055413d4005803a000c076808700be0294002822500590016001803900460074203817f03222ad42d885130a0e2ab413d8caf0b3a1dac2c784e90055000e0778011000a01340508007000600e41ac80df072e083a003c005009a004401c80d914de012a002c00d000a009c004827f003a09f400381cf0022089401f8319062e36c4044873112362ca462c8046801b009c004827d04fe078c15b801d000e073c002801101420da41928a551d6e007c4b54009800a009c01c800906120074169840f001a1fac2308a3104950036207801d05a6089425a8ad3098a0702004c02708fe00741128369002e1cc2003c005014200740038009000a009c00e8225007e0c64020831700ca015c16982490969002600280270022007413e827f05a6002418c8041062e006c39881491b62074448d80468013001400e80a1000f00e41cb846a800b009c00e83690062002402b800504fe0adc006800709160a42006c2b70142122c2094007804e001413f82b7003a0da40188057014200246c280390022122c03a802501bd001600e8039000a1674013836900ae00c400480110032003401780070dc600cc15f828d06e200f406181010a7e38d401b852d09560152019c01d0062015c006802f000e1cc400880a100660252017c2b7173e2ee408a4019803a00e4002859d004e0da402b822509222ca40e08019056e285467e4019804e00741128369007200142ce8b2918b20704301849100ae00c40048011000e1b8c08180ad0b1a00bc56981a914fe039c00c40379c6a0062017c0a1003a1fac0618ad1048e0a2c5d74005804e0da402b8031001200741128039005e001413f86e300e215ec0d0800d04920dc40248116801b17dc25a4005803a073c02b8031002202841128039056e3614002800d0067030c00fcad1175d00360f182b7003a29b425a4005856e12440028d0f003e25bc03a8a3302c50016002800d024100be013836900ae00c4004801d005e06640cf87eb158a12d4048803303ee09fa019c027003a089401c8ad31ed60702018c01d05a6015a004c00306d2009c008801d044a00e400481cf1b6200c4019891b006e09fc371810f096a30a41248071038213640f840338062007400481cf06d2009c0308067006e00cc0088db1000600741128039096a1244056830d02d9019e019802f002200740e78db118b2336c3a68b13146230a403340618022000c01c8e6c808f0074112809e8063004400e8009039e36c4001800b06d21fac22e8027002200e408b8e6d0af6246c13f80808013002c1b480270022007411280390b3a011c02b80310fd611746e88009022e3df42b98db1012500c600e8057021e089425a81c11efa00c2004c0110006018400e802706d2015c087800b001200e43f5845d044e0a2c26f80b5172e07d2030c0390a31015e398801d044a09f423f8017818a181c00b4047803a32ac01c858d0b3a000c1b480270022028407a80371cda043c6f381ad051e05446d58ce2807b1fac1b8813115a201f201bc01d044a00da008c01d0a720044018cd2f13210046052801d0a7200e4023843501f603cc018801105c624e46dc845d000100ee5888ede8023) (q (ReplayFast.packedGroup 4 0x1c3968735000a00442d080130e721c3427e80448027000c003872d01a21cd43b1871109fa134427f4005800a1cda008c0ed02e2004404b87390006001c3968735056a1c32008c003000e1cb439a873909fa112c12f8c390df61acc48982f307f5003e00480ed02e20014294800f0006002413c836f01da05c4003873900f61c32007c003001203b40b88007000a1cb439a87210026140438e82a90e3100260068728800b0034004877d04360012006c2d9001a00440b2800f0e5d00460088736801f003c00a821f0019005600680110e6e0e240068c590b42001c396835f088a023c398846d0856027439240138006001c39687350e3614043904005811e0012006c73900061cd4003872d1d76003437f401180061cd400881cb0006001c13687350e5a0a0434f869d1d761ce2008c6330002000c0078b2f000e09b439a873904c6316416a82d70b4230c439381c309f61bbc50585d70d42194c06886651499003e39d8003001d001e0008006801f1cd4668870b001b1a8c0c5400b994a07e2004c00100b60ac4076817c800f0ac402d400181e61cc40018001086602a407680090e1a016c01080070e5e38146c982fb0aa61ce2003c009000203b438680210e6a001c298800b0c6a1c9c16682751c42003a004c009000d002e003800b0013) (ReplayFast.packedGroup 2 0x1a1ca400380ed00021924016870d000605fc27d8001000e1cb439a80d108e21404390800b04461c8a000c73b0002000c0048005055a2a742978213097e03b40b880070e5a1cd439c870d05562aa423d8ec70e4201740db80da800b0004001800f00122a7429780ed02e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19928 : (runProg 6 (evenMask 217) (s19928,get4 s19928 0) p19928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3981 u8 8) u15 15) u72 72) u79 79)
  have u81 := (R (R (R (R Z3982 u8 8) u15 15) u72 72) u79 79)
  have u33 := (R (R (R (R Z3983 u8 8) u15 15) u72 72) u79 79)
  have u97 := (R (R (R (R Z3984 u8 8) u15 15) u72 72) u79 79)
  have u20 := (R (R (R (R (R Z4768 u8 8) u15 15) u72 72) u79 79) u84 84)
  have u39 := (R (R (R (R (R Z4776 u8 8) u15 15) u72 72) u79 79) u103 103)
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s19928 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6755,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1344,(R (R Z7839 u64 64) u128 128),Z1344,Z1344⟩,Z2189,Z3044⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6971,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1468 29),(R (R Z2459 u16 16) u64 64),Z3496⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z7355 u44 44) u108 108),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1752,Z2750,Z3880⟩,⟨⟨Z1143,Z7654,Z1143,Z1143⟩,Z1957,Z2879,(R (R Z4864 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6810,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1382,Z2241,Z3082⟩,⟨⟨Z491,(R (R Z7061 u44 44) u108 108),Z491,Z491⟩,(R u29 Z1505 29),(R u113 Z2549 113),Z3617⟩,⟨⟨(R u20 Z991 20),Z7508,(R u20 Z991 20),(R u20 Z991 20)⟩,(R (R Z1814 u97 97) u103 103),Z2778,(R (R (R (R Z4769 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1181,(R (R Z7698 u44 44) u108 108),Z1181,Z1181⟩,(R u39 Z1996 39),Z2946,(R (R Z5066 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6834,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1403,(R u45 Z2332 45),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z7174,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u29 Z1554 29),(R u113 Z2613 113),Z3710⟩,⟨⟨(R u20 Z1007 20),Z7553,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z1847,Z2818,(R (R Z4801 u8 8) u72 72)⟩,⟨⟨(R u20 Z1208 20),(R (R Z7731 u64 64) u128 128),(R u20 Z1208 20),(R u20 Z1208 20)⟩,Z2073,Z2988,(R (R Z5248 u15 15) u79 79)⟩⟩,⟨⟨⟨Z267,(R (R Z6862 u64 64) u128 128),Z267,Z267⟩,(R u12 Z1423 12),(R u109 Z2364 109),Z3331⟩,⟨⟨(R Z696 u13 13),Z7266,(R Z696 u13 13),(R Z696 u13 13)⟩,(R (R Z1630 u16 16) u64 64),Z2668,Z3826⟩,⟨⟨Z1118,(R (R Z7605 u44 44) u108 108),Z1118,Z1118⟩,(R u109 Z1905 109),Z2850,(R (R Z4835 u8 8) u72 72)⟩,⟨⟨(R Z1278 u17 17),(R (R Z7778 u44 44) u108 108),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R Z2158 u44 44),Z3016,(R (R Z5310 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6772 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1349,(R (R Z7852 u64 64) u128 128),Z1349,Z1349⟩,Z2229,Z3049⟩,⟨⟨(R u1 Z414 1),(R (R Z6991 u64 64) u128 128),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z2482 u108 108) u128 128),Z3536⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1761 u97 97),Z2763,Z3885⟩,⟨⟨Z1147,(R (R Z7667 u44 44) u108 108),Z1147,Z1147⟩,Z1966,(R Z2888 u128 128),(R (R Z4875 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6817 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1388,(R u45 Z2306 45),(R Z3100 u128 128)⟩,⟨⟨Z503,(R (R Z7100 u44 44) u108 108),Z503,Z503⟩,(R u29 Z1509 29),(R u113 Z2553 113),Z3635⟩,⟨⟨(R u20 Z995 20),(R (R Z7515 u44 44) u108 108),(R u20 Z995 20),(R u20 Z995 20)⟩,Z1819,Z2782,(R (R (R (R Z4773 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1187,(R (R Z7704 u64 64) u128 128),Z1187,Z1187⟩,(R u39 Z2031 39),Z2965,(R (R Z5072 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6840,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1407,(R u45 Z2336 45),Z3211⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z7182,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u29 Z1566 29),(R u113 Z2617 113),Z3733⟩,⟨⟨(R u93 Z1070 93),Z7570,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1854,Z2831,(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z1216,(R (R Z7741 u44 44) u108 108),Z1216,Z1216⟩,(R Z2082 u72 72),Z2992,(R (R Z5256 u15 15) u79 79)⟩⟩,⟨⟨⟨Z290,Z6870,Z290,Z290⟩,(R u12 Z1429 12),(R u45 (R u39 Z2384 39) 45),Z3339⟩,⟨⟨(R u80 Z712 80),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u80 Z1640 80),(R Z2678 u84 84),Z3854⟩,⟨⟨Z1124,(R (R Z7612 u44 44) u108 108),Z1124,Z1124⟩,Z1924,(R Z2861 u64 64),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R u93 Z1292 93),(R (R Z7797 u44 44) u108 108),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2170,Z3029,Z5547⟩⟩⟩,⟨⟨⟨⟨Z35,Z6795,Z35,Z35⟩,Z1355,Z2233,Z3056⟩,⟨⟨(R u65 Z446 65),(R (R Z7009 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1489 93),(R u113 Z2508 113),Z3570⟩,⟨⟨Z980,Z7490,Z980,Z980⟩,(R u39 Z1770 39),Z2770,(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z1167,(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),Z1167,Z1167⟩,Z1972,(R Z2892 u128 128),(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6822 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1392,(R u109 Z2315 109),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R Z508 u76 76),Z7120,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u93 Z1529 93),(R u113 Z2557 113),Z3653⟩,⟨⟨(R u20 Z999 20),(R (R Z7521 u64 64) u128 128),(R u20 Z999 20),(R u20 Z999 20)⟩,Z1825,(R u39 Z2795 39),(R (R (R (R Z4778 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1198,(R (R Z7711 u64 64) u128 128),Z1198,Z1198⟩,(R u39 Z2038 39),Z2978,(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6848,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1411,(R u109 Z2356 109),(R Z3237 u61 61)⟩,⟨⟨(R u12 Z579 12),(R (R Z7247 u64 64) u128 128),(R u12 Z579 12),(R u12 Z579 12)⟩,(R u93 Z1583 93),(R u20 Z2646 20),Z3759⟩,⟨⟨(R u93 Z1083 93),(R (R Z7577 u64 64) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1863,(R Z2837 u103 103),(R (R Z4817 u8 8) u72 72)⟩,⟨⟨Z1236,(R (R Z7749 u44 44) u108 108),Z1236,Z1236⟩,(R u109 Z2115 109),Z2996,(R (R Z5283 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z6894 u44 44) u108 108),(R Z294 u72 72),(R Z294 u72 72)⟩,Z1440,(R u45 (R u39 Z2396 39) 45),Z3434⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z7331 u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,(R Z1654 u128 128),(R u113 Z2713 113),Z3866⟩,⟨⟨Z1132,(R (R Z7632 u64 64) u128 128),Z1132,Z1132⟩,Z1943,(R Z2866 u64 64),(R (R Z4848 u8 8) u72 72)⟩,⟨⟨Z1328,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z1328,Z1328⟩,Z2180,Z3033,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6802,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1359,(R Z2237 u108 108),(R Z3076 u44 44)⟩,⟨⟨(R u12 Z471 12),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u29 Z1501 29),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3595⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z7501,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1801,Z2774,(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1177,(R (R Z7686 u64 64) u128 128),Z1177,Z1177⟩,Z1976,(R u113 Z2933 113),(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6828 u64 64) u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1396,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u12 Z521 12),(R (R Z7154 u44 44) u108 108),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u93 Z1533 93),(R u113 Z2603 113),Z3680⟩,⟨⟨(R u20 Z1003 20),(R (R Z7546 u44 44) u108 108),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1834,(R u39 Z2804 39),(R (R (R (R Z4782 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨(R u20 Z1202 20),(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R Z2056 u8 8),Z2984,(R (R Z5231 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6856 u44 44) u108 108),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u20 Z1418 20),(R u109 Z2360 109),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z671,Z7251,Z671,Z671⟩,Z1606,Z2660,Z3763⟩,⟨⟨Z1108,Z7584,Z1108,Z1108⟩,(R Z1868 u108 108),Z2843,(R (R Z4824 u8 8) u72 72)⟩,⟨⟨(R (R Z1252 u72 72) u84 84),(R (R Z7769 u44 44) u108 108),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,(R Z2133 u97 97),Z3005,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z299 u72 72),Z6920,(R Z299 u72 72),(R Z299 u72 72)⟩,(R (R Z1460 u76 76) u84 84),Z2435,Z3455⟩,⟨⟨(R Z908 u17 17),(R (R Z7346 u44 44) u108 108),(R Z908 u17 17),(R Z908 u17 17)⟩,(R Z1736 u33 33),(R Z2731 u125 125),Z3876⟩,⟨⟨Z1136,Z7637,Z1136,Z1136⟩,Z1949,Z2872,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1337,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z1337,Z1337⟩,(R Z2185 u108 108),Z3038,Z5747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1345,(R (R Z7841 u64 64) u128 128),Z1345,Z1345⟩,Z2203,Z3046⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z6975 u44 44) u108 108),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u29 Z1470 29),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3528⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z7363 u44 44) u108 108),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1755,Z2752,Z3881⟩,⟨⟨Z1144,(R (R Z7660 u44 44) u108 108),Z1144,Z1144⟩,Z1960,Z2882,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6811 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1383,(R u45 Z2297 45),Z3087⟩,⟨⟨Z492,Z7086,Z492,Z492⟩,(R u29 Z1506 29),(R u113 Z2550 113),Z3619⟩,⟨⟨(R u20 Z992 20),(R (R Z7511 u64 64) u128 128),(R u20 Z992 20),(R u20 Z992 20)⟩,(R Z1815 u97 97),Z2779,(R (R (R (R Z4770 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1182,Z7699,Z1182,Z1182⟩,(R u39 Z1998 39),Z2958,(R (R Z5069 u15 15) u79 79)⟩⟩,⟨⟨⟨Z139,Z6835,Z139,Z139⟩,Z1404,(R u45 Z2333 45),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z7179,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u29 Z1555 29),(R u113 Z2614 113),Z3715⟩,⟨⟨(R u20 Z1008 20),(R (R Z7556 u64 64) u128 128),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z1848,Z2820,(R (R Z4802 u8 8) u72 72)⟩,⟨⟨Z1210,Z7733,Z1210,Z1210⟩,(R (R Z2079 u72 72) u103 103),Z2989,(R (R Z5251 u15 15) u79 79)⟩⟩,⟨⟨⟨Z281,(R (R Z6863 u44 44) u108 108),Z281,Z281⟩,(R u20 Z1424 20),(R u109 Z2365 109),Z3333⟩,⟨⟨(R u80 Z708 80),(R (R Z7271 u64 64) u128 128),(R u80 Z708 80),(R u80 Z708 80)⟩,(R (R Z1631 u16 16) u64 64),Z2671,Z3827⟩,⟨⟨Z1119,Z7606,Z1119,Z1119⟩,(R u109 Z1906 109),Z2853,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7780 u44 44) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2159 u44 44),Z3018,(R (R Z5311 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6778 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1350,Z2230,Z3050⟩,⟨⟨(R u65 Z434 65),(R (R Z6994 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1484 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3559⟩,⟨⟨Z936,(R (R Z7387 u64 64) u128 128),Z936,Z936⟩,(R Z1762 u97 97),Z2764,Z3886⟩,⟨⟨Z1154,(R (R Z7668 u44 44) u108 108),Z1154,Z1154⟩,Z1967,Z2889,(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6818,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1389,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z504,Z7103,Z504,Z504⟩,(R u29 Z1510 29),(R u113 Z2554 113),Z3639⟩,⟨⟨(R u20 Z996 20),Z7516,(R u20 Z996 20),(R u20 Z996 20)⟩,Z1821,Z2783,(R (R (R (R Z4774 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1195,(R (R Z7705 u44 44) u108 108),Z1195,Z1195⟩,(R u39 Z2032 39),Z2973,Z5117⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z6841 u44 44) u108 108),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1408,(R u45 Z2337 45),(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u12 Z567 12),(R (R Z7208 u44 44) u108 108),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u29 Z1568 29),Z2626,Z3737⟩,⟨⟨(R u93 Z1076 93),(R (R Z7571 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1856,(R Z2834 u103 103),(R (R Z4812 u8 8) u72 72)⟩,⟨⟨(R u20 Z1219 20),Z7742,(R u20 Z1219 20),(R u20 Z1219 20)⟩,Z2083,Z2993,(R (R Z5257 u15 15) u79 79)⟩⟩,⟨⟨⟨Z291,(R (R Z6873 u64 64) u128 128),Z291,Z291⟩,(R u20 (R u12 Z1430 12) 20),(R u45 Z2385 45),Z3341⟩,⟨⟨(R Z722 u77 77),(R (R Z7291 u64 64) u128 128),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u80 Z1644 80),(R Z2679 u84 84),Z3860⟩,⟨⟨Z1127,(R (R Z7614 u44 44) u108 108),Z1127,Z1127⟩,Z1936,Z2863,(R (R Z4845 u8 8) u72 72)⟩,⟨⟨(R u93 Z1293 93),(R (R Z7798 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2171,Z3030,Z5550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6799 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1356,Z2234,Z3061⟩,⟨⟨(R u65 Z447 65),Z7010,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1490 93),(R u113 Z2511 113),Z3572⟩,⟨⟨Z981,(R (R Z7494 u44 44) u108 108),Z981,Z981⟩,(R Z1789 u33 33),Z2771,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z1169,Z7674,Z1169,Z1169⟩,Z1973,(R u113 Z2921 113),(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6823,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1393,(R u109 Z2318 109),Z3158⟩,⟨⟨(R Z509 u76 76),Z7124,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1530 93),(R u113 Z2558 113),Z3672⟩,⟨⟨(R u20 Z1000 20),(R (R Z7532 u44 44) u108 108),(R u20 Z1000 20),(R u20 Z1000 20)⟩,Z1828,Z2796,(R (R (R (R Z4779 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1199,(R (R Z7712 u44 44) u108 108),Z1199,Z1199⟩,Z2041,Z2979,(R (R Z5215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6849 u44 44) u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1412,(R u109 Z2357 109),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z7248,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u93 Z1590 93),(R u20 Z2647 20),Z3760⟩,⟨⟨(R Z1091 u81 81),Z7579,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1865 u108 108),(R Z2838 u103 103),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1242,(R (R Z7752 u44 44) u108 108),Z1242,Z1242⟩,(R u109 Z2116 109),Z2997,(R (R Z5294 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z6901,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1443,(R u109 Z2409 109),Z3451⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z7334,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,Z1712,(R u113 Z2714 113),Z3873⟩,⟨⟨Z1133,Z7634,Z1133,Z1133⟩,Z1945,Z2867,(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1330,Z7804,Z1330,Z1330⟩,Z2182,Z3034,Z5660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z6805 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1360,(R Z2238 u108 108),(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u12 Z472 12),(R (R Z7033 u64 64) u128 128),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u29 Z1502 29),(R u49 Z2525 49),Z3596⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z7505 u44 44) u108 108),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1811,Z2775,(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1178,(R (R Z7690 u44 44) u108 108),Z1178,Z1178⟩,(R u39 Z1983 39),(R u113 Z2934 113),(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6830,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1400,Z2329,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u12 Z522 12),(R (R Z7156 u44 44) u108 108),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u93 Z1534 93),(R u113 Z2604 113),Z3691⟩,⟨⟨(R u20 Z1004 20),(R (R Z7547 u44 44) u108 108),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1837,(R u39 Z2807 39),(R (R (R (R Z4783 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1203,Z7719,Z1203,Z1203⟩,Z2067,Z2985,(R (R Z5234 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6857,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u12 Z1419 12),(R u109 Z2361 109),(R Z3263 u125 125)⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z7257,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R Z1627 u16 16),Z2662,Z3764⟩,⟨⟨Z1111,(R (R Z7587 u64 64) u128 128),Z1111,Z1111⟩,(R Z1869 u108 108),Z2844,(R (R Z4825 u8 8) u72 72)⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z7770,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,Z2136,Z3006,(R (R Z5307 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),Z6926,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,(R (R Z1463 u76 76) u84 84),(R (R Z2456 u44 44) u64 64),Z3456⟩,⟨⟨Z926,Z7349,Z926,Z926⟩,Z1749,Z2734,Z3877⟩,⟨⟨Z1137,Z7638,Z1137,Z1137⟩,Z1951,Z2873,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1341,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z1341,Z1341⟩,(R Z2186 u108 108),Z3041,Z5785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6757 u44 44) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1347,(R (R Z7842 u64 64) u128 128),Z1347,Z1347⟩,Z2209,Z3047⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z6985 u44 44) u108 108),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R u29 Z1473 29),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3531⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z7370 u44 44) u108 108),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,(R Z1759 u97 97),Z2754,Z3882⟩,⟨⟨Z1145,Z7661,Z1145,Z1145⟩,Z1962,Z2885,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6812,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1384,(R u45 Z2298 45),Z3093⟩,⟨⟨Z495,Z7091,Z495,Z495⟩,(R u29 Z1507 29),(R u113 Z2551 113),Z3620⟩,⟨⟨(R u20 Z993 20),Z7512,(R u20 Z993 20),(R u20 Z993 20)⟩,(R (R Z1817 u97 97) u103 103),Z2780,(R (R (R (R Z4771 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1183,Z7700,Z1183,Z1183⟩,(R u39 Z2001 39),Z2959,(R (R Z5070 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z6838 u64 64) u128 128),Z141,Z141⟩,Z1405,(R u45 Z2334 45),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z7180,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u29 Z1557 29),(R u113 Z2615 113),Z3716⟩,⟨⟨(R u20 Z1009 20),Z7567,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1850,Z2822,(R (R Z4803 u8 8) u72 72)⟩,⟨⟨(R u20 Z1212 20),(R (R Z7734 u44 44) u108 108),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R (R Z2080 u72 72) u103 103),Z2990,(R (R Z5254 u15 15) u79 79)⟩⟩,⟨⟨⟨Z282,(R (R Z6864 u44 44) u108 108),Z282,Z282⟩,(R u12 Z1425 12),Z2382,Z3335⟩,⟨⟨(R u80 Z709 80),(R (R Z7272 u44 44) u108 108),(R u80 Z709 80),(R u80 Z709 80)⟩,(R (R Z1632 u16 16) u64 64),(R Z2676 u84 84),Z3829⟩,⟨⟨Z1121,Z7608,Z1121,Z1121⟩,(R u109 Z1917 109),Z2856,(R (R Z4837 u8 8) u72 72)⟩,⟨⟨(R u93 Z1286 93),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2160 u44 44),Z3026,(R (R Z5312 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6793,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1353,Z2231,Z3051⟩,⟨⟨(R u65 Z440 65),Z7001,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u93 Z1485 93),(R u113 Z2506 113),Z3564⟩,⟨⟨(R u20 Z941 20),(R (R Z7397 u64 64) u128 128),(R u20 Z941 20),(R u20 Z941 20)⟩,(R Z1763 u97 97),Z2768,(R (R (R (R Z4751 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1155,(R (R Z7669 u44 44) u108 108),Z1155,Z1155⟩,Z1969,(R Z2890 u128 128),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6820,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1390,(R u109 Z2313 109),(R Z3102 u108 108)⟩,⟨⟨(R Z506 u76 76),(R (R Z7111 u44 44) u108 108),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u93 Z1527 93),(R u113 Z2555 113),Z3641⟩,⟨⟨(R u20 Z997 20),Z7517,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1822,Z2785,(R (R (R (R Z4775 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1196,Z7706,Z1196,Z1196⟩,(R u39 Z2033 39),Z2975,Z5150⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z6842,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z1409,(R u45 Z2338 45),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u12 Z568 12),(R (R Z7231 u44 44) u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u93 Z1580 93),Z2628,Z3756⟩,⟨⟨(R u93 Z1077 93),Z7572,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1857,Z2835,(R (R Z4814 u8 8) u72 72)⟩,⟨⟨Z1229,(R (R Z7747 u64 64) u128 128),Z1229,Z1229⟩,(R u45 Z2084 45),Z2994,(R (R Z5271 u15 15) u79 79)⟩⟩,⟨⟨⟨Z292,(R (R Z6880 u64 64) u128 128),Z292,Z292⟩,(R u12 Z1432 12),(R u45 (R u39 Z2393 39) 45),Z3385⟩,⟨⟨(R u80 Z819 80),(R (R Z7313 u44 44) u108 108),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u80 Z1646 80),(R Z2680 u84 84),Z3861⟩,⟨⟨Z1128,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1128,Z1128⟩,Z1937,(R Z2864 u64 64),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R Z1304 u81 81),(R (R Z7799 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2172,Z3031,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6800,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1357,Z2235,Z3067⟩,⟨⟨(R Z455 u77 77),(R (R Z7017 u44 44) u108 108),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1493 93),(R u113 Z2512 113),Z3589⟩,⟨⟨(R (R Z983 u81 81) u84 84),Z7495,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1799,Z2772,(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1170,(R (R Z7677 u64 64) u128 128),Z1170,Z1170⟩,Z1974,(R u113 Z2927 113),(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6824,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1394,(R u109 Z2319 109),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z511 u76 76),(R (R Z7127 u64 64) u128 128),(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1531 93),(R u49 Z2589 49),Z3675⟩,⟨⟨(R u20 Z1001 20),Z7535,(R u20 Z1001 20),(R u20 Z1001 20)⟩,Z1830,(R u39 Z2797 39),(R (R (R (R Z4780 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1200,(R (R Z7714 u44 44) u108 108),Z1200,Z1200⟩,Z2044,Z2982,(R (R Z5219 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6850,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1413,(R u109 Z2358 109),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z7249,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,(R u93 Z1592 93),(R u20 Z2648 20),Z3761⟩,⟨⟨Z1095,Z7580,Z1095,Z1095⟩,(R Z1866 u108 108),(R Z2839 u103 103),(R (R Z4822 u8 8) u72 72)⟩,⟨⟨(R (R Z1248 u72 72) u84 84),(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u109 Z2121 109),Z2998,(R (R Z5295 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z6910 u44 44) u108 108),(R Z296 u72 72),(R Z296 u72 72)⟩,Z1446,(R u109 Z2411 109),Z3452⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z7336 u44 44) u108 108),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,Z1723,(R u113 Z2719 113),Z3874⟩,⟨⟨Z1134,Z7635,Z1134,Z1134⟩,Z1946,Z2869,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1335,(R (R Z7807 u64 64) u128 128),Z1335,Z1335⟩,(R Z2183 u108 108),Z3035,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6806,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1364,(R Z2239 u108 108),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u12 Z475 12),Z7037,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u29 Z1503 29),(R u49 Z2528 49),Z3614⟩,⟨⟨(R Z988 u81 81),Z7506,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z1812 u97 97) u103 103),Z2776,(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1179,(R (R Z7696 u64 64) u128 128),Z1179,Z1179⟩,(R u39 Z1984 39),(R u113 Z2939 113),(R (R Z5058 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6831,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1401,(R u45 Z2330 45),(R Z3183 u61 61)⟩,⟨⟨Z554,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z554,Z554⟩,(R u93 Z1535 93),(R u113 Z2605 113),Z3707⟩,⟨⟨(R u20 Z1005 20),(R (R Z7550 u44 44) u108 108),(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z1844 u44 44),Z2815,(R (R Z4799 u8 8) u72 72)⟩,⟨⟨Z1205,(R (R Z7722 u64 64) u128 128),Z1205,Z1205⟩,Z2068,Z2986,(R (R Z5236 u15 15) u79 79)⟩⟩,⟨⟨⟨Z247,Z6858,Z247,Z247⟩,(R u20 (R u12 Z1421 12) 20),(R u109 Z2362 109),Z3317⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z7258 u44 44) u108 108),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R Z1628 u64 64),Z2665,Z3771⟩,⟨⟨Z1114,(R (R Z7598 u44 44) u108 108),Z1114,Z1114⟩,(R Z1870 u108 108),Z2846,(R (R Z4826 u8 8) u72 72)⟩,⟨⟨Z1254,(R (R Z7775 u64 64) u128 128),Z1254,Z1254⟩,Z2144,Z3009,(R (R Z5308 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),Z6948,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R (R Z1464 u76 76) u84 84),(R (R Z2457 u16 16) u44 44),Z3458⟩,⟨⟨Z927,Z7351,Z927,Z927⟩,Z1750,Z2748,Z3878⟩,⟨⟨Z1140,Z7639,Z1140,Z1140⟩,Z1953,Z2876,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨Z1342,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z1342,Z1342⟩,Z2187,Z3042,(R (R Z6747 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1348,(R (R Z7850 u64 64) u128 128),Z1348,Z1348⟩,(R Z2212 u44 44),Z3048⟩,⟨⟨(R u1 Z408 1),Z6987,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1477 29),(R u80 Z2470 80),Z3533⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z7376 u64 64) u128 128),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,(R Z1760 u97 97),Z2762,Z3883⟩,⟨⟨Z1146,(R (R Z7666 u64 64) u128 128),Z1146,Z1146⟩,Z1963,(R Z2887 u128 128),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6814,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1385,(R u45 Z2302 45),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z502,Z7099,Z502,Z502⟩,(R u29 Z1508 29),(R u113 Z2552 113),Z3632⟩,⟨⟨(R u20 Z994 20),Z7513,(R u20 Z994 20),(R u20 Z994 20)⟩,Z1818,Z2781,(R (R (R (R Z4772 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1184,Z7701,Z1184,Z1184⟩,Z2030,Z2962,(R (R Z5071 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z6839,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1406,(R u45 Z2335 45),(R Z3209 u125 125)⟩,⟨⟨(R Z562 u76 76),(R (R Z7181 u44 44) u108 108),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u29 Z1564 29),(R u113 Z2616 113),Z3722⟩,⟨⟨(R u29 Z1044 29),Z7569,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1851,Z2828,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u20 Z1214 20),Z7735,(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R (R Z2081 u72 72) u103 103),Z2991,(R (R Z5255 u15 15) u79 79)⟩⟩,⟨⟨⟨Z283,(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),Z283,Z283⟩,(R u20 (R u12 Z1427 12) 20),(R u45 Z2383 45),Z3337⟩,⟨⟨(R u80 Z711 80),(R (R Z7274 u44 44) u108 108),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u80 Z1638 80),(R Z2677 u84 84),Z3830⟩,⟨⟨Z1122,(R (R Z7611 u64 64) u128 128),Z1122,Z1122⟩,(R (R Z1920 u97 97) u103 103),Z2859,(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u93 Z1287 93),(R (R Z7786 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2162 u44 44),Z3028,Z5451⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6794,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1354,Z2232,Z3054⟩,⟨⟨(R u65 Z441 65),(R (R Z7002 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1486 93),(R u113 Z2507 113),Z3566⟩,⟨⟨Z979,Z7489,Z979,Z979⟩,Z1765,Z2769,(R (R Z4754 u8 8) u72 72)⟩,⟨⟨Z1158,(R (R Z7671 u44 44) u108 108),Z1158,Z1158⟩,Z1971,(R Z2891 u128 128),(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6821,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1391,(R u109 Z2314 109),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R Z507 u76 76),Z7119,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u93 Z1528 93),(R u113 Z2556 113),Z3645⟩,⟨⟨(R u20 Z998 20),Z7518,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1824,Z2787,(R (R (R (R Z4777 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1197,Z7708,Z1197,Z1197⟩,(R u39 Z2035 39),Z2976,(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z6847 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1410,(R u45 Z2339 45),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u12 Z573 12),(R (R Z7237 u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u93 Z1581 93),Z2645,Z3758⟩,⟨⟨(R u93 Z1082 93),Z7574,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1860,(R Z2836 u103 103),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1231,(R (R Z7748 u44 44) u108 108),Z1231,Z1231⟩,(R u109 Z2110 109),Z2995,(R (R Z5272 u15 15) u79 79)⟩⟩,⟨⟨⟨Z293,(R (R Z6883 u64 64) u128 128),Z293,Z293⟩,(R u20 (R u12 Z1433 12) 20),(R u45 Z2394 45),Z3433⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z7321,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,(R u80 Z1649 80),(R u113 Z2708 113),Z3864⟩,⟨⟨Z1131,(R (R Z7622 u64 64) u128 128),Z1131,Z1131⟩,Z1940,(R Z2865 u64 64),(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1307,(R (R Z7801 u44 44) u108 108),Z1307,Z1307⟩,Z2179,Z3032,Z5605⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6801,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1358,(R Z2236 u108 108),(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z459,(R (R Z7020 u44 44) u108 108),Z459,Z459⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2515 113),Z3591⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z7500 u64 64) u128 128),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1800,Z2773,(R (R Z4758 u8 8) u72 72)⟩,⟨⟨Z1175,(R (R Z7684 u64 64) u128 128),Z1175,Z1175⟩,Z1975,(R u113 Z2928 113),(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6825,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1395,(R u109 Z2322 109),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z512,(R (R Z7138 u44 44) u108 108),Z512,Z512⟩,(R u93 Z1532 93),(R u113 Z2602 113),Z3677⟩,⟨⟨(R u20 Z1002 20),(R (R Z7545 u64 64) u128 128),(R u20 Z1002 20),(R u20 Z1002 20)⟩,Z1831,Z2802,(R (R (R (R Z4781 u8 8) u15 15) u72 72) u79 79)⟩,⟨⟨Z1201,(R (R Z7716 u44 44) u108 108),Z1201,Z1201⟩,Z2047,Z2983,(R (R Z5221 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6855 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u12 Z1416 12),(R u109 Z2359 109),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z7250 u44 44) u108 108),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,(R u93 Z1594 93),Z2659,Z3762⟩,⟨⟨Z1107,Z7582,Z1107,Z1107⟩,Z1867,Z2841,(R (R Z4823 u8 8) u72 72)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z7758 u64 64) u128 128),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R u109 Z2122 109),Z2999,(R (R Z5296 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z297 u72 72),Z6919,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1452,(R u109 Z2420 109),Z3454⟩,⟨⟨(R u20 Z894 20),(R (R Z7342 u64 64) u128 128),(R u20 Z894 20),(R u20 Z894 20)⟩,(R Z1735 u33 33),(R u113 Z2720 113),Z3875⟩,⟨⟨Z1135,(R (R Z7636 u44 44) u108 108),Z1135,Z1135⟩,Z1948,Z2870,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨Z1336,(R (R Z7814 u64 64) u128 128),Z1336,Z1336⟩,(R Z2184 u108 108),Z3037,Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6807,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1381,(R Z2240 u108 108),Z3080⟩,⟨⟨Z478,(R (R Z7046 u44 44) u108 108),Z478,Z478⟩,(R u29 Z1504 29),(R u49 Z2532 49),Z3615⟩,⟨⟨(R u20 Z990 20),Z7507,(R u20 Z990 20),(R u20 Z990 20)⟩,(R (R Z1813 u97 97) u103 103),Z2777,(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1180,Z7697,Z1180,Z1180⟩,(R u39 Z1987 39),(R Z2942 u125 125),(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6833,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1402,(R u45 Z2331 45),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z558,(R (R Z7171 u64 64) u128 128),Z558,Z558⟩,(R u93 Z1536 93),(R u113 Z2612 113),Z3708⟩,⟨⟨(R u20 Z1006 20),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z1845,Z2817,(R (R Z4800 u8 8) u72 72)⟩,⟨⟨(R u20 Z1206 20),(R (R Z7729 u64 64) u128 128),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2070,Z2987,(R (R Z5243 u15 15) u79 79)⟩⟩,⟨⟨⟨Z256,Z6859,Z256,Z256⟩,(R u20 Z1422 20),(R u109 Z2363 109),Z3328⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R (R Z7265 u44 44) u108 108),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R (R Z1629 u16 16) u64 64),Z2666,Z3823⟩,⟨⟨Z1117,(R (R Z7604 u64 64) u128 128),Z1117,Z1117⟩,(R u45 (R u39 Z1873 39) 45),Z2847,(R (R Z4831 u8 8) u72 72)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7776 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2157 u44 44),Z3011,(R (R Z5309 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z6952 u44 44) u108 108),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R (R Z1465 u76 76) u84 84),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3495⟩,⟨⟨Z928,(R (R Z7352 u64 64) u128 128),Z928,Z928⟩,Z1751,Z2749,Z3879⟩,⟨⟨Z1142,(R (R Z7653 u44 44) u108 108),Z1142,Z1142⟩,Z1956,Z2878,(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z1343,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z1343,Z1343⟩,(R Z2188 u108 108),Z3043,Z6754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19928 ok19928)
