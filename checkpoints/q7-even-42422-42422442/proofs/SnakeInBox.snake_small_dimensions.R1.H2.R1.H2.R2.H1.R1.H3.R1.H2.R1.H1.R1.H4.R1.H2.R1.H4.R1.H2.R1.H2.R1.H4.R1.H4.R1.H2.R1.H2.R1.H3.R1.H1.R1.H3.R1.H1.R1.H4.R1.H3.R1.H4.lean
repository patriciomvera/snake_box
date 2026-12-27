import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s13245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6494001601647080685604) (lf 57349) (lf 57349)) (lf 1441187619047669808) (lf 68727329169461) (lf 9372080991117006307372)) (node (node (lf 95667109314694) (lf 8560226107782356140102) (lf 95667109314694) (lf 95667109314694)) (lf 44535388872717) (lf 3424537) (lf 131955086458956)) (node (lf 1351843) (lf 1810635) (lf 3211625) (lf 108860778528776)) (node (lf 16174817457) (lf 15638257831) (lf 954873083104755784) (lf 9002947934765865107470))) (node (node (node (lf 2483200005) (lf 114360215797796) (lf 2483200005) (lf 2483200005)) (lf 1613893) (lf 140204444672243) (lf 9150449850652492824628)) (node (node (lf 1543675923) (lf 134155988795496) (lf 1543675923) (lf 1543675923)) (lf 7583965257) (lf 3162407) (lf 139654620758136)) (node (lf 15637880999) (lf 1040479) (lf 3391869) (lf 6051198665889813790732)) (node (lf 135801968320663) (lf 16175145161) (lf 16643981379) (lf 7674638249566820237332))) (node (node (node (lf 4764852231) (lf 7674737344151785357360) (lf 4764852231) (lf 4764852231)) (lf 1646665) (lf 66528440295481) (lf 105565330604086)) (node (lf 712727) (lf 12544308438262509764628) (lf 3547567) (lf 7231790284410349322248)) (node (lf 59926672416805) (lf 1892515) (lf 10469531676) (lf 6789194529629104635916)) (node (lf 12953526455) (lf 132507057823949) (lf 98966515908636) (lf 8560226080294565445652))) (node (node (node (lf 9597722763) (lf 114361557975096) (lf 9597722763) (lf 9597722763)) (lf 13490512009) (lf 139104597410012) (lf 139650862661696)) (node (lf 156136825397268) (lf 135804116066455) (lf 3473749) (lf 7305703361494888349704)) (node (lf 96768768655502) (lf 15906676933) (lf 12080930868) (lf 6125057700878335901710)) (node (lf 2072757) (lf 62129856913489) (lf 7895990184446622285868) (lf 7305793441184017317910)))) (node (node (node (node (lf 1335429) (lf 7305703376888051138596) (lf 1335429) (lf 1335429)) (lf 1441187619047669808) (lf 9298276040563618513108) (lf 109962840309806)) (node (node (lf 3288457229) (lf 114362497499206) (lf 3288457229) (lf 3288457229)) (lf 112713566560397) (lf 3473693) (lf 117661971955796)) (node (lf 88255274414894044026257412) (lf 6241820701) (lf 3309935) (lf 9002947931467330224136)) (node (lf 31339638464533) (lf 16577781927) (lf 1135017065582231619) (lf 6493929535256949604372))) (node (node (node (lf 10000343173) (lf 7231952430489609371686) (lf 10000343173) (lf 10000343173)) (lf 7822338331541218279556) (lf 136905775440055) (lf 8855337974269622157364)) (node (lf 3557007381) (lf 132506252353737) (lf 3457325) (lf 6493884492663606050824)) (node (lf 15637717129) (lf 1843297) (lf 3506557) (lf 7305577262904345001996)) (node (lf 1107986675685179542) (lf 7449960523) (lf 17046683715) (lf 7674674278363839266836))) (node (node (node (lf 10134560903) (lf 127555160834096) (lf 10134560903) (lf 10134560903)) (lf 57729796874311) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 117659959222418) (lf 1761367) (lf 3162439) (lf 81372987424776)) (node (lf 130304007577741) (lf 1876069) (lf 1134992876326379548) (lf 7231952416195958210572)) (node (lf 16711622837) (lf 1957999) (lf 7822320292945868685340) (lf 134150351650836))) (node (node (node (lf 3020136461) (lf 7674737355146901635140) (lf 3020136461) (lf 3020136461)) (lf 13490495625) (lf 140204243271902) (lf 116561655005256)) (node (lf 1286285) (lf 16711950551) (lf 3424599) (lf 7674674271766769500168)) (node (lf 3288719405) (lf 7449944167) (lf 864791194952532022) (lf 8560027918612425900046)) (node (lf 1135012671294636188) (lf 132507192107185) (lf 7896017206044386557996) (lf 7674737329858134196246)))) (node (node (node (node (lf 1597575) (lf 7305739405685070168100) (lf 1597575) (lf 1597575)) (lf 565315) (lf 9298262528114529304756) (lf 117659421818926)) (node (node (lf 5436219407) (lf 134153707094086) (lf 5436219407) (lf 5436219407)) (lf 8707854109071898132676) (lf 3408159) (lf 139652204838996)) (node (lf 10846928735012479320070) (lf 15101305037) (lf 3277175) (lf 130851011411976)) (node (lf 1098979476296204436) (lf 13282196226605860044900) (lf 14362001443) (lf 8559964871516177481748))) (node (node (node (lf 11074117765) (lf 108862791794726) (lf 11074117765) (lf 11074117765)) (lf 1630279) (lf 140204310323415) (lf 7896125296833490157620)) (node (lf 83418980840616371454885892) (lf 1728595) (lf 3424567) (lf 6051171642093026263048)) (node (lf 15637880969) (lf 1843421) (lf 3506559) (lf 6789077436038792790028)) (node (lf 66524279136309) (lf 1941613) (lf 1117010363385823299) (lf 7305793440084505690132))) (node (node (node (lf 13355835527) (lf 8560172056890246201400) (lf 13355835527) (lf 13355835527)) (lf 44535120437257) (lf 1121531563521933496) (lf 109964048269376)) (node (lf 3825393673) (lf 12618104419007622332438) (lf 3408201) (lf 8559964864919107715080)) (node (lf 26941189316623) (lf 7315693605) (lf 918828887084392492) (lf 108861046964236)) (node (lf 1007679) (lf 13503521126143666995246) (lf 117658213859356) (lf 91269531746326))) (node (node (node (lf 774704907278172292) (lf 8560226106682844512324) (lf 774704907278172292) (lf 774704907278172292)) (lf 12175328511995280900106) (lf 3449251) (lf 136352864600136)) (node (lf 157236471513102) (lf 136353804878024) (lf 3440987) (lf 7305793433487435923464)) (node (lf 7583703085) (lf 7986864231) (lf 954868685058244672) (lf 90169483231246)) (node (lf 8523358271) (lf 1085498367650955440) (lf 8855337969871575646252) (lf 9002947939163911618582)))) (node (node (node (node (lf 1335443) (lf 8560172045895129923620) (lf 1335443) (lf 1335443)) (lf 1614019) (lf 69827109511223) (lf 7084369478396991160372)) (node (node (lf 5436219401) (lf 129756331606096) (lf 5436219401) (lf 5436219401)) (lf 8707854109071898083468) (lf 3522847) (lf 139652339056726)) (node (lf 8486322024707295297670) (lf 1826911) (lf 3539321) (lf 6789041407241773760524)) (node (lf 30239992635415) (lf 16175145189) (lf 15033983072) (lf 8560027921910960783380))) (node (node (node (lf 2617319431) (lf 7674674293757002055728) (lf 2617319431) (lf 2617319431)) (lf 963880284776317062) (lf 9372058511608756486326) (lf 131953475846196)) (node (lf 954862087049461892) (lf 64327135043605) (lf 3408193) (lf 9002650693891923230728)) (node (lf 1044936280432230536) (lf 1925349) (lf 864776894858919964) (lf 82472767504396)) (node (lf 66524816023605) (lf 68726792233005) (lf 6641611578635998052380) (lf 7674737328758622568468))) (node (node (node (lf 1122313) (lf 8560181064089500958776) (lf 1122313) (lf 1122313)) (lf 12101532530700077006856) (lf 14020088513050675347548) (lf 123158187999296)) (node (lf 153935386148872) (lf 14967038151) (lf 3178833) (lf 7305649318299359805448)) (node (lf 91277957943850287122169870) (lf 16443580645) (lf 11678277678) (lf 6051198666989325418510)) (node (lf 1581213) (lf 1144046262788374758) (lf 139648446742556) (lf 96767089967126))) (node (node (node (lf 122891) (lf 114362363281476) (lf 122891) (lf 122891)) (lf 1679437) (lf 3457297) (lf 9298122893429356281928)) (node (lf 15033958556) (lf 761931) (lf 3162467) (lf 107761266884616)) (node (lf 16174686383) (lf 6912794663) (lf 1080969474624847936) (lf 7674674275065304383502)) (node (lf 516143) (lf 68727597867093) (lf 131952938975276) (lf 129752439291926))))) (node (node (node (node (node (lf 1106053) (lf 8560036937906308562980) (lf 1106053) (lf 1106053)) (lf 1441187619047669808) (lf 64328208916533) (lf 98967723868206)) (node (node (lf 11678113930) (lf 8707800060372300988486) (lf 11678113930) (lf 11678113930)) (lf 59928820162573) (lf 3375389) (lf 136353133035596)) (node (lf 1368227) (lf 122060556353738) (lf 3342697) (lf 8560226073697495678984)) (node (lf 1080969475564880044) (lf 16040911047) (lf 954873077803057219) (lf 114358739402766))) (node (node (node (lf 4630683653) (lf 127554355527716) (lf 4630683653) (lf 4630683653)) (lf 97926681079912863791333380) (lf 136905775538359) (lf 9298023803242437673012)) (node (node (lf 10134659219) (lf 135255500439656) (lf 10134659219) (lf 10134659219)) (lf 7584096337) (lf 3211559) (lf 139654889193596)) (node (lf 15637733513) (lf 15101321431) (lf 3416479) (lf 6124985642184786214924)) (node (lf 101167352037526) (lf 16712016073) (lf 16912769148) (lf 96766955749396))) (node (node (node (lf 2617434119) (lf 108863462883376) (lf 2617434119) (lf 2617434119)) (lf 44535120453701) (lf 66528306077753) (lf 9150449851752004452406)) (node (lf 5838921751) (lf 14832803989) (lf 3178821) (lf 7305577260705321746440)) (node (lf 59926672416781) (lf 1925283) (lf 954848888547205148) (lf 7674638245168773726220)) (node (lf 136902151184567) (lf 132507057823917) (lf 100066027552796) (lf 114359142055956))) (node (node (node (lf 13624254603) (lf 127555697705016) (lf 13624254603) (lf 13624254603)) (lf 128106595147913) (lf 2089087) (lf 9150539929242110165056)) (node (lf 156136825397260) (lf 9076798001593970114710) (lf 3539285) (lf 7674638242969750470664)) (node (lf 130853696299174) (lf 15906676901) (lf 963869287243235380) (lf 6789140487533087719438)) (node (lf 1417373) (lf 62129722695761) (lf 7379508371979579588652) (lf 7674728322658879438870)))) (node (node (node (node (lf 1138823) (lf 8560081973902582349860) (lf 1138823) (lf 1138823)) (lf 175926222979120) (lf 9298276040563618513076) (lf 7822320302841473335342)) (node (node (lf 5435940877) (lf 9003056051943247773766) (lf 5435940877) (lf 5435940877)) (lf 130305886871693) (lf 3490077) (lf 131955623329876)) (node (lf 12148121765) (lf 8389369933) (lf 3482023) (lf 114358336749576)) (node (lf 64325255864357) (lf 15503777959) (lf 954875276826345539) (lf 7231799298206673846292))) (node (node (node (lf 11074084997) (lf 7674728331454972461094) (lf 11074084997) (lf 11074084997)) (lf 8412634141899923931268) (lf 136905775308983) (lf 9298059832039456702516)) (node (lf 5704491029) (lf 123159329734856) (lf 3359023) (lf 6789032397843495747592)) (node (lf 12416589961) (lf 193520556818524) (lf 3539325) (lf 7674512144379207122956)) (node (lf 135252212498582) (lf 16040960235) (lf 963886879429279828) (lf 8560117993903508357140))) (node (node (node (lf 11208302727) (lf 134152230699056) (lf 11208302727) (lf 11208302727)) (lf 44535120453641) (lf 16712130793) (lf 131953610063926)) (node (lf 117659959222406) (lf 65426780905495) (lf 3211591) (lf 7231799291609604079624)) (node (lf 130303739076749) (lf 7852597349) (lf 783720904101576748) (lf 7674674273965792755724)) (node (lf 16711688377) (lf 69826572574827) (lf 112160655638556) (lf 7305649325995941199894))) (node (node (node (lf 5167620109) (lf 8560181070686570725444) (lf 5167620109) (lf 5167620109)) (lf 128106595131529) (lf 17114775774) (lf 117661166649416)) (node (lf 157234323701774) (lf 15101239497) (lf 3539287) (lf 8560117987306438590472)) (node (lf 4362477615) (lf 7986815079) (lf 12215148598) (lf 8781388847497343172622)) (node (lf 4362592311) (lf 132507192074417) (lf 8264952087519248678956) (lf 8560181045397803286550)))) (node (node (node (node (lf 1204363) (lf 8560118002699601379364) (lf 1204363) (lf 1204363)) (lf 581699) (lf 9298276040562678857908) (lf 136351119769646)) (node (node (lf 3288440841) (lf 135253218738246) (lf 3288440841) (lf 3288440841)) (lf 8117504253868195217548) (lf 3440927) (lf 131955757547606)) (node (lf 10847144907794593103878) (lf 16980386013) (lf 3342711) (lf 134149546344456)) (node (lf 1499191) (lf 13282160193960349040712) (lf 14362632278) (lf 9002686729286012026900))) (node (node (node (lf 13221601413) (lf 114360350015526) (lf 13221601413) (lf 13221601413)) (lf 12027736542807803314182) (lf 140204310323383) (lf 8265060178308352278580)) (node (lf 810733704834072708) (lf 5839167571) (lf 3359035) (lf 6493893499862860808200)) (node (lf 828759099600830600) (lf 1843409) (lf 3539327) (lf 7231799293808627335180)) (node (lf 4362543159) (lf 68727060930637) (lf 1135024762163740739) (lf 7674728321559367811092))) (node (node (node (lf 11208417415) (lf 8707746009480191049784) (lf 11208417415) (lf 11208417415)) (lf 57729259970569) (lf 1024123) (lf 112163071557696)) (node (lf 3825377289) (lf 12618104422856248573974) (lf 3457353) (lf 9002686722688942260232)) (node (lf 61026184060967) (lf 7852564517) (lf 11544059948) (lf 114358605185036)) (node (lf 1414197357364789290) (lf 140203907735787) (lf 131951865233436) (lf 7305703369191469744150))) (node (node (node (lf 918820095354028164) (lf 8707800059272789360708) (lf 918820095354028164) (lf 918820095354028164)) (lf 15772262603) (lf 3514795) (lf 138551887888456)) (node (lf 15101075613) (lf 136354475966664) (lf 3318163) (lf 7674728314962298044424)) (node (lf 7583834161) (lf 7449927751) (lf 954868679756505152) (lf 6789194530728616263694)) (node (lf 4228309039) (lf 1085497268139327664) (lf 112161729380396) (lf 9076734915458884042774)))) (node (node (node (node (lf 2483101701) (lf 107763145932836) (lf 2483101701) (lf 2483101701)) (lf 1630403) (lf 66528440148023) (lf 9150404814656219037748)) (node (node (lf 1225005487863463944) (lf 130855843250256) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 1712209) (lf 3178789) (lf 136355548954736)) (node (lf 11208532105) (lf 794719) (lf 3187075) (lf 7674485122781442850828)) (node (lf 65424633159703) (lf 16712016101) (lf 16107462768) (lf 7305658332095684329492))) (node (node (node (lf 4764803079) (lf 101166881374256) (lf 4764803079) (lf 4764803079)) (lf 1035937878814244998) (lf 2039929) (lf 136351522422836)) (node (lf 954862087519248516) (lf 12544308438262509879364) (lf 3440961) (lf 78074452492296)) (node (lf 3154485291) (lf 1990885) (lf 900809546141335580) (lf 7305649320498383061004)) (node (lf 8120639541) (lf 132507057873101) (lf 95667980976156) (lf 8560181044298291658772))) (node (node (node (lf 73733) (lf 108863999754296) (lf 73733) (lf 73733)) (lf 13490512069) (lf 1711436586065756268) (lf 131954281152576)) (node (lf 1286173) (lf 16577650887) (lf 3211601) (lf 7674593206973476683784)) (node (lf 97318524477583) (lf 15638241477) (lf 819754099167117364) (lf 6051207674188580175886)) (node (lf 2072769) (lf 1080995317913796782) (lf 8855392004271011168284) (lf 7305739397988488773654))) (node (node (node (lf 385039) (lf 9003056050843736145988) (lf 385039) (lf 385039)) (lf 44535388921925) (lf 3277077) (lf 9298239987019668127816)) (node (lf 1835200) (lf 778323) (lf 3228003) (lf 7674737322161552801800)) (node (lf 132504104607919) (lf 16040927463) (lf 1116998271643877440) (lf 101164599672846)) (node (lf 8523341871) (lf 68727597867061) (lf 136350985551916) (lf 130851950936086))))) (node (node (node (node (node (lf 1138821) (lf 91270471270436) (lf 1138821) (lf 1138821)) (lf 175926223028280) (lf 112434528969722038816768052) (lf 100067235512366)) (node (node (lf 11678113926) (lf 8781587036667273412678) (lf 11678113926) (lf 11678113926)) (lf 59928551661581) (lf 3391773) (lf 138552156323916)) (node (lf 10773348923200854310916) (lf 8389402717) (lf 3244399) (lf 8707800026287440527368)) (node (lf 3691421747) (lf 16040911015) (lf 963880282359513160) (lf 127552879132686))) (node (node (node (lf 4630814725) (lf 129753378816036) (lf 4630814725) (lf 4630814725)) (lf 97926681115943859833552900) (lf 140204444672215) (lf 109963242962996)) (node (node (lf 14161191059) (lf 134156257230956) (lf 14161191059) (lf 14161191059)) (lf 12396716473473078755400) (lf 3309863) (lf 9530466318)) (node (lf 11879620745) (lf 17114603743) (lf 3441021) (lf 6789068428839538032652)) (node (lf 135252279746726) (lf 9150666052579048063176) (lf 16912449603) (lf 7231952420594004721684))) (node (node (node (lf 4765048839) (lf 8707800048277673082928) (lf 4765048839) (lf 4765048839)) (lf 57729259987013) (lf 1693419988264583224) (lf 109963377180726)) (node (lf 100065692762246) (lf 16443416773) (lf 3195205) (lf 7674512142180183867400)) (node (lf 59926403915789) (lf 1990819) (lf 963856087936163868) (lf 9002803818478277361676)) (node (lf 16711622839) (lf 132507057627309) (lf 105563585773596) (lf 127553281785876))) (node (node (node (lf 13624270987) (lf 134152767569976) (lf 13624270987) (lf 13624270987)) (lf 14027399365) (lf 14093884496544902398014) (lf 9298113881832055013440)) (node (lf 10537312397) (lf 15101255893) (lf 3359063) (lf 96766150443016)) (node (lf 1071953480082833550) (lf 16443547845) (lf 1135006070465912884) (lf 7231862345302922264590)) (node (lf 2072749) (lf 62129454063665) (lf 7527082324569524437036) (lf 8560172038198548529174)))) (node (node (node (node (lf 1204359) (lf 9002803831672416895012) (lf 1204359) (lf 1204359)) (lf 1581241) (lf 9298276040563618382004) (lf 9298059828740921819182)) (node (node (lf 3288457225) (lf 127556637229126) (lf 3288457225) (lf 3288457225)) (lf 121509793800333) (lf 3522845) (lf 136353669906516)) (node (lf 15369412773) (lf 6241755165) (lf 3277173) (lf 127552476479496)) (node (lf 64324987297813) (lf 1908841) (lf 1135019264605519939) (lf 7305586274501646270484))) (node (node (node (lf 13221568645) (lf 107763280150566) (lf 13221568645) (lf 13221568645)) (lf 8412670170696942895236) (lf 140204310421719) (lf 112162266251316)) (node (lf 5704687637) (lf 131955422757064) (lf 3506479) (lf 7674476113383164837896)) (node (lf 15637881009) (lf 1585320401457348688) (lf 3359103) (lf 8559955859918876213260)) (node (lf 1515577) (lf 15906726091) (lf 963886874261880899) (lf 8707691946493453205524))) (node (node (node (lf 13355786375) (lf 7305793459875714990136) (lf 13355786375) (lf 13355786375)) (lf 57729259986953) (lf 16712114409) (lf 136351656640566)) (node (lf 1543675913) (lf 12617996332616565440534) (lf 3293511) (lf 7305586267904576503816)) (node (lf 1062946280693858444) (lf 7047258181) (lf 864785697394393132) (lf 8707691942095406694412)) (node (lf 1116998273120780468) (lf 69826572574823) (lf 7822338307344378200092) (lf 8560027923010472411158))) (node (node (node (lf 5167751181) (lf 9002902928456405270596) (lf 5167751181) (lf 5167751181)) (lf 15638012041) (lf 17114710238) (lf 123158724870216)) (node (lf 157236471185422) (lf 16711950549) (lf 3359067) (lf 9002839845076273135624)) (node (lf 4362477613) (lf 7047274567) (lf 12886237248) (lf 9002749776382260445198)) (node (lf 4362592303) (lf 1085498367919587536) (lf 105564659515436) (lf 108861718052886)))) (node (node (node (node (lf 1335435) (lf 101166076067876) (lf 1335435) (lf 1335435)) (lf 614467) (lf 2023543) (lf 138550143057966)) (node (node (lf 5435924489) (lf 9003056057440805912656) (lf 5435924489) (lf 5435924489)) (lf 8707800064226900869260) (lf 3473695) (lf 136353804124246)) (node (lf 10847144912192639614982) (lf 15101304989) (lf 3424633) (lf 135249057988616)) (node (lf 31339772698647) (lf 136905372803303) (lf 14362001475) (lf 82473304375316))) (node (node (node (lf 13221666949) (lf 127554489745446) (lf 13221666949) (lf 13221666949)) (lf 12027736550504384708614) (lf 140204310192311) (lf 116560312827956)) (node (lf 954848892909928580) (lf 8929188018558074372242) (lf 3350935) (lf 6789041405042750504968)) (node (lf 1044936280432230564) (lf 106994141370981130044981282) (lf 810737553593761820) (lf 7305586270103599759372)) (node (lf 8120639543) (lf 68727060930605) (lf 1135039055815114819) (lf 8560172037099036901396))) (node (node (node (lf 13355901063) (lf 107764488110136) (lf 13355901063) (lf 13355901063)) (lf 57729796874249) (lf 1040507) (lf 116561118134336)) (node (lf 153935386165268) (lf 103367511432038389123694614) (lf 3293515) (lf 82472499068936)) (node (lf 61026049777679) (lf 6778560549) (lf 1135001672419401772) (lf 127552744914956)) (node (lf 1581237) (lf 140203907735783) (lf 136349911810076) (lf 7674638250666331865110))) (node (node (node (lf 918828891447050372) (lf 8781587035567761784900) (lf 918828891447050372) (lf 918828891447050372)) (lf 13758980235) (lf 3547567) (lf 139651399532616)) (node (lf 1573020) (lf 778333) (lf 3408225) (lf 8560172030501967134728)) (node (lf 11879702701) (lf 7449927719) (lf 963875884313002048) (lf 7674638246268285353998)) (node (lf 516151) (lf 7986913395) (lf 116559775957036) (lf 114359276273686)))) (node (node (node (node (lf 4630585349) (lf 8560181053094384680996) (lf 4630585349) (lf 4630585349)) (lf 1663171) (lf 69826975031351) (lf 105565196386356)) (node (node (lf 1225023082331226120) (lf 134154378182736) (lf 1225023082331226120) (lf 1225023082331226120)) (lf 5436448841) (lf 3260709) (lf 138554572243056)) (node (lf 11879637129) (lf 8523604055) (lf 3219847) (lf 9002650696090946486284)) (node (lf 93696104730989123407855638) (lf 15638241481) (lf 16643981347) (lf 8560036929110215540756))) (node (node (node (lf 1543626759) (lf 7674728336952530599984) (lf 1543626759) (lf 1543626759)) (lf 8486466154191170060422) (lf 66528440393833) (lf 138550545711156)) (node (lf 1237015) (lf 12544200348022960848916) (lf 3473729) (lf 6051198663690790535176)) (node (lf 1417261) (lf 1876131) (lf 900805692213452828) (lf 8560027917512914272268)) (node (lf 8120705081) (lf 132507057873069) (lf 7379508363183486566428) (lf 9002902902068126203924))) (node (node (node (lf 598025) (lf 8560226100085774745656) (lf 598025) (lf 598025)) (lf 110514274869385) (lf 1711436586065756252) (lf 136352327729216)) (node (lf 156132597465100) (lf 14430036119) (lf 3391829) (lf 9002758780282980319240)) (node (lf 131403519221927) (lf 15638241445) (lf 864790095440904244) (lf 6789077437138304417806)) (node (lf 1482925) (lf 1144045712696983726) (lf 9372080982320913285148) (lf 7674674279463350894614))) (node (node (node (lf 95667109314694) (lf 127556503011396) (lf 95667109314694) (lf 95667109314694)) (lf 44535388921869) (lf 3375385) (lf 116561923440716)) (node (lf 303139) (lf 680011) (lf 3260771) (lf 8560181037701221892104)) (node (lf 16174686381) (lf 16577798375) (lf 1135012670153392192) (lf 108861181181966)) (node (lf 1040447) (lf 66528305913909) (lf 138550008840236) (lf 134150485868566))))) (node (node (node (node (node (lf 1204357) (lf 7231916400593078714404) (lf 1204357) (lf 1204357)) (lf 175926223028272) (lf 136905641205941) (lf 105564793733166)) (node (node (lf 1006739465) (lf 9002947965552190685254) (lf 1006739465) (lf 1006739465)) (lf 100344237589254090412032012) (lf 3440925) (lf 9150548943038434689100)) (node (lf 10773348927598900822020) (lf 8389369941) (lf 3285391) (lf 8781587002582412951560)) (node (lf 1482805) (lf 16577781959) (lf 1080973872671359048) (lf 134149948997646))) (node (node (node (lf 9463472261) (lf 7305703377987562766374) (lf 9463472261) (lf 9463472261)) (lf 125908377247941) (lf 140204444672183) (lf 7822320306140008218676)) (node (node (lf 14161207443) (lf 135256305746036) (lf 14161207443) (lf 14161207443)) (lf 132506252353741) (lf 3326247) (lf 5239505895649074839560)) (node (lf 15637815461) (lf 17114587351) (lf 3473789) (lf 7231790286609372577804)) (node (lf 135252279746710) (lf 7449976939) (lf 17046986878) (lf 7305739396888977145876))) (node (node (node (lf 9597689991) (lf 114361021104176) (lf 9597689991) (lf 9597689991)) (lf 40136939708425) (lf 1693419988264484920) (lf 112162400469046)) (node (lf 117657878806662) (lf 14295802005) (lf 3293509) (lf 8559955857719852957704)) (node (lf 11068532859376786292748) (lf 8929278100447367282850) (lf 1116978477548462108) (lf 96766418878476)) (node (lf 12953526453) (lf 9298240007368016167084) (lf 109961632350236) (lf 129752305074196))) (node (node (node (lf 1155085) (lf 135252279214136) (lf 1155085) (lf 1155085)) (lf 15638012101) (lf 14093884496544365527102) (lf 9298276011418640646208)) (node (lf 1286293) (lf 15101255881) (lf 3408215) (lf 7305739390291907379208)) (node (lf 1450033) (lf 15369543845) (lf 1144013272338382900) (lf 7305649321597894688782)) (node (lf 2072733) (lf 132507192107241) (lf 98967589650476) (lf 107762206408726)))) (node (node (node (node (lf 1335431) (lf 96768029491236) (lf 1335431) (lf 1335431)) (lf 1581233) (lf 9150688575524852891828) (lf 116559910174766)) (node (node (lf 5435940873) (lf 129755660517446) (lf 5435940873) (lf 5435940873)) (lf 130305886822541) (lf 3359007) (lf 138552693194836)) (node (lf 8412526040113556504708) (lf 8389369885) (lf 3252619) (lf 129751499767816)) (node (lf 11363716797751741530132) (lf 66528037642313) (lf 14227767363) (lf 7674521155976508391444))) (node (node (node (lf 10000375941) (lf 7674737338654227218470) (lf 10000375941) (lf 10000375941)) (lf 8412670172895966150788) (lf 140204310421687) (lf 7822338320538517733428)) (node (lf 46732801187861) (lf 131956429430984) (lf 3424565) (lf 76974940848136)) (node (lf 15637815433) (lf 1843423) (lf 3383707) (lf 81373255860236)) (node (lf 3825655861) (lf 16040943819) (lf 1135023662652096579) (lf 101165002326036))) (node (node (node (lf 10134610055) (lf 7674728341350577111096) (lf 10134610055) (lf 10134610055)) (lf 57729796874309) (lf 16712016057) (lf 139650191573046)) (node (lf 3825393685) (lf 12618104422856248672278) (lf 3342663) (lf 7674521149379438624776)) (node (lf 1433647) (lf 7047258149) (lf 900814494413422636) (lf 107761535320076)) (node (lf 516139) (lf 69826572574767) (lf 116558702215196) (lf 90170020102166))) (node (node (node (lf 112711552966797) (lf 108864805060676) (lf 112711552966797) (lf 112711552966797)) (lf 8560226109437932765320) (lf 3187075) (lf 131954818023496)) (node (lf 157236471513110) (lf 16711950537) (lf 3391835) (lf 101164197019656)) (node (lf 62126769446957) (lf 7047274535) (lf 12885450816) (lf 9076536752677232869390)) (node (lf 532543) (lf 1085498367919390896) (lf 109962706092076) (lf 8560226081394077073430)))) (node (node (node (node (lf 1597579) (lf 7305793448880598712356) (lf 1597579) (lf 1597579)) (lf 680003) (lf 69827109511255) (lf 9371909855430677545006)) (node (node (lf 5436219405) (lf 127557308317776) (lf 5436219405) (lf 5436219405)) (lf 8707854109071898132620) (lf 3490079) (lf 138552827412566)) (node (lf 12282355879) (lf 14832804045) (lf 3449251) (lf 6493893502061884063756)) (node (lf 65424767508519) (lf 16175145191) (lf 15033172035) (lf 7305649324896429572116))) (node (node (node (lf 13221798021) (lf 7305739412282139934768) (lf 13221798021) (lf 13221798021)) (lf 1035945575462789314) (lf 9372063017957968363702) (lf 117659824472116)) (node (lf 954862087519248530) (lf 1744981) (lf 3375425) (lf 7674485120582419595272)) (node (lf 1044936279761125512) (lf 1892581) (lf 864780749122306076) (lf 7674521151578461880332)) (node (lf 4362543157) (lf 68726792429645) (lf 94568469331996) (lf 107762072190996))) (node (node (node (lf 13356032135) (lf 7674737348549831868472) (lf 13356032135) (lf 13356032135)) (lf 12101424440460528091144) (lf 2072701) (lf 117660629778496)) (node (lf 153935386165256) (lf 14430134471) (lf 3391821) (lf 7231862342004387381256)) (node (lf 91276186993368266130636814) (lf 15906709733) (lf 864786796906020910) (lf 5534689832924518449166)) (node (lf 1581229) (lf 140203907735727) (lf 138548935098396) (lf 8560081966206000955414))) (node (node (node (lf 1171471) (lf 9002947964452679057476) (lf 1171471) (lf 1171471)) (lf 1053954476615417994) (lf 3383707) (lf 9298113886230101524552)) (node (lf 1835164) (lf 761939) (lf 3514795) (lf 9002893888271801679880)) (node (lf 12953460911) (lf 7986798631) (lf 963875879145463872) (lf 96766553096206)) (node (lf 8523341879) (lf 2007157) (lf 117659287601196) (lf 127553416003606)))) (node (node (node (node (lf 2483134469) (lf 108862657576996) (lf 2483134469) (lf 2483134469)) (lf 1728707) (lf 113038991888536552793096246) (lf 7822284277342989189172)) (node (node (lf 1225023082331209736) (lf 135253889826896) (lf 1225023082331209736) (lf 1225023082331209736)) (lf 7583965261) (lf 3309861) (lf 138555109113976)) (node (lf 12416508041) (lf 778327) (lf 3375485) (lf 78074720927756)) (node (lf 135802102669463) (lf 16712081641) (lf 16644333688) (lf 7305703368091958116372))) (node (node (node (lf 2617368583) (lf 107763951239216) (lf 2617368583) (lf 2617368583)) (lf 1035945575395639430) (lf 66528440393785) (lf 139650057355316)) (node (lf 450583) (lf 12544308438262509879316) (lf 3522881) (lf 6124985639985762959368)) (node (lf 26941055082509) (lf 1990887) (lf 918820090991370268) (lf 9002749775282748817420)) (node (lf 12416639157) (lf 139104396091621) (lf 7527082315773431414812) (lf 108861583835156))) (node (node (node (lf 109960357789828) (lf 8707800052675719594040) (lf 109960357789828) (lf 109960357789828)) (lf 15638012103) (lf 1711436586065690716) (lf 138551351017536)) (node (lf 1279072873654419468) (lf 16577650839) (lf 3424597) (lf 91268592222216)) (node (lf 131403519221903) (lf 16443613413) (lf 900818892459933748) (lf 82472901722126)) (node (lf 1482909) (lf 1974385) (lf 95669054717996) (lf 101165136543766))) (node (node (node (lf 9597698182) (lf 129755526299716) (lf 9597698182) (lf 9597698182)) (lf 59928820162629) (lf 3408153) (lf 117661435084876)) (node (lf 319523) (lf 12765696389844770111562) (lf 3178857) (lf 9002902895471056437256)) (node (lf 132504104607917) (lf 15638257863) (lf 1135012667535679552) (lf 8707800029585975410702)) (node (lf 1581121) (lf 68727329300533) (lf 9371909854331165917228) (lf 135249997512726))))))
set_option maxRecDepth 524288 in
private def p13245 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf4131812f100a1dc440784a7103d00f601e8822894f00fc253403d8ee22084267803d04c2142c267824110420dbc40788bb07ca129404284cd09fe09dc28b452389fe22ba28bc269115e205a288c3e5101d142e0488800807b133c120812b0a1600f440188130a2e098440e403d8ee2142c26788050256205401e824102321294266827704c2207a285c7710f9e133c120851b100a142c01f85230a220452297c8af1035148e25284cd04ee207a28dc261099d13ee163822c899f236c3e784cf018219aa267c821099e13ec3b0804b0a0e048c3cc44fb91b6133c3ad882109f613f43b384b30eb204c4067876289f71e643b48523009a146c40c836f11ee1dbc3b5876d033610f41f0834b0a0623b2267c4fb0246133a27dc805099e04c440a87cd11b61f3c01e84fb103d133e3e68821099e04ac048852e8a170dbc1bc881c899f20843e684cf005a236c02f808b0e7620443e584cf1206033c285473b8e7a092439d44fb86f213ec25284cd018208d2475c02d009a017a28bc1950a2d1f36026823889fb013427e47cb8f9a09243e548db8092237400380c68ecf1d9c1218764899f133c40e824f102d23561b68232917700fc48d48af869a0e4a40cc38304792046409824910211e663b482490ecd0e4621e83908a5f2024124880a8a471da412787648a2f09dc47f88e6899f09241218818894f09dc1bc8151094d0f661ec88da894f133c25381128a23064c064450b8f3209243cb4507871608f227ec37f047913ee0228918844b114c46a410781fa041a088c211044903fe07f8110822703fc089446588aa1192279c453115d130622988ba88bb114c22e4235842608d222fc45308bd119e22a84668933130424c448d89821232138c4f304e1133627984cc89a7142c26944798a1611e2257c517095d135629184d489af148c26b44ed8a5e13b2278c5070a210cd627e833489df13ec19a42ff89e20bfa276c4ed05fd135627782fe84e3135413848e7808a242228dc21b11e50ad610d88ea84ef011447342298042146a10ec21d04ed043e080810e84330864114422f843208ba11ec21b0479087e10f82b485c30e1c17048cb8432232a492c04d1189248e0098070924301341c188c4896b098410d82db11e508ae1b0822a894f12d4253491f808e017a47dc0050101137647d839281970e1c06542df8a4613720aac0ff02aa044a08ac0ff0229046607f836f05bd014e0298103034204620f4c0e903d123e607f88f8923b0b1c178491b86de2412179c05505e50b8610d805505c208f2483c0db0a1f07fc07a45058a1e1412259c35b058e241a0e9c52f0966074a482c0ff120924660ca8908922f00a402f423b84360dfc131823a8a27107c28984a6922b10ac0d4422d843208b2489c33907b52446013805e85bf065408a422b843200cc115419f85be067c06448f181ca03d2179c37f043623c2161c33105860bca478c25f11e123fe47f84cc84570a3c115428d851a0a24181407381ca00bc0394513896a144a487c3ab07b524361f3837b07b5241e10c8906921703fc1bb819b0229241e01a8906921303fc1bc8114920f099c116490582a2044a281c503094d0d96001801106ca0b14116490381ca000c00682c70169240626284ca91ff13cc25248fd846623ee26484fe91f3054c08948c380ae230a47bc365058a22fa25fc219097d018601780e500c123d60cd88ec8a0712d4281839091e70e1c026823c91db03fc47648f185ba08f2477c003018d23b61b78043022908de10d823691d7014411d441389ee03ba065c2db046d0326065800d01911036209833b0819149e229830b00da23541dc81470a4e12a628584a88ccb0fec1fe8664871304ec0ac40a38146031a08cc389023112c628b84b080c3018403948e9801e0d1a473c3790467084c119450d893a141c28648e582060e141a348e3810a13fa26cc4c909b1238615d88df8a4a137e28b84de917f0864134802d0459042607e88bf02111456222847188e21452111c2110445146e00f80250e4d132628d84c8820b03f4082445b88a6116a46ec04900bd236e1bd83a4886b0c9c21a846a91b307d405f80ee8843108423548d783da081a46ac3b908bd234e192846c91a30c7c06080ed059f0b3c05dc4e9092502de05b80070175233e009800d00fd120628b8480862f076407b4297862e0a5a466c0350171232e1b380370455131e27984c691930dfc46248c780ca01fa11cc21b0471231610d823a9187086c461445988a61162461c38b0475230608181188a3b036c07b423f843608fa196c8c1065911ee283847a85270c4414944c58a3a1312272c52f09c9230629084f489d311c427448bf898e13cc24f4501898a1474280452986fa0e9221bc337086d0f6619b833907b111ce23985288be305cc0b685f089f3114c27c48bd88a60c3c45dc3fb08b922e64558204890b148c24248b7843a087c18148b585660afa459c2b3059d22c60b98206915f0c3c1da845e915b0c3c070420388a606e41fd820308b622ae29084b888ef11dc27282ce89f30c3c22e44bf86ca08b2250c49b010b146c25040838106002c042447588ea12fa237c46f09f20cd2255c52f095514862918520915303c4296c4b7091f14bc24744f78a62125e27b8496891714bc296447388e6122a148c273052108260d981eb0411) (ReplayFast.packedGroup 6 0x44249cc821113a062c4304913801a244a0b7c16f076a1f2e3e5820691030dfc11b432d8042220200dc01b10410b86182832c80ab015417040b5802602d2498c35b126124de0f788ec920701ec48146ad8d52023404480910d591a9e04c80970d4d22e6005800300e10a3e14788b8814b029405a4931806608b2480c35b045904ce08081328a9705b40b5854a91ff07bc1034285850a217a099c103026522e61b088fe915307bc4544511867e0cdc204436391721da2087c1b501ad00464988011068d0436023851080ff0d8c087407d8392043200bc0cf0f850016002800300fd0046008801700f9030e0fa80c2813b01ec04e41fb83f62402499c3b51265196627b8658926b0c5c07d493387f6116a402c1fd100a105a0c7c1af031d196618b8658920b045c0fe832111e624140d24161802a003c0b04931802a003c03e406580ca0872496c013001a02023a1c1fd0e851d1e49686e50e8e0254423492d925a025c04c86ae925f1e0c423808d0e150e8e1d18132925b1d4c049870a92571c2c3e180cd0fe924a608081030269249e0dc820492370e841f94759822e06aa0b1c11702ee1d6424b853110220f240b1475982ee01de43880770eb122ae45584868a2b14940dd851491d323a440543f787ee1142474c48d0a5622f2405c30f0ed5038618480af01c112c60f5820488e7052c239880a833b07d447440c381860c7c0ce84b101dd24663a586e9010e1de2489c003016901d6005800300e9243e19081fd01dd21c60fe88708a37090428d4743840a14b428646b38902124a0b0c07f02c10abe1ce82ae8d531aa43598087011e1d0a1d1c3a300bd243624988ab8902035240ac1df01ed2016298849711d912ae0f88206863322ac27c42c1861202ac160415981562012078c1f9091e12ac078815906322052484c39f07e51ad604a86b4859f0acc18f82ce8eb71d6c06c48f9861223e245ac0ab1169241620a80bd1209104e0fe8321082620423bac2450df51c5e37287a3019a1f62359c6b30e2e02543ba46a98d661aa404586e2900b22b42468804879f07e41e74815879211b21b6c04b06d913de0ff80fa879f0f3c48084f71021143619088d8880f07ac0d98204880b1434202414d80ee2052086c407021a0642085c17d02160f140a641138086044a482c41308c90a16142884e83a711cc0714157891e12ac0ab81d292030c84480490383f203c23b1c3f90ec5149e03d81f90a4d20760f781bd103a23b20ccc3371225055e0ab819901d50ee621983b8839f05b40e7490180f603c2100c52d040123fe019822e91fb022c3a348d782d6235a1dcc42f068d051e1dc81468a4f0c7c0784225817e03aa0e7c2250a4e14ac0e78475040d23a6061831f01dd202e1d9880a902f0c3c40b42f989e60c3c2398816828f01b40a34277854209da020c243008109ee17c827a89bb092426e488186a623a2401c03b110103b618f80ec8e7700fc4824271842a09c2232c32108c9146e012851a8a0f011439d44fb860e200a10dc03509f5032e10d80ca80630d8c018405780ae141a232c1fd08c923ee18388f981560382479c117034510a62118429077513f6184881682970c340a542cf859e03ba04ec0f109fa0272476c31f018203ba071c30f01c5052e03580e2806300c40a5810e91d306340834223898a088a472c36511890e1601283550209004600888e884470d34111432d865a117a0aec3e9070a057448748af805202d2440c247046521c619080f0903b14b410248018642200427b88d885fb02b417e43ab8756243240dc18d0ac1044e25081128a5f0eac4724039807214ba40cc1ef040903b606080ec87770eec1e0834682c3040c0b0440f867e0cdc207481582f2205240bc06901c51c0e4388703048e220240ac11702c90bf6183840108b2237c45a427b85fa09ec15e4425884a0c9c23543d787ae11b2409c3fb07fa19da170c2e10a0e0692408c1fd0642119a405c30b08bd1f2605687c8895b109c23543c3892e12b2112c30b04490ef6217843307860ef41a3480983e2105e18e8416900f07c423248058a561d9a401c40108b9200619081f68ec70c1c222876308b91f2e455845e896312c42494799891a138a3b8c4750a31105e20b84648edf0fe41fd86268edb0e1c11b476b815203823b4c30707f211723b3c3f909f1106626f82ba83ef07dc20c84648ec711c429247618a4a11c4224475b890a11fa3acc11702c11cf602a823889fb11e424a426384c613f239dc3790225013e02780c684ef0a7c13b4367864a11aa13bc223120209da16cc36705b113ee12d84fa803f0d3c00f403786ce00dc11742d9806e08b216bc2d905ae0c0a26ec36907c21372155c333055514be1ba88f88a2f062c28b452380aa232228dc3550445145e1a981068a2323ec02f450b807e128448244dd89ba08ca280c2230a020e4a00fc01f027e041208ac043032a045227fc4df05fd133e022837911f10c060238910853300ac02f423b809a08ea14ac29506020a621b6c385118101061b688fc807b1dc401e81231042133c12085170a2209a4411804106da08cc26484ff0a5e0f9428545178a22208428d80911011144608e803c8a17202c403836d04661444264852288c302fc324431386261182253c32901f5028e02480a2847f0e0c11f41198086046201ec4cf0482)) (q (ReplayFast.packedGroup 6 0xb8624984e9040508260de836283a3084410b83f9060e23843b441c985ce084410b820905be165418f820309d6126449b81c903a2076c0f3853906120aee05582bc83a3072417382eb0b2a0c7c10184eb093224dc0ed857283930b9c17582090b2a0c7c10184eb093224dc0e481d10b5e15cc18782a381e6150a0e8c217042a10c4184857f01e615220e4c31f040613ac24c81d10391083e1fc83070575082617582e709ce082417a82030b5a0c1c184820f0b65082617582e705de082418f8594847b03cc2a2420989ce080c2d685b1041216cc11e84e3091a23e4107423d8422085c15e80ab041f079c2a242098422085c10a845307f2106417f4203842e084c06082cc8393085410b84d4835f06bc0d9862082a3054405480ad0b9105462de80ab0c4d03fe0a8803f01fd05d60c68405020d0026004823c82af00241dc40e780120eea062c0090721016e0048350808700241a340118086242a004c05b01ee00440f1800880b707240088009018a07740f1850f01ce15f402d81570ab9031600880c482032364296820881cf143c29b4011802205e407381c90b45039e080820301ce00440ba81770a9a0c6c1514203802205dc2bc41018652039e008865902ee07242b68343067a143c0f181df078e016c07385530b36168c19e8345081604041da88a5104a206c3e340118022080c107856c8397078c07a415791d215ea008c20f0ada059c00881cb05c100461a2833d06860d04008816708c607bc10384b703961564352815685c307bc10384b7091e21c42d34157891e149c03d85a70aa6164c09d8157086a15aa151c2a305c10c6609c802b0269069e21181a6856f06ec1fd87611265037e18480de8517093c3ba40638516018a0abc1f302ad08f6193842908d508360f7873c8407078c28741cb80f615620e4c1e703b6143c2b641a580f6069208bc1bf022d071619283d682c31054167414386320812099c41b0889003e182832a8013003c06280090392016c07d40dd80d2037200cc4450ee2082a004c009018a00560ef80f48013002400780c50399002600781bf02660024062854d0aba15ec19e834503ce15f420583fb02c2155c0b4884a801303142ae854d0012006400a80710a6e02cc03480a90e5d04ce00781bf0b3e04cc0b0854a8267154c06280f503ce0cf41a2840b01d215840f781010b460fec0a18202801f04cc0078928828707140a281431019071639f81410e89040e1278500818b0314007820d1251003e004800f04da017a062c20d026502be1a588e311e9016e02d820f00b6072c0818009001e04041d1892880b70ba400c800f018e016c2ae8563126e123c24b84b70a6202bc06284650acd03162ae83ad080e156a057c55d082a02bc1b38566815f040c20e88190ab606b40d1405b8a5e016c176857080b702bc0048019056e02e419e834500b61044007856109da15f420080c5038a1e4c17480c6838b040c05e80c10aea071448a40c5801e0064062823d0ad113b620185a2836307c40d8440383de06c60d884fa847b02fc3c940af815a158202dc33305de0024007805f0b020d04174823d05da0cf411680190172016c2af85ab0156079c29a405b86660bbc004800f00be0d04174823d05da0cf41168103020202b42d5805b0d861b0435e86bf0d8a00941aa82770b0e01041cf86c680b70bbc17482ed067a0024116800f068208f402f8333015a16ac2c282b300b61a9c0f3853b09da02bc20181e50a9e1aa4034872a8d53040c08080950e4e1c84391818b00821c94227872c8d4f1ee404a872903ce13b22d5c5ab0d4e1ee412887b08d4f091c12587b28b571b0c36082430d89160617682e905de16ac0078341047a006406080c70b020cf4004822d001e017c02e86cb0d9a090c19986ce8a5f228c2c944ed801200540f2807089b3079c46741b18a5611d40d841a59152082a08bc1170349024e35486ad0d4e1adc049871a81a3034436787dd01a61e3a068c4d90d8a03443d444d9819e0334374443188a60c1c26a442d81a603443ca4429886210b41a3442782da12aa0e8c1d111d902be18480af12850b3e06082ce877b092415284d911a90eb6213836680c70eb4031821c877313b41dc43bb89da0ef21c8c4ed08510dae276852e86a313b41dd434789da0d1a1a5c36b06960e42020c379008a09dc0208350858f0b1c4664219805a08623a1c1b30e85065e21f81970c351dbe409876f0c55228e0db894881bf02ac06f486791ae14b40fd4007800e23ba39ec16d040d11a619284688de307f447640878ea61c2c04387828b33092412a86f089db0c5c39e859884f70acc055827b09d9219610089368883110443288a3087e218a432c43d0886219a220c865114e1104450494b83de22c2258c1b70961252649b852d1031251e0e181a68eb7093437944a791f202ac3ad432983fe129a18bc4a706520c5a4a2c0a901a902760fc809c928703843cc82be836306dc10240c3830a06c420d80c2919f076c07a438582820e1245bc2b70221042601281088eeb094c3ba473d865e0cc445b4393890e137c15e4351869e0e4a082c3510209013e467804e85bb0b7439e473b86f21cec250838492830cec10f41058282041249fc00b043924f605588ab11f10b861da82e0921b02fc46c81af121904261aa81089277064c47341098212) (ReplayFast.packedGroup 6 0x5e403b427187520f4413885088227044c16f40178fea005c4304213837a084a02dc3ef07e20e5402d42f780d601a42f24113885a044a170c135063201fa16fc6d50dde033c364427b84f623e20fbc5d503ee170a15ec1ef10c9080e219842f00b6080a14bc1ef061e05ba101c295052e089c10140b3800602ca03bc48f00ed035605480d5059a0af423e41c387860e22073c2b30385010e1b3846d01ce10bc21983d300860fca0abc15706cd0b56154891a800b001448f41b98706230c0b2414387f606e40a142cd859a1daa15ec2f708ed05d61a9817484fb09f42df80ad0b9909f605480ab0c5d09ee16a848281bf09ec06f828104fa0af216ac4e5116509ee241827b090d0b3605488aa84f7137c13d42c1837e068a15fc0c10fe9045e20a8116857717f41d985f8854f10ac4a340e18cee038431542998376251212ec06b00da16da0a9c25d11d5040e1a68102826706d40994139826a0a6409c413b8f7a1eec22187a680130f4c004411382761f7a00fc84711361fd43a988971066208400f836902a6044a11ac07b0c25010e1cc8042842f1ecc06687e2842b0de411a4201925e085404c80910d75063e100818f042e1dda143c77901121d2a139c33b086d095e03d8614831f08043c14185830a02a40c740a5814a0a320f5c1eb03da181211ec07b0c0d08564238777011e1b92108c1ef124d06de03d860e80cb0ebc03241af836e06bc1088642836f06bc0de81b70c35084e0d9864c842306ec30c4207840e188433384010cc5081e332862307f2187a0d7c1b5035d0806100809101121d4a100c8fd108d070e1fc82be834b1c0c145875b10d105ee00680030171053606281db020104ee06687ae808300941aa8040820303d40f380c481e305ac0d240dd81520372075c20101d5031634b817b01e2031449a81c303de17dc0b68207096e123c34c82150792040409d816d03de081c25b84b90d32148410981d1047904060b681ef040e12dc10a83c9091e1a64080813b8d2621c40a68210820310ec0b681ef040e12dc10a84b9090a205c2e886990a42122c1da83cb079a0c8408084650b22116c0ef83f50c6e107c1ff813a838717dc0b688ff097212140e188170ba1070e0e286930bee05b447f84b90a42070c0ef823d8d2a24cc31b41c382da07141d68693076a070a007c3a706e20fd41db83d10a0a003a10ac48b10221a62109c48f0421070e0f787cb05ea0404324413b89e2070a078c0c502f61844109816b11ae12dc2fb813b00f603c20bdc17b0189084e4338698801f003c27741c3801e0cd20bfc00f08dd05ee0ff832703c617420a3c1b30401031612b82730ba2075c062830f028e123429581d50425051e0ea823c818b24d40a3821502fe05ec15381d7038a174418781d5047a120c246848f0a5608440e1839f0189083e49180c6818b0fcc1d880c5041d08f6187876b102e17a20bfc147126a08542e8817f050e0a9c04181d7047a1e0c0c08777012e026438f86bb03f722e4488417f854e0aec0bf823d03f6124424288170bed05fe0bf83c512110aee153832511a60d9c21083d50896016c0c083f285470704479428785d60a1a10ac1d704290a1e34a81590d1107ee4388698828f17440fd814705761a1a0a3c287126a174415181470cfd0aee47481d50c61051e0a58489095218440a381d70bed07ee33f8287126a17440fd82a3838a052c241848f0422058c34c42118d32143432441fb8cfe052c2418489091e12a415181d703f6051c108861685470c94256823d0c2219240fc822483f717840fd85fe850f174433f84730d25051e0b4813b028d09ce07a8257926a03cc32b423d80f6184210bc0970e3d08562e8869305f217da109c695098218da108c1fb0c21083e1fb845883a306fc48241c98f320b0205dc1ef06c5003e00785a503b602ea007c1c90636085410b8453060a135427a800e817702ec07d41c98b2e02ee0e8856f017603cc2d481db0b4a07242ca8367082a0c7c22982170426085406082d509ce13541878540817707240e882170426083c2bb831d03fa030405d88ec841f07f4107832105c1083e10781c90479083e13981db041e0c3c2d2420f88aa072410b82150642135424881fd11da16520e4c27305ca0b3419e81c9041e162c12b84d105be0aec1a3420f83920cf413982e5041e095c26884d70546084410a806b061a0a1a107c27305d20d1419584e101e60aec2a4820f0a8d0cae0e4833d0685072613982e50392160c1a2832b0b110cf60e482e5059a0cf4139834b06a20a742c680f303ca14fc2a882bb0f3213f21a8c2730392076c2c4434b83920b94166833d04e60d2c195c32b01e614f21a5c1c905ca0b3419e8273053a0cac1a3c0f30a7d0cf619e858a859b0b942c782cd06560b3415d84e3091a138426981c9068a162412b82a101c213f406f85b50aca1554085c06702150d160ed827285770c2415d420f8422085c10742cd8a8203cc139c1d10add080e139804283a30d14483854104061654172858f03a2079c2d240bb81760b321a2c34505d216821a2c2030b290d0e2698256868308dc3b683d508d1095e108821300ba095a19ec29d0b050af627f82bc84070c7c10180bb126d0cae1878211042e02ac1c988fa86531e6447c42bb8422085c15d432781b603d2170c2e111d90bfe05e84150eb1))) (q (q (ReplayFast.packedGroup 6 0x1b6c2678706811b090c1428039105d01d61ae8279055a20841ab8359066e02341898279055a01d415d814101271b8c121884080eb0ad4462807501250236422870502220ad4046877e8223220c1218704804f0a641cc839d004e01be1288680804f0d6c1ce8337004e01bc492805d0df101be013835b073a01bc41f812f04b101be013839d05320e641ab835b05360a541ae8091013221fc03785f902821b5c180876480df0a641cc839b06ae0d6c14d869b052a019c03781e50ba61a74071848d0a5622f41dd402787360d5c1ad829b07320a641ce869b052a0d7419b8349049a084401380910316044414e8925111d062e40f8925056a1ac2088c06704f200940a083850bf2127c03781e5098e174c34e811103a61d9a013c39d042209341cd835706b60a6c1cc82990d360a5413c835d06b20cdc1a4818b004e203c09786d88317093449a8925046e230c29182e50d16062c09686e48317062c31c83fd03761bb20c5c1e105821a7432583f90dda1b740ca86d2804f0094013812d025e1b9c0d9818b0a2e18e424f81e1098e1a741fc8110804f1b840988123004e237441b88270fa606540d1864a853b09343874299873a093a14bc6c7048a1b0a143c7ef049a1f92142c243049a2212141c0c1063e0c6c13d4281860a1a5212cc2590422091c37c42598e02093443741b38366221c384824310ed006e410801b004a1bca0d9c1b310da091c37b41b3849a09620a8c28103660542073c6830cfe19f4073868484ff04a40c8427180ba035a137c85d109e088c42b426b8e16090c444425d8386225a07dc25d03b203ea12ec2a901ed03ee15480fa84b31bfc108870882af055c1e9846c835312d40d4410386d2040a0d4c05703510046008819b0a2509560728912845b000c116420f800e22e410740dd8bba037430040e781ce1da2120c245044621da119c241046501e612c807884a7094c03c4251853a01e2127c2a100f1093612880788497093c03c4249849a01e2123c24b00f1091612480788487091c03c4223848a01e2108c24300f1080e12a807883870e3c03c400184920002021c17d008504661b7811882ab05a40e140418492010201fc03f02a907e61ad826a8167003405941dd815202fc0ee82f5121907760dd82cc80bb017403c41cf85ee09720cec919033a1ad438c41b385060a120d2c361117d0006152831709b60004111419d811e022c3554185850e024404b871882a30a043a4827f0e95051e13781a500f1050e16982fb05a10386101836680f301e40ed81d50c4a050c07085c7101619ca0a1c14303aa18920a1c483091e0c9c0a1814703b603140ce86f10c8a0eb433a41478286121c240867102a2076c0a34151891a14ac07088bd0b8d051e07085c70cf2030414c414381c2171c24384af028e19140a18671030a0fec0ed8672828710940a381430c89051e19382e9030e03840a380b7064e054433881bb03821eba0a3c2e5064d050e241848f0a1a19d2077c93307f61452070c07901e60c9a03cc65101c213dc0ff80ef0ce2143c03c81e7037a18340f7881d06c6050c080407983fe03bc03c8671037a0e8a0a1c2e50c1503be03c81b309ed010e192804281c313dc03c81c501c204f4077845702860a5c2e3414389ee01e40e280e1027a17c40f781ff028604040e781470c89073e03c84f7075a2074338414383de0384077807909ee1094338873d0972148422b81c5027a19bc0ef81f881df0ea428740e18bde0edc27b807903ca07140ff81ef01c204040ee80ef096e123c0ce8645075a19c41ca867b028618a2070c1e503ba13dc2128671038a03bc25c84850a42073c3b784f901c103be4a580ef0c71073e17284f680f301e433a40ef89ee12c41088671075a191203cc079076611942998475041a17ba03cc4f7082a0ef407781f10642219c1e181cf084e12dc25c848f09160ee43a18871121e119c191864500f202f41b881ab04e20b94461866905c60ac421843c3876617ba1dec4d90ce50ede0f185c6876707741db813d07650eee0ee8638876f1364339840309ee19a417fc1ff11460eda077c7430c8a05cc25584b70916123c0f8832110ce03bc23282ff0c110ee6378866a876f0b9408043b38396178a0a8c0f302a1097612e85be875f1e243c780910ead0ea60f38672874703c41d1831f020106ce174814d075a19140d98948852f19cc33782970bdd0e8e21a80eb0c890e560ff8101072707bc1c8c937091e12dc45841198a0604621c4c051047d0d4e346863b08021a7a0dcc1b9124905561ba8154868f18e4054834686a31ecc06787e286971fdc38680cd0f890a2e13087cc834b0d2c0d2828b0b310a06429885f05021d3201bc03711950d2e0d2834b04a2090c37e434b8dea092c43543478c7202b42ed40d581aa0bd416641f98bde19cc4998624828f051c0ce41c383f201ec0e18526868b1f143fb8343819e218a19ec35b06c20fca135c26b005a08b218bc31707790cd618b85ea86570c5c31942a5862e0a92193c3170cd903ae0d980bf03de05ac03d80ea863710541b3431983ae03d2184c5cb053a171a01bc2eb006d072e0eb81ca81bf02ac18482b3063e037a0b7c30702dd039e46f80e6861f0304080430d870206a2063c049018d0c160ce864c85bf0f541f840e7860e039a0bac30911690086010817480ef) (ReplayFast.packedGroup 6 0x3440894057838a07d40c6822c804306340e281f500ae08b402d802100aa02340c6807d050d02ce0e2818d110101f60ed81c50182031202bc021011a0634014802100aa015c0c681f50042015404680cd01e6075405b405b838a0634440802100aa02340c6802900af12cc089402183aa07140c6805b00ae07d407980b300aa023421d807d089a112c0fc8129073e076c06280c1021a043c3f8878f0fc620843f983f505720082087c1a104221e2a086c7e903421e32069c2a50fd901f60e2818d00b6015c0fa80f301660154046810d009604d416c8199052209bc48480cf01a600c403e410d9222017c016829104de033c069807d8532043c12580970fad015e026826300ae04e202dc05b031a015404681c503ea06040bb812f00fa03cc09b828b033101f607981c5031a04bc0fa80b305160154046818d03ea01f445f829104de033c069810f049608443f5405b83aa063407981d703f601540d381c5035202340fa80b70232068c151811b0246012c086803d00be00b4148826f0332033c0c4805b039e0a6208cc0f303ea02dc02a818d038a06a404681670302047400b81a10232045409d41a1849e0d1a0ccc0b7052209bc1a380cf049e043a02ac1c5031a236c0e2808d01a2063402a802881a30714003818d03ea24040684137838a07d445f88f706760cdc0cc8451042e10e2069c29106a2033c14e40cd819a0a5a068c1f505b204dc00380c9034212fc22840cd855a034406680d3048e1f6a156c297056a034406786d1048a1b3214bc297055a1eec12387c0855b0a5c15682030f710abe111829385760844125888c844721e4111889685230abc148405580aa0322143c293050e094c10187e284930924155c2ab0582091c3864249912e2224124870a8583091415542b58dd21b9c12286ea84df0ad413742bb90f221bc122887c8447088c44442b5856a08441258858856b2144122884c847312841964011887a0042116c239046e0cdc116423184d2086208ac7a3046204bc08e812b0f821e743d582af06f200b446e8791022a129426680c1007104ee3dd812f0f3d04661c682b50f3e1ee43c6879b024a04ac15787970f4e23dc1a7813b049e046215ac2450f850abe157824504961ec2157c7bb04221ed214bc2970d890ab612482450d890aae44682030e01084e12287f6836b084c32e81b50c8100461fa801085530dec07c42a58fce08443fa42a180b224ac101834a84830904150824b0422222a150c86d048a21ea148c2910f810a763f082450fc90a66399873704221cd2149c6cf0d96092c3684241912a090444342918f72088c3d942858ca60a7c32d42838e3a1e0404a86b884ff0a0c49a40e181c224d20abc157126909ce17f893484d70a4c49a4043808624d201bc0371269096616a8934848711a449a423f868224d2112c3671269085e4698934842b0c8c49a41f585da24d20e9c2eb12690716174893483670b9c49a418d85de24d20c5c32512690616198893482ff0c5449a414f865e24d20a0c93506220dec1d5829107b504863d6815104f904460648112821f1f8c3f482230fdd04261228016820b013411f40fd85ca24d2079c0f3126903e600d83a481ef0e5c16f40bf8422091c12288550dde218c47b84b304fd01d60c2807480e70144463406d830203d2024c03f061a0e9201fc01b0a5100a612c803e8017002c02e87008017216c00587bf019e1fb402488dd122200ac3a8881f031200b44378029066622241258097111a04bc421402981ee2054195806d03c60cd2005c029122e247c005877d00e61d4404582ab111102ce4898916816307d4112406b80d613640ea8685101618b2050c1c5126902760228234812702fc087408d866624d202dc39f00b60fcc1e0836b05c101e615c807880eb1d0441c808b0ee501be127806e804f017404e401b804e0a641ad839d126a006c09188c3007f09ac43c401b8532006c0138399073a0e6c1ae882106b60d641a48879106624e401281070936021401f836711a606640a785070196222201fc08506b222741ab889906ba208407e833706920f6444d8375074e00fc0bf878307ea0ad444f8889127609ca022c257047a0d8c0db401186ee004200dc04503a6006a022c333003500e602282148037024c0908131004e0d741ad835707320e74410801b00ea03e4082849b010a00e203ac08d004e04c41ad82f300ea085c379407585e601d41ce805c80eb02341ae802702620d6c00d882101260d5c1ac87050e121b1436781050282063415c80a1093a042423d80750a3a02c2046c0b306ba009c410809302620d6c00d839d06ae03e4082849b010a023207cc11110e5023604981210262009c1ad8399073a00e6046839d0732009c1ad8093024200e44158243105d00e601c80f90332053c283888881f30a1443a408d8de61bec36d808d0a0e053c0cc40b3873a0e6c161835b06ae0e7419b80b3052a2204462893505ca0952059c39d0315024e0968131004e0d6c1ce839b053220f4371809305e61f5406687a1058606cc1ad812d02620e7414c8027107a1b8c04982f30faa03343d08357066e0a540728881118a02cc48981c705ca03e214cc33303a70e641574075825a04c40138399073a072c03a418b86720cdc0c541b386720cdc37182431082062e44088c5127e0b5a046c08d0df6)) (q (ReplayFast.packedGroup 6 0x9c00281bd03ce1a8c40e8053007b03f40a64029807a00a407e814d103a009a022c6bb0f061dec3be824502621e1201ec08d000a1984329801301420944041806c805303d4013843b037a00f400980a105e2020c0f3843503d60174022802904621aea01ec027037a03d4002869103de079c073400f837a06ec30e4005804e001402888050189001600788cf001e03d40c081b300ba023407e803d004e10ec0ea840d00ae00c400240578c6a056431e4005913a1c4c425800501221e1a01ec00f004e10ec01e80fd0b9e01442eb83f901ea075405b840d0f921702028c00f119d00f60078027100a1742007c0f3004e003c07e88050201003e03a81f1004e06f4046846303ce20140a681b300ba003c01e802900a222fc0d281f9066e0ce419e83ed02f20f72028c17f03661bbc02882ab05ae01cc14480e90d750146498812d0e8d00a6046817f036600f402b80290df2043416b88c900e6080435d83eb00a2011202bc00500ae04c4097877b012220ea02bc43b011a0a4c0658925124214441f8812b088100f604688610e1604c4095805707e22484111400f811a01d401381e7100a05340d9805d03e206f400788610e160c840788131007a001409580630372088a03ac02703ce197c4028801029a190407e8655060e0fe4190845d0a3e123c03b89030c0d01b611e878280cf176434886a307f2072447d40278042009c32e806701e61752033c06700da124405484850c76052c0f086830d3e205c071810b0bf501b6013865d00ce124424288ad03b61a7a033c06701fa1a5437880ed0d42028411a40678d1a23e4241848f00ce01b4350827f086a1a52036c0270cba1a3447c8483091e019c43881630469019e32682810a1a02c410a86a107ae08d2013c06d0d42028430981ed004e1a3403380eb0c99019e21a822502c21a52013c06d0d4202843098013011a03f434a8937063e125423c823500ba05ac01380eb01360944326806701c21a0a036c1ff01ea037c036863b036209cc346406d8e86193443381d10c25018e30a82090c1d014e05d869080731294266803880a3230c028817902c9010e02185ed02d6177a021c16d02d2181a01ec0fd043100c61fe83fb0d1d006614781d30455004e01080fb0026001c00c8031039a00f40c58157077e010c087403d81f6004c0c580a108da0fa4041818e8063004c01883e9042d00c61d08019000e004c050802101f6020c01e813505c200c402181af00e900f60d983a101f603dc1f8801903a602840a6803d11820db40bd8110807b02840418019000e004c0c581d30042055c11283bf06be105401e8053020e081c3c34053846a06f411e403d81061dec11a82570ec606da00cc015000f07540508083044a1054009818101e6062c0e980fb000e06cc0c2814d00322344158830300c6063a00cc1b7015602b403d85b8800f028404181d301e602dc07d81810026085c1f382250366053406083af033e001c02981d700fe04d2009c3a103660534060806d01f6044c00c83ed07e60284041819d04d20a5408e8059036605341e9818b03a6046406480c70146064c0ab82250026029c1a48415043a05f40928303007a05fc04241198e621f74045875c822703ec1f981b3029a06040e980a10042089420a8107047a23441598654820f06f40f782cf0d19021611480d702a211f42f984e5028602140838187024209f40a28724810b126c24f8085098e239c28d882881d3021c045808f0d5d006600c806d81f60fcc074806c821f06fc0f44019835a03ec1f981b3029a06040b380210256043c0f38113044a06fc20a81d300421034050808301f6046408d8283003208f208dc2bd040d04660e98021081a028404180fb046a0d4c141411383be0732087c0fb00da0fca073c3630d4501ae449889f048e1c52007c00f01ea076c073810f04a21a14035868311d20754316406b8d0a044c248848500d6038a089c90f0de2143405e80c5054e191a087c0e703b603440fe88ed0922125c2428531031a052c20b868281cf07f400783090366174437884970a62105c0c685d4801f003c01080fd036607f407982510ca619f434181bd06c6079c342400f81e605340078021100a1972007c14d063a01bc1ef8021018224dc24884970a4214c440486830b3a003c06fc1e70d3d003e185886708be1174209800f100d01be26c806e8167036c467406f81660a7c07380b300de1a742e98453021e031406f81d30d15043e0d9806e81cf01bc06880e700de03cc142881d031a1a6a073c29f016701bc0738285004203cc05985ca81cf1a04037817303de23fc25b848f11da03460d980c48167074c0d9867d0156039a02bc12b034a0fca010c08d0042113c0c681c503ea015c05980d1112e1c2c129822d10f10346086822d01a10436126824b0e19034637c820310f9015e010818d011a113c124812b038a07d40a782af00ae08c4016833b00be247c006818f043e0a3202bc249117e0aba02ac0ab0521008602a802100ad02ce0e2828a80b71fd412587f680af06340e2805b00ae02cc145808d050d016e02b818d00b6023406980218042071418740cd8f521e9410887a680b7015c0c6808d00520714003818d11b9015e0468057004206340e2805b0202092401688dd057e030410987ec80fb196c32f83b50bd9016e0fa84b303f2) (q (ReplayFast.packedGroup 6 0x1e01181ff01ea079c01181ff000e0404010801103de1a7c0f185fb02de03f43464007804607bc1c88010800b00140034025800a060a011c0230023008400840238042008c079865c804703d401081db03ae1a7c2ea82f90bf5007e0d98000803b001403e401b800a1a2a00cc0050bf1005e00285d28027001434e4011800a1a6a006c00d01d2021c04a86ba801b03a438f400b837a082c25e84bb09a61204238805d049e070c06c80790891002618f80c1004e24f421f827a8007001432d4001811a00240018001001a04bc09481230262005c48b804d008e004c00580108027245c023804d111221e4410884710661e0c39d813d027e006c3a9400b801621bc41681950182004a005c2111086207c418800b0efa0d54012819504f2022407f87510946095426288b6802f000c00681310012000400b823b0022033c3df82110f6d004642d821110a900360018009055e013402f8917122200ac0068017124204ac08f801e801b00240008003055e013448b8911001a033c008824b0e9e21540958097107d00460048003055e013448b8911068a1d540958097109100363db824b0f89002600e8003011a00b40a9805f123e012c004812b02620064008812b005a017c006891f058e071c478818e8033000c016836500bd0046008881f0f7e20c43be8891111a00644214011802209143c187c3106622744108847003308e445d401191421e1441a88230f8a212419683790a150026001802d00be012c0a9801d011a0004004801101fa07e409a8167003204241a181148013000c016805f009600340a9808d004603f445780b9004203cc0d181b50011008e010891c803b0b6407e80118022053200cc7bf019e216a008c0c10001000e046800100060e34124801900461c2c12586f9071a0924010801d05e20b2416d87151186231436f836500221c4a011c00104a6080c43c80cb113e008c472889c8047080c00e802105e20b2446180111065007607e82368033000c1c6824900020cdc00c8253040621e410d82a080330e34124838707160e0c38587110dbe1c5412583e10df20064057871280330cdc19f8021058a103c0f084088007000402e870d0006008402e870d000a03e2001c38106fe0df436f870100d6066c16580128003000404687f4800300043f38019003a0d6c00187ed048e1b5401084b3024623dc3ca87d10ffa00140988129007e1f7c02487cf03221ffc0c481968007007400c80010fce2324440800301fa240200ec01900021f9c3fb8203048a1b5447587ec8033000400c87e680030074000822105360934069823b0da9007600e86d50002097c3f680230ff600ec01482790002088414d8005028200bc3e7851b09861324119808f06f202643af87d102b61f62017c001024e02643ec4023805209e400083731006026426587d9098a049c28d87ce803b09b4000c0290536016c3fb822100021ce41358095012e022c13a86d50fb21d7c0928261008e02043e787ed02b601043e840018536016c0d987f7069a00041f183e507c21fe43ec87fb029200743ca802302ba1f4413b87ed071204143af808f0da9007607281d3005e02d403840018536016c3fb8221005209e40d980010daa051c00e808f0ebe0e2408187fa800300a413c87f70536016c13080010fd900a6002806e803309a436a825b0fda00ec13287f504ce1fdc0148279012a1ce400c87f907c60c5a014c2690daa00a40a7818504b61fb401d82670fee09943fa81d3036600dc3e7834f011e13743af87fb00ca0c0c36a809501321ce438b803302be08bc4968940805309943fa8029012a023c39c80610ebd00a601a814f04ca1fd40e980950e7203940524027865205d200dc0e503f5004e01c88e68013218405f885a800f00fc1548242800b001400380130012075431f40098052001400386910026060400481b304b21a641d882fd03b61a8a004c005000e004c01380f30bb2002406582dd118607740d5864e8013002401481870026023401380f3016e001400385d90d2202b40dd80cd038207743274009802600a401380f3000a001c11081db00cd001e01480130302009c21d808d000e085c11281db05e20024065833d03aa006c021840d00620902021c08d0026060401480270876001c178821700120cf411280cb01e6075400d80b70c6a01542e04029802603f4021818b07ae085c0ea814d079200a4301815503ae179a014c0130086089420a80fd01e6074c11f814d004e06ec022802901aa030c2e140458316060404681570382006c19e826e8087004c07e81d3000a009c34c805d0182010c31f81bb01ae11fc0ec81d7090a17640ed880b01b9010e0ea801280530304230401381ea00a402180fd0cae001433080a10c0e004c02e80270a4e0304249848101ae077c0074043800a00a433080a10c0e004c02e802708760bc421a81b50c8207cc02185c503ce027405886b30125010e014802708760014330801305e210d40da865500ba129a014c051002600a4065822480530144009804300b202840468083004e06f4014818b08760114029843502ae0bc400d8227055d014e07a81e700a2028401381bd087607ac10284bb0902035c060814d01fa0272021c051044a014405080f5004e06f420a8053071a111c28c81e308ea010c1054053811a004c124405181ea) (ReplayFast.packedGroup 4 0x1000600140798016800b001c01080030396002400080f3000a173c3b4851f0916002c2ec8321079e07dc0b185ba8017001c07985b7044a105407781d50b810016000800301e6002c00285d8801700340034003800e072c00580190006083401381bd0021002e003800b002600240e585ed002a187415b81d30385002e00381cb002617b40b8800908ae007432a876907f2147c29284e508e2006c005814d063e030409982fd1166190408b861c8017001c00486550ed214942408015001e002a00dc083004a08f43bb4013800e07fc0de83931032004608084bb0902002e0d98011003d0026004800b0026197c1c9801a8017002c00081e703ca16da005c0090046001c01481b30002079c2e2801702da03f400585ce805300040a6802703ce1712013c81d000d008e00380090cbe207400dc1010366001c0098173001603f4347400980020022006c8050079002607981db0bad0006004802301b6074c07e8001041e236c027808d0019002600380230166006c01484fd004e00240684029800e05642fe401b803617d417c868e804f001c244848d08f214ac0138769003613cc2fa4027802617f402e824f00d205c404f402381b60c62002c021000e074c0468005049e0972008c0bd04e1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13245 : (runProg 6 (evenMask 217) (s13245,get4 s13245 0) p13245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s13245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7489,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1627 u16 16) u30 30),Z2965,Z5508⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z7770,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1937,Z3434,(R (R Z5792 u39 39) u103 103)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2315 109),Z3794,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u84 Z1245 84),(R u113 Z2605 113),Z4562,Z7149⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7545 u64 64) u128 128),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1712,Z3026,Z5605⟩,⟨⟨(R u1 Z408 1),(R (R Z7841 u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u8 Z2049 8),Z3498,(R (R Z5836 u39 39) u103 103)⟩,⟨(R u84 Z1024 84),(R u45 (R u15 Z2398 15) 45),Z3874,Z6903⟩,⟨Z1406,(R u84 Z2673 84),(R (R Z4639 u39 39) u103 103),Z7230⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7652,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1818,Z3061,(R (R Z5655 u39 39) u103 103)⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z2162 u44 44),Z3620,Z6754⟩,⟨Z1108,(R u113 Z2514 113),(R (R Z4159 u39 39) u103 103),Z6971⟩,⟨(R u84 Z1444 84),Z2772,(R (R Z5119 u39 39) u103 103),Z7266⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7711 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u108 Z1853 108),(R (R Z3205 u125 125) u128 128),(R (R Z5731 u39 39) u103 103)⟩,⟨(R (R (R Z694 u13 13) u16 16) u30 30),Z2235,Z3712,Z6820⟩,⟨(R (R Z1195 u85 85) u95 95),(R u113 Z2554 113),(R (R Z4438 u39 39) u103 103),Z7082⟩,⟨(R u94 (R u93 Z1533 93) 94),Z2846,Z5425,Z7353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7503,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1631 u16 16) u64 64),Z2993,(R (R Z5543 u39 39) u103 103)⟩,⟨⟨(R u8 Z356 8),(R (R Z7775 u64 64) u128 128),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1957,Z3455,(R (R Z5817 u39 39) u103 103)⟩,⟨Z908,(R u45 Z2336 45),Z3824,Z6860⟩,⟨Z1321,(R u113 Z2616 113),Z4583,Z7176⟩⟩,⟨⟨⟨(R u65 Z63 65),Z7578,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1760,Z3034,Z5613⟩,⟨(R u12 Z471 12),Z2073,Z3531,Z6719⟩,⟨(R u84 Z1031 84),Z2435,Z3878,Z6908⟩,⟨(R Z1410 u89 89),(R u49 Z2693 49),(R (R Z4647 u39 39) u103 103),Z7240⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7677 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1824,(R (R Z3078 u44 44) u64 64),(R (R Z5681 u39 39) u103 103)⟩,⟨(R (R Z561 u76 76) u79 79),Z2189,Z3642,(R (R Z6763 u64 64) u128 128)⟩,⟨Z1137,Z2522,Z4183,Z6982⟩,⟨(R u84 Z1454 84),Z2787,Z5150,(R (R Z7291 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z7733,(R u8 Z261 8),(R u8 Z261 8)⟩,(R u108 Z1859 108),(R (R Z3258 u125 125) u128 128),(R (R Z5761 u39 39) u103 103)⟩,⟨(R u94 (R u80 Z711 80) 94),(R u108 Z2274 108),Z3719,Z6831⟩,⟨(R u8 Z1204 8),(R u49 Z2576 49),Z4470,Z7089⟩,⟨(R u94 Z1552 94),Z2870,Z5437,Z7362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7513,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u49 (R u1 Z1669 1) 49),Z2997,(R (R Z5560 u39 39) u103 103)⟩,⟨⟨(R u8 Z363 8),(R (R Z7795 u64 64) u128 128),(R u8 Z363 8),(R u8 Z363 8)⟩,Z1971,Z3462,(R (R Z5822 u39 39) u103 103)⟩,⟨(R Z957 u20 20),(R u109 Z2357 109),Z3855,(R (R Z6880 u64 64) u128 128)⟩,⟨(R Z1357 u89 89),(R Z2650 u20 20),(R (R Z4625 u39 39) u103 103),Z7182⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7604 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1765,Z3042,Z5619⟩,⟨Z484,Z2083,Z3575,Z6734⟩,⟨(R u84 Z1035 84),(R u108 (R u80 Z2474 80) 108),Z3885,Z6921⟩,⟨Z1417,Z2734,Z4683,Z7248⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7691,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1831,(R Z3100 u128 128),(R (R Z5709 u39 39) u103 103)⟩,⟨(R u12 Z573 12),(R Z2213 u44 44),Z3653,Z6773⟩,⟨Z1154,(R u49 Z2529 49),Z4335,(R (R Z7008 u64 64) u128 128)⟩,⟨(R u29 Z1476 29),(R Z2810 u39 39),(R (R Z5166 u39 39) u103 103),(R (R Z7331 u64 64) u128 128)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z7742,(R Z294 u72 72),(R Z294 u72 72)⟩,(R Z1894 u39 39),Z3333,(R (R Z5765 u39 39) u103 103)⟩,⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R u108 (R Z2292 u76 76) 108),Z3737,Z6839⟩,⟨(R u8 Z1217 8),(R u49 Z2586 49),Z4526,(R (R Z7094 u64 64) u128 128)⟩,⟨(R u29 Z1557 29),(R Z2891 u128 128),Z5469,Z7374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7525,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3006,Z5587⟩,⟨⟨(R u8 Z372 8),(R (R Z7811 u64 64) u128 128),(R u8 Z372 8),(R u8 Z372 8)⟩,Z1976,Z3467,(R (R Z5827 u39 39) u103 103)⟩,⟨Z988,Z2382,Z3864,Z6890⟩,⟨Z1374,(R u84 Z2667 84),(R (R Z4632 u39 39) u103 103),Z7209⟩⟩,⟨⟨⟨(R u1 Z91 1),Z7635,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1813 u103 103),Z3051,(R (R Z5628 u39 39) u103 103)⟩,⟨(R Z509 u76 76),Z2156,Z3615,Z6745⟩,⟨(R u84 Z1040 84),(R u113 Z2507 113),Z4147,(R (R Z6931 u64 64) u128 128)⟩,⟨Z1426,Z2754,Z5102,Z7257⟩⟩,⟨⟨⟨Z141,Z7699,Z141,Z141⟩,(R Z1844 u44 44),(R Z3179 u64 64),(R (R Z5727 u39 39) u103 103)⟩,⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R u108 Z2220 108),Z3689,Z6797⟩,⟨Z1172,(R u113 Z2550 113),(R (R Z4390 u39 39) u103 103),Z7039⟩,⟨(R u94 (R u93 Z1529 93) 94),(R Z2834 u103 103),(R (R Z5171 u39 39) u103 103),(R (R Z7342 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z7747 u64 64) u128 128),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,Z1924,Z3395,Z5777⟩,⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R u45 Z2299 45),Z3765,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u84 Z1234 84),(R u49 Z2591 49),Z4538,Z7120⟩,⟨(R u29 (R u15 Z1567 15) 29),Z2958,(R (R Z5484 u39 39) u103 103),(R (R Z7391 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z7495,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1628 u30 30) u64 64),Z2966,(R (R Z5513 u39 39) u103 103)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z7771,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1940,Z3451,(R (R Z5793 u39 39) u103 103)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3800,Z6857⟩,⟨(R Z1251 u72 72),(R u113 Z2613 113),Z4563,(R (R Z7151 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7556 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1735,Z3029,Z5606⟩,⟨⟨(R u65 Z434 65),(R (R Z7842 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u8 Z2050 8),Z3500,(R (R Z5837 u39 39) u103 103)⟩,⟨(R u84 Z1025 84),(R u109 Z2409 109),Z3875,Z6904⟩,⟨(R (R Z1407 u89 89) u95 95),(R u84 Z2674 84),(R (R Z4642 u39 39) u103 103),(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7659 u64 64) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1819,Z3067,Z5660⟩,⟨(R u15 Z531 15),(R u108 Z2175 108),Z3632,Z6755⟩,⟨Z1111,(R u113 Z2517 113),Z4163,Z6974⟩,⟨Z1446,Z2773,(R (R Z5130 u39 39) u103 103),(R (R Z7271 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7722 u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1854,Z3211,Z5735⟩,⟨(R (R (R Z695 u13 13) u16 16) u30 30),Z2241,Z3715,Z6821⟩,⟨(R (R Z1196 u85 85) u95 95),(R u113 Z2555 113),Z4446,Z7084⟩,⟨(R u94 (R u93 Z1534 93) 94),Z2852,Z5433,Z7354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7506,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1632 u16 16) u30 30) u64 64),Z2994,Z5544⟩,⟨⟨(R u8 Z357 8),Z7784,(R u8 Z357 8),(R u8 Z357 8)⟩,Z1960,Z3456,(R (R Z5819 u39 39) u103 103)⟩,⟨(R u84 Z920 84),(R u45 Z2337 45),Z3830,(R (R Z6862 u64 64) u128 128)⟩,⟨Z1322,(R u113 Z2617 113),Z4595,Z7178⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7589,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1761,Z3035,Z5615⟩,⟨(R u12 Z472 12),(R (R Z2078 u72 72) u103 103),Z3536,Z6720⟩,⟨(R u84 Z1032 84),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3879,Z6909⟩,⟨(R (R Z1412 u89 89) u95 95),(R u113 Z2708 113),Z4650,Z7242⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7686 u64 64) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1825,(R u108 Z3086 108),(R (R Z5683 u39 39) u103 103)⟩,⟨(R (R Z563 u76 76) u79 79),Z2209,Z3644,Z6769⟩,⟨Z1140,(R u49 Z2524 49),Z4314,Z6984⟩,⟨(R u84 Z1457 84),Z2789,(R (R Z5157 u39 39) u103 103),Z7311⟩⟩,⟨⟨⟨(R u8 Z262 8),Z7735,(R u8 Z262 8),(R u8 Z262 8)⟩,Z1860,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z5762 u39 39) u103 103)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R u108 Z2279 108),Z3724,Z6833⟩,⟨(R u8 Z1209 8),(R u49 Z2577 49),(R (R Z4482 u39 39) u103 103),Z7091⟩,⟨(R u29 Z1554 29),Z2873,Z5438,Z7364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7516,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u49 (R u1 Z1675 1) 49),Z2998,(R (R Z5563 u39 39) u103 103)⟩,⟨⟨(R u8 Z365 8),(R (R Z7796 u64 64) u128 128),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1972,Z3463,(R (R Z5824 u39 39) u103 103)⟩,⟨(R Z959 u20 20),(R u109 Z2358 109),Z3857,(R (R Z6882 u64 64) u128 128)⟩,⟨Z1360,(R Z2651 u20 20),(R (R Z4626 u39 39) u103 103),Z7185⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7611 u64 64) u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1788 u39 39),Z3043,Z5620⟩,⟨(R Z506 u76 76),(R u45 Z2084 45),Z3589,Z6736⟩,⟨(R u84 Z1036 84),(R u108 (R u80 Z2479 80) 108),Z3886,Z6922⟩,⟨(R u12 Z1419 12),Z2748,Z4687,Z7249⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7692,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1834,(R u45 (R u29 Z3115 29) 45),(R (R Z5717 u39 39) u103 103)⟩,⟨(R u12 Z579 12),(R Z2214 u44 44),Z3656,Z6776⟩,⟨Z1155,(R u49 Z2531 49),(R (R Z4338 u39 39) u103 103),(R (R Z7015 u64 64) u128 128)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z2815,(R (R Z5168 u39 39) u103 103),Z7334⟩⟩,⟨⟨⟨(R Z295 u72 72),Z7743,(R Z295 u72 72),(R Z295 u72 72)⟩,(R u109 Z1905 109),Z3337,(R (R Z5766 u39 39) u103 103)⟩,⟨(R u80 Z819 80),(R u108 (R Z2294 u76 76) 108),Z3756,Z6840⟩,⟨(R u8 Z1221 8),(R u49 Z2587 49),Z4527,Z7107⟩,⟨(R u29 Z1564 29),(R Z2892 u128 128),(R (R Z5473 u39 39) u103 103),Z7375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7530 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u113 (R u65 Z1701 65) 113),Z3009,Z5595⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R (R Z7814 u64 64) u128 128),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,Z2030,Z3488,(R (R Z5832 u39 39) u103 103)⟩,⟨(R u84 Z1018 84),(R u45 (R u15 Z2386 15) 45),Z3866,Z6893⟩,⟨Z1380,(R u84 Z2669 84),(R (R Z4634 u39 39) u103 103),Z7218⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7642 u64 64) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1814 u103 103),Z3052,(R (R Z5629 u39 39) u103 103)⟩,⟨(R Z511 u76 76),(R Z2157 u44 44),Z3616,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u29 Z1044 29),(R u113 Z2508 113),Z4150,Z6950⟩,⟨(R u12 Z1429 12),Z2763,(R (R Z5107 u39 39) u103 103),Z7259⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z7704 u64 64) u128 128),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,(R u108 Z1846 108),(R (R Z3180 u30 30) u64 64),(R (R Z5728 u39 39) u103 103)⟩,⟨Z671,(R u108 Z2223 108),Z3690,Z6810⟩,⟨Z1180,(R u113 Z2551 113),Z4422,Z7054⟩,⟨(R u94 (R u93 Z1530 93) 94),(R Z2836 u103 103),Z5174,Z7344⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z7756,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,Z1925,Z3417,Z5784⟩,⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u45 Z2302 45),Z3769,Z6848⟩,⟨Z1236,(R u113 Z2602 113),Z4542,(R (R Z7127 u64 64) u128 128)⟩,⟨(R u29 Z1568 29),Z2959,(R (R Z5485 u39 39) u103 103),(R (R Z7394 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7500 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2970,(R (R Z5524 u39 39) u103 103)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z7772,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1943,Z3452,(R (R Z5794 u39 39) u103 103)⟩,⟨(R Z906 u20 20),(R u45 Z2332 45),Z3821,Z6858⟩,⟨(R u29 Z1255 29),(R u113 Z2614 113),Z4566,(R (R Z7162 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7560 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1737,Z3031,(R (R Z5609 u39 39) u103 103)⟩,⟨⟨(R u65 Z441 65),(R (R Z7847 u64 64) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z2051 u39 39),Z3505,(R (R Z6167 u64 64) u128 128)⟩,⟨(R u84 Z1027 84),(R u109 Z2411 109),Z3876,Z6906⟩,⟨(R (R Z1408 u89 89) u95 95),Z2675,(R (R Z4643 u39 39) u103 103),Z7238⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7662,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1821,(R (R Z3075 u44 44) u64 64),(R (R Z5664 u39 39) u103 103)⟩,⟨(R (R Z559 u76 76) u79 79),(R u108 Z2176 108),Z3633,Z6756⟩,⟨Z1114,(R u113 Z2519 113),Z4167,Z6979⟩,⟨(R u84 Z1448 84),Z2776,(R (R Z5140 u39 39) u103 103),(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7731 u64 64) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u108 Z1855 108),(R Z3234 u64 64),Z5736⟩,⟨(R u80 Z708 80),(R u108 Z2269 108),Z3716,(R (R Z6828 u64 64) u128 128)⟩,⟨(R Z1199 u95 95),(R u113 Z2556 113),Z4463,Z7085⟩,⟨(R u94 (R u93 Z1535 93) 94),Z2859,Z5434,Z7356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7509,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u94 (R u80 Z1644 80) 94),Z2995,Z5549⟩,⟨⟨(R u8 Z359 8),(R (R Z7786 u64 64) u128 128),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1968,Z3458,(R (R Z5820 u39 39) u103 103)⟩,⟨(R u84 Z924 84),(R u45 Z2338 45),Z3847,(R (R Z6873 u64 64) u128 128)⟩,⟨Z1327,Z2628,Z4615,Z7179⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7596 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1762,Z3037,(R (R Z5617 u39 39) u103 103)⟩,⟨(R u12 Z475 12),(R (R Z2079 u72 72) u103 103),Z3542,Z6723⟩,⟨(R u84 Z1033 84),(R (R Z2459 u16 16) u64 64),Z3880,Z6911⟩,⟨Z1413,(R u113 Z2713 113),Z4651,Z7243⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7688,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1828,(R u108 Z3092 108),(R (R Z5684 u39 39) u103 103)⟩,⟨(R u12 Z567 12),(R Z2211 u44 44),Z3649,Z6770⟩,⟨(R Z1144 u85 85),(R u49 Z2525 49),Z4326,Z6987⟩,⟨(R Z1462 u76 76),Z2792,Z5158,Z7314⟩⟩,⟨⟨⟨(R u8 Z263 8),Z7738,(R u8 Z263 8),(R u8 Z263 8)⟩,(R u108 Z1864 108),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R Z5763 u39 39) u103 103)⟩,⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R u108 Z2280 108),Z3733,Z6836⟩,⟨(R u8 Z1215 8),(R u49 Z2578 49),(R (R Z4522 u39 39) u103 103),Z7092⟩,⟨(R u29 Z1555 29),(R Z2887 u128 128),(R (R Z5456 u39 39) u103 103),(R (R Z7369 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7521 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u49 (R u1 Z1678 1) 49),Z2999,(R (R Z5564 u39 39) u103 103)⟩,⟨⟨(R u8 Z366 8),Z7805,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1973,Z3464,(R (R Z5825 u39 39) u103 103)⟩,⟨(R Z960 u20 20),(R u109 Z2359 109),Z3860,(R (R Z6883 u64 64) u128 128)⟩,⟨Z1368,Z2659,(R (R Z4627 u39 39) u103 103),(R (R Z7187 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7622 u64 64) u128 128),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1791 u39 39),Z3044,(R (R Z5625 u39 39) u103 103)⟩,⟨(R Z507 u76 76),Z2133,Z3613,Z6737⟩,⟨(R u84 Z1037 84),(R u49 Z2505 49),Z4138,Z6923⟩,⟨(R u12 Z1423 12),Z2749,Z4715,Z7251⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7696 u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1837,(R u45 (R u29 Z3121 29) 45),(R (R Z5725 u39 39) u103 103)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z2215,Z3668,(R (R Z6778 u64 64) u128 128)⟩,⟨Z1167,(R u49 Z2532 49),Z4363,(R (R Z7026 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z2818,(R (R Z5169 u39 39) u103 103),Z7335⟩⟩,⟨⟨⟨(R Z296 u72 72),Z7744,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u109 Z1906 109),Z3339,(R (R Z5767 u39 39) u103 103)⟩,⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u45 Z2297 45),Z3759,Z6842⟩,⟨(R u84 Z1228 84),(R u49 Z2588 49),Z4530,Z7110⟩,⟨(R u29 (R u15 Z1565 15) 29),(R u49 Z2895 49),(R (R Z5481 u39 39) u103 103),(R (R Z7376 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7533,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3018,(R (R Z5600 u39 39) u103 103)⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z7816 u64 64) u128 128),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,(R u8 Z2043 8),Z3493,(R (R Z5833 u39 39) u103 103)⟩,⟨(R u84 Z1021 84),(R u45 Z2394 45),Z3868,Z6898⟩,⟨Z1383,(R u84 Z2670 84),(R (R Z4637 u39 39) u103 103),Z7221⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7644,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1815,Z3054,(R (R Z5630 u39 39) u103 103)⟩,⟨Z512,(R Z2158 u44 44),Z3617,Z6750⟩,⟨Z1095,(R u113 Z2510 113),Z4151,Z6953⟩,⟨(R u12 Z1432 12),Z2764,Z5117,Z7262⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z7706,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,Z1848,(R (R Z3181 u30 30) u64 64),(R (R Z5729 u39 39) u103 103)⟩,⟨(R (R (R Z692 u13 13) u16 16) u30 30),(R u108 Z2224 108),Z3708,Z6815⟩,⟨Z1181,(R u113 Z2552 113),Z4426,Z7057⟩,⟨(R u94 (R u93 Z1531 93) 94),(R Z2839 u103 103),Z5192,Z7345⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z7758 u64 64) u128 128),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1928,Z3432,(R (R Z5789 u39 39) u103 103)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2306 45),Z3771,Z6850⟩,⟨(R u84 Z1240 84),(R u113 Z2603 113),Z4546,(R (R Z7144 u64 64) u128 128)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z2962,(R (R Z5486 u39 39) u103 103),(R (R Z7396 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7502,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2987,(R (R Z5534 u39 39) u103 103)⟩,⟨⟨(R u8 Z354 8),Z7773,(R u8 Z354 8),(R u8 Z354 8)⟩,Z1946,Z3454,Z5804⟩,⟨(R Z907 u20 20),(R u45 Z2335 45),Z3823,Z6859⟩,⟨Z1307,(R u113 Z2615 113),Z4574,(R (R Z7171 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7569,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1755,Z3032,Z5610⟩,⟨⟨(R u65 Z447 65),(R (R Z7852 u64 64) u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2070,Z3506,Z6713⟩,⟨(R u84 Z1028 84),(R u109 Z2420 109),Z3877,Z6907⟩,⟨(R (R Z1409 u89 89) u95 95),(R u49 Z2682 49),(R (R Z4646 u39 39) u103 103),Z7239⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7666 u64 64) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1822,(R (R Z3077 u44 44) u64 64),(R (R Z5672 u39 39) u103 103)⟩,⟨(R (R Z560 u76 76) u79 79),(R u108 Z2177 108),Z3639,Z6758⟩,⟨(R Z1119 u30 30),(R u113 Z2521 113),Z4179,(R (R Z6981 u64 64) u128 128)⟩,⟨(R u84 Z1450 84),Z2782,(R (R Z5149 u39 39) u103 103),(R (R Z7286 u64 64) u128 128)⟩⟩,⟨⟨⟨Z247,(R (R Z7732 u64 64) u128 128),Z247,Z247⟩,(R u108 Z1858 108),(R Z3235 u64 64),Z5750⟩,⟨(R u94 (R u80 Z709 80) 94),(R u108 Z2273 108),Z3718,Z6830⟩,⟨Z1201,(R u113 Z2558 113),Z4466,Z7086⟩,⟨(R u94 (R u93 Z1536 93) 94),Z2867,(R (R Z5435 u39 39) u103 103),(R (R Z7361 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7511 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u94 (R u80 Z1646 80) 94),Z2996,(R (R Z5559 u39 39) u103 103)⟩,⟨⟨(R u8 Z360 8),(R (R Z7790 u64 64) u128 128),(R u8 Z360 8),(R u8 Z360 8)⟩,Z1969,Z3460,(R (R Z5821 u39 39) u103 103)⟩,⟨Z934,(R u45 Z2339 45),Z3854,(R (R Z6877 u64 64) u128 128)⟩,⟨(R Z1330 u30 30),Z2645,(R (R Z4623 u39 39) u103 103),Z7180⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7597,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1763,Z3038,Z5618⟩,⟨Z478,(R (R Z2081 u72 72) u103 103),Z3566,(R (R Z6730 u64 64) u128 128)⟩,⟨(R u84 Z1034 84),(R u108 (R u80 Z2468 80) 108),Z3881,(R (R Z6916 u64 64) u128 128)⟩,⟨(R u12 Z1416 12),(R u113 Z2719 113),Z4667,(R (R Z7247 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7689,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1830,(R u108 Z3098 108),(R (R Z5686 u39 39) u103 103)⟩,⟨(R u12 Z568 12),(R Z2212 u44 44),Z3651,Z6771⟩,⟨Z1148,(R u49 Z2526 49),Z4330,(R (R Z7000 u64 64) u128 128)⟩,⟨(R u29 Z1474 29),Z2796,(R (R Z5165 u39 39) u103 103),(R (R Z7319 u64 64) u128 128)⟩⟩,⟨⟨⟨Z293,(R (R Z7740 u64 64) u128 128),Z293,Z293⟩,Z1867,Z3318,(R (R Z5764 u39 39) u103 103)⟩,⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R u108 Z2285 108),Z3735,(R (R Z6838 u64 64) u128 128)⟩,⟨Z1216,(R u49 Z2579 49),(R (R Z4523 u39 39) u103 103),Z7093⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z2890 u128 128),(R (R Z5465 u39 39) u103 103),Z7371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7522,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u49 (R u1 Z1679 1) 49),Z3005,Z5576⟩,⟨⟨(R u8 Z369 8),(R (R Z7807 u64 64) u128 128),(R u8 Z369 8),(R u8 Z369 8)⟩,Z1974,Z3465,(R (R Z5826 u39 39) u103 103)⟩,⟨(R u84 Z967 84),(R u109 Z2360 109),Z3861,Z6889⟩,⟨Z1369,(R u84 Z2661 84),(R (R Z4631 u39 39) u103 103),Z7206⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7634,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1812 u103 103),Z3047,(R (R Z5626 u39 39) u103 103)⟩,⟨(R Z508 u76 76),Z2136,Z3614,Z6740⟩,⟨(R u84 Z1039 84),(R u113 Z2506 113),Z4146,Z6924⟩,⟨(R u12 Z1425 12),Z2751,(R (R Z5094 u39 39) u103 103),(R (R Z7256 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7697,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1840 u44 44),Z3158,(R (R Z5726 u39 39) u103 103)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R u108 Z2217 108),Z3672,Z6796⟩,⟨Z1169,(R u113 Z2549 113),Z4378,Z7037⟩,⟨(R u94 (R u93 Z1528 93) 94),Z2822,(R (R Z5170 u39 39) u103 103),Z7337⟩⟩,⟨⟨⟨Z300,Z7745,Z300,Z300⟩,(R Z1920 u103 103),Z3341,Z5772⟩,⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u45 Z2298 45),Z3763,Z6845⟩,⟨(R u84 Z1232 84),(R u49 Z2590 49),Z4531,(R (R Z7117 u64 64) u128 128)⟩,⟨(R u29 Z1566 29),Z2946,(R (R Z5482 u39 39) u103 103),(R (R Z7387 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7538 u64 64) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3023,Z5601⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z7817 u64 64) u128 128),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,(R u8 Z2046 8),Z3495,(R (R Z5835 u39 39) u103 103)⟩,⟨(R u84 Z1023 84),(R u45 (R u15 Z2395 15) 45),Z3873,(R (R Z6900 u64 64) u128 128)⟩,⟨Z1396,(R u84 Z2672 84),(R (R Z4638 u39 39) u103 103),Z7229⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7651 u64 64) u128 128),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1817 u103 103),Z3056,(R (R Z5631 u39 39) u103 103)⟩,⟨(R u15 (R u12 Z518 12) 15),(R Z2159 u44 44),Z3619,Z6751⟩,⟨Z1107,(R u113 Z2512 113),Z4155,Z6956⟩,⟨(R u84 Z1441 84),Z2771,Z5118,(R (R Z7264 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z7707,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u108 Z1852 108),(R (R Z3182 u30 30) u64 64),(R (R Z5730 u39 39) u103 103)⟩,⟨(R (R Z693 u13 13) u16 16),(R u108 Z2225 108),Z3710,(R (R Z6817 u64 64) u128 128)⟩,⟨Z1184,(R u113 Z2553 113),Z4430,(R (R Z7067 u64 64) u128 128)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z2840,(R (R Z5423 u39 39) u103 103),(R (R Z7352 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z7762 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1936,Z3433,(R (R Z5790 u39 39) u103 103)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 (R Z2312 u13 13) 45),Z3793,Z6853⟩,⟨Z1242,(R u113 Z2604 113),Z4547,Z7147⟩,⟨Z1606,Z2964,Z5498,(R (R Z7397 u64 64) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13245 ok13245)
