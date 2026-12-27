import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s39760 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 918834390481076278) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 7896125284738862252062) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 101164197019656) (lf 17114587295) (lf 17114587295))) (node (node (lf 1122313) (lf 3293509) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 6715326490739862650896) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 1008900882853265452) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 118756785979406) (lf 16040927463) (lf 16040927463))) (node (node (lf 783705509597364358) (lf 3506553) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 7969741127546529169444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220749) (lf 15033983072) (lf 1220749) (lf 1220749)) (node (lf 516147) (lf 13690847308) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1130504672680280102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 135253889826896) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 112163272900684) (lf 57728185999399) (lf 57728185999399)) (node (lf 14295801989) (lf 963857189998084126) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 82472767504396) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3539279) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 7084324422609508073488) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1080959575597367342) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 9076689875064563744782) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 100067101294636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 8855446078252865290324) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913489) (lf 7969876235535350530084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12819095695) (lf 878300893987373086) (lf 12819095695) (lf 12819095695)) (node (lf 2056363) (lf 14228095060) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 16846323828) (lf 761939) (lf 761939)) (node (lf 7986683961) (lf 8781541992974418231352) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160329) (lf 1080980471888609364) (lf 128105521160329) (lf 128105521160329)) (node (lf 13356277897) (lf 8264952085320225423400) (lf 13356277897) (lf 13356277897)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472331) (lf 3318163) (lf 13758472331) (lf 13758472331)) (node (lf 12148170899) (lf 819734305340571664) (lf 12148170899) (lf 12148170899)) (node (lf 43435743043599) (lf 1008905280899776564) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 114359142055956) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 10940039198) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 117659421818926) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 1130522262853320712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 134151559610406) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 918841537642201128) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 756691607138664478) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 1130538759554515012) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 8781713129760258621496) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2617368583) (lf 3506487) (lf 2617368583) (lf 2617368583)) (node (lf 24741897609229) (lf 95667175669776) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143113) (lf 9372026945722454507560) (lf 15638143113) (lf 15638143113)) (node (lf 15906676933) (lf 7969669057857863204878) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3244397) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 9371954874934276915216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395921) (lf 105561438404672) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 127553416003606) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 12885450816) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 112162400469046) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130494775867523092) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705544077493) (lf 108864805060676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517413499013) (lf 107213927448620) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 810734799580200990) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 1130537662458789992) (lf 1826911) (lf 1826911)) (lf 9408965512754617893054)))) (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 963877534855512118) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 954849988058923038) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 118756383326216) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188972292462395396) (lf 3227975) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877763674252) (lf 7822131135164449013776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 7084369475098456277038) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 134149948997646) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 9002839869819446395028) (lf 100066832859176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 1080980466318344270) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735727) (lf 101166076067876) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1810573) (lf 1015843) (lf 1810573) (lf 1810573)) (node (lf 417835) (lf 131955086458956) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 1130534359494672422) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 135254426697816) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 1080976073842098252) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 9371954882630858309662) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3293523) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 6715398548333900709904) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 954858786836348974) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 9002947934765865107470) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940489) (lf 878288798419763216) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 116559775957036) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307530389) (lf 1144030862041382996) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792662138960) (lf 8781541981979301953572) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1581215) (lf 89620801503262) (lf 1581215) (lf 1581215)) (node (lf 8389140541) (lf 14362312790) (lf 8389140541) (lf 8389140541)) (node (lf 778315) (lf 1130522266074546232) (lf 778315) (lf 778315)) (node (lf 7047159865) (lf 8560226100085774745656) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 117658683932758) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143175) (lf 864783492666884136) (lf 15638143175) (lf 15638143175)) (node (lf 7047258181) (lf 7969822179145682452492) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 3473761) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308920467) (lf 7822284257551779889168) (lf 16308920467) (lf 16308920467)) (node (lf 100948774286038799349235726) (lf 963870381587415094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 135249863294996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645083369476) (lf 11543085091) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925158) (lf 139649654702126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1130538755527983112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 7969930279830390702118) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 107213659013160) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 7895981169550786134046) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 1130538759688732742) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 9002947965552190685254) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 112159850332176) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874094915720) (lf 8264961094718503436332) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15369543845) (lf 7305649321597894688782) (lf 15369543845) (lf 15369543845))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632502292496) (lf 8855401031261475225664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8855504637150434525356) (lf 7305739397988488773654) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532435) (lf 13691805772) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 123157516910646) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 1130522263658627092) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 135253084520516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 8412490009117514285188) (lf 95662746656814) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9371756724247253647390) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338079) (lf 1130538762775740532) (lf 6510338079) (lf 6510338079)) (lf 16175079617)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1144021519950659638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940565911115702338) (lf 86869740732446) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1585320401323098192) (lf 134149546344456) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9731907719) (lf 3375437) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 9371657637358869921808) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 9371765740242601426990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 7674674275065304383502) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3473789) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772698647) (lf 116559507521576) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 1080981565829988430) (lf 16309182611) (lf 16309182611)) (node (lf 9372026984762366017710) (lf 118758262374436) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551816850382935736334) (lf 17046986878) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548467) (lf 14362001486) (lf 1548467) (lf 1548467)) (node (lf 6510288981) (lf 16845930564) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 135255500439656) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 116561319460942) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504384708614) (lf 7084324435803647606824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990887) (lf 9076536751577721241612) (lf 1990887) (lf 1990887))) (node (node (lf 42332338626571) (lf 3178841) (lf 42332338626571) (lf 42332338626571)) (node (lf 1071961176664260774) (lf 7084360451406527102992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117504253868195217548) (lf 1144009971320455214) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 9076770939857856561166) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 107212048023568) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 11543740460) (lf 135802505339063) (lf 135802505339063)) (node (lf 134705007239381) (lf 1080981566635507798) (lf 134705007239381) (lf 134705007239381)) (node (lf 16175194345) (lf 9076870031144286797860) (lf 16175194345) (lf 16175194345))) (node (node (lf 15101075615) (lf 1008895937332641822) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 139653010145376) (lf 12953559221) (lf 12953559221)) (node (lf 1827037) (lf 1130537659237564472) (lf 1827037) (lf 1827037)) (node (lf 1693418338057388088) (lf 9076734934150581715000) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 1144037461594194016) (lf 11745468587) (lf 11745468587)) (node (lf 15638077637) (lf 9371864816135868874792) (lf 15638077637) (lf 15638077637)) (node (lf 7852564549) (lf 8560262104693537964044) (lf 7852564549) (lf 7852564549))) (node (node (lf 11610988677) (lf 3195235) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864371) (lf 918813494055895056) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 954863184882860086) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 7231862349700968775702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12147925125) (lf 11678277678) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 12080234548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130504670935449612) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727329415221) (lf 108863999754296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88255274378863047984037892) (lf 819749701120606252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 6715398556030482104350) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1130531064315183192) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 9002983999846767853648) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059404) (lf 123154966773776) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5302231115) (lf 8265060173910305767468) (lf 5302231115) (lf 5302231115)) (node (lf 7986815079) (lf 9076536752677232869390) (lf 7986815079) (lf 7986815079))) (node (node (lf 81605370723245044590043142) (lf 3482023) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103916265447589) (lf 105563719991326) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206733) (lf 112158508171340) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 9002902903167637831702) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 1597518) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717040857256) (lf 112163071557696) (lf 101717040857256) (lf 101717040857256)) (node (lf 118211661586583) (lf 1130504671606538262) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 129755660517446) (lf 8523800631) (lf 8523800631))) (node (node (lf 30239724216359) (lf 107214061666350) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028280) (lf 7896026205547059920926) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523604047) (lf 7969669054559328321544) (lf 8523604047) (lf 8523604047)) (lf 139654084690112)))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 954868679756505152) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295867589) (lf 954849990743326750) (lf 14295867589) (lf 14295867589)) (node (lf 15101272273) (lf 8560117987306438590472) (lf 15101272273) (lf 15101272273))) (node (node (lf 11342520453) (lf 3539277) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594852390) (lf 756683907470262288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 918829989817319470) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584161895) (lf 9002839848374808018958) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250851340) (lf 3383707) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633258023) (lf 11275305000) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327403610181) (lf 1144037459110920270) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144045712696983726) (lf 134151425392676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86441664369572064459407374) (lf 774708756708950046) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 17046683726) (lf 1564843) (lf 1564843)) (node (lf 15101272279) (lf 16846094424) (lf 15101272279) (lf 15101272279)) (node (lf 7986913369) (lf 134156391448686) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 13087244366) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035945575395639430) (lf 8264916056523206393896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315))) (node (node (lf 9731940491) (lf 3359067) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 7084369458605781860368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 918833288352202804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 82473304375316) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 1080971122617221136) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 105564793733166) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 1130484879457419272) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175145169) (lf 114360350015526) (lf 16175145169) (lf 16175145169))) (node (node (lf 15101075601) (lf 107212987924510) (lf 15101075601) (lf 15101075601)) (node (lf 1548469) (lf 6346436652957855711262) (lf 1548469) (lf 1548469)) (node (lf 1827027) (lf 1130531062973005892) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 8707908139066776682552) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3391797) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 139651063988348) (lf 15772016811) (lf 15772016811)) (node (lf 15637979273) (lf 8265096200508301541416) (lf 15637979273) (lf 15637979273)) (node (lf 16443580645) (lf 6051207674188580175886) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864341) (lf 79173159338000) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192783) (lf 1144014369366966326) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873069) (lf 107762206408726) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954862087049461892) (lf 12214255651) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558569) (lf 131953475846196) (lf 35737953558569) (lf 35737953558569)) (node (lf 65427317907527) (lf 16845488142) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852433461) (lf 129754720993336) (lf 7852433461) (lf 7852433461))) (node (node (lf 125905692598437) (lf 1008900885470511148) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 8855220868584682405918) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 1130537661385048152) (lf 1843421) (lf 1843421)) (node (lf 17114783935) (lf 9076843038133824847960) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 6198817656675055681552) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8855392013067104190508) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 101164599672846) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3309943) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025317) (lf 117658348077086) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178579089) (lf 8265105227498765598796) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438094895) (lf 9076897045045469675542) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 963870386419851410) (lf 14362894422) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499763) (lf 123158187999296) (lf 499763) (lf 499763)) (node (lf 135804653068439) (lf 1130533258909286422) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975031351) (lf 127557308317776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100617059377319) (lf 98966985883700) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559225) (lf 7822284265248361283614) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 8560027915313891016712) (lf 17114603743) (lf 17114603743)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 127004935774343) (lf 100066497511478) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 8265060166213724373022) (lf 614467) (lf 614467)) (node (lf 1144037465621446814) (lf 107761266884616) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 22541129293831) (lf 3342661) (lf 22541129293831) (lf 22541129293831)) (node (lf 846771849111306380) (lf 7084261372214724771856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 9371954890327439704108) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 127552879132686) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908618) (lf 3539321) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 6936804533563976614036) (lf 94569274638376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1144026463994871884) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 8560036937906308562980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1548437) (lf 16107044899) (lf 1548437) (lf 1548437)) (node (lf 516139) (lf 116561923440716) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 1130512369261789222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 127557845188696) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335435) (lf 3490065) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 954875284275494988) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 9371909846634584522782) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 7969669056758351577100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476770955) (lf 3178833) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 774698305979777040) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960662733) (lf 95665833754670) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789404841) (lf 7969930266636251168782) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 114908697059469) (lf 3539327) (lf 114908697059469) (lf 114908697059469)) (node (lf 93696104703966975552176150) (lf 105564659515436) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632852) (lf 1008922873085821012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 8781532974780047196196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14966579343) (lf 819744752982736926) (lf 14966579343) (lf 14966579343)) (node (lf 1126004373065187498) (lf 139652204838996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761931) (lf 16846340214) (lf 761931) (lf 761931)) (node (lf 7852597337) (lf 9002902921859335503928) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3326247) (lf 10000343173) (lf 10000343173)) (node (lf 828755251310133384) (lf 116559172304980) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564335815) (lf 819747496393097256) (lf 14564335815) (lf 14564335815)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308936883) (lf 9371765723749927010320) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556239) (lf 864791189248278582) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792478797) (lf 118757188632596) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 945853788350218387) (lf 10603749406) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802505322647) (lf 123156980039726) (lf 135802505322647) (lf 135802505322647)) (node (lf 8117540287063797563540) (lf 1130531058946473992) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 135251071254566) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 1008898681950502947) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 9371702681051725103134) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1130517868967493702) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 9003083065844430651448) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764852231) (lf 3359035) (lf 4764852231) (lf 4764852231)) (node (lf 59926403964965) (lf 98965710602256) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874766020804) (lf 8264925065921484406828) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15906676901) (lf 9076473702282449567758) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789811215) (lf 3162479) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 1080943083728535568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418129) (lf 1144019866924728384) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 129752439291926) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10256777031044682629126) (lf 13087801408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3825639465) (lf 12214452278) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 16845537300) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615636) (lf 114362363281476) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 125906229502117) (lf 1144008874291871788) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 7822230222052832739358) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 1130537662727225452) (lf 6510338135) (lf 6510338135)) (lf 17114734817)))) (node (node (node (node (lf 155659) (lf 3211529) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 1080963977066709046) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 963857187447881758) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 127552476479496) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1188972292932182022) (lf 3260743) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 8707709974640019669132) (lf 8264852992934283558928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 7527091332868290822190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 135249460641806) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3391869) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857884217955877012) (lf 105564391079976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 116556554731598) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485231) (lf 107763145932836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1810621) (lf 1335420) (lf 1810621) (lf 1810621)) (node (lf 1007659) (lf 13691224140) (lf 1007659) (lf 1007659)) (node (lf 53332287348821) (lf 1130538757541249062) (lf 53332287348821) (lf 53332287348821)) (node (lf 1144050111280365782) (lf 129757942218856) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 112163273277516) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027736550504854511682) (lf 1080950780309930014) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1876163) (lf 6789140486433576091660) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3391829) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 783705505234534416) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 9371900848231422787630) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241449) (lf 9076734911060837531662) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026940553) (lf 878296495001272336) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669491) (lf 117659287601196) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319301) (lf 8855446079352376918102) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792527921232) (lf 8781623046772594769956) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1843359) (lf 107212987547678) (lf 1843359) (lf 1843359)) (node (lf 4094074925) (lf 139652339056726) (lf 4094074925) (lf 4094074925)) (node (lf 1007711) (lf 1130531062167699512) (lf 1007711) (lf 1007711)) (node (lf 1693418338862825560) (lf 8707800052675719594040) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 117660831416406) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564253833) (lf 7822284270745919422504) (lf 14564253833) (lf 14564253833)) (node (lf 7047258149) (lf 8560117989505461846028) (lf 7047258149) (lf 7047258149))) (node (node (lf 11611021453) (lf 3490145) (lf 11611021453) (lf 11611021453)) (node (lf 8929043885775664726162) (lf 7896071233846752313360) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 1008906378532208694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 9002839851673342902292) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147925139) (lf 11544059948) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 1130484879725854732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16309182643) (lf 8781587019075087368230) (lf 16309182643) (lf 16309182643))) (node (node (lf 1466531) (lf 1144021519011135528) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8264916051025648255006) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1130533262801600592) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 9002983994349209714758) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 9664315408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044953874766020744) (lf 864785691690139692) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 9003074085041038983332) (lf 7969732108252646506510) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81605370651179753903570950) (lf 3375473) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 95668115193886) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226540220432) (lf 963882476215320652) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1080994218401956012) (lf 7969822184643240591382) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118209782145171) (lf 639011) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719529) (lf 131953610063926) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441649815) (lf 1130533258775068692) (lf 119311441649815) (lf 119311441649815)) (node (lf 134705476960436) (lf 114362497499206) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 8412526037914533249156) (lf 107214061289518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 7527091324072197799966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 76974940848136) (lf 6376054863) (lf 6376054863)) (lf 17047617760)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 918839882200670272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953868503918561476612) (lf 1144001175227056158) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321425) (lf 135249057988616) (lf 15101321425) (lf 15101321425))) (node (node (lf 11342520455) (lf 3391821) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 6346436645261274316816) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 9371810776238875213870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15503777959) (lf 7969822180245194080270) (lf 15503777959) (lf 15503777959))) (node (node (lf 1224988445433233416) (lf 3506557) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 117659019165736) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 117656066375758) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 127554355527716) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960965571011592206) (lf 17046683715) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548459) (lf 15033172046) (lf 1548459) (lf 1548459)) (node (lf 1549291054346977364) (lf 13288128539) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1144050110474928310) (lf 130857722298476) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 117660831105102) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503909063) (lf 7527046293573482151976) (lf 15503909063) (lf 15503909063)) (node (lf 1892547) (lf 91268860657676) (lf 1892547) (lf 1892547))) (node (node (lf 42332338626565) (lf 3211609) (lf 42332338626565) (lf 42332338626565)) (node (lf 1071952929991475342) (lf 7822230214356251344912) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707800064226900869260) (lf 7822284277342989189172) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 8781695092272004923406) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 954852740864573456) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 139649520484396) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237781) (lf 1080987064193646688) (lf 121510599237781) (lf 121510599237781)) (node (lf 16175194321) (lf 9076897052742051069988) (lf 16175194321) (lf 16175194321))) (node (node (lf 1581201) (lf 1008913529518686238) (lf 1581201) (lf 1581201)) (node (lf 12953559213) (lf 16107143280) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (node (lf 1693417238545760312) (lf 8560262128882793775160) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 1144037463741677664) (lf 11611234443) (lf 11611234443)) (node (lf 14027366537) (lf 1008898681950814248) (lf 14027366537) (lf 14027366537)) (node (lf 7852564517) (lf 9002983962463372509196) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758472325) (lf 3228003) (lf 13758472325) (lf 13758472325)) (node (lf 64324987412517) (lf 8855355968876922372112) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750412365) (lf 8265105215404137693238) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 7305649325995941199894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14295408773) (lf 13087653934) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1130531059214909452) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566565) (lf 114361557975096) (lf 8389566565) (lf 8389566565))) (node (node (lf 88255274414891845003001860) (lf 918841537910636588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 7822203200455068467230) (lf 12953575607) (lf 12953575607)) (node (lf 8389369933) (lf 1130533263338471512) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 9076770976141740277840) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3506497) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 131951059927056) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 954857684640317484) (lf 5167996939) (lf 5167996939)) (node (lf 7047274567) (lf 91268994875406) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447573) (lf 112160789856286) (lf 103916265447573) (lf 103916265447573)) (node (lf 16174948557) (lf 8265096220299510841420) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574799) (lf 7969930271034297679894) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 118209782145159) (lf 14228414548) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897448) (lf 12885540928) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116164759) (lf 1130512368188047382) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 130855172161606) (lf 7986667575) (lf 7986667575))) (node (node (lf 88859811084653856798556166) (lf 1144021519413788718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223011896) (lf 8264961087021922041886) (lf 175926223011896) (lf 175926223011896)) (node (lf 6375989279) (lf 6125057697579801018376) (lf 6375989279) (lf 6375989279)) (lf 139654084690112)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 105564056027200) (lf 22542605918217) (lf 22542605918217)) (node (lf 15369609413) (lf 9371900839435329765406) (lf 15369609413) (lf 15369609413)) (node (lf 1843417) (lf 9002839845076273135624) (lf 1843417) (lf 1843417))) (node (node (lf 11342585993) (lf 3359055) (lf 11342585993) (lf 11342585993)) (node (lf 11142328842320922066958) (lf 8264898028930557345808) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 112713566560397) (lf 9371864819434403758126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161893) (lf 9076626824669780443150) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250851336) (lf 3408255) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 65424633258007) (lf 139649252048936) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972254741) (lf 139646433460302) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 135250937036836) (lf 1974385) (lf 1974385))) (node (node (lf 10671546511) (lf 878296495940796446) (lf 10671546511) (lf 10671546511)) (node (lf 2056383) (lf 117661971955796) (lf 2056383) (lf 2056383)) (node (lf 15101272277) (lf 16846225512) (lf 15101272277) (lf 15101272277)) (node (lf 7986913337) (lf 9002893914660080746552) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 139648916504654) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027382981) (lf 9371720700947792756776) (lf 14027382981) (lf 14027382981)) (node (lf 1925283) (lf 118756651761676) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743115) (lf 3391835) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 7527091316375616405520) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 1008905279020580916) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 90169885884436) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 89619862355984) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 112161863598126) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 16845438984) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919587536) (lf 118758396592166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 123158188507280) (lf 1144003926154002462) (lf 123158188507280) (lf 123158188507280)) (node (lf 1548461) (lf 6420223629252828135454) (lf 1548461) (lf 1548461)) (node (lf 1827019) (lf 1130533261996294212) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8781695115361749106744) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 15771984011) (lf 86871082516496) (lf 15771984011) (lf 15771984011)) (node (lf 15638143185) (lf 8265105207707556298792) (lf 15638143185) (lf 15638143185)) (node (lf 15638241477) (lf 82472901722126) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 954842294161932304) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412305) (lf 918839882334961728) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 108861718052886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 12080611380) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300533) (lf 130854232637496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 99517145063557) (lf 1008913530458210348) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 783713204902936606) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 1130538760896692312) (lf 14832804045) (lf 14832804045)) (node (lf 17114718431) (lf 9076897081329353392216) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 6346391609265000529936) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 954857687324721196) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 107761669537806) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3408249) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 123155906297886) (lf 134702591025301) (lf 134702591025301)) (node (lf 16175079633) (lf 963882478765523020) (lf 16175079633) (lf 16175079633)) (node (lf 110620845065368920025317422) (lf 91270471270436) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870385950048390) (lf 15033172003) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 131954281152576) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 1130538756467507222) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213249465437307715638) (lf 129756331606096) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 96218610196615) (lf 107214463942708) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581245) (lf 7896071241543333707806) (lf 1581245) (lf 1581245)) (node (lf 15101321375) (lf 91268592222216) (lf 15101321375) (lf 15101321375)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 100617059360903) (lf 100060793167926) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 918821193724297246) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297))) (node (node (lf 1188959098322862084) (lf 3162439) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1062952877763674276) (lf 7526983229984559317008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162629) (lf 7527082325669036064814) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 129751902421006) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206245908614) (lf 3187075) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759972) (lf 95668786282536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102158438002440724053245970) (lf 963886874261880910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140203907735783) (lf 9002758795676143108132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1810581) (lf 16107462768) (lf 1810581) (lf 1810581)) (node (lf 516123) (lf 117661435084876) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 1130522264866586662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 129756868477016) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597579) (lf 3522833) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 1008918477656555596) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 8855446048566051340318) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 8707538819708075819020) (lf 1892581) (lf 1892581))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 8264916043329066860560) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 1144009971320078382) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 8560226076996030562318) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956873) (lf 10939924496) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 112161729380396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 9371954912317672259668) (lf 119311307530437) (lf 119311307530437)) (node (lf 1657386792662171752) (lf 9002893903664964468772) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 999903581552427150) (lf 878301993499017246) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575925) (lf 123159664394326) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 1130511270958104632) (lf 1007709) (lf 1007709)) (node (lf 7852597305) (lf 9076689898154307928120) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962468516) (lf 116561319788628) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638077639) (lf 8264961092519480180776) (lf 15638077639) (lf 15638077639)) (node (lf 7315726437) (lf 135249326424076) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940485) (lf 3408225) (lf 9731940485) (lf 9731940485)) (node (lf 12282388627) (lf 7527136352371890192400) (lf 12282388627) (lf 12282388627)) (node (lf 61028197523471) (lf 9371810780636921724982) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792478765) (lf 127553281785876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 131953073193006) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 1130533257969762312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 8560118003799113007142) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 1008898686447255592) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 7084324430306089467934) (lf 8523358271) (lf 8523358271)) (node (lf 1126021967398977738) (lf 1130522267014070342) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088513050675216444) (lf 9076897063737167347768) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617434119) (lf 3391803) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 100065222246416) (lf 59926403964941) (lf 59926403964941)) (node (lf 972891882010476680) (lf 8264952087519248678956) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973740197) (lf 1143993478646038544) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192721) (lf 7896161332227578953792) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218402152652) (lf 134150485868566) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10256777044238822162438) (lf 13690830883) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543145) (lf 116560447045686) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 1130504671472320532) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706416615604) (lf 127556503011396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 6641602578041397330052) (lf 1144021519279570988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9371810785588483047582) (lf 7896017198347805163550) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338127) (lf 1130537662861443182) (lf 6510338127) (lf 6510338127)) (lf 17114734785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 100066497888310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 1008893184392675358) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348688) (lf 129751499767816) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1188972292932182020) (lf 3293511) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1062952877763625100) (lf 8855148803294062952464) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 7822239238048180518958) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 7231952417295469838350) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3416479) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424645268) (lf 112161460944936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1144030862041055310) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120958896734348) (lf 1015875) (lf 120958896734348) (lf 120958896734348)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973401685) (lf 12348489755) (lf 5973401685) (lf 5973401685)) (node (lf 1144050111280365750) (lf 130857453863016) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378440740) (lf 1144026468625399884) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12027664488512300269574) (lf 1144001175227432990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876131) (lf 7231862344203410636812) (lf 1876131) (lf 1876131))) (node (node (lf 909820592747806859) (lf 3424597) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131404458745999) (lf 7895990169053459496976) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 8265105211006091182126) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145129) (lf 8560262105793049591822) (lf 16175145129) (lf 16175145129))) (node (node (lf 936828446616682632) (lf 878297594512916496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 105015777091751) (lf 123156845821996) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 1008923972597448790) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 9076770951952484466724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12953313425) (lf 954870333990141982) (lf 12953313425) (lf 12953313425)) (node (lf 8389107765) (lf 131956428636256) (lf 8389107765) (lf 8389107765)) (node (lf 778267) (lf 1130533261190987832) (lf 778267) (lf 778267)) (node (lf 1693418338862825528) (lf 8781587028970692018232) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 15637995657) (lf 864783495753891880) (lf 15637995657) (lf 15637995657)) (node (lf 7852630117) (lf 8707691942095406694412) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758505101) (lf 3514795) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 864770301614358544) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 100063880265782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 6125057705276382412822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408787) (lf 13087637548) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 105565196386356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1130494775330652172) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 9002947947960004640806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 783720904101576748) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 774706005648179230) (lf 4228243487) (lf 4228243487)) (node (lf 8389402717) (lf 1130534362313244752) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529086) (lf 9076897071433748742214) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 116557896908816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874766004360) (lf 7896071249239915102252) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1892455) (lf 8781388847497343172622) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3408241) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573477) (lf 98966650126366) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078771728) (lf 1008918473160114252) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1067481769849749676) (lf 9002839852772854530070) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488007) (lf 1335374) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288703145) (lf 12214829110) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804250415255) (lf 1130494776001740822) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 118760544075846) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113556504708) (lf 954870335063883822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 819741998834958366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523604055) (lf 78074452492296) (lf 8523604055) (lf 8523604055)) (lf 17047617728)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 105564055650368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 7896161313535881281566) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843423) (lf 7231952413996934955016) (lf 1843423) (lf 1843423))) (node (node (lf 92918464454789) (lf 3457357) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 6420223621556246741008) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 8265060175009817395246) (lf 130306155323595) (lf 130306155323595)) (node (lf 9076870068535266164902) (lf 8560117990604973473806) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508503) (lf 123156577386536) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 1080987063388209230) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374702) (lf 129753378816036) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551960982613777399830) (lf 17047249022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 16107044942) (lf 2056381) (lf 2056381)) (node (lf 123709622509781) (lf 16845946950) (lf 123709622509781) (lf 123709622509781)) (node (lf 9372058511608756486326) (lf 134156257230956) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 131954482479182) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430036103) (lf 774711500119310376) (lf 14430036103) (lf 14430036103)) (node (lf 1892515) (lf 101164465455116) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3277145) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260750) (lf 8855247882485865283600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132620) (lf 864790092823658548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 9003056021156922195982) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 954870333050617872) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 98967723868206) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771141) (lf 1144037459111149664) (lf 134704738771141) (lf 134704738771141)) (node (lf 16175177961) (lf 101166210285606) (lf 16175177961) (lf 16175177961))) (node (node (lf 1843345) (lf 1080971123556745246) (lf 1843345) (lf 1843345)) (node (lf 1581245) (lf 139654083887216) (lf 1581245) (lf 1581245)) (node (lf 1810635) (lf 1130512371275055172) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 9002983986652628320312) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1105927) (lf 3506479) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 131954482577520) (lf 15772000427) (lf 15772000427)) (node (lf 15638143173) (lf 1080956277062484008) (lf 15638143173) (lf 15638143173)) (node (lf 6778560549) (lf 9003056020057410568204) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 918813497142902800) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434573) (lf 8855446061760190873654) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 91269531746326) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295670933) (lf 12080930868) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 117659824472116) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 1130537656284774412) (lf 65426781003847) (lf 65426781003847)) (node (lf 8389566549) (lf 118759604551736) (lf 8389566549) (lf 8389566549))) (node (node (lf 99517413531813) (lf 94568939372588) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 7895990176750040891422) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1130534362850115672) (lf 15101305045) (lf 15101305045)) (node (lf 17114783983) (lf 9003056057440805912656) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856010252) (lf 9664692240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7181295691) (lf 1008900880974069804) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 7674593210272011567118) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387271) (lf 3539313) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859493557) (lf 10603839518) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432081) (lf 8855392030659290234956) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574767) (lf 9076734915458884042774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 14228676692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105565532881064) (lf 116561118134336) (lf 105565532881064) (lf 105565532881064)) (node (lf 135804653068487) (lf 1130522263792844822) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 135253218738246) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88859811120682653817520134) (lf 864790088998453300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581247) (lf 819742001921966110) (lf 1581247) (lf 1581247)) (node (lf 8523603999) (lf 90169080578056) (lf 8523603999) (lf 8523603999)) (lf 16107962560)))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1144019869408149568) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758931077) (lf 8265105202209998159902) (lf 13758931077) (lf 13758931077)) (node (lf 1843409) (lf 78074720927756) (lf 1843409) (lf 1843409))) (node (node (lf 756683911430455428) (lf 3408207) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142328850567594852366) (lf 8855193839290336739344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 963865983540903982) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161833) (lf 7674737325460087685134) (lf 7584161833) (lf 7584161833))) (node (node (lf 1225023080250834952) (lf 3441023) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633159703) (lf 95669054717996) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 8855401042256591503444) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946281) (lf 8560118002699601379364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095703) (lf 878297595452440606) (lf 12819095703) (lf 12819095703)) (node (lf 1466539) (lf 123159530176596) (lf 1466539) (lf 1466539)) (node (lf 123159866687700) (lf 16846258284) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986815065) (lf 7674737348549831868472) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160357) (lf 139651063988302) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564253893) (lf 8264925063722461151272) (lf 14564253893) (lf 14564253893)) (node (lf 1990851) (lf 127552744914956) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787531) (lf 3440987) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691421747) (lf 819734302253563920) (lf 3691421747) (lf 3691421747)) (node (lf 44535523106831) (lf 8265096207105371308084) (lf 44535523106831) (lf 44535523106831)) (node (lf 15772246187) (lf 9076536755975767752724) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013723795) (lf 107212048400400) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 11677581358) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 1130504670667014152) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 127554489745446) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8264898036627138740254) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 1130534361507938372) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 9003056044246666379320) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 92368640737296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564335753) (lf 1008898683830009896) (lf 14564335753) (lf 14564335753)) (node (lf 15638241445) (lf 7305586271203111387150) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204107) (lf 3309929) (lf 17043571204107) (lf 17043571204107)) (node (lf 93089501971846011145191444) (lf 9371900831738748370960) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434513) (lf 954868679756595264) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823949) (lf 114359276273686) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650327059) (lf 12214362166) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655849) (lf 139650057355316) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151174) (lf 1130517865209397262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329169461) (lf 134152767569976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 125906229469349) (lf 1080971124496269356) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 9371729702649489375262) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 1130533264412213352) (lf 1810645) (lf 1810645)) (node (lf 17114718399) (lf 9076897090125446414440) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 6420178585559972954128) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 963864886579478572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 108861181181966) (lf 7986798631) (lf 7986798631))) (node (node (lf 6420178585566483398790) (lf 3424633) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915996881045) (lf 131951999451166) (lf 103915996881045) (lf 103915996881045)) (node (lf 16174948497) (lf 8855446073854818779212) (lf 16174948497) (lf 16174948497)) (node (lf 110621361578709332567638062) (lf 6789149506826970382372) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 963870386419851398) (lf 15033720928) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499739) (lf 12885917760) (lf 499739) (lf 499739)) (node (lf 9076798002144061571270) (lf 16845668388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 130855843250256) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 127005338443943) (lf 954862087988478004) (lf 127005338443943) (lf 127005338443943)) (node (lf 1581241) (lf 9371810767442782191646) (lf 1581241) (lf 1581241)) (node (lf 17114587351) (lf 6789149491433807593480) (lf 17114587351) (lf 17114587351)) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 127005875364007) (lf 107214598160438) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 9371864810638310735902) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 114358336749576) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740061023700435124228) (lf 3211591) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062944631225090188) (lf 711647911196475408) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 9371756733043346669614) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 130851414065166) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 98967321215016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1008922871206674510) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 9076545771971115532324) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1548429) (lf 16107724912) (lf 1548429) (lf 1548429)) (node (lf 1007679) (lf 123158993305676) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 1130533259983028262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 134154915053656) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 1008918479804039244) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 1008893186271871006) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925349) (lf 6125057699778824273932) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3244369) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 774698309066784784) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 8265096203806836424750) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145189) (lf 8781587005880947834894) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940559) (lf 9664225296) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957927) (lf 11543363628) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771155) (lf 1080980467123880020) (lf 134704738771155) (lf 134704738771155)) (node (lf 1657386792662171728) (lf 9076680879959936892964) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1302673) (lf 918841536971112478) (lf 1302673) (lf 1302673)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 1130512370469748792) (lf 761883) (lf 761883)) (node (lf 7852466233) (lf 7969930289725995352120) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 13221568645) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1144030866671910996) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027382921) (lf 819747499480105000) (lf 14027382921) (lf 14027382921)) (node (lf 7852597349) (lf 7231952416195958210572) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308953267) (lf 864770298527350800) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465414) (lf 8265060179407863906358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722662989) (lf 129752305074196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1243039678052057092) (lf 11275624488) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 7010591510958326464662) (lf 11677958190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 1130534357481406472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 9002839861568947552294) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 1008913530189774888) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 774706002561171486) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 1130534361642156102) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 7969930297422576746566) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 4764917767) (lf 4764917767)) (node (lf 59927477723173) (lf 105562780467216) (lf 59927477723173) (lf 59927477723173)) (node (lf 1044949476048404616) (lf 810742499248603180) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16443547813) (lf 6789140487533087719438) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3244399) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 92369580261406) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716473473078771788) (lf 954868682440998976) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1080994218402152620) (lf 135249997512726) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615985488019) (lf 13691543628) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 117659958689846) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 1130511268542185492) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706416484532) (lf 134153572876356) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 8412526040113757855906) (lf 918841538044854318) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 8523620447) (lf 1130538762373087342) (lf 8523620447) (lf 8523620447)) (lf 17114603713)))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1144014371850010678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 1080950779504345118) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 130851011411976) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 711647914283483152) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 8264961095818015064110) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781959) (lf 7305739393590442262542) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898505) (lf 3441021) (lf 44531361898505) (lf 44531361898505)) (node (lf 1499191) (lf 11274928168) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1008923970718318670) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374758) (lf 114360215797796) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1302559) (lf 1597564) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 14227767374) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 16845832248) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 134155988795496) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 116553870327875) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736546106338197510) (lf 6715389554328785485864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925351) (lf 7969732107153134878732) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3424599) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 783705508321542160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132676) (lf 963865986091106350) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461608) (lf 9002983963562884136974) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1204243) (lf 918841536031588368) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 131952938975276) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237829) (lf 9371954913417183887446) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175194349) (lf 8781695104366632828964) (lf 16175194349) (lf 16175194349))) (node (node (lf 15100797073) (lf 963877533244899358) (lf 15100797073) (lf 15100797073)) (node (lf 8389107757) (lf 15033401440) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 1130534360702631992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338862694456) (lf 9002947957855609290808) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 123156242071648) (lf 3154485291) (lf 3154485291)) (node (lf 14564335813) (lf 8265060171711282511912) (lf 14564335813) (lf 14564335813)) (node (lf 7315693637) (lf 9002839847275296391180) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 9371810759746200797200) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644899552838074382) (lf 8265096208204882935862) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792429645) (lf 90170020102166) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136283283) (lf 11677319203) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 112162266251316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 16845471756) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 878297596391964716) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 6641611579735509680158) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1130538760359821392) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 8560262142076933308496) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 11068532857727317475340) (lf 117657408552976) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1663051) (lf 8265006130714777223212) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 9002749776382260445198) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723245044590043146) (lf 3457393) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 134702322573461) (lf 100066161770526) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396716473473078755344) (lf 1080976068271784012) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080994217999302828) (lf 9076626829067826954262) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (node (lf 105565532897460) (lf 139650191573046) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 16845553686) (lf 135804116164807) (lf 135804116164807)) (node (lf 8523800663) (lf 127556637229126) (lf 8523800663) (lf 8523800663))) (node (node (lf 1368103) (lf 1008913530592428078) (lf 1368103) (lf 1368103)) (node (lf 175926223028284) (lf 7822239229252087496734) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (lf 17047486656)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 105558351306816) (lf 1384489) (lf 1384489)) (node (lf 11953940565910645915652) (lf 8855392005370522796062) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101272273) (lf 7969822176946659196936) (lf 15101272273) (lf 15101272273))) (node (node (lf 9731907717) (lf 3490125) (lf 9731907717) (lf 9731907717)) (node (lf 11142112669538808283150) (lf 7084306408210998558736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082829) (lf 8855355985369596788782) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 8781478919489890746382) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 3359103) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 131952670539816) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158341) (lf 123153624596558) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144046262788341934) (lf 130852890460196) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10551960982613777399822) (lf 878294296917508126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 1015886) (lf 1564851) (lf 1564851)) (node (lf 14564384981) (lf 16846028880) (lf 14564384981) (lf 14564384981)) (node (lf 7986913385) (lf 135255768875116) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 10939760718) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503777927) (lf 7822194198753371848744) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 108861046964236) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3342681) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176664227982) (lf 810727106085814288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 8855355988668131672116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 9076842997451894620174) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 963877532305375248) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 100067235512366) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 138001057775643) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175177937) (lf 108862791794726) (lf 16175177937) (lf 16175177937))) (node (node (lf 1843393) (lf 89620801880094) (lf 1843393) (lf 1843393)) (node (lf 12685058221) (lf 17046683772) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1130522266879852612) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 9076770962947600744504) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 139648916504700) (lf 11745452171) (lf 11745452171)) (node (lf 14564237449) (lf 92367298871336) (lf 14564237449) (lf 14564237449)) (node (lf 15906709733) (lf 81373390077966) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 3178857) (lf 13758734477) (lf 13758734477)) (node (lf 64325255864357) (lf 1080943082922950672) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523155985) (lf 9371954895824997842998) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 101165136543766) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 123157382692916) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003799) (lf 1130538755796418572) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566517) (lf 127555697705016) (lf 8389566517) (lf 8389566517))) (node (node (lf 95119098552453) (lf 107213927071788) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114341567) (lf 8264925058224903012382) (lf 17114341567) (lf 17114341567)) (node (lf 15101305037) (lf 1098997064119549979) (lf 15101305037) (lf 15101305037)) (node (lf 17114783967) (lf 9003056061838852423768) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 139647641436176) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 8265096202707324796972) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 8781397854696597929998) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 116558836432926) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 954875279510765644) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 9002983967960930648086) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963857191810515078) (lf 14362001475) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516157) (lf 117660629778496) (lf 516157) (lf 516157)) (node (lf 122609976533143) (lf 1130531059885998102) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975162423) (lf 118761215164496) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88859811120685952352403462) (lf 918833290969448500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 9371765731446508404766) (lf 12953559225) (lf 12953559225)) (node (lf 15101321431) (lf 6789140484234552836104) (lf 15101321431) (lf 15101321431)) (lf 3195139)))) (node (node (node (node (lf 1597575) (lf 3408145) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 112155421147203) (lf 31338833174537) (lf 31338833174537)) (node (lf 15369674949) (lf 8855401012569777553438) (lf 15369674949) (lf 15369674949)) (node (lf 843877) (lf 6051207673089068548108) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3457359) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 756683910557270032) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 1008901980485697582) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040680) (lf 7969885230639977381902) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855654) (lf 98967589650476) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135043605) (lf 963886876812034132) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946257) (lf 9002839860469435924516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579351) (lf 810737553727979550) (lf 14966579351) (lf 14966579351)) (node (lf 2056371) (lf 131955623329876) (lf 2056371) (lf 2056371)) (node (lf 778333) (lf 16846274670) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 7969885253729721565240) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 1008922877850550356) (lf 128104447385737) (lf 128104447385737)) (node (lf 15637995717) (lf 8855220874082240544808) (lf 15637995717) (lf 15637995717)) (node (lf 1990819) (lf 129751768203276) (lf 1990819) (lf 1990819))) (node (node (lf 11610988683) (lf 3490139) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 8264961079325340647440) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 8265105214304626065460) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 101165002326036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161207443) (lf 1144003925214478352) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 116559910174766) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1130511267736879112) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 130853024677926) (lf 7986913395) (lf 7986913395))) (node (node (lf 319523) (lf 878296496611885096) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 8855193846986918133790) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 1130537660042870852) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 9076843020541638803512) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3424567) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 94567664025616) (lf 1417261) (lf 1417261)) (node (lf 15638077577) (lf 9371954888128416448552) (lf 15638077577) (lf 15638077577)) (node (lf 16443613413) (lf 7674521152677973508110) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226315) (lf 3195245) (lf 25839664226315) (lf 25839664226315)) (node (lf 93091568025198314593337380) (lf 1008885489690476560) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 963875879145553984) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 118757322850326) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327047) (lf 12886237248) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215151126) (lf 1130534357884059662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706483601589) (lf 135252279214136) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 125905424130181) (lf 94568939749420) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 7527082316872943042590) (lf 12819226783) (lf 12819226783)) (node (lf 1810637) (lf 1130534363923857512) (lf 1810637) (lf 1810637)) (lf 140204310388959))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 6641539514444890226704) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 8855446056262632734764) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 114358739402766) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 3449251) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702859460757) (lf 10604216350) (lf 134702859460757) (lf 134702859460757)) (node (lf 1080987069898653840) (lf 1008918475039309900) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 110621361578709332299202606) (lf 7231871364596804927524) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 139650862661696) (lf 1007677) (lf 1007677)) (node (lf 8191327264458147414166) (lf 16845684774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421687) (lf 134154378182736) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100616656707719) (lf 98966986260532) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 918821190637289502) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 8560036922513145774088) (lf 14967038111) (lf 14967038111)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p39760 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241440450a58036429286ecda10f2e368a86dc251055d436626c84e51531435e290890f115b23fc4564ffb8f6e3fea86acf7f0f2e3e02869c6410f7a1d1c2e250d18d021aba485c35b16d923f61e083ea8ffb242c3fe88c50c151ffe3ff88fca19f0ea43e150cd8b9a1f0220ac3ff082910ae200842aa197241444241d1837a07423e1c7b70f8543265378a6502c2296a863c7b7075a1f0a861c7bd218543161ff86490829430e3a185c4a183094405380fca16b42d430550bf8bb6106425850bd82fe0f340738196a10b0f0484250bb875e1b443e350b9875217342f190b78c1a42d61f7849391962334439448f891e168c24950b38ba61b247fd50b18abe22bc41750af838a011433382f9047607aa3fcc021003617fc07f47f79016003600687f90fed42b635c847ca1570084052817b0ae6171221cc07b087142a630687d11db3245c4614439881215ec34784389dab15ec7a14d939f063d5c3d08f90900320047aa879f1f1120063d4879d1ebd051e1f084828107071c19982370425001e02c805d01063b6c041811100b23b74041805900b63b540418059088a110c21d8ee11dbe3b6404180590f521e7476b8ee7066a0ff40034083822201740a380831ed514ee295853b0b89020e02d805d028e3cdc0a3805d00ae39f402a8109028e0444041805900ba015c6ca8d9310013d0e1a2818a913f029c15080fc9003066c3fd908705420a9c19c81f907462b9c58785f3032620c4400889f099211c458684f1076a06ea0a3c11100b6051c7a18f38a14f066c0bb90a5804203fa7a1c14700b6015c7a18e728a5f149429785c49e87051c084805b00aa066c222844301fe00840bb857b1e763cf43ce8f42a13f0b1c1d1509b8bb612d284cc2bf069142460288158a10b0ea41f741478222015c0a38e7f02121fec0888057028e39fc0cd8d9702120a84153908506660d1419c8f531f020e8c84883fb0c3606ea848c7a11eed42160a3811100ae015484f4eb7826e05ea74dd0851d6e3ac43d48e9aa10b4214756879f1d2542163d0879d1d291f861d38fe689071eec3f0414780ae051c349840900aa10e42bd90991d15051e3498409021201540cd87fb212a10e415082a7087615dc2b884831b2217148438339028d120e02a8693081210e42bd81090ff6110c222819b0222020c02c805d00ae426c0fc8b0f15ce05fc2f981931062200444f84c909062c348489084a147101c0e280530055428628385c4a13f04248438e7ea13b094414148e3920a238a75cc82711b122064608880904f241c41b47fb8336040a0c5c7410f21051e0c583a2800f044402c805d21363b7476d8443088a3b7c77080071d72051c3d1836f05f63b920a3c0591dc21ea476b400982720e8a003c6490012001c000851b082e21fc3fd8827028d426e088810900b6017402b8055210e39f473984090d2610e42bd8e8b1cfe426622184451d021e747415097809e0c040ac50878336421a45ac8e91169425605480fea0a317141ca818c9057414441550858bbe01542048445087215dc2bd85710b8a11e407f9084a1271a2c34982b0a12336646cd879d1b45423e0eb802aa0e741cc415508d8de20ad2845c4c9211341544184807900e20aa3e0c7b70f81421e07f802102e9247e48f889ea10b3a04741879d1d15420e359870ea1030ff476b507f8f76085434686910fc141f63488212a0f7071c10a5079827a05d283bc13702e941d60d58af0a0e72464461507182a60534015506f8c6e1d92836c251056941ae2ed8542a0d3102421c5067a0a61832832c4090d2610e2831c1c70d260852830c5d709e212c240ac8f71029226e48c889aa0bf23a4413505d8e821d8a82dc5d709614166483887aa0af1a4c10948e191c223dc43e50559002227a424c90d1091201e40388c30c19414e7fc88c4a0a3246448448af8ffe22ba827c881118220ea826c3b3204d22ce43d89071165412e1289018a09321ec48388d8a08f1ecc18987aaa08b1d5c1d687c4a087038c7f550418d3a073c789503f8d661b9a81ec85b11fe243a81dc6890e1d40e612882b0a06f094437181d9050940d6312878ca06718c431b870ea0631894313870ea05f1a243c648ef900223ba816c917121140ae1ce82b8a05307240e583a2a04f09441444fe78f721bcc7f3502588f21712811c69d0e51408600880fea03f01cc07f501d9002208408c501b9fde0faa411c8730232200e4018822a03307541db8282a02f21b442cc90d10b14056205840d0b89404e24b85c4a0230b94805500f8d9609c2806c2bf201709441db83a2a0131edc1b0875707d61f0c7f7cff910d93fae3db83af0d961c9c47588ed100e1ff444d890b0f8e167c7f54717920a20f238ac7150c5e1c5a082c0e31fdd040e08180190209401e491887587d62016402887490af201442b5005a0061f4248fc8f1123d400e48f885391e2214a800c29d11d6213e48c884e9fff04dc0154ffd8a0e15127fdc7270f8e23b47fcc90d12153fde03580fe9fdf1ee47f74ff582fe0f0c1f781971fe721ac7f8c91910553fbe2f9817f0de60f443e881971fdb2484419c8cd1065245e48c89169fd7168c2654fe9876e0a127f3c3c50be21f447f2c3ef1fc7245c48c886a9fc313641f9c5e50c190fc61f9837707e13f7e0bf85e907860652308c477095d183e308859f0c1d) (ReplayFast.packedGroup 6 0x234c31145af917a16ba45cc8b90b5d22a645f85ae90cb22ec2d74505915214121c6c8650719452e32f914aa3ef18dc37351f58cfe01a425e842ea34b018c8d251f380da46428b0c06922c144760e2911ca1f71ef487d50f180d243c2856c40b215942f62f990bc913f01d444f474d8f7a1d3212ec1c904b908460e38210841f071c107447d881611f20f6c1c503d907ae0e281ea83cf07140f341e9838a07a2106c1c70419109e20384268d7f1efc35f42cb83960b2a289c40d0a2507960e281e4a0fb01e483e408380f2020a831c07d20c5210e8b0884310d2223c87851f1873a0e641a451ef85561c528f6c1f9020547ae283857ca3d346b443c51e7824a1fea8f2c57b23c71a3c146c33703150a1e14383930519478604f80eca27b00f489e51dfa2ae10ba1a1c343033a05d2806c3d9201947761668158a3b701bc11a9170a3b321a4421518d844246328ebc4790969475619383a2a3a70ff40dd51d1813a473e0088100a3971a248e550e5a1ca1a7a29ec6890faa14f283ec1c7068a41f2853c06d024a429a810d021013945368a6869ea2e3071c8b848ab921a22aa89ec3ff0c9244f28e6c0350111470e20091c2a2a31a4419a818a8a7b45443c5452d8a7a14b220bc3ff082d07d60df81f4a31b06fc33a918ca2bb06fc8d2829522b9472e3ea878aa393042c043421580f2071c1a28214a38f197c82e51bd838e46f28e2c0310111470e2a8843098cf071c19a8c66a3830bec8dfc3fd06e946f61998c66920b01dc834483d920a20f482b51bb8a2a16728b8c69122e146e635987d50e1d437e35a85c4902f437c40b51b7883216728dac3fd0fe946ce03e9064a2f31acc37245758aea45e2294c5290b89241e35888d18df6188c472890711a146c62ed8544a35f17742e250a98bce42a246fc90711bd46b6482881691cf23dc47348e9833605da431c91910c60e32414c82911d2203a8d5c3fd06e546a61db830aa34f1d043c551a58cf2131421751a38c6e1c4a8d0c1c718cd152e021809c8a8f151c2d9854a811b01a4046519f885e4676076919b903622228ccc6270e25465e34186aea32b16fc2dd857ca327085c8c8c041025202728c7c393055d463618881f4a3170cdc1b9518985e60b9c1d1408da2b645540df808ca30f0c3c1b95185833603fa8c1c401063a44dc8b09155a2aa22328c0c05d011145fe0cd90d490f721ec483880b011145f602c8088a2f712a424d85c4a2f315bc2e25177851e04028bac05d22b545ce19d8341074523e648388d10c451dee33d8401226e156c446877b118223e2109c1c7042543de0df805b011b19f487b408b811600040465171866a084a8b7c3ff006a105a8b6c6b30e2545ae39686810e2545a639a86aea2934524372516784b20e8a873d0e710f5459601a9146a2c706fc33e831d03e945860df867f03e9020e3438082a2bf10040df867f03ea10c4187854d0f214576446915503e5456e200867b0a9e10c28acc61b0b39455e82c8886a2ab230442051538d121f5487f91518c6e1c428a7c6370e3115962b385650b89453686588d6a2971b9c8a4c6370ec5451e1ff86510a32105a8a2c19b02f1450e3ea878e8b0b1e3438586408b07160c2dc8584a283141c2c0513f8e821994320513d8a36105a89dc31d20ad44e6200843102c60c3444551378cf6156c218481191ba02241a7c8c110210d361a68397069d44d6020811f221d44ce3b182c30ddd415e0df9056903723dc40d51318026003c0ba512f801e05da896c1bf043e07cc55b8088a0af19d403281f4861b23a44144309861a0e441844c6780fa415a0bec3a9074a0e9c633417982fa006c0bc512b86be2eea894c1c500960792720c3c30bd242d25ddc36516991dae07180e517751d9e71e8e390e423902377c76b0c521d9a375c6ef0c4e1baa893c4f10bae12e2892c7b70ba602d485d86d104e2448e488884b91e2212a890c7570eb2339a426c8771099447e127829ca23b19a40f6511b868a0cdc122452d8a5a17127f5c4dd1fd544663a08764a00b1d0433287649fab059c09e830b06dd3e9e203866903da052c0aa802b0182109a756c3d9068d3a567568e949d6b3e9c75a8fd51f9d394609b81769c9739447248e4b0f46393a753c4dd1d4d3a567498e950f463a6275acfa71f513ab675687a90f4a3aba756cead0f4e3ad27eac7a71fa93f467d48fad0e3a3eaa753c0e50dee3a9a72ac4dd09ca138c6764e53853a1ee48024e519caa394c3d28e509cab1ea43d38e549f4f44647e887a51f4d44663d487a31f5d445e3a090fea22b04dc0ac511382aa0c1a888c0a101f9443e05080d88f271eec3f7478f8f1e18c43c9510d9ef63df438e8f78a217071c10ac691042944261ea906ca20f040412980a10515441620385d50bae109a881c92310cf0e3443b886690bf23fc42f51018ee61dbc5b750ff8d121f543c650fd8f760e8a87dc5090e99435605080fe9b2743547bc48019002364a87cc1c904a600aa870c05d21c143de18981f4a1eb0a3c38950f3803a1902878c67f085f100421750efa1de1e943d18fb6a1df3f143d48fdaa1db10040348430a1d70afc1d14fb38f361e647d950e9838e1a343204ab78e2e2022559d0e9156e1d5455950e98eae1d6456d4837906e439e483880aa1cb1c5c46b50e3a196228a870c401085e021c442c88521bf)) (q (ReplayFast.packedGroup 6 0x1a1c108828f08b21184041907d1e0a00147178f2d013e19ec8cf400580c612f47168ebd1ca2063c00280eb103600e4444915b1c613af675e8f331c553af603184bd013e00e407691e31036146c444915b1d7938b60318e2d1e4e027c8ce915a9e0b00dc030823900de1a1c76880631e1e12f48c88211051e11642308f21234a3c8c7958f051c5d4696037854b034e3942791c063097a38a475d80390a36478a790c0631e4638b4782d1a5013e4672768c061089a3c32078cf210aa23b42030cf131e1e03c425e80631e0a00dc03782352322018422b91de907b09ec35b883ca3c7027c24391e89e0b3c3c01b806f01e2478c22b8f04a32700e42439192a3eb182c43288c4a32713ac45288a320b2432c8fe4f0580c612f4782919323bd01860308f10a3c73c4c7888061006d47863908f16a31b0afc18151878d22084248cc181061103c648c8f0c80bf3b44716805f23c103be12c8640800b03c400280ee9e671e9c3d08f330cb2419639886ae9e5f1e7c78d4f059e263c2c78486730f3e1e94217921921963c12737c53f084d246601b806f20c921f635d883d81460972030c7a90f3a3c248ed8f1a806f399477d891908b2118443e8f0f23ea221c41e80371e223c2c76785511cde460c0308f2583023aea737c87d1e1e20f401b8ecf12321184788855108b23c2c8fa888720b212f47928e6f1c513c9601c84871e4a16442094e6f825229ba48cc87d1e1e47d444791d9110e416433f81bf00c612f4200883d1e2600dc767918d1e1224648c18e6f1e22115c785864903023aec01e8131082e003428a80df0b3a07dc0db9186923321f478791f51e26018c214883d006e3b3c44488a7110e416425e8f2f1e22246422b8f0b23be192434e84ed0c0a06042ce91e31d753cbe43e8f0f107a00dc76784bd1cdd00de8fa8887037e018c25e840100da47cc8c191f91c52063c04f8e5102ee3aec097803690fb20f47878f0d08961134038844123223c448c18f131e1638a4892848710fa229c3ce87a31e5e486427550458d02195c39686ae81bb195c35740618cfe100403081bf026200f400680dd2089478e28a803d082d3cbe0388f2ea2b312148624f31a2be13aa797c4bf1e5e41a43ce868f0d163cc2792d0f121c613a2780c659232d3b361ee83a29ce301b404e4e6f8aa22e42736c06d1ca139ae34590689cd301948c6483d842e20f4230844d0d4a090477d8f0f1d9a399c7358e690f4e1e847378e710e82484c3c88e6d24193b367888f0d1e1202343d38ecc907b20f47894e598baa150a41ece651e1e396441e8efb042e2464787483d8896110477d8f11042e1e743d192190cea3c2c78d8f19226e1a3c0c588d7061e20f248cc05f1e1a12f4466891910863c6c78b830f228539667328f0f048a39647678f011df53c1e2c78a6e9e033c3c8fd8f009e0b235c89b4f019e1e3c0404982171e0a0c3c75b8f0d1e223aec8fa8457110e3c2c82c8649007a105c28a91589e0b210c7864f01842e1e743d18ecd9e3601847868f191232484c78b4e598126085c22584411d9a3c9472c8e6b0f3a1e8c73891e31cdd3b367668f010f3a1e8c78391e31e093c96788867500c21e743d18f250c92486434f88d911ae416438b913d242e07d290cc7211e2e3c6c9098f189e4b3b4479391e31e49485e1878ecf1d6e3aea90ac3150aa62d9a909c74123953cbe25f90690d163cba8f4c0ed23d2104a769ced31da2387c25e8063013e121c8ffd1ff01d9477e7898f0b23be38a2908c14f0285449601c9124a41f194420b520d861e210a905cf110aa63c6a904c38f06a1481e1608142a34f1a0c8d35205858a050a859d0b31e11480e01c8673224a455c21852018b7e12c28efc039224a19cc8ef515f914e21f277fce1f0aa238ba713c6010349206623c80ac8c3f0e741a840eb897a018c8fc80eb20fa1a1c108828f01e2206440d9059111210bc30f867b1e4e38c4243841481d7018c25e8e271dfe457c04f80eb23ff206440d9059111247f620a861f085d47ee25e8f0ca3f3018c8fa8889103603ac04f8e28a3070434714515f9c4e121c77f515da09244da8aac0a5093642b289fcff1032944e6339842ea26f192434f512da1c613b2895d15522c1449624390c4806f00dc0064f299cda39a425f8f28817302e401550bba066472a736c4bd097639b2859cf1304423bea855c68d0421421e034915e9fab04dc7ea507f803242aa2c2c6890b0941160339138a01f016c8964fa7838a3e9a7d9c7b72165210e0348842923319e48ae477b80ce1dea486c3af224923fe039908691ef071c83f48f18f7e171246ac3af201d234e203913e919b01a48c148cb880244da460c3e7225522fe3cb8fb2917b1edc85d47c9836e41d20c8c17f0321065e0bf819683a71edc3e441bd837a074a208c3ff0821104e1ff8412833305fc0cc419582fe06520c9c17f032507de0df81f68863100421841f3837e07ca3e6c7b90f991f4e3dc87d28f9f1ee43e748778f6e41123e2c7b70f8910b6200842c8f8f1edc3e347d18f721f42412c877104922a646688a8912f23344654869919a225a409c869102514164608504911b2304446489591e22252410c8f11041216e47f885a908b23fc4224865921a21921c6c90d0719224e48688929173246445c485d92322172453c8f7114d188e46a86229177) (q (ReplayFast.packedGroup 6 0x1bb28dcc72f0d1246e28d2c02f23494d4e02e8430a6a31acc874534f880e1024234534d83c20a0a9a5c05d269308940445347843e02229a2c6570e6a1b9a8b4c65722d14d0e31786eca683122420a533f8b9a4cf62f49300a6771a1c1085339956e021a99bc3c307d94cd6220843f048d4cce04981ff04914cc6349807d23f54cbe0fd81fd20d14cb636b86dd0c814cae330865f0a814a5e2e69296a653217c43753278f7e1ae42e253258392071c157532389e61074236532182d205bc015531f8a0e165c2a1531d86020ada98dc25705694c66203840b095d4c5e2f3923d1db2182a729c24f01ca394a98ac46d08ca4c4e34290689ca70f3c37c8e52a6230304015530f83f23ab4124839d0e620ac291ec3cb24794c3607184db032e41cc307530b8c1e4c2608c8825904a233a983c6a10866118a982c0d303194c0e2df85bb0b014c060cb8275a0e6182a137c27506f609ba97fc1f905654bf635a847ca5f742b42e2419987a2066297cd13306054bde1d392bca5eb01dc2c342b78cce07b2159c2b707320aca45ec5cb24ce22f2979d2eb04854bc628188b8a5df07e41a652eda3e20ac2975c65d03d94b2e3ab83af0d961f0c487891110b6212c96552e99fc61f3a973cf5d246e3c22972c1cd04d54b8e348820ea5c3173443b52df849e243296ec50f02851f4e2fa83d10ef21f4a96dc07504194b661e885f50fa10b8e1d581cf06c60b8a42bc29d10ae132a96bc5d30f8d486e127921aa2071ee43b882bd22061f3a96ac74924391f4e0b087d303333fb40cc508d81b64232969c863108e09b2968d2cf0539079e33181e6a59f20cc42a52cd892216a430352cb839e09b4964c38905bd4b1e3ea8348a58b0af41ab82dea587213c14e52c18b92164430352bf828a148a91ec5e724794af6127827083a71b442e981d2a577174c45e52b988e2124295bc5030b1a157a95ac5f909054ace1028eaca5631dfc3c292af8dbe1b6432052ad878a49fe2f6927ea5570f143e752818be24a02954c3ad0eba1f12063c1d505820c0a05dc0c701754a9e12883e105694a962f983d1250102ee05d802aa547075412152a1857e0c1a94fc5bb09694a76456846f0a42103c25848a99152244a94dd01b0f894a660ff8346a52f0fac94acfef0f8d4a4e2df84b4a52311c4245528f83de0c7a946c3ad207a1f12945c3c90bde05843b981990642217c41752898d1a083a943c70907c20ac403a82b4a50b245c3e8528384363cf2940c6f30fa149fe3b787cea4fb17cc0738198a4f70a0c93cc66303d549de34e872aa4eb0754182527391de1ca2938c5070afd49be0f8831ea4db11c4265526b80ea00aa934c4e31f65499e48988970c0d499637080cf0511498e84484caa4c3163c307525f87a21f3c92ecfed032d496e344878aa4b317c42389250a4af1b0414452558df21f4281ed03d05c1494e48d8ff910ed49463e8891f0995493e1ce8284a49b17443aa87c4a49716a424852498be248fa923d02d0f8949164568520a487149c2e252418ef21f3a91fc3cb247b1dc43e7523b81ee0ad242bc857114148e64348912a46f199c0f35235921e1ffc3d9523388fa1712918c911112a1242917c283245b0954372522b809e0792914c15b0eda0d2a913c1f9055d48964108830910b016c33f8089110a10c2911ca6b14c2039c52d5221808a07a27ffc0731ffd487e33f81f2a43b04e4165430d80ea0c32474c07311d146968d28088a41f02840908100a0cb19643409064a1e3137427190f0a28f21ec8a3451f8a3e483a078c07501e1486e431884704e1468e31891a2a433012c0f452178cba4342878c41522ae43c2906c837037938b632a8e2ca3ff08cc0f551fd8e8a0b2a8fdc66900a63bfa8fcc211201a084a8f4c0790666084a8f1c04f0cce0c040f551df972a134c5d651dd8cd2014c21350ad814a42b28e4c6bb04b9470e0178057239146f611791bca34b001c0454149829206f28bfc12122fd467614a8e1ea17719bc39084bb2175049e039812723093c161198f048dff0bdc0f546fd85ae4672310c6fd0c421bfa8cfc6550829467632981bca33719e40178111097643828bbc4770d7d20e615f834a829320e40a4515d80f23c128adc6930421453633c805d005e12ec088842f110a021285dd14d085d417e20a90490d3d413e032831103e93d0e2d885809e6718940f44f2d876e409a795c0cf09653c9e32e81e89e47134c5354f21808a0a1a0e8c65503a2413c20b4f058d0e197477fc213042207ac80681e89da719a40f54ed187320a2275ec66903d138c6022809c9073417c41c4e2f80420562716c03f082e06f428a91dc9c3f19d411181f28973016c11191c4896712cc2da84b890371f5485d45338cfe01a438b917703e514a6370873a861b0aac0b2c68d20f503c615590aa81db457489240eb87b60d2a030c5110e92050a02fc5330a5100de03391c280171a447a140059cca00dc0378f0f00c208e48c89183006e018411c806f23221a1c108828f08b211342308f0f1da212f4031800500be002c717809f090e00e48ff400b80de08e43438211051e464425e805f00c6084c18780eb1dfe387c21688891116206c18680ed00160592075c063097a027c01c80ed1da6206c2a888890859017e03180f100be466c21640059da2018c78784bd006e018411c806f2322) (ReplayFast.packedGroup 6 0x1d410951718e120f8430081472316069407d91710562072412c837328b31eec3c2877f28a61cec3538641202a276c2ef93f3144d514e2799451965a510e9f98b869fab3f545bc542386e64e960ea8246a02306041434fd59faa40428d7c3bf191d3f5639781bb0dc21b641db87bb0c020f8c24190290e6e1cd49d28e27254e0cdc8c58439042a0754123809328461e0c0bd80211faa04fc23e91af238d508e0ea83b728a215b4a2b8790a74b1cd439b83b70f760f8c814860109061b7c9d2942306e60754a21869128a5510e0ea86df0db20edca21945128ae43cc32080250201515e16187410efa0c2c0aa859ca8a31b8436f86d908d6118c04c840711a6109c95781550bba1d1c2a2544388125142a11c78528854e961db90290dbe1b64a11903901f645c49d2945583124052a29c2470126040405380a12031514695780770efa41a2a27c2c307455136203840908c5512e0708196a88f107c3b0866aa87318a43128790a82717740c65011a022504ca1c86a70d5a1a84a235449874640a412a8640a88f06ec30083e30906462c0d2837328870edc3dd82bf0efe0e8c129825521e60402a1cd011076e0d4c39d84d109e6510c1b481d5050a0a1c1cc80af2872421443888210232047406d8081193e389c1238601288b01e447b54438e761344808835307e221c441094430375327ea1e8c9f01c62f5aa21c60107c6120c1b983e30c020edc3dd82bf066e1dfc3c283a3034a094c12a80db0202046487980af2883078c14354138e621ccc3ea87dd0fb6504c0dd543d81c203946065413876e1eec81490110de21c143808353287a0da40ea8285050e09341298181282606249f3847d2872405486183c1210a1904435886d0ec2213c7fc829d272a0394683543d876e1eec1b982bf0746094c3fd8e2702da05c40b39069287a0a1c0c480d1287f405487c543d83c2428ca1dc09d08cd1fee07887fb06a11dae3b58c52a8730ea46478c95077e174c1f6886d1ff24e543e28ca7286f1d3ca1ac15527cd40461db87bb07c209448088284a867441ca19807708d550ce0359106a8630134213542f804205eaa16c7470c8150ae0358e26a85318040dd542788da118c0389068a84b01bc106542384a20edc8088282a843035c67e541f883212baa0ec0e30be6065aa0dc59724e1506617283a2a82f18041f18482a82b05540c65413876e177c06b818d05ee0a1aa08c70d0c81503e3bf8640a81b02d495cc4d72571502e05a8118a81309548bb5407830212daa02c3bf2035500e38486ad0e7550062f78196a7ff3fc49fec3c3032d4fee26e8726a7f30eec06b8288a7ef1c2c8bb53f58776035c81353f387524aec486891507064fc640283eea7df0f6c1d153ed83aa4e5c18153eb84aa1afa9f4c1610bde06529f3c3b703aa4e5c18553e58b7e12ba9f1c3b702aa035c0c652d78d924b5a9f0c1dd04954f7e0c084b2a7bb106c33553db857e49d29ecc39d05154f5e175828aa7ab077412253d3853a4f46427886aa79f060418140eb857e03aa9e6c1d504954f2e1db81e32793094414253c78e061c1c32050a98f7242a29dcc5dd27714d9e33a9366a52f0ea494b530d8bca4c329a3c05b268d4576119915c9f4f01447d353578d0e4d5a9e2c05d085d394e2f88e52a5970d8c965525f8bea497a93ac3b724e9467602d919c8a0b101428253b38bea4eca920c3cb2481467e01f919ea43f01a490f52a98ba24aa228fc03d0a3d074e1d781d2801715b400551ff8cba47fa465c067119540261d49008a1df43bc3cb879f0f3a3ed29c5c663271504e617781389cdf19947374ebd80a63af288ec05322394f061e88ff1122e4f029e1d2a51db23f829e0c5f5276606543b6815b0b014efe1f0870d03fa40e29dec5cb09be1832964d2c904d54eee0ff806b048d4ee69b8866303d64ede0a9818ca76b24544029084a7670f443e753b183f23ab2920c5ed24814ebe1d383e8a75b17d47f88917032a0c543e753ab8bce182a9d4c06b05654e969d286410f7a0b0c80553a7858249aa9d2c1fd0e0e40e29d1c3b7019640342db818ca16342c40ca53a186b20fc29cfc197244a046a9cec5e90f72183485488c30de23fc488480db032d4e6e30593999db21f3a913c3d9244d4e5e1ce839103aa0a12935c2b1056a0284935524f876e493c1825395875249329c9c54f1cc14e4603a910aa71f18140dd538d8606052c87c4e2787c6389a9c5c04b050207b29c4c499094e1712845c65f26a10c9601a86490ce60224405880920b2432c20b858d26a50c8e1928381064538b62f9908b032504e609c91fc9c3f016c70f4827a0b2209c7164e6f80a239ba9c3c06d1d6d4e167328e73043637b29c1c5690f1d4e06345870ea293197c8a4537f8c2e1faa9bed0592189439687281f2a1eb19fc034871721ea07ca879c01f21e54dee0fd82aea6f3048486a50e189764382833d0670f8d4dde82987c6a6eb0ff43f6537180964dc29b9c04d08cd4dc6331828103d14dbe3448712902b1a0c39c86ae8293194c16d8148816f02dc40a880ca6db17d40cb536b8212040a9b4d15f08294d9e32282230d3d4d9603a8106a6c742f49b0cff307d9456e03e915aa6bf212c438535d8aa222129adc44b0b0145ae359916aa6b308cc357506fa0de1b9a870c67921c14d5e11b86aea63b013c98e53558c6e)))) (q (q (ReplayFast.packedGroup 6 0x33ce8b88ccb198e135c08c452587c61eec1db90290c02405401580af0ff61d4c1d483ed10e22084a0b80db11fe01dc0358cf30c5e1a843c1847d0b8a046428984d128a614942354cf3815e1fec1d483ed10e220844368ff90f224abc87986bf0b7e15fc2cb8cf3084e174c3e38119090a3d3aa09c2c3073a0f8c3dd83b72052180438087050e5e0a1414481e303125242999c1e305094bee0bd81a4a3f30edc36f81e30515238e0c480d725f5234e03c821080bf017c0dd94170efe1e1430083dd057e1eec46983b920520e8c596944309e6517c2ef9015265a12d4257818108361064470c763060d234ea0b877f0f0a18041ee82bf0f760edc81483a304aa524c3a788d3282e0f743dd83b7057e0e8c129825f0e3623841b28b150d5a0754999911b0202389a470c3a91eb60fc47a7886d1ff21f143e193950ba61ac4327841111c21b4a02fc1bb11c6180438083dd057e1eec1dc83a310fa097405380ab034a05c402f87d520231cc4400405f8b3a017ca0948e38faa0edc38283dd057e0d241a5872f00f208440ea901106051eb60a5815100551886a4f87f517620b9c5ab81bb28aa4fcc8fc83b929522e1c1f08709282e0a3c38d87ad042e1ab4a0186c10c421d4e1ad8b688c430ea41f88f531eb63d5c436866f1ff24e543e187530f461a7c7aa88d911ae416447184110c423d3c25d843d1ea11eb63d6836506b631123d6c76d07520fc4436886f1ff21ffc3d6873b0d821b743e1874f28f251c434894ab873a0ac23d6c6970d4e1a843d6874f28f152a69f984f3170d515659691f98e12505c30083e10f760edc128900b207240a494382c30d2247e480c939728aa4abaa4fc7f517620b9ca4f8b56a94f176ca0f54a39fe60fbaa4fc1bb0e12505ca4f8915100a0fc41b282bf13022c54a3086ad2762077488d549fa93e528ca2154a5883212caa51c709282e1dfc3c28601057e0f843dd94a30e9e13cc1dc85df07460c1480a94830cc61a9c39d54a389e61c241d487c30f8a1b042e393190e761a9ca30549fa93e2cb2a50c74f22270ee4889549f857e0f843dd900aa93b3fcc0cb549b86ca2c52a4cc5d30da250325ebc3c107862f5a679d39519e5525e3598284a92b0edc1ce82eb0505524e1db8305060e078c0c29491a02a1902a47c21511ee01d471351998c4a4662a46c30d11ee01e40d2548b998e3254a438c4ea91309341d1548783e20d6479a54858836509aa41c39d072603baa40c4dd023551fe5d2816115f551f61ce8393060951ee07c802aa8f3518c1ce839328e151de2e887c6a8eb0b0c3a654738ba22e72a38c305060e013c0f4546f93b2276c320546d8d963deaa35c6cb18e151a625b844f0969519e160802aa4e749cc438545d85d606329d4c3b7201640a4161864085cf0b9c5bc53118bb610649f28540a5a342f41e692d0a0ff0a5c18b81909fab01bc9d442e99fe2065a173cbb116ae1fd47ea82e905ce1b041d483530e6e41fc36b86dd0e5e1cd41f8886d1ff21f1c3e185c70ba21d3c0dd83b90f7618041f19417202a40a4a14940f28ba0dcc04c8093173a10640aa8549031a142c98854658bbe0632a14c3b90bbe40a480a864105861d1c1d1945f0b8941fe17386c107520d4c1f8886d10923fe43e393950b8e174ca328c9518e2055497b83b9015e0632173d07f0e6a13cc38486dd05cd503e3c2940e85cf0f843dd83b90bbe40a4a1483690376180480a945705ce063424e80c101a612ac2e2856f0056118c285850f0b390b9e1dc902905ce05440a583a304ae00aaa2bc1fb01f60acaa14c7bb06e650a43eb901528c150a6a148146a6e7509c007804720d211aa83fc7090e6e0f841a987bb07724dcc1b486ad28b605542ee81bb031a18040a3907f0132076ca2b537387c21eec1dc90290e120d4c39a83b90d820ea41f8886d10923fe43e387c30b8e174c2e8874f144e31c4a328155031a02bc9b882710616093415f82c105620ad493591a1226a4dcaa32ccf3257631daa31c2b123160ad2a30c3b9057e5142a2fc47708f20972a2ec68f0f06516623391b708d5515e026846d28ae514a83fc0d9221e41fc0d25453a63e119c34787908adf1eec0a385c50d1e1d1c2b78790a8a30f843dd87850efe03ba8d7c04d08d903be81480ef074514be66580e317e50c8e1e183bf17e50ba61d48bb116ae1fd47ea8353064614bc1b486ad0ff60fa4438882105d21cec26884f328b60ee40aa85dd031a02bc08c8b2d27e632540728cec85d31ab41b483530f761c0438287330fba1f6c1dc9029235e516c2ef931905d20e8c43e825d015612d2174c2e905ca0b0c9ee8640a35f0ee481481550bba063480a887d07460b9416194470c8114be29783730f760afc1ee81bb0c020ee4241902907461e1c19b877f1c4e029ca29945902021af400d94510bbe171425784190a2514be2978372a2e3332c0728c8e8ff70f048d7452f8e0a1c043dd82bf07ba1cc439987d50fb606ec3fd83b91c4e0e8c0b6817104ba41a400880ab013a11ac233852f0b390c8e5d88b570fea3f541a9870922e20da4a0184d109e6516c0dd8601077205542ee8147031a1db40578b2d27e60fc4663886b10e22174410811901b6389c159815b03de0c8aa2dcc6927e60fc4679886d1ff24e52634c3a918d231dc1df901b272945c65d88b570fea3f548b881baa317) (q (ReplayFast.packedGroup 6 0x15e603681748a7b2d0c084951d057e0d1ca618349076e06a44e289c719e615e40398173292614f470090c1021638d229ed52722e214f2a49cdfb1ce6042c7195171843e0884a679526938f54946c74579876e0afca149501205233cc1d19415138e1e043c4816b0af243e43159170938f0edc0bb8e5129820c1c0f1905c938b0edc15f94290eda271c4e2876b177a497c62f87bb281e1e143bf87d719e6078ca919492aa4f087c6f682951c1d54966bf821f1a75548e32f8286aa434344357951f8d06120aa8ecb4316d2546458a551b8ee2497aa8cc1f106ba3cd2a8bc3b70a96464404e81e1060654561ce8282a9ab07541db8043008253529f1c5dd27c5544e0f18659060954461d185c3015930f661e8c4518be314c1e39002aa1b01aca86809caa1f1a0c3c6550d802203f2a85c5130b8954262f783d124820584a2a54e3879a538aa83c3cf24fd541617583a2a98f03945c954c3876e01b4a61809ca007531c8019254aa0716ec0d254c383c2530aa80c3b703c2054418151d180d64742a74c0d129d153fe036817aa9fb017c5bc54fb9042046aa7cce79113e0e8a860ce79074601cc86054e184a20abc81c80db0de253849b654f783c6493aa7ac06d1ce253ce009817aa9e3081c158518780de461aa77c2b5055e1a34a76c06f042553ae66387030e0e4f1c3de93a8a9d30edc0c080bf28ce0c0aa73ce3b1c12042c74054e584960914037910a82cb01bc0b254e38dea504ca70cfed25b14a660b69298a9bb195401f90f080bf0f9c02f54b187c252c2a66d3f11229531608481ba80bf1fd402f8baea79744c47384cc78dbe4f2a02fd4cd04a20edca6e81d5050a1b0480c80d7298a0ea43a9805f078a0fb4435886d122e3fe43e3859f0ba61f3c3b88cc6a9bb533408494dca9bf034414154dd84a253743c9900ca9bb06eca6dc7ef29b30f7c384948f28c55336a668baea98f1be4a6354d782e20d2aa6ad019073a0c0aa69c0d72965533602f8b4307520f141f7886b122e5332a0ac5dd28295346220857e80bf0424166805ea99f1cc470554cda4aa2e4aa65c00f041953269719063041a01e42c154c781ca0a7aa62c3d904a20edc0ea836903f20a1481c872d0489530e0218302a91b18041f1948ca9830b0409b8302a97f0ea43e254bd8f0e120aa5dcbcb2826318a679ccf3074552e62f887cea96f1b5c8bb4489891209aaa5ac6890f294f661db93d9060552ce0ea8286a9631c3438593a8a6671b8414352f7a5ee0e9c4249332a6bf4d7c13554af89ba52baa10ce552842135c68a54afa83a038c1ac54ad8b7e15faa54c1031cf141fe3c185828b573fc4070907f0b56065aa4fc1db0605523e1f0870d05621a44a0b548da91e5234a0b548b87c61804944948f282d51ee26e8118a8f31bc43b69416a4ab17c492a546fa47e2fcaa32c3c32839517621a8582a74f0e5c1ce93a6a8b74ecca2acfed032948a69d992290329514e2d985bf096d512e0e59466a887081c81c5401878a5002846d2d9211a4db294fc5b1253d50a63df8255074541fe0bf8ff1109e41fc43154138bea512aa00c909122a4eb443a53cf81ae5192999c86d07dd40761db83a30606078487c4359a03a20c214ec85d109e07c41ac829ca60b01ac12152fb879a065a91ccff90f8d4046160900a999f03eca3d4c8f8f0e0d2a634c05f16f11fee95d923929311d1e0a893048c4339e496d8f348a5347cc0d24489839a0c0a190c0e1079a500218cc07502010c5e2da818c853b49bc1c48296852713cc294405f83762ec45ab82e70fea188402f829d07c618043dd83b90632505c14983a3062e18bc3c1825d0032008405392fa862f2ec41f187bb16ae0b9c3fa862100be0a7418c82930c02505ca47875306420c5c79a43218c5218dc3a094292226516a18bc3b9074609341d487b70ff61d4c1f4886b1b1a218c7ad832110da3fe43c88489272a0a5473c88ff014e3b5c12e83170d7a4284667429387c61804a0b948f0ea60ea43fd83e910d61edc15d8293168514b63a787c485273d6c6c68f350526218a244c75306420ea43fd83e910da3fe4631939527e6329c5c3815508324c7a18cc75306420ee41f186010f761c0418c83a304ba006401080a7015606940bd85c50aca15cc80843218bbe1774a2d43198e0a1c041d487fb0ea60fa443583e30f760ee481487b705760b0c3ea872f0e623d5c6c68f5f10c60c641908f591e12511c1318c688643199c3cb8f5c863351bc320824f13dd0a763a983e30f760edc81486010ff60ea419083a304aa33cc14e9417291e0fb44368ff906324ccc31286a109120c0c18281550ec5122612a8253076e0ea413c81d50e763d6471a84f308fa522c2e984890f8a3d3c3a791dd0a5a0c1a18cccf304aa094c1db87410e8e0c1c182818504f238d42e2847d09e614a42598f5308b20444700429d87c61eec1db83a319e6093430087fb07521edc378948d0faa1ccc1f68f5310d63d7c6c68f351c6a213c431810d06320a746475333a2e2495e36f9440a2e3524c32087630bba4052679c3b704ee4f3a190c753076e1fec1d4839d07da21b47fc832105060bac0c685c724ae1f1a292c6bf051616d4a2e432187521fec3a982bb2826505c3b683ed10d621c4410885d05820b0c1ce83b7015e062406b80d1017e0604679832102b6389c29286df2665) (ReplayFast.packedGroup 6 0x1226057941485cf2ebc2448c830352323c3e582cd02120b9a3a3c5df07721d1a692c54b0e7a0632647c05f16862cb4a968bb09907122408491d298ef1d0481a876298df0f8c0b88c8e944f143c2e2484787720544a4f4621874e0fba2d5cff1109e064414b815b03de0d1a244c4890fea017c2448b43035216aca928c808b5706a431083d709122d0ca6a83af049e1edc1dc8afb175a1b2c2d5884712124af492680af282a2e722d5c3cd01c205fc7f885ab10c60c840c88b6905762e940ad8c8e89132ebc5a186210fca535412783af0f6e0ee4513941502aa02bc5bc9085078221ac43688491ff2122413582bb039a218c2d3852d0611289e5bc908510da3fe49ca8b9c8c432d0c3108d3500be531c64046218c422ec2512ca25144e00aa310cb432a5a18825e5d52f24320c0a310cb4300be320c1e78621035252dc6374621821206ec02f83f518ee2d0c6ff862119022f2c69a46219bfe0afc1fa83b90c420ebc1278bcb1852346485e882d10923fe49268d25091250525e5c24f1ca62f2c6064c77aa262d0a5e5c0e11bf918866ff82bf0772017c0848bcb190652ec0708e8b245220c431081ef1212214c03a829722220deca0a924d18ed48a62fa83d1245154c6484924ca4533fc448b9228aa5f0c0c3338306aa5b394c5c9552b879e039437c85f109ae11c442b4489877202bc0c08488a96f4214a5b886aa5330f6c94c5529857e444a9f7c2bf27dd549e12790c0aa4b309c699824f01c2430468b5523860a198ca38551f875e4932a8ec245049601bc83d5517a8be0e8aa89cbb116d22bec3b880e124bd53f61e283eea9d701ac04e54e98bfe0692a6bc2bf29ad5386242919ea9ab017c59654cf8bfe05c40d254c79ca6345aa61c68f0f1952de48b925518e9430637b92d08fef1fdc0444dfd9d16504c0f78dfc8c430afc745941303de20c442990c083e307c41ae8620a59f089c79e4ded9bda39e41128e649bff0f341e78c289bfb4b3c14b4df39bfa37cc1138dfea9371c04a5b548b8b62150aa44c5c10b6e150aa40c3cf1fe2504aa2dc60120295156340951ea87f039408c538d881a101c2a450b18bde42c2941d38d1e264a0c705538da71a088c1148efaa87b067c0b68167287d496626b9258a4a317c4928542b87924e7aa10c06b00de0abaa0dc39d05da0a129f3d49b16f11dae0858e0085cb0edc172876aa71b37d410e8dfaa6d7109c8ee804d0505471e1db81e129bd45c631986390e1d45261ae8b68a1171a1c3574f9184563e3274ec01904193a2e2fa83d1057e0d246228e1d8eda056ca2d4e138de24b62679ce1304563e4229ec76f24bd017e02f8b7907ea14f2528c3d10bea515496c491981c6520229ed4fd07fa29440e3853d04a224640ea901903f62604a7449198a7a29440e38919040e40343dd87eb198e260467949198a7a04240d48a5122e20edc8d089190c4a18bc34682090d0e442407f90d50022409ca0a8e1d0e6e1b84213846699a71dbc6694e1d876e409c3f586e50f764f3ca4a900a9233071c12883b70426518c00f94eb0fd61eeca58862903c60a14141908b123133ce80687bd0f7e1902528c3fd0a7a06a412882af207204246798a51003e0074a7581090a7a40e412882af19e6294400f83b70fd61eeca5881e3050a0a0c32f891894a3294412883b70f7603fc86a80250506078ca584cf3a0721f2c64f87eb136226cca754c9f87a25382622c2bf068d29463f58a5314a253aa29ec05f0a7a2de261ec06d285527be0c093e68ef7138c248453d87fa14f23b5c27907451cf6020809c8a7b017c5bc8baf076e14f43b581d503521cf415f81ff24ea0c0c3a79501030205540c2814b20320a1c1d090f90d82471c4f789b3202a28fc1a580e10bc217440ad819310561f0239ec1d5038e0edc8318c3d04961a1c83d801f00ea01e462292750606530ca14818102aa190414391c70e7a1ef439a87eb0f96327c08494f91d1639f472d83150ef5311683181d5187a092c343907b00ea01e400f8109073a0b0c9cb90190cae1cd49a880d703020c248a487eb0fae120c2fe8c9f284213fc74e8eab1cbe156c5d247d78f221f5ca0d4c3d83aa071c1db806f29aa41ec31994e920320e749c6476b8a7a0edc0848c3d22e2311415f94290ed61a1ca61821121e601d43de8cf30d5e1ce464f89c59bda38740888e7e8ed730f429e8b43021245c462282bf0ed601d403c834b138a50f44e3476b82120edc8b88c45057e0844348834b0ed6400c1d1889f29151dae0ad81ef0ed62ef41e681911062214c9b590c19ab2522414b4c4583de083c971820d25b61a1c03c8b43188a50f486054c3876e544aa45cc9f138f37b44e38e78a00734ec6c7822b1b353116622876b1cb6188418a8e8a987b2d0c29e81ef187a1a1c108807500f2400a80ecded1bd604347034c3d8a7a30f415f81ef203a0d2c348821100ea400e7138bb117260f3c801501d8a7a0edc61e82bf00f20d140b382110c6218cc312948b203a0e8c87c81e102ae524e3b18304a917363c6d1879f1b3545c60379516987b07bc107942525b6522c3438b43187a531c860cded0c42271e1158e828a7b14f40ea8243048a53540ea83b7218249d41818659030205540a590190ec60724129863d138d4306a6a81cb073a0b049cb90190cae1cd406b80bf0dca18e44e3c0930055))) (q (ReplayFast.packedGroup 6 0x814963852e921b18ac4ed8a4d147e1b9c36587551f290bb61dc82bf060a07141838181030a052c0a8911305ce0f540d4805f0fca0bb4a6a89b30e661cc448681f9276207741a48249278e1e04736490d875e04244868c250a9639c49594c25938a400c15283a293670afc18281c5021214bc68c802b013a548c75e8f2704ae4c6c0548c4f0745122613982bf05ce0f541dc8489296e0b9c1dc83d504e6122461282bf22ce06a402f87e50e661cc44d98c53278e1d8c87481c5048a2fca629d4d5057e0ee4173952f0cce1d840a8818118a607e41224c53875e0afc1738109121a314c10282ab013a2712629cc451ce24a0a612c2bf0e82527c71c490d98b23094a9844898e9e09cc15f82e707aa0ee40d4805f19aa1fac3dd83a3049a243431e862b13b629343b1848921e524361dc82bf0fd61eec1d18257049a294c297810901fe0acc0fc8bf322962cb44868c530e8e33f472a84ff28d9335617383d514a609cc0d4805f0fca26cc66a4a538392071c15849b3857e18f431589b314a61d8c74581f917e533561738273057e14bc1ea81a900be042468c8bf319a934660fc92ff0562095c07f4cd583520b9c1ea827329aa0afc297805f0212314c008874701fe0ad4126890d170d314e1dc8109185202740a58185030200ac12b931b015238e41d187630cbe19643328c4f896e400c62987fb189d309662f9229177920ae3318d9c8a5f0814959807305650bb615f862b1366294c888947084e72ebc0d4827329aa0bb4378852e85db0bb417383d5077209cc3f587bb205220ac2ee941502aa444c6ff938d274d20aea6a81a9075e2bec5b48b9d249a24247f890a117250bb617383d5077209cc3f587bb205206a402f82ed0de2445c38587db0e1a535441585dd0ec21d7ca48482b875e1d3c8a5882b0d961f0c7ac8f9712221e7c4778724905733546128d211a2a493441590a08a5f2bec5d6904317250bb617383d5077209cc0d4810929aa14bc1ce82b5056201d417690d528290bb6173839d056a036c176805f229644cc312865928c6092c04083af175a2e74365924d1f263e2c488872129f514bea6a874f05ce0f541dc82730fd61eec81481a900be459c1d1824d04ae346429786e71c4a50540578bad21e70ebc36588d5203b448c3e14e258ec638943a08e4d8bfa120a297c62b0a5d38960bc8b6915f62eb45d286cb02c23b8a68ccbf3229634647ac86cb175934668a48b14981b3d6478482691c692fce1dc941502aa2f2a297c847077254bc333814b260a00aa139c2e707aa06a402f87e5165a26041398d190e6230345c38bf303960b0c87f901d162a45242974bf383520ee43f282e707aa017c5968d19181a2e1c3a385df0e621ccc3978981060e0c145f9814b0302071425a901d08f238e401582a30126092268cc1a90fca260402f8b2d05ce0f540848e2503960e7416182b5056201d472681fd21aa42546068b870bbe4cb4665c4f3096930361d792bb0ff624246658d19181939361588b1528c6452434386910a5d38961dc87e513020b9c1ea9167060e0c140a8814b038a2fcc0ee952504ae54cc0154bf3860a017ca388b151e4e18a431291490f1a14be7ae8f5f0f2e3d5a139c1a907721f944c0805f165a0ebc17383d502121d3c13986f10e0e1c0c2978e25282a1d843af93c721e64354992452f99ae2fcc29792d907a217d492e4e2595f634648ae427383520ee43f2805f165a0b9c1ea810904e60e7416182ef05da0ad4158946f00ea41e4a9681fd0f1a45dca7c94152266197c7268e25298e3e5aa7cc2b5056201d486a5177873a0ad415880750582072c4c086c10da22e1c2ef874722ee4e9ca7c552d856a0ac403a8b1528c645243438e351e123d5c8c8947384523802139c1a90772260402f8b2d05ce0f54084916728e6211c1398155029606140c0931d260a54b4a9a863f0c5a1d8aa9ac3b922ce00ac12b83a32a4a197c6ce552d93021b043688b8729f2008c07f9324a9f300ac12b84792a4a199425b530583f64c14159547380be06a41dc8b2d05ce0f540848b152292363c1d1824d121a2e1c3a38c2903024c7471a8f0904d23d6439b87351ea63d5c086821d29f23cd2614c3032a5e07a2139c3b900be2cb4a378303039a0714a9782e707aa459c3a783af2a4a30a412687c3224609caa37c0af016a06342ef8b8698530b9c1ea83b922ce54bc18181c52a4a095c1d088470e9e017c0d487e5165a0ebc08486c10da22e1c2ef818d2a5a19043af8c2922bb2424a3987c498531d0c0e28109122e54cc01580ff02860acc0ad915d0e76125c86185e12a6a51bc61455359fe234642978192aa6707ec159806b0d5a092268ccff121420c6c68c552d8d4607f4159824900d64352a92c3b91c720ac40fe8640aa2740c40f454c7862a2da2a5dc1fd0565459e3df9166a96f1fac3dd87d50746527e1518348a89f0a8475653dd87a24b647f6941ca57b141c2cb85db083215028e9c0e309ba0d64850504389ba410a8e4c6570d5e384e31786e68637245c70987b9079205fc7f8891726da0c6c06d8863049a0ad20b6c16d02ce00aa888c1f91d1542861e4941c86370f2c2fa93b30636065280ec7310e5e4f1c0ee93dc9c731ef4a274dff8092012c1844dfd856a0abc69ac68d0425323e2ed90a09907029c8e449c5a03a2714085810f1c71) (q (ReplayFast.packedGroup 6 0x198c91053438c4a4d0aaf5c3c307dd57a683e82b295532aa49d68aaca48717342e58ad48a6314c492154498cc21cea625c3b7289130c66188c4aabcf071c12155e587ba120aa18c6612861578e160830aabc30f743bf9564a93b41cc0ca42758bd209d40ca5419878652727a2d40f09053c762c7859117350bc617894189d9b1eec15f8ecc9e07178c3054e1996120d6c5854df98336050a6f9cdf91dfa386410e82291be53bf66fc822b044237ca70ccdf704463bf26fccdf91c3208641128df29c333d1410d8e189bf33c74781821f1bf1577e3328762abbb0dcc9ec55db8cde1a7aaecc39d07260c2a79ed5d91e6a3cf41158dfaabb3576470582211c015766111821f1ead575e2c7859119c957562e685cb1809574e1d383a913bd57461dc9467a052519c1d155cf912e1832ae6cfef07e1572e31886250ec5524e0e281cb292557262c88af6a99b0ea4a6694beab8f0e74a1754938c7e18b4a49501ba72a0ea480d55c58b222c42ae1c5e9078657063069073032d56fe9b08196934f0f3499e499b934e266c95d89b8a4df0f1c9374cf78b9a172c2e48cf6ab7b032c0dd55bb831a00ac2d98142ab7316445ba55b78b1e2caa980c5e907864c02a17c3070e822386a9788e09d27225c3074e4986b62992553c3a707522a9a2aec5e30ab9385e7498e1702163922626c019285d30c662683af1861312e625924d1899423648b8ff104a20f648465007878a401c93f55abab560692adac0790afd56ce75e81e7225212ca939d27307e151fea3f8b68a07f195c81f4d2387523fd2660c6670ec932f665e8d23198132f63ab8cbcab63227c8b955af86d60db416555ad8cc607b2ad5c33d07453a9675487a51d4956a61888e5eab47195c12254df83ae537a19ec33d2b4540860359020aa770044a9d55a78022003c07f55a583d6006c31482ca81fb008400d80fca85b4054a1685c4ab4704f4ad0c7490595567e424826aa8d717c4072946aab3b212446a53cf87764f3aacdc30f03ed4ede2ee83bb01a24edaaccc07920f1504e1e79412a46f17fc8a0429f87b20a7a745d23703ce44a488e922b1d1532f63aa8cbcaa4b0eac13082d7059e5492acbc54b0086006c0ac55838d96560a170c3a505c156563659008ab27013c1415591a552341aac7c393031956361d487c6ab1714342e242dd90b20b72869c68f21a556260b88350aa971894aa55587875a440aac2c5d310ed560e3ab87c2ab031b849fc546b8df25522717c6250cc6547270ec631229d34ce416885905c134860088e2e99ff0f640fc83d10bea4ec470e834885a721241c682d304d931fe63f8cff19021b346994c7f98fe1b24a354c7f9a4231fa994c2bd077e4fa4994831eaad3075cab4557f83b20a1aabec5db083212daabdc1d9048955e614186b32aef198c3725575815211f2ab9c021003604029b7d32726dd55c63138764aadf14243c8556d8bb6171424d85489a471d64691556b8d820a1a3a2c7450ec955a606a8282aacf1d2c28782ca85bb051416e5565858e0d22ab1c1f907b2327aab0c2bd05bd557e0fc955d87b240e2173c3c505cd556e288874caab30dbc12255578f7a0b241d1555583ae091aaa9cff1122e4232aa8c3a52a85553e1d692d6aa9b07140e38244aa97189c38c553184aa1c621c4c389057654c2aa4c47109ae132aaa3c3fd1eb555160eb80d5050d5296a52886aaa870f14aa0c36107d94a3e435891724fd440e3b891029047208c1f8510387960d5c15e817f0bea4ecc92f9103123a036c126885f251e0abaa9fc7410f1952f61ee94bcaa7b1a14320553b801e0402a67c3db299d54e60fc9227056609ce1ce8272aa6f0f640fc836b2a6e20cc49093b325b21db437892ecaa6f0dac1e885f52086065406d815b2a6b54d491354ab8326056c97793b10faa52aaa9ac39d2761320e1df93ae854b0a9464155339eba41bc7ac553186920a660f78298aa5b1db4947552590ce24543e1506f8cbe41baa91c2832923198ca4854fb86720abaa79c251204e535614294c7809652de32e81eaa94b3fc4821549f84523d5aa48c04503d50a7e7f8891724520e74846429b853e0e0c14d54718cb21abc3188764a8df1974143546d89e652922d5c3cd0b555046343918aa7d30efc1f6508d87a242329d6c3c927d14e9e31287649da7242443b4d2f80a63b4a66bc01300360272024c04b00920c0a669cd2f19a6335a697c7710ee634ba7d4cfaf0f2e3ea2940c3c525011dae71a876b1cf14e363859410a6db452ca7980d8a60b212413852c7a1aa01dc0358466a4bb0c1c0278304a2ef1c7c7ad515d83022f2a8a5c019001e0362891c5f507a20652888c4d1095d43ce1e893aca0870f449b64157884a055c8354e8b8bb612dc2df85488ea71d4c5bc4e258c621aba6ffd417066e389a690c6d119f93466219846a99ab095c060881898d3098c3e14c4f815e313a629c65d0cb20c22486c7cb0fdd017e5d7810900be24343f7405f87fa017a627c1450319309637880db0565293631b862f0f2128fe2cb85071367106483542ed8d221e4202fcbaf00be26cc17649db80f20aca4d9c109121b0b343e58c688913038c92f42ed80be1fba173d0070fa1017e02f8bae84e71f54a4f405f85ce0ee41ea8273057e459c02f848922260c1c18281510296071417687eb0f760e8c12b890d0056) (ReplayFast.packedGroup 6 0x85c6df8e1f1b2219d434f805b006a431404384e31b2d387e2218d948da7085c188823d0da604be33a805b03ea0c3c0df87bd0f7636445088da1025e1e5c3d18da31b321e349c185331b2904be324803507fe236446e9059069e43148b7851f010e14546b1804f05ee0564097800d016206046a74a118f7a3302369c23d0622085c3df85c30f7a16f42db81c5080e19a400190d31b461e5c369400380065a0c33a805b0f7a365429986d399823682299c7bb0c8e1e5c3d1869f1b46366438d86891b3e1fac85d86171b2d000eb41867500b607d418788d72196000c6cf868b0d1236546d19139227645d46b78d991422356425e844f1b2d000e70f828f233a35642998d970e42000a299c8dd069e235c33a805b0da6042429991a51a9d14ce865844f087602846cc8d95006e14cc0398d6e8da7021c01780311a9e06046b1400391ba0d3c46c88df0cd2101c02d8675037e1efc2e185bd0b6e07148a2911d04be4d740438003005e00c46a78d632716367432286b121761b4c47c8d9508fe434c7378da30e7e36829aec1090222353c9c580a11b3a191485d8d9500ee04028a2c2f7238a358a895c809219643b42a6878e99830be4660423d862208f46cd4d8587fa1e4a508d0cb21da15348a243118a720c4412446a38f7a1eec3c5878d0a9a0c3c6e44313a14a23a2188c3110b7a0e6c1cf85c1038a19746e083130d461a0c1a48a110f761fac3f681b102f10c4e0e2865d1b82363c18885390f7e1ef4b418641062636520ccc5f503310c4e8958da3073e0e6c1a482170f760c4c35687a1062a3612508c3150af90c4e1898a110ede3722895c7bd0f761e2c2b686ad2d0211926e4d12b21d937063df87bd081254f26c5c40921a521ee43d916e9a9700bc0188d4a9ae719a43de8d729b070c546d44d7b8f764dfcb454d7591ba0d3c8e64d738a6a1d8a6b6c7bf0f764e02504c5690f290c4629c82490d4a07141cf839b068e14e4124865d2a1e1efc3de96830c82092418886ad062b1eec30d87ea862310241cf839b068e085c1888d3d1b0235c46d48da726ba3692188c5bd0b8210242c383111ada360c6c28d8b0a9e0c545044311881216f42e08587062235ec6ba808d1ae50c4620487bb06222844504876f1a9237246e08ddb26bb00d49ae550f8f7a1eeca874e698f3a1ea46d94539847e366c29c823b0462085c734568b8f3e1e746d44e698e2e39a46bf566d9b1e1e7c6d14e699b1e39a46b787bb0f3e368c3d48d99089615b46ca966d0f1d14e611d823f10f2366c6c787a51b42199c3cf8da30f52366422b8d9120ba192428a84170a7200f46b156898e423654b43c68b1b3d5a163448718ad071efc3de81c5080e19a432056818c3a1faa6dfc6490c8e36fa9b4c4850c9e4da4277567f89be1b24833567d8d021a34123521d85d64872872c67521c953ee1ce94faa7570f142e693aaacf71bd4854567989ca0384b395677878617a485b552781ce549ab3ac3af0d96419aa58c7bb296159ce2f485cd2b813d161ec8f44ace3038c26d95c2acdf0d6c9f4483784621cf2408c035045619cc40891368dfb20dc37e566d861e4582b35c0cd096559a623b84b4accf0c3c38b9160accb042427f50ed8cfe43b2974c3c50bda4ba4a7e55cf8bce573c9555663a05a4aaab30d41d1729597e2df85b50a8159762fb9270acb7089478a53998bce4e62b2cc5db0a81595e2ec818c9ffb17542ca8ffcacab4cac37290df8f7e437aa52d4a507e14eae1d493ab273623144678ff9100a594ea5f879b07d912062c887550ba61edc28185e32582230c46288ab1ff214843e287c106fa120445c565187521b2c94a8620ac9f1c9c47788c8ac9b58bc930564b87a249faaa0c3a52a8159262f1858f0c15430607390c0a67701d499d5647879e4e6ab22c73726fd0c9602e8324a69700cc9a553f784b24fda92ac3cf24a94d5e32c9356aab70b24aad539d87a24e72935ca5324d54b261d592c8a0cf1734833530f87b24c3ab21c3b90f5a512c1854c8987963222a7bc65929ed59061e7899ca50b179c942860a99230f141e083bf1921585620481c72c2958fe1d787c49847179c2f485e31845269e07089a695530b0c3af874c94fb2aa453e52fb81c24beab1ece6f28f95276a4e860cac771a4c3205431895650c2b1cc25b0d7d58de7c18e0904563d52ae7d5cf12414e669cc860ca50b4a1446156358bce4aaab19c5e7078a42dab18c60f2c5f124c1f8562d8042004c06c524fa3ba493ab0dc1c52c3558ae233840708361902b14d1dd08cd589e94182f12c4b366c69d9623844635fab10c3c52151587e1ce82bf28c558768318248a82b0ee4a0a52118a164842b0dc1c9050958667aa8e09044a3c42b0bc5cd0b922912a7ec3a929f956ee33186ec90530ee43d6944b2b75058e4148162ac2b1a4c9965613a1de22fc7eb56119c0e087c79c560f8cb21974182560d86da1fba673c5cd0b92339ab05c3a9074e2f32b04cff30c41581e1e294ccac0b2e842c58ba8ac07414c3e256018b1e164460a541b876e506aaffc5cb262d4e6e2f3939aabfb3c4479d821b1c1157ee16095faa6ab18a49aa55fb873e0b0ca8555f98772512c1838305038a1eb2afbc5df095d57d68998308a5f34be418455e7838a579aaf9c0c9005557c615f83dd068d48461609210abdf18b431d86ecabdb))))) (q (q (q (ReplayFast.packedGroup 6 0x365c005812f0a7236d46de87331ad914e60978d970aaa002c6ca87bf0f76111c29c8d468aab34dc0978d970aaa19143378a110f6a37943d184431ba91ed63df87bb0d161c64387828f0e3620acb118d7f00b64392337cd97088610240978d970f7e1ef40e2866f0cda19043338d72882f1e8c20b466f8d2e020480185550c8a19bc82c88d90d3e330434788008cdf10243df87bd038a367c6cc868b22ca19043338da0825f365c2aa86450d2e1c743378b0d1a6e04bc6c88d3b1b1e400c01a8d670d3e416446e834f088636643d1913d268e368411e81c50cce478c3da4d678cde1c7432281c511b21a7c9b3822b1b021e543338db10f46110c6d4412f9a6e2c342aa871d1ace235c38b8d3b105635fc111812e9acf155469d882b1ac34d9c6bf4d3780163652586c00b088e3652415c23d0b7a170434991a100fa46f419a9069088616023dac7951ac115560058d951412366c3df87bb0aaa14e634585388aab07142aa87b510561e523dacd7f0446111c69d45558aaa36422e7cd831af115562aa84090f7e170c2de85b7038a367c6ce866f0cc644dc869871b1b4635ec3ce93828aab08f446c90591b3a4dc46a78039218a11fc39b8c5e89d71efcadd400b8f6a1efc3dd84eb161a002a08fc11f0e79002e2758d910b9e1214243800b0e5e36442e784851b39002e0058dc118be37742aa8d368b9f366c0058dc10b9e317c2758429047a0e841ca87bb1a6e1554057828908ce0114a894d378f7e0e841cd87bb0e1e1c5434682ae8b9f366c27585cf1b22002c6e0823d0c9215546ac84bd138633c44439059218a104401e87552275155611e80f11a9e35fc2aa823d044634ec0358d368b9f13ac6c885551ace173a6a4c68d0e31173e38d8d49047a1ef46ce8d9b1ab2193c2e780f110f235fc8658223044243b469d8d8f0a9a42bc8e590dc9acf1cbc2754d4980c612f408691929a7301ac11e8d3689d7367c0058dc11b2212ec2758d39001637046ce8c5f8f7e55da275c00b1b82364462f871b1a92364411e937109d635562438d4e89d736440058d9b0c9210a42338d55082a41642754d55847a4dc401c8d4e89d712ec33c823d110e229421784eb00aa04247184d49801637046c88c5f0e7534fe1e785cd2735317e32e84bb0f7e317c3728d9d1a73121438f8cee98bf19743df87bd038a1c6c62f84850e6a367269bc11f1c61317e6778a210d421902586c6810e621c3a4e1c063097a44e22aac5551b2120568ac90490ce61c8c89b4811847a378c9b88d548aab15543dac00b1b2d173e01c93408aab15542428487047a15666a793711b39155611e800b1b822c3220bc7a91b61002e0058589102a10a4234800b082e199c2c48e1e882f002c2c488150b6e17042a085551b7237842ac84171aed156628c8589085216f42e0815b0aa215fc5cd45559b421e8c0054417808a08f40958e708017366422e800b26ba156440a86170c8e19cc3dd87eb0e36400c34f88dd069e1e946d285551a79002e9ae87bb001619243228db68017173c46c88dd20b20d3c3da8da1047a478c00584171ace117469f805d2389105e11e91e30cce1ef43b18515082e451401e845d1a71173e2e787b59bb21dd63338e1e8b9f19cc6d0800b0b9d155602e91cc801708f48f186670ce615642aa87bd0eea36cc6d28d65007a1d8c28a841710f2432c3da800b0d4635c42a6806708611ed66c0822308ba34f23bac22b044235fc33387bd08ba35243b185970d45173e34f871b22dd15666cc86171b0915562aa8a11102a366c3cb8da08aab36649ae8d91233a20542aa845d20051556324871b0cf61344200823d0f6a1eec89b88d911ae416486588111a6e117469e803526a64f148a290c50ab215542e784711172230c3048c5f0eea1cdc39986171b5a36bc4e186b111f1317e27d8c5e9023117469d871b00ba20429c1c79722de28446ec537f836613fa37fc04f0dfd4d7640a8d9aa33b36648b7c7bb26fd205622d865d102a387c6cc87991b4144ee6b191e31b41205632e823d102a368a87bc21f21ed387e11e87bd23c652243b14dc1847a170c2db84b126e212ba30cc7bb0c321ce43f54dbb8f2a35fa6dbcdb72c8a36ea6bacd9b1413071432e8dc0864b1ef43dd868f141108f61928d95047a08bc11981c50f2a199c6ba4d8380b247326bacd9b1ae7363c3d28da099831efc3dd871b0e3a1c3c6cf4841806a45623cac7bf0f7a1024b1d45398e661c3a192c539064a34ea369c56d0da50c9611e82331b3608f419296830d221e543d287a90f3e376c6b98de8907f1c846cf4795847a08bc6c74325864a36446d0805d042e1ef433391cd101641643b1851522891b4e3de87bb0d220d143ca43259b22085c11e822f00ba0c946ba86d28d471ef43dd86a28da719cc89b87a50e36360a351c6910f1508f611e8d7e86231ef43dd83108a671ef43dd94c2847b14e411e8d3a86231a3c2b4878a847b08f4369871711ae20fc10b831100b619d45088da10f2e14cc3518da2907f1b4c38b88d7107e416411e86750622085c3de8841227645bc6608dbfad06387c6df513ba27645be5088d911b3245946d051458c9245ba89dc43b1b292106369871711ae08f433a8311042e284442096831c3e113c6df4e1f8c8e36826dfcd972d121a7a420c31114221b4c38b88d710820d3c41f9059047a) (q (ReplayFast.packedGroup 6 0x101c27d846508c61e7e356809c8da716444ba46b78b1e25e2337c96909a625c2323c6471442137c51a464789a6136451446459252136c4d545598f7617e480a455589e6513229bc041235d13ae7c4855b1dbd12863248035082a439c250432d865a475225cc6b30d6e0ad2250c057021e021a20bc05900664d221a7c031043e43dc55b91808623141ca459270847b0ebc36585cd0f8d04be32f9118811b3de41138f5280174cc4001c0031b2e002c097808d047a34bc17c91e32d06114c228843b0622002c228808d0f52366a192c05f15350c463dd8d651b5634f46d38e690d22360425c82230cdd023630e823d00163af43dd8311011a13f43f5408d847a04bc8f1808d1ad2002c69782f91b525a0c336845308a210ec6a08dd11b8a00c4115805d01120d3c46e84ff0e361a7c32287371ba504be11e800b1d7a023409786690dfe16dc2e0854523ba0c46250849f064904be6c7800b08a2366c04687a5082e3762046c00b089e365c001c00b0006115c046812f1b1e1ea46cc408d811a000c0058669047a16dc2e090af0aa902360058669011a1efc20387bd21d2367c005800308821b4c097800b0cd2000c220845723ba5a0c04686910f7e101c3de90e90b7a17042be883f047a3af434b82931a2236546d1854f1b31023600591dd0cd2000c22b8441025e1a5cb41823d1d7a0e841cd808d107e0ac434a8293062236546bf8d9f1b32088425d8d8f1a1242bc37f8da10a3a358a188c7bb18c2315461f86f91baa41743d18de4811b002c00184571b32002c00184412d061a240978311215e36546c78d7f011a368a188c7a31b4104be001800b08b2366a001c0030ab2000c6ca81c5001619a43ca8d7f00165a0c11e8d2f1a76071433487950d2e13ac41585bd080e16dc3df85c321a614dc17c8003025e1344336805b0622021c1a788dd1b7d14de00185370ab335d46ca4537800636540058669080e1efc2e185bd0b6e0714869966c800710a4268800b2d06000c343846b0a6e002cb4180030d221efc20387bd0cd243a43438559200620443238de70f3e36ba323c811107e20ac268800b047a12ec32390e118aa478c29a8d4b28621cea408c12f047a37746ef93712336354a323c05d025e466c85d8647102114de21484d10f7e002c20387bd0cd2000c87496830d0e04bc11e8d2f1d7a0e543dd839f1a8a350c6a3883f0976210437091dd08d6166c29a85370fde0ff4183484198aa400c23585598c363612294c6050fd5000e097800b2d0608f40018d3b1b3a366c9b886811a9e45346cf4003800634ec34b842900165a0c34a812f047a34bc3dd805d09d614a4337882b010e00bc2ac482b825e08f408885588cdf2024b33912a8a5304bc11e8d871b124dc48cd8d4c800734ec6bf823d001634bc34b84eb00ba5a0c3448429025e0c446ce8da326e21e7c6a78d8f02224ce400143118d2e002c334823d00620c449b88f971ad61e7c37f8dac8623002c334823d005e352c37f882a825f04bc69d8a091b2a08f40058ebd0d820e841ca82891a720c4425e8d588623002cb4183110d121a3411e8ebd0d820e841ca82891412014c0948e710b7a17042c3845707360e7c1a88d991afe368c6b7854f063a3322188c23d00163af436083a1072a0a2433784d10b7a0e6c188873b108234e415a85cf194204a456b8d5901c214a46074a098882002a420c00b08823652337c00b025e116469d45cf897a12ec6af408d84420232097c6c1025e19bc2e7482b9aa6355c3cf8d508cdf134400596830cde28243dac68b0e7519be00596830d4219ba3bacd9f0da712ec6ca466f8102134423545cf825e0204268800b2d06173c6ba866f08d616f42e086810d0615f46cf8d991b2a368c25d854f1a2119be38f8d9b0d02367a2e7c12f0102134411e800b2d0634bc33481c50d2e1c8c23587950d161a5c1d0839b0f7613ac1588c6118aa30fc37c8d9e8aab1bfc2a244eb81020e841cd9627200504be30d800b025e46dc005823d1a5e0e541cf91dd0a6a14dc6c28306864b0e841ca828886231c8c38f8dde825f1b04268800b047a3af42e185b7025e035c25a412f8b2e4772005cd371412366c0e28d37064a1e543338a090016020409784d11b421e5c23683111b450c966c8812f064a002c69b8a091b361c8c420905911b23582192cd9d064a04bc11e93711aaa3642192cd911a6e28246cd800b006a020469b8a09025e13442368dc1047a1eec32490c510f2220c82c8717102623642758c51064a317c2aa871b2bb50c962758d370016173c6c3867500b607d41878771064a3e5a2e7c4eb1a6e002c0e287950cce378c3cb8f970da6173a275cd371412002c0e28d9b1b3a088c3318dba8017002c2758a091b2913ae2758d368a7312fc6ad44eb8a72366c2758d3a8aab10243df87bd038a198cb43864089d7112c204812f09a237043de81c50eea15543d1879d1bc637a462f84eb0d1e4aba2aac4090f7e170c2de85b7038a374c6ec86630f2e434c6ed45398a7234ec6cd84090f7e1ef40e28d9f0d1619043338da10f46112c6cc45399a7604bc2688dc10aaa199c38f86f10d8213442db85c11b221cec6d08485089614e46cc4555808a04bc38f86f10d8213446e0823d07361eec0e2879503d2364439d9039090a340464b86f919dd14e62a0851919e904be69b8a091b36) (ReplayFast.packedGroup 6 0x24be3688a2d1ca6279a38ec92f127a1b4449546338e721eec30cc1b70fd5173e29c85bd036e2604204840d004a049c2bf86b71b3114e629c86190c66173c29c86390c56007c012871d0dce13e4503471d8c6614e46ce847f080e36442048d9b1b2a193c00180290ce635f46cf803f0e3a417c114845d1a7518ce29c916f0c7218ac3768d9d0e720ff422e80032006092c3194775824636722e7c5cf0c7218ac37687751b3a26fc4fd84c51ab127ee0148d9e8eeb10246ca45cf8a7213cc8b745398b1216dc3dd81b7130200a4204840b080e1dd425786c10a7237346e185cf1aba131451e8a3913ae179c2e683af26ee181a2e7c7750b9e007c0128a068a731dd400f802513f614e450385cf880e102c2db8121096114e601485cf0a7127ee2db840708161dd425786c10b121eec0db8981147a28e44eb85e713bb17341d789c98ffa1f1a4e0c4d309b624ba3bac6390c561bb401484091b3a26fc3ba8d96937f28e451086d113ad191e31c862b0dda16dc32381231b9526962e78dcd098a357229cc0290812371c29c8dc29343268449680e31339268607380e5125125a681692ba92c73cd410e8f568c6727044e486d1137d00a6014898109f7186c27d402992c628c44fd85e70c6600a432286f10e5e359c854860d07a20f2c46188c5122e3fe44ee81a9149625a44dc89a510ee40344d049dd8bce06a452a49699ace29024b1c963146227ec31986f113ba25a252ad2d92c821f42520ca410c1928c6319866e945705640c64a07835203fa4fdc0290c8a26524f0c5e5147927762e596208fbf0f2c85446338052102c20386330e5e57da319c733005115661e18620805300a46bb412393ba29544f086cd145500a68b887bb146206cc4fd9171076a0f5c3dd8d550c660e8c3ef9171004a18e4091825d03520a8c2ac8a07081200a400f840d0b3a17f43ea858702ea0dac8f847dfa2e21eec6bc4633940e45c44fd8123002e009406c8d550f7618e43198029003e18f4ad78d750bba165ca0a8d53202a05dc16587df25de1c4a6bad1710ab20f5c50386390c66102400f840d004a16742fe81a90faa03fc2c3871329f641e24fdd1710ab21eec4fd8d6126fd22f64df89c1117a27224fdc7db22e1048e8b887bb0c7218cc2ac8d7707ae1c4c4fd81231ae927ee8b887bb13f635e62ee8d758fb640524fdc9fb0c7218ac3729171140e15641dd86390c661c4c3dd859d0bfa35d249ac935135927b64dc89ed1279048e1dd86390c56177c27f86e5024535de8b885590fe935d620688e3204d048e12883a30c6618ac014801f002e18f4144828502460abc77f81f903aa0b2a6aac6330c56102400f8017080e35526b9c6e5051135c630287f49ad3593c3074d558d5e50ea6a6c5910c1d281e31c8633140e1c3a525cd67035228cc520860d148b179c2f489bc9483230c46289171ff2266c96c8c5114b128ce00183a1072a0a12503ca0709f61eec51981b309fe28c63ed8d6093db292c19089f0926b29044f68a31126928ce27d87f4946320ac5224a0789f6260431c86330c561024203871322e2119423186af013608e412089390fea085c27d898107c21024014801f081a00940d480ff2a721f543ed81750afa1adc7e98fc71e92233477949fb8816101c2ef80d7096126be1d492d6932f0ea485a46478816101c26884af0c8d24e649c84d909ca24c24bac0e3147125c62e683a92ced24de1dd8d548c13182444a88c88c8b35a43dd89711a9a177c6b08d530bfa19142e689b91472292c49e83c30b1e4c32322c9711a9a177c6a987bb1ac217f466089751ad21914b388937154e163c72046459ad2009400f80ff137219144d790b92c9a0f041df8365133a26944cb870925fd25c64b8896892eb35a451c89ab14660f0c4fd964892e3359c4ba897093f70ea446288cf1ff220149ca94bf10ee59bc1f68a310e9e27ec5038d6f86a654a26a3c3e11a8d25d63dd8975202a1f6c6a984d30bca35a430688c3119e3fc44028d6f13720f0cae190bd01b627c4953862113c135be2f284d30c1a23147fc8407081a0ea49ca94bf10ee1d3cb3b89ad134205542a449758bba134c2f28d690c1a23147fc898f272a25d2249c49307d935b6269860c9ad70f344a94d698fca258a6b3c5cd0b9628aa6b2c5e50bd226aa6b1d0730c1135862ef90149abf065ca0e8d5781c227aa6aac0cb204d354e3dd945a9983102c20386e1198121d61b08757075221dc9468915070221d26a8c24f01ce4b426a6c40b080e177c27c80cd0961352e06694149a8f1c2415a4d459fde4cda6a1d3371fde074a6a0c5df019a063269ec3c51a7934061d88d009a7b0e9494795429a730ea494d4d378ab63bda684d39724e9340615f8367060d33d626988bc99930f149cd4a35925224c485e892c927324e426d8a349983177c06b84b6992f23147fc92a898c313843064c3f9db2181a27dcc3f036a13ea11fc23f03d5317e62f84c5097639d262fcf4b097a39da61fcc3f0ab317642ac4c51945a4aec4f24c3f836e1fb2586c5f70af928a6816939493bb2c3451486d113b92c3636486cb13a513ae2758f6c956f17dc2bf4a9b9ee23c341348e3694230f5486d4a0987ba54e24bcce93122521062fe85c48c2717a41e4949c8387184c2e241c18382070c1c6482b879a59e2408c0e3208513ee204801f002e))) (q (ReplayFast.packedGroup 6 0xc18183050f7a16f43dd85c102aa1d8cb07865f0e76261c37481f927c231dc0ba845d0b02366478e805f15491ba63dd809d20062a4c61d8c37186a30e45dc85910dd135ee9b081949af308c4a764d778786528c97d4d75831e53126b5c5cb0786359e3688d4e9acb3fcc85e4d618cb241726afc81120e60fca6aec825023535662f18a549aaf143c0b485809aab1e0c3be86409aa717a497d4d4f87524a541f747fd8bce17243fe92a89a9b09441579027125a0a0a69dc3332849333e13c827f074533062fc871498c3139c8719138816f027c08580b72385314675e95ed0965312e359868b0c8130feb39837720cd29661d495ea94ab17243054a4b883a034c2584a478bee47aa522c68910f21c5c86590f50c6e421a520c7911d9a1e2a51ec6b5014a11f200bc0171ffd28e600b8f44946b005cafc4a31802e590a516c0171895288e00b944a9053005c4144a21802e519a503c0172ba11eb600b87ac82db005c0b649fb802e4e324f9c017199d27c600b94b093db005c9d440ef802e03ba4f5c0172905279600b940e93c3005c95849dd802e51424ebc01728c1274e00b926a939f005c9a849cb802e4aba4e4c017278d270600b9320937f005c99649bd802e41c205dc0170175161600b85849373005c87c499d802e43a2320c0170c8100ae00b802a8a7711f429d416380b204c40b1899c936b44b44e1423f808a08fa4d6c5cd262d26ae2e685e7139126863df87bb1a912676019917c933720144cbc35527d126563de85b70b821d9437786650a85263e37790050a85261e0018d7d1a9e09a46ce49818d0e08e4a764975800635f24b1c68d05561c624a9c0031afe35f410d8d3a87e7136c1f9494da10a3fcca094945802e0a2414280a1211d24f61eb8e4c92730e741c98302818b005c05e95f28173005c06280b892632c2c1b08b06925f575c5bc492d802e198c9a8492b802644ba494c0172bc24e323bac37907d91b4e92a8fed21791ade2c7939a8c8f0d941f8464589ca58c22e7c5cd132d13ee07b83df20d9007e1c7906c802f007c27d89810c8a005c3f7401f89f6007a014c3df247500961d48e40803f1fd400bc1b30352173c3238017036e2604014801f004a24a449c893101fe442449689a1079a59cc49e46478da606a40db89810b9a171c2e780170052007c012893901fe442432387bb202a17f435b860f11863fc44f646478052005c012801f035203fc88486468da706a42e78017036e2604014801f004a24e407f8d6522121b4c3ba89b5133a26ac37b8e868eeb18344618ff11ad6357a369c9a11aae26aa323c5cf0c8d048e1e981228c8f261c4ca894529c6254a31ec367213118ce27283cf2cf518ae1ea90388c07032c14145cf8b9e06cc0db89810c8a005c66081a9148a180c4618ff1122e005c014801f004a03fc8848a350c5628f44f990bd137918ae31589ab282627aa315c81124aa2672301c6470c19173e00b81b7130233046b345398bce3182205cc3f2479048e1b38838802f06dc4c0840b0c8a005cb0b812309a206cc0d48539118a3fe4279899b0b9e585c36986330c56180c4ba893c8c571dd44954603875e4aec9268a228a7318346a685e9135910363aa963e8817102c09181b7130214e46b085e109a224ba205c1b726fe048a203cf592cb6383200bc1b3081614e42ee9015002e009406c81a9282a06dc4c0812309fe1914315863d080e103430185970eca1502205c40b0a72177480a85e1024613440db892f1301102e0d481b3024613440db89810c8a263c2c4860f118a3fe44a6892b081624f24a6c9631299263e2ee862b0c7a101c20685410a8605543b249638c1e23147fc840b14b226e43748a38881717742058407081a17341d7963f0f8e1d3c36094070a9124d62e6963e925f25344c39675131d22f61fe8f131c1608947ab479f87fa092a3bac0e313ad19be859896304324b3a31cc0e1267d102643b858f24cd048e4a681230816101c20485558bbe12c2204c1b30c72261c20481b713021914091840b080e57dc36085391ac219bc2f085890aaa18ac00f863d004a17fc07f85970eea1d8c5238a59147a26f43aa84db01c63aa2204c409003e101c23184650d5a1cf23bac5550eea277451c477589b6183c46188c51fe23fe440889b90b9a0ebc3e346e987a24c32337c1a90c0518e6091871b0c7218ac20584070dce57da2e7c5e713c1155649589dd1279048e31c862b0b9e1ba42aa81231ef5173e0db89810c8a15543158409002e101c2e7846508ce162435681e91e1e19bc703822507fa3d4a2e7c0170366007c3cf85ce8e3b0a84196466f917a179c4e54647938224c42708a208c674cf430583d1118a29647fc8c508b9f00a431c862b0dda1cea2aac1b70cde260229cc1b71302173c29c866f1b2d14e60db89810b9e18cc29c85b70816101c2588409003e101c2aa84650d5a4642319c5b70c7218ac37393190c8d173e31c862b0e3a1b9c3ba840b080e18e4315871d0dce16dc25b80af036e18cc2688539130210349a784f50102173c0d481811aca150c49a85c90c1a230c4648ff11042047451a45cf8b9e0e841cd802905691c7638e801f004a13f4503471d87420e6c01482b50c66134429c87bb0e6e36742aa84fd137e1c744e7892f14b2394c4f849cf93ca274c4e7847113cf0f3c37c80e524a1) (q (ReplayFast.packedGroup 6 0xd4c4378973077e406c4c5486f93460f0c9d7886b1fe2280a179c1ab021227fc0dd82f3130a0d4c1f8886b122e256c6c08990877b19541a9896d02fa266450689df190621bc3ff883b119a0ef408489ff002a072c0e280230772505418580d90e9e1ebc3b987711492295c28389851366166c0dd499992da0ea41de883b02fa19541a981cb038a26644e893f307e22804435886d10de245c7fc87ff07720c2c3a794bf0f861ecc2e686c114161a5c02f84f703561cec4d186f10fc64b64507499992da0ea432a835310760ef40e581c52cde21b44378ff90ffe252c1dc830b0e9e52fc3e187af0b9a2afc3b8897d0fc62642466c62d0c7e072c0e288cc877b20ec316863f039607141de88cd8ec62332120c4650482118a440c3b92cad0ef64b6883b021200540e581c50046220402f83b9282a0c2c06c874f0b121064a44902913160ef44b3c5cd2999220641d81cb038a2204466c3b90615220641d865505ea17542c4817d021218ec31a8015004622044a588cd0b7e14aca0a80d909e257dc9a29426919b05f4013801d02f618d431f87910212085c0e38015038a008c2a189b3266a0364af78a9b12ce02d47198e21119a39124c2c7bb07c640a2440c5d50c6a071c0e4801d004e18fc0e581c50bee141c440931e92db27fc4af4881a66a291c2bf878d068643f241dc17d0caa27fc1b7417d93fe257c32a836902fa20ec4a58881039204241ed81cb0f760e8c4ff862d003a18fc0e280230356061c3b287f50202389c19b94170e5e25545218f94910319541b4817d13fe210e0d587ee907719541b4817d07b60d4c0e381c90396489c158819b0de20d443b687d507e221ac48b883b078a264241dc7cd132105f61a9862d0c7e20ec0be876510860f0c1f4886b13aa27fc084817d0c5a18fc3b2884307860fa44358ff1037600540118881030203640c390290b82368430d91b113f922061e1941d13f20f0ca0e81c5146e1d5c5219008908707240e581c51332267c4db875707e2368443683a31ff2061c52190c690770d4c1de83dd07b227349d7886b1fe225044c8941312a120d613088628cab27fc4af95e72a9a085c0e381c501361ab422c844d08be24944c28d85038a0d6c1b0896d1076195478788351e1920ee7b18f61106b137442146558caa00fc0de883510761c5c4409161233e138c7b5496d838e3ce426e896c9b0b3d3c7a88f091e6a53747a94d838bd20ebcb3f49ff87ea27fa3e9c6f901ce1f4a6c0d23d12f927de3ab89f69afb13cca0f49ff9afa25546be862d0c7e27fc3b28da09afb27fc1ca83fd1af935fe3b88a0c9afb072c0e2830302aa524a66cc7d10e3e1832505ca0d0d96282a521ce4304d23c624ffc1c903960fee1fd83a293fb27f44ff8759148527f63ab875513f930ee78c8f41043638424ddcf091c02086c79a493f927e26ea61bc6e52c3530ce1aa83f0980b038ca3d4a3b87860f144dd493f927e507451d4a03a83a280a5f7c86b0b3e44fa5e1c5cd2c912b862fa8d7692ab25543ab898a93c750641f849d587863fc4a0e89d4939b0f741ed83d913c626644e680e129492afe4c286cb13152a4e1ec8251056a0eec1d182c5058e353405f80d100552a2e26a926c94a71c2424149d38d0a24124d6c1f92131261e27f8451096d186630c84e509b229aa30cca7309b62e522e3c6050b8e477c5c445c789b2137c5c0448b856a273c157415184a2171c7f481e3091605441ea90110096274c4f889870c31171e24580d714a6122c14083090cbe261c1ea815104a2404437286b30b8d261e24583d504a20ec471c81512052404466389c90b8f03444e9448b82a240341ea900b04a20ec48148a5320223cb480c82830d8207845498a231bfa036c07989f31876261c2c4861b18661f9437087370916017c5458ae12a362afa245c48b0bd2171c99e860b06ee0f441e488c5247233622e3c5c70319122e4d6848b185a3014aff8bf4891717345e185cd0f6e2fdc5f68beb0bce26ac26d83f308e20df446291f511263fe4a0a848b0f82145c5f74bc3a62e2f0c609835d09b63d4a4d6ca91150226b45474c3382a24034128901907aa2a4c6fe8c37231618bc79683b10506198c5298c32986f3cb461b862a9877078433183d51e0a18ac359868113d92af627284db181d2aee08d88250c19261e1ea83b104a20a0c80c81e102a2402c5498a23201a37f40798e31130d2a9655e84d31575261e0a883d50762094414181e1203240345498dfd2016288c0798f2d14a6261c8d0846b0e6e2a924c3c15107aa0ec48148251050607848089019201a2a4c6fe89f31e5a198c3158f3d13e2261a549cf2d152630de359872f0762294c79682510506198c619d3cf0dc92a9630e93cf09fd2a4e88480750c55294e128815107620f540c09495074522f645e8a53044e51ca529cdf504563c224c3c3d515ce327c58d415187620e7c0018303074205440c082828b6f1904625868108c505460db83b1073e000c18181810f761fac1d8839f00060c0c0a883b1073e000c181814b07620e7c00183050f7a16dca0a87628dd30ad452989f28b6f0f541d881b3073e000c18283a10b8616dc31686652c1e1d8432f8987096e06a4549942100560274056824505561ba2549c00307421eec801824b152630ec6198c3718722ee42f384e12582554c46146e9873e) (ReplayFast.packedGroup 6 0xc624fbc5cd24a648f24f9c3c507524eac2e683ed0f421e9c923963493cb183c30685e70bd2164460d46f9879e136c37c90a893c3172c29c49d187fa05424e5c3a72c652726127952a9383154c2a78ee8937f095c05649bd872e40aa4d8c873112e21ac48b83c50bce173466c89d4935303dc15949918ef233224c5c6c9143926167748eef0a9e3baa3a6c74d21f616cc2df84b523b9197e32f86b5004d005600a8c4a92db00546aa45b7802a16da4a8c0151525251600a89448173005405c40c5802a0312494c0151251005e00a80169297005451c493f802a28c2499c0152c5520a600a88288f5b0054a164653802a1eb2320c0151b1505b600a816c8c7f00544fd4635802a27ca316c01513c9161600a89e08a3b00544e541cb802a27220e4c0151381071e00a89be838b00544de40bb802a02ea015c0150b09009e00a864080470054015401d80ca458a00ac51d004e085c4ff81c5038e005400e896d013a4a0c1ba86350c5a45a4500863f039626141dc802303020c2c4a887628047005400e8027042e25b404e898b0c6a14740e281c7250645a40e489ff06ea3fa450089530ca618b431f80230356281ca0a83d90ec6252c61d893f1265262e28e8027042e27fc0e38015003a25b404e837512a6194c0e481bb07724fba4c2c51d004e085c4ff83750ca6186c3f783b9135125b628e8027042e27fc1ba83b90a3a009c10b81c913fe0dd432981b512bf3b343f746538a3a27fc013821706e51476013851d06ca25b228ec015003a009c10b8db5013a04240e381c50cde18d4316844d08b21abc39887390e6a3c247ac8f531eb63d3c28e84bb0ca525460e281c91fd20054011941501b235f42df89b2928f1be46a8493b9ef23c3c10e8f388a3b009c0e381c51e1a3cdc10c8f508293147401d81488c770e94b194027838a07244a3802707760a0cb0d8603127618ec39a954d07fa06ec4c287ee928317dc834493b836e257c4a0893b128e009c1dd89512c361b043f1898b13623fbc4c849b1ab1a433c2e989f69283251c01381c9039607147f483b70d8227441a983691ba60c2c3a781ab1baa30dc1f8894110d621b448b8ff9219e26c261bcc37128d37563f1893a9ba7251c01381c9030240624e8c9470392009c80c818113a124ee4a380270c7624ea61bc36d12bd18ee31d862d0776035c61b493b928e009c0e481c507760a0a499c93b0eaa24ca6b2cd65210936e63658db89ba3136437b80e710ae570a6dcc4d90b9a3fea52bc7ef1bfe0dca51dc6d1143b174c6a74a1b8bd237024c8d4fd132128563658ffa936f038c2f989e293531eec1ee902892a3035c3708db8927f1f8c4a8893f143626dc52b95d315c124fe50a8a3b210a21ac7f8893f1ca625344d44a15943a394c50a4dcd8782372e3ab94cc9b8b17341f94dc38be6038c6914dc189ca59d26dfc5cd24ce4aa26dec3b71d9936ee923964a87030d841d49009218e0e0481e4db9839207141dd828a9b6f141c2ca85809b6b071c0e289ba9b6707649e44dafa7f21b048334dad849201141224dab867e0ce41d14da9838a00ac12b89b91e6608426d3c2c525b91bf603e8d88882f105c11286fc8ca71214a70871f1e6114fe29f909685af194c019934b05ae08949064da58cd21bfa0a4c1310291368e3f186ae90f700d443d4da1806a451a13ec27d04ee45ca465c013001e05ea28fc8cb22ae147a5f7c3c30c422fbcb284d9d87b24c9412882af040a36745494d9f9a5e12ca046c08d1e1d36761ec87bd0f7641b43df8251055e267451986df206136661b084929b2f52fc3cc96349a8b0e946a2427387ba09ca14ec3c7053935f62ed8d7c999f000c6674a4b8bbe292a6cac39729f520de03788369b23036c4e24d8980063c126c3c72d207d36160218e70948f16545234d578bfe355a529c3e114a518f61e9863c9b03196488c49eb873227aa51ec49d147908fe32e823e8f2b071c3ca4d7f8db65022169c3ab05a509a613495248faf1f5c3c641f1842e07c21c4c381071135161aa93289a870ee48ae4c4d989a4db2641c3c125ed31561cb961e984b0eacac14abf8cae38ba172c00305c92a6eb4191fa949f195ca7b42f180060bc2524c3531df927ae1d089ea94870b1c3a64a37a4c23b64b254a2589b6139462a4a0f8b9a2c62506c50b0a852286128958090af0f042cf85a30996215c450837b27e1124e249860a9417033c9994a0387c20e8a301c3bb0c05280631a862d0d5d0b861aa82bd05c127f62f290b693f3136ca1f49df85f60dba4ecc3d906a127562e68d4e93a3072c0e283b706052736ae68924936b05c491b49b194ae35fc9d949ad897a26d24d1c3691359267e1aa8999875250143e2497d8b9a25561d483611a8a21da32ac5cd124a0bce829964882fb1b04ac6402782fa18b431f876513fe257c179865502fa0bd417d8d4106d206d40d3874f06a6005400e80270046574c4aa89b113b2293c6a18a2492ab25541f6886d1ff2262c492c5cd297d20ee8218c2525b105f641d817d034e24924b9c59114a9256e7fc92e092ab0f0c1df89a2907725b40be865506a6252c4a08925074e4cdc4368ff907860d4c0da897d1316173480d94bf12e625541dc883a919b1734305486f8ee63b9a41dc1cb038a055418543bd852a3ce2179c92502fb19540be883b12da0ef44a582f302aa)))) (q (q (ReplayFast.packedGroup 6 0x1d461c385f507a20e941f7886b122e1f443e786771fe2410c4b389d5136225c43a8875b120d285e0a689b2942726c4a7e4907897e241a502c36d02a127a634789e893eb25b420049e9a0d210e44c9c0771c4d26361b3815092ff0f743bf848292ef1434a3a496f8a0e18042cb858092c31e1c529495d8f321f124a1c3c3203502960528022924f0eec065818c870f0e1c4bf48ada112133a3cdc5ff03920692304c25504a648ca170d01705c116be06080d3004514b6b2f84b0870f0e1c4c644218bba05bc0e481c50841100e71388f100ee02a431a8100870f100c1c34405886a0712201c52d128606a40d38961124e25bc1d485cd0f6e101420185e507e6230c46288cf11723fe44028385297e1e9c1f6452d8b9a1edc202840302fe17a445c886b14b217a43db85cd02fe100c20288b9118614b44938dc512dd14b60d989608a4310d44784387870e25fc4c685cd080a100c3dc85e723ea0df46db894303521e6c4b0448d8bba141c24644018392165c91b438788020e1c4c6448d8b2e15121c3c38712ed0ffe2f28cf4870f264c4bf8609091a25fc1c389430b9a0ffc43b8913112e06a46e28a1687ff14840d487b70b9a17f43dd8405080627d450c850702aa505450b80af0bca0fcc8fa83ff118a0df45098ff90a5a55b2290c521115a243c926837d0b5e17940d48a1692af0f8c3c394d6870f25fc6ea838706a60d6c4ae878707ba27a441c895693d305c44a1438795420e1c2f289e910da21cc7fc8897124a183c3a784e1143e4af451749e987520f9c2fe966f210a27a43c38a0493d32a4c3fa8a5313d137562e683612b9a21da6e9ca530fe925fe549897e9b6f1014201817f0bd247d26dac50f02d2052c90346098bd218226c5c3a92cdd35562f284c88f3717343db8405080647d41c290b48c1305fc20184050f6e173443288c511991006549897f080217344c6455d9a8206ea246c943034e249a200ca9312fe1004202848d0aba22bc4638f02891b26343db8a9312fe178c2028403091a1edc549897f080a100c0d4860b23ea2584462837d070e3fe43cd87c4891b250c0bf91f4870f17341d4838685e717341798876870f10142018493070a0e1c8fa43ff87fe100c2e584e10c121232290c3ff080a148266cc477004d332636080af209932860b9834c989717dc6db4c378aa64eca210c421263d2a4e0d58a9298370d6c80d4bd98e9e1f1c360931095bf1d5486b4a939526250a56ac611004d2b2e0aa8ffc955b0ea499b4a93836e2a4a550c3ff080a1d542e890d727292a4e4b083c3131a0ea40da892707de21ac7f8941d12dd27363b983c902c242c24afc3a90786594a2d7c5d10b5d14863aa85d10a4116be1ff840508061edc3aa92450b5d23c62ff927090af0ec4875452b8a5603940708c0e8a5732840718bd88a4f0604ac9815885f30764354824a84cf03941e084db0bca215c85b83f306f64b0c461425d8c6a0692105c1ab077206a44af81ab0a56017c17c82670a4e50541dc81a902aa177412e874f04162dcc2e68dc5118a3fe4b1f8b2284170ee42ee8155282a149c12e82bf0ebe1d8405183a1035606a41ed80d1287a28b4908802304160d443c287ee90fb50540aa83b917e609dc181425d81460f6c15f830b009609dc75e816d1526152490886270b72008c12e80fb034914ae17c81a70352299a192d2e506150be629381a705f2297413381ab034e149c17c832507720554a0a83a907b614ac3a789251226225c6e28b0e8a5702bc15f92a106160d4c0e682f104ee0fc4126935f16050be61339415034e0ee40d5815506ca0fc4436887310923fe444b83db057e0be453885cd124a59243a78a6f25420c2c2ff94cf0a0e000c178804b014255b413b80d885f30ea405783db057e017c6e289250e9e4a8418581cd05e2093413b826b164d099e47881550a5606ac0d382f910fa099c9e7836507e221cc5c58b97112e172c1f948f18a4e2c62133d41502aa149c15f83b917960d4c43e81ab034e0be4133852b015e0fc44358871122e208447889cd0232295e26d8b96939b036c08794cf139923c608e811309b6036c71394cf1a364ab4689487d834e29d2298cad509a62b6217cc05f15bd099e1ed819b14ae0ccca0a8aad02da0afc0aa83b900960c2c3b0875f04ce0abc1d0916705f2067c55084d1004e0acc23e86810a6214da133c2bf02aa0ee4a0a8aad02da012c18580d1033e06a40d585dd12be20f412e887d0d7a099c4784aada82a0ee40d481ab0146257a550ca5706a605c44e6852a94af149ca0a82bf07722fcc02480bf02d90be63a382f8939b59345d4452b83522df2293d41502aa0afc1dc8369108e0c0c00193ef0146306c0b6921085f303040b642678e9e50540d383b9035206ac0aa85dd057e141c285852b0a4e306c5e5835305f2099c02f8aa1139a017c52b858f17512a8602f8a570b1e2dda52bc05f015e295c06d8101261644448a5426794e23c1c7c28aad1e222a845658acd04ce178c2e696030c15306e15f8369108e4a640114aad94ea173449294cd12260f0444b964915592a4e15f92a106160da490c4a3984a20e441628285204e012c0114a318bba07142a448c1918224c250ec333066a4c0a4f3c6f90b46279a4f7c9ef296528060ea94e48a73174c29c49ff86b60d5c5a649fb84323ce218cc2ab0142) (q (ReplayFast.packedGroup 6 0x40a69e780d72929405e470942f0a1a161a80ac0811fd940263c48694a007036c9855001a6061afa6aecd5d0c1d148e3aa852299df139426d84e119dd3ffe21391dd0cb61984a194ffd80065412644c73705110f3e1e283cf19113fee0b781c9137202b27b0c0bf1ec128ae2d9850f145509761ef825c9dd73bac2f28b989fdf0eec0c68159009e010c84e8f49138906761dd816902de06740cd81c9067a26e405f95109fdb183c7f2c82502393d2671095731e913f4e352907b04853f1e24a89c49f674c9c6bf4f97884659627c4c16f033607247c2c9b910313dc62e585cd17153d8e2ee8507077601dc08080a90b8a1ef400191070b2e10cc28e96549e9705bc0b489b91e953d8606881c89e9705a41dd81c902b202fc0c685b501593c0e1288f029e93473c0ac4f458c0a1fba7a0c0210a1e48ca798c0d103ae0a1a782c4db1de53c0e1dd94de999b48f46664de7817e379a77fc59117453bf62c88b8e9dd733dc5db8b8d16ba2e8c2708eea9def11f431b862f0f193bce2708b809ddf0ea4b194cdb89b6138466d4eeb992e1832774c35d24dd3b6694492e312793b4e378876d12793a4e53f89f7150139de21a84649cd326e41d14e4d8bca134c9604dbf8bca134c6df4e4585060a1c32b922c9c67072c1594e2f83fa091a710c01b001e056270fd23d16cd384624a84fe9c1b3c745d249d9840e27626ffc4f11bf310642cd846495272a4c1574de99afe009a116c3630459379e06880229bcb001c1c34a17aa4e337a44cc50b142d21367138cd502d909c61d384e50b9602d43668de5277a16a42488899100a21341384de5874e23144678849100a09c613883830c4109c605a86cd04e1378e37b911e9bbf0da40ea82bf1bbe4fba6f0c36903aa0afc7668ddf92724a64a8082530296008a363c69b0d8e1caa6eec6f71515266e1d2899a8e935004ac642eda2e61d241764ddb8c5247da6dcd5fb0745302e2f48c0a9a23173430690532575302e2f28c0a930f261c25a48078bd2201c6a9435989ae038c1ac46cf97520c6c6888a6f075206ac57c83c307de21ac7f8941d17211b0e2fa83c31316174c1d48d4f299a0fbc36786c310d63fc448b881125564b6433b873f117536be278859b2621239e2e8958c91771bec47388ba9a6317c41734d2d8f7a427a695c3bb01ae4f3c1d1921d05151fde0ea8fe8870f0e1c3fb48bb870e22ea311c3870c4523e61c388f8801b0e1c0064d1196ee06dc18d477b8d921dea663c6c909c63ecc393837b06ee4002374c3df0dc20edc1288cc71e5a38e451980d5039640443744d0fa086489408a435986b2410a67dc6e101ae4a7a67cc4630d1e509a675c74f0f8132fe0708119103a207c7f8889324964bea657c6f701ca3faa18dc31b174932b620c8462993b1b845e4c0d728d92e6e370946c85a73fe43db958d219e169c169431b97920c6c5378ba90b9a2ddc1d48c9d174e32b45a08b9109b6371446288cf1ff220146578b2b0c420fc41df8b6706c24e545aa820b173532be1dd8c7d2c662eaa656c5cd210a21cc44b83f3172132761d484e5193a2d045c885e5145e59fc8338b2b170a1b049fa4c9d97e22e4263ec25107be1eec3008a530e12523c1d190390e9245cc3c84c1f84a20eec1ef8cc71c72471c0e582b50dd2052c80882c10b8237e260ed3cd274a0da4a464c0181ae4cca5f8c6f704cd2f961e0824f27a64eba48fd46b123e49525ecc5e517212f561d78db8979306a418d4a419c722902589c3ad2cfd281626d89e686370c6c0dd48d197b21f12319c387075e0f442e6860d2152230c4628ff1122e3fe440893b32c7e1f1c39f86770c9a1b14468431b974a29bc18d863317522be42f485cd140a2e9c58984e51b82183459588c904a223bc93b86c10d924fe45c24a058bd217345d384e51b82183459588c51ff221dc5028b54926b07e450480db295518ce18d8a6f17522be45a0882b174d14e6a3e89390e9e0604ab587c086370c6c3f28baa863729bc18d85391a5a30743198d2b020a343a319c05f197e30743198cad04a20f544508cf90ba618e6aa98ed28c6731f460e4539863629bc29c863304a20f545f889352aa6230c31c493584a2179c60f863909ca230c46289171ff224d41bb83ad0f9e2f940a88367179124d696b8daf180118ce49a85cd0c6618e44618ff12826204464e46398b9a179c6e2860d09ca3442319cbd50c66307a29cc31b14de18e412883d5114232bc57c9553118614e46e28cea995f22841ea8251184233ecaa988c313c10c6e18d8ba498fb1b4c6874bf1984234c40828d12926b308465794e31a6118e65378ba915f22d04a408934863729bc31c83d517522be459583af126a554c18d839d16ce0ff49144935918637145c84639968229bc1e7863917522be42e6941301c24cf4416925f0f323fe449a4bc98ee22fc231ccc7d2b6e18e45e44dd98a3a28e26eac5f30dee039c85e9089151536de1d98ecd06ce18b40f1947c952704f45494cff86ea0d3267ac3c5074e3f9492a49b18b9a26c2627d24d20a625ca550c3c1216d2a4e03c817a945f1364b3a4a1f879a13640739672943321ac461890907da23343d3892493634aec8298d6c920f0f0cb0490bc8fa30afc1b48cfe8eb70ea491f8fe32cdd0b8e12883d9201a327c71c8a33040e1472116c1cf045a1e5c1718c4f2591) (ReplayFast.packedGroup 6 0x78c9ec44038f760944501431d878655020cec60503763d140ce86050b2e100a14ec7391e79067630281bb1ae23d14524831d128a2ac42b1819d0bfa177c06b84f31f6612cc20d896c833b3d146b885b5063a251455885630efa393c60f948d1492389c2fe87bb077606743b1862703c6441c00c8c3d08fa41cc2e28373030a506ca97419d9e8a35c42da831d128a1f5455885690eda393c60f948d1c4e54ec6da80db149206744f78373154a30f460e829d08b63cf452e429da10e2b6c53684670d2e0a7429887550f5623ec4808ff9112e249471c429d8c1e230c5338a6114ca0a7452e4c1da3ba109c184818120912ac67a28d710b6a0c744a2877d183e292471383bb0c0a328c55887631ac219940f19107187a01dc2344ab1928a1f5460f8db51c9e292471383bb13de0dcc5528c3d00ee2ac439c924f08d12ac6a9d8fff08c92a96a9d83bb146a441c4dc80a903c61afc4b64945983e36d47278a4907c617f43dd83bb282e1c1438087311a5606044718de70a1a30f40138c1d03c60dcc49c8fe8863b06748438f451ae216d43778ab31ec20c743b687870ad214841b78fa30f5e1f5447d89011f863fe444b8ab1124a183c25d8ad8863b1bbc5248e2707c617f43dd83bb14a6505cab98f490e0a1c043998731279e0c747d4834d069601d4078839d12890c76290836f291a3ebc7a38eed1f8a0c745524f618dde3d8c3c38f609ec714841b78fb49ec3389c2fe83bb14a6160c2c08d572a7610d46f38a2a9c9339245334f4ba85225b22dac19d1e8a18146b8908703760eec0b48f6102de29242da8e1785120a1c02789b88b6b29240b88f6102d24f3c70b85b511fe3fec7a58f630ada15aca0b87330e620a1c8ee804508cd3d8e37781710a420dbc5598fb49e970784a5995dc9c73182c2f28ac69c2f0eec844818c98df17a4ae04bc984aa0a22164c2c925b927fe35c9574833b18140ce81ba8a4331bc4ff44038bfa1eec28385dd0b8a4edc3fa8e17033623c420188991ec506761dd8f450bfa06741f185210f76141c2ee85c5276e18143fa8bc91c2e02a4200847d0f0e189ca14911925aa123270bca4907c60eec713879b1ec2094c1444bc99e8a29245e4819c996731bc1f849ff93fe2d7a290c6050376165c29042238bd21644604419d9c2e088cadc8cb3044656e40ce8cf71dfa58bc1f94e17844656e40ce8cf71e8a18140dd8e4f1dfa0fcc46788051e960fc20cecd7111424f3c11185891e8a18140dd8ca31e92385c713819d009e3002651c1bb07c61b849e780d70f761d1c0a58f891c4e38e42c1877d0f06400a637c9ff1fdd2ffe0b9816b00452f6e307860b07e613842f48bfe8447181411181ba8a4b328c0718bda8447088c2928cb318dd3fbe1b08b4a99670d845a88b531d322d6a637c5251e8a0f8c2fe87bb077635c45248cb3297a1e1ca6781710e021c1439887092ae63ea4637834d073a0c641444fa987760dd430f8de711c64eec28681d9004d187e1438289045e187a659c2230a4a35c43778f4506de32cca0b87330e62385c7828fa91f61385ea0b87330bfa294c2ef80d7279e3fbc7a481691c4d32ce6598f052c6132ce3c1877d07c61eec06b93cf114232cc7a482531c4e1e6c2b680431c2d400e814944114593d2e1ad8b6d16ca2d8c74cc3a90bca313a727c3e30bfa0eeca5e8787299e37840b88cb581e240fa292cd711e8a29246da83e30bfa0eec29294170e021c1465a8d2b85120a1c12981e303c2009c0e489b90f36143497a45259e8a35c452483e30faa149465ac0af017e035c068879b01b63c1498545258f061df43dd83bb288225b451682550a4932ce81e8d2a84473d1411185fd07761814659835313fe2d7ca5e8787299e31bc0b8834d0fea0e7418c8a49051132ce1118cb30dde18143fa8f4507c632d405780bf01ae034466d90030f3532d67a28a4907c60eec8138cb5279e336c30788c70ffe1ebc3b694170e663ebc144828706de0dd41ce822f2b1132d67a48e27299e3d2c1b780431c9e3a640858e1a9967448465a8755196514e636487268447088c67b8f450c0a336c30788c51ff242a41a989570fea29245be8b5f06ba2c2c0ea85391fd142a61118cdb0c1e231c3ff88c311363d146b88c1f16fa2dcc5b88b751672179407287552a9251e43d74a498db21b7c4b687b38e5e505a111cdb51e8a0f8c2fe87bb077618142ef80d7279e1d1c7c48e2704ba036c71c87f50dc241c4a5983a3285209344dc8c3d00ea1ecc4b681e31492088c8544a4986a6583c5248b0a8f67161c2c185bf28d1088e46387ff118a3fe4461884f16fa2dcc5ba8b391616493426d875506ee35743d98223052d42a62fe860f09a212d425985bf083625b42c3509f809e0632791ca89255229fa566cf2314d12b261dd83a32852094438c4ab195922b349548ab08a4336d4a0a8f610a42379a7a1c5b31e85425e35f80269ec717fc03b819b276e17742cb8f63228203e412e81c51b6a401698f90050919423e5448a83272a2a3a844cf610375421e2c88a6ca0e71ab49d25071873a4f5a824c1e328fa47e281fc2bf06a140f637186db004d3e167c2802295b717342e48adaa0632284081502ba96e34bc2344e39a79e052c3a383bb00ee40ac4dc8e38a05b1b8c20d9452a0571d1c9e780d7077601dc4dc8ffd05161b8c36d8433004d))) (q (ReplayFast.packedGroup 6 0x14345214567862a1be422e819d191a0c5450087390df2111c39b8a3319ee1f9426883f50766024c04c8bdb0b0606a42b38efd1dfe357cae44bdb97b652cc0c08ca297b733dc37787fd0446230c7f890fd0ace584c87d47fd8bfe1ff237cc19d140233dc18a87390fca1344646879f04924f348ee906308d2162430788c3118a245c7fc81a90df12f4e10a857e9403181427f83148ffb05a44dc912e862f3f4c3cf4315833a32343029121062e0c523d8c34d06960b140ff89008ef717f41fa83b30f3e09249e681d911ee2ac410190f6862f0ecc06b89c508ae0264259844b0dc20c5c292c7eb1c7244aa18bc31707ea271422b8093013212cc4808abf0a1e43b43f585fd15624f3c83b8586862f11243d84315a24206741fa8c8d07660c543f286ad0a4a0c5c3bd856d0126369c3fe87810f12147414495310e751ff61a6834b046254523bdc435089615ae6d389c4862f0ecc2b5817302d615b46d380991372406429383171949149689083150d5a06743f28589191a0ecc29281a90ace1dec05781810f6215b40498de7018e020467b8f051ffe400c86347b1889658723bdc589138a112c04980990ef620a412990188ef733dc51585870bc2182c78288c51ffe43ec7fc8d631602279c3b892e117e9159e67b876d140243ec2708b8d262e591c6454525a242067418a86ad0ad615b43f28589191a024c0ad8cf7076606a483b8579018e3c147ff8bd31ac62c044f393170ffa2fd218ac525062a369c0ff8173012601fe21a807e862b149405791210b1232340ce856719de405418a456195d6038c59e4315830206240d480d1062a18142c483f507661fac2b0856d0d4a1aac3bd81d525f11dee67b8bdb118e1ffc4628ff911261a5c67785fd015e3ecc2c385c50eda25b42378a3d04aa0a148ff87ab0f6239d43bd92e10eb20d5c668477b97be1dec5ad45618bfa15842b488e31279159e2929121191a159c0ce456dac521e7a2b3c56d0ad6159c18a858907ea0ecc0d481891e9a024c2bc907922593d360ad82170766153430287eb127a1bc486680790492090c34b81d519de1bbc67b860f17a6232446388ef0ffe45143ac8fc91e9a411c6e451458e522d62866d07911ee0e8c13b82428a4b4484646819d062a18141d989c50896024c04c8525219a1fac895c5fd0f0e161c0918a2aa19b0ecc2b6816b1f2e47c47fd82891fd21b92292d121033a271404c809308c2112c2c483f5191a0ecc89581a919de183c46488ef118a3fe430287eb19ee17f447b824503aa07643778a2b0b0e454c4b6825505121b042928ea59d4a3a42292c52b0a4a43347a987a50e5544ae890819d138a1184646856d138a024c1d981a920ee15e406386ef19de364a890c19d191a448489586e12a8a0fd41d980d7138a0a1c144914504620e7471c8346a28b1b84aa28a330fca0fd41d989c529660a1c144929f047e0e7412982930f36024c56493cf14561a2483b8580a27f4774231513b85060a2469691dd1ec144ae0ce912119ee1f940d48f0504463ddc4618ff121f9448689580d7224144de21a81ff00fd4486895819d07ea27140498099120243b489086191eed448677e95c909b64482897d5ab196215f2896d4291e8144ae6778f771dfa33bc0ce81a92b9244860718e7e9b4f379c0c08ccd82d6369a65cc57f196f17f43f54c8581ae2712521c78114852f8e55f91788df33ffc6b189e716024b8437c8ccc97a7183c4628ff917a6358c5f1887718312f7e65c8c85196e20ac5ef5111931e1512687d5c91dfa3bfc0718d0ea21743fc2c151078b06143487f50fd9dfe57244088efca1f73ffc4039647160143e62fe88f720c656d287bcfb30b0d326e7888f3b043a3e0a5eecbdd01c2326a5eecc1301ca2f7287ac62703d543b601080132ae61e6a874ce091eaa087c79d50e7ac223d4a872cf551f06088479d50dd874632c4ad08580a1b71ef481e8a32a1af01d40358248a1a709441d9927b2099431e08a8821119218341f985e7173142ce5ae87df16953f1e5828b1b0df22c3a4a2c283050e0e847e38944991b0ff40ce4bd397a6184c64650b187aa09441d9904d1fd212e437245258a5614947538807182142be9178286a1530754a3e9018a113418c8858582a0532c044038b48a00703840728af49ac717a46b18d529fff2cfc59a8b490ffa2d1a7fdc255004611ec6524e758a562dacad48e749fdf2c144038ae69fd30a2433182829f8b34b481e4dbfaaae40f2658c5c12ace0e8a652c0231bce02b264dc0e3194932662e685cb1931321e64d8ca5196236fc6434fb38a1a559c7d4d429004d3e5e0b589b91b553e26354957a9f0b10a42644f6381ce31ba7b0c737260e14727a4c463008e11aa6c4c2b31b121cea727c5b327c938e60b9816b120135563c1877d0a3a0edc0ea86ad050a511c12a896c9a570954a4d4ca3876e4fb260ec68f0d0611aa558c7d5156130263b08f9697d3141c2be807b22812f3e60493951821088e111860e95a71d54a664ad19fc64212558cd7f12d913262f2847109a61322524c0db149223c2552c787069929262148d5492c317f44b049e797c22fa44f38bce84470fcc111860c9407109406a84b293fb0ea44fe49ef8a1a40f24a2c4a30b8924067c280c3004523ee47d84d909a62b4a47dcad709be2b422dac5e90bca2a1a298c51d004e) (q (ReplayFast.packedGroup 6 0x622188c6af0503195ca37422388661a0c2c14189833a088c3f280c7076606241408f050dc2035c79084b308ae110422c8d630b050a060c484e109b6271406b8b8083131e7c111819d07ea0ff406383b3194632dc0c48cfb0bbe4f3c06b86e11a4a405425a807129590626063819d07fa088c3cf83f5194632dc04089fb0a4a02bc0c48181050216247f64281818e1cf403880af010206743f283b30a6216f47bb8d0f062211640468281011a118c13b8d2f23ba0e8ca0d848c8a63160c81a857f0e621a9c35087350b7e17049f587ac8a4b031c0ce83fd04461e7c1fa8ca3196e27ec3f283b30a4a16242cb844b08c233dc04680451c6201bc2f0860f1186245c39786df0db249e46678c4505d60b0c89985311d4a1a545ee876d247a4eccb238bd08bc3023400182891ac61cec1ce8ac92b96364a292c0c7033a0ff4111879f07ea328c65b89fb0fca0ecc7e485b10bc2349403885250b053f2681a86a70d42113439a85830afe28cc14485b30b7e09543d64cb79e4239c439a80450119328e1d989c51ea6439c5e48f790d4e1a8439a88d3041e28cc521885729a927ee2ff94cf034a27ec0b7820d21cd1e7e0ce8ca3044512268b6879e844718643028fc9200206741fa83fd018e0ecc4fd82230bbe4f3c06b8d251b0a32dc03890151eee160c2b58fe50eda3bf4ae484891dfd40562cb845708c2565c259904701193f962c1857f156216fc20d86e32bed088e30280c7033a0ff41fa90011f9227ec80a80af0e7a1fac0408fed0b1217f4040856b19ee3f94111501587fa0fd480a87eaa08f5254667501593f60ecc80a904708c20234718806f1ef23d4c110c2211e71411e2fe9035089a51542bf92710d5e16cc5279597031940d60468e3100e215ac89f50158bfa39c49e58f21008a52f48b5808c93f717fca6781a5284a39c40228f0f13f63d4a804c357161140060ce83fd018e27147e480d70c0a33bc7a990e717923de4343908b041e189c3898fef8fd63f4e2fe94bc9f9306740638a25035220927e3c46b08ca196c8684f21a3e63c847384f898a1a4e227a6d455149e1aba798d1dd2c7939d60d4819c9c2f18a481a4d6385121cec12a96849a07456ca64827d0b0532e6a6794cb0f35328e3f280c7141e3f1a645c7d50b052f261158e06904b283c7f741158c1e209408a49e78a1a1e322a2c7eb215e07547d985872b423d2a063c0c7062b067417cc1a90205031e18a82f9018e165c049809911322402063c2f9062a06741fa83b3018e151404980990d5a369c2ee818d038a053470b82531ff61cbc36f8d2d0506009c1188995886640222a2c0c705f20c54283819d0766165c04980991b4e17740c6814d1c2e3fec99586e48a771e1c3f540c785f20c540ce8c8d13ce165c1fa83b301261ab429d85b10b7616f42ff80c721123e2412281d50a8a06046454545831a12346f3874525b9031e04c80930af241dc83c80c7031a4c7c1d1841f04ee1514122453b8fca141c29d858124e217745e4453b87ea024c1d985dd035215e483b90790042031c246931f2852265429d4c8b838a2f8e12980ac97931a3c220953f0a81150e02380430a85279e17c8315033a32343028597131f1fac4f383b307ea1fac2fe856b0a0e43e43dd8bc90302141c2be83b30a0e17742468de7018e263a5e4c44d088209140ea81d904ee06041d187450a8d279e2fe856b0766141c2ee818d029a595470b47b1876610cc2bd893d17c61e7e5e487128ad701b40389270862f0a1cad190ae85f306741fa8c8d0c0a0c5c2b58bdb0dc20be4aa28e390f621e2452193f88ad70c5c302819d191a0c542b584f30f3d25166a989e725c230445028c2c8f3f321418b456b8a0e0fd41d980d70b2e4af44e287eb0bfa43e44a2824903aa11146c0857c862f0c540ce83f5191a0ecc302831719160be42cb86ad0f3e092400181d7040207fc7cb856b0e6e1ccc5218d2d22e640040134c8b89fe271447891371b4d2fd6100869491e305cc6d34317862a06741fa8c8d076618142cb831717ea1f9417c86ad0f3e09249e6800320c611ac268854524e2160c47885e10a4b1db46458c990c1a230c48b85249917322440380e10b9a172c92f8d0299132c043feca0515e915168318507042a01e42be907b0ffa16c431890770eca15125fac3f5076613fc2b389c49457418c21f82488acf165c28387eb0f7617f487c824904861aac0ea827707461d142b39271228210fc96a85468acf141c0c0833d0a8e10fc2be452595d64ecc5a44315833a0ecc30283150ace28ac5fa80d7279e010c27984470a492fd65158567062a06741fa8c8d0c0a13cc5edc7eb0bfa52f43c38bdb17bf38e43d84bdb83ae5514b3e916c9457159c18a819d0c0a28ac279845d088e024c04c890103524f3c287907719710c5e00781d7062d28ae2b3831509e632340ce86051456110c22d87eb17b61dea515c605033a159c18a8c8d01ae13cc1d987eb0bfa28ac0ea90a9279a293c4a2850d0ec528ae9e785fd07ea0ecc710831711ee075c0ec824914562ac4222857c97b706a49e7913120ee445403c92a28acf0c540ce8c8d0c0a159c1fa83b317b6117404980991b4e13fc39b913b050e0e744dc823102d60d1a5edc3f5076613fc39b873905f228cc7988249040207fc7cb8da71912290e1ce8255069628063c080268df3) (ReplayFast.packedGroup 6 0x8fe119860502961fac0ce83f507fa031c2fe823e84ef2ad443b8ae2847f3cf4a2a86af0cba293c32c8ab3187508ce063814b14b9080ead08e6882cb379c0c092dc82970c540b2819d0c0a052c1e9836b0406026429d8bde840705940a5819d06d60f4c3028bda8297080c0b2819d0c0a026404989010a1e0fd487693cf029641dc0a687eb0bfa1bbc6098ab126b6161a101c165033a181411f87eb07ea0ff483183b30bfa511447b877b04061aac11987b10a6108fe0b2819d0c0a0ff4121824903b21a943f583b3156224f406b848882cb39d4081819d076605941b583d30c0a151404c80931b4e0b1411f823105060e741d08f970a760d2a11fc3b306d60f4c0498da70ace0c5c0ec81d5047e09dc38a8995004d0b16162942884ef0ecc3c3827723e218bc6b945678f0255922a2c19d0766059430285450402159c7f787b193ca1c4a2b3c1ff04020ecc1b583d3000607640eb8f97148626741d18027058b0b147fd4545833a0ecc0b2836b0c0a092435287eb04ef17f4a5e8787091223c41a641659cea040c64680c70c0a09dc2a28165046208e4a8e86250c5e13fc47d86e5221a29ca2a2c0c711f6181427f8277191a15142cb8461048a07543778ab31efd15160ce80c7191a181427f88fb04ee263c65142778f6218143f58605033a0fd483184ff076617f447b94450036080c2b381d90466151413b89508acf06742fe87bb1cea18141fa80c70b6a32341d9824b1c8a1a5c35581810ace1f5cafa90168f63323412486a50d2e090c0ea81d91cea1ec400180c70c0a16d43f587d7833a0ecc1fa8fb3018e23ec2fe92430c1a231c3ff8cab127a1db43be8a2b0fae421c55987aa9957238c2444a2b867a3d2a3d8c19d07ea18143f5819d191a090c21a8249089228ac1d981d90d4a07547d981d70006031c47d860509fe39d42fe87b10b0225b46c08ffb004228c4651d0871eed1ec62fe8435076643343d8432d84a2081c86d832c99433a040878e08990f10742334c1388361b8c0ec86ab0cd504563c087890229279e4f38582980f088c3574bed8bca49b25f0d02f0d12453a5eecb63247a2e62564ce651d06087473949fb9e7208747bc49e584aa525a4cec3d31a592546233846b0b2e4daa085ce05021638da264ce831c16042c71e420d840a08341d1432b84a255a4128903703f618fcaab890084fb17f43ea8586818f031c12886050656132413e93f889930674063825107660f542648d2d07fa05440d488252b4e254415581f929f2434a4a8c19d018e132412883b307aa34b4412899d035218ac39787330e62072c82682850cd24b1a412c3d5076644245088d4d040a369a2b6ca11040a2542264c19d018e0cac1ea825107660ff40a88e75104a442431594f901b6569c85288ff209a0a0c8698ccf046608c48fe95a1133a1cdc26485830b2e15b2264cf0513ca10a426489fb1ee2357a4fdceb50b2e3baa264d5d507e6230c48b889b0992301c9248bea93cb27945cc83d118de17342e58cf093cb2f846098c1113ee2fb24cec32b0a5120de2e5939c904b39d4063819d07fa054419582510766181441288372b4e4294165862920661cbc398904d050a435486b81ea906f18140ce80c706561bc478283fd02a20f5412883b314221fac39787330e061cc48268285106e3d4c7bc8f71179242cc804894584a207ec6d98de72aae2672412c5c10e0e1faa2e0c3d504a20ecc8b383a30e1e1cbc519432b833a031c2fe832b0b8252f438685e187aa09441d98d2d207a4fe22e0c32b033a1eec06383d504a20ecc1fe815108064f3c09c8009257a149a195c19d0bfa031c1ea82510766100c1958525a97a1e1c69682c50c7e3fa41fe8de7040a32821a3c2ab06990cae0ce83b3018e100c3f285fd0f760f5412883fd02a232c473a82f9214a0b2cad086290c6e24f437288e320990be688488e3216109f637087ea841b0b1c1038dd883131bcc59e411586563ea2063c525033a0ff40c480c70766170439c82f9022a141c2cb85dd041a114c692931f0a8201bc8f1866e841b4edc2ee85970e6e28cc39c83fd07660a7445e915b299220948158d03282904560ce85c1031213cc67b87370fca14941fa83fd09a2031c1d9820d13ca230c4628ff1122e3fe42f0827d010211742238f210b061db48c390fd068e31141ce894505122bac05793b317ba045213ec7e509a233dc4f288c31fe223147fc873714661ce41fa83fd07660a7445e8ac904fa1bbc8f182bf285e048a13eccf713ca230c7f890fd118a3fe448b89fb0eda1a4413e9173148641244a28aeb2766321c65549fba1fa20e44fd4ac9a1fa05cc19c8f972a0227ee4a28ffe8bc313442798cf713ca230c48b85e1205248f48018b36841b1cdc2ff94cf034a05bc790820d053917063028189018e13fc2e08507147e4af42ed91e313f61fac420c7bb108127ee27f8e11092e0a1a2e0c6050fd6062430284ff0a4a06741fe80c7076617f473a80d7279e17043c394bd09121a34340834d1b0a3cf22e0c5fd07ea0ff44fd8ed90b82117422385bc8b8317042fe85bd2992111479e49fba0ee3614a228e211e9a3cf2188d455062120964788173213e3e5a2f0c5e115d62cdc3cfc3c918dd178640381f115dd170622d8f3c8b7b160c2bf902d156114c66bf896d127914960c480c71cea13444124189862a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ae1ec82b3263608140e24ca5a7460bf43014ca3922e4ecc3b692d90de23fc4891815b2086036c41d83d9053e08140fc955326360dd41c98653199a02e40c685b30b623d0c2c3844b088604b23ebc3d90bba3fc448b955310760e4c12b8205038a1f5c0c64c99877e1882646c96d14a530fe477927697db29fc5cc4bd58dee2f52571d23510ed2abe513802290d3172c44b8869259925a65938b9712d22f720cecaaf16763dc40ce497989ca25e411e419d95c62abc0ce896f14d2201c5f64c3b875e313a5f6c1a915e52abe5718aaf17b713845664bd389a62cf2557cbd317da2abc05a8b470a8b172c2a24aaf97da2f4c571819d17b62aba5f6cbd315c6012c58e4bd38b9606745718bd3100e2fb496f8c1383522bfa5f6cbd30096172c40381a915d12f7e2c88b2897a72f4c53a8bdb9a2217a40d48a5a97a7012c52f4ae383660672563d2bb164d2b1657f92bb15d10ef67be83bd1cfd1af635e847c812b02540964ab5965e4aec5d94aab8d921b345984aa397a615f235ec6bd07452a8626f84e114e5083666d820c953f26e46524a998776377a54ac3b71bc129fe2e58d6c816f00bc05b49e589ca279245ec3fd117923ee67788fa85fb0bf47fe4a79876e41c2517c58b1ab123062f28a2e90fb0f9c4604857873a21f220bc3d310ad00ce019841686730ce4acc4a4f80961b3a08fc06b023d290e1289226945708d469d49a387b2268a508c07322fd09a63db826883e30a3c0f849fd8c92417a4f2c5e9187d16de35985b6931f0f0c6bd4971874250f24a8c3bf16d523de7f1923c833b06745c088f712a2067457983c30bca2cec5c590bd07523fc450c45318b9a0ea4249419d91ee25440ce84d30b96171c59e8af5172e14c459383a90bd22cf41e08a1912fa313c7f8891716a22e3c7ef815b12e22e649da8d97275525c62cb8507167a17f42c0857f0f0e35548318b63161e0dcca43495192a2069c0ce896f9702136c5344951833a134c27088f7034e012c5558ad90a622a8a4a2d2bb164523de0ce88f196e2134c5b948378d925632412c0cb28291f5e66680b88b83039c5cb45a98da62e020cec5a9033a17042f48c990c1a233c40288c51ff22cec5a383a91a221f1458e874f155a0d4c1d4897d2cde0d9459a8b3727b62c122e0c19d0b5217044b88b8a8b8316a40ce85cb2b86039c4b88b9683bf362c5cb419d83be2bcc0ef8aeb0b52077c57f8531033a2ba2298c3c10b81067657f819d15ea172c2f28d6d0a62231457b8ff901964b843d8d41515d91dee1d38aa08bc3179457a425584a6095423e45a99672077c5b88b7315e2172c2b3c3cd1ec505f67fc817c8a8b344495d86d10b5248c218acb7116fa344459141df83be2cec0ef856707822e047b889fd1715077e2a28315163a2cf40ef8b46862b15142b383c1062a2c9c5cb85c18da2275218ac5cb0bca35b44678805062916f64678805164e15ae1e0862088f717fca5e94cf0de211ea2b3cb7116fa2dcc2f28d11164615160d3819c8a770d6c91e8fe3074e23f2298d39520a6393223dc0db17d9102e2f3840a883f1dc45af43478b96207c410889311924b3218bc5cd1ddd0c561e090850c422cc2178cb9717024fcc593427793962e62106cac509a62b1a0efc5e51a21054623d96388297077c3358047048d031e128820c809709dc0a588a1033a09dc3f2814b018e012c0a881a9131a0f5453b95a714b6327ca9b820521aa434a0a8c3d5076609446968824809706740a589d1033a031c0a582770096036c3f281a9248629d453b8e9307a22b34637404b8fca0f5412883b32212284438187070e5e1704826828500960bc40a8404b84a20a1402589452b4a37f2140c5fd297a1e1c1a34277833a052c4e886050fd60a040ce814b0bfa52f438685e1050217f4a5e819d018e18140a58277062e16d428388fb2486183446188c51fe23fe420f83148a4b165c8a0441f8f760f541fe8935276e238c86943178fd60be60b8878712dd0a0630287eb050209dc0ce814b0766100c9e7813925790a060ce80c7029639d447d82770502296c534883714ed0a062fe87bb0a0e0ecc20185dd05f2210485289ff2b4224f213bc19d029627440ce814b07aa09441d986050fd617f420185250c0a1fac0ce83b30296031c8438e750b6a29ac56d860b118a3fe413b84d908062acc2fe87bb07aa0944658828101b6442450887d52b32161c8d0832b05f10a0656d860f118a3fe41408c6f06ee0f24188c7c51581052e0ce814b018e1f9473a8a61062229da18aca7f25c22a3a14ec29d21cd0c4652d82c58da629aa13cd2db04f10a067918a8e847f43bc7eb4233808e109a0a5c14b033a181411f86050fd608cc0ce83f507fa052c06385fd06220b142fe94550b2e1abc140841f0cb206042a34311953a2a5454c8a9f143e06a453c42c59e7a0b142cb856a846718140ce814b046608fe11f87ea84f3533c74e8cb8847f0ecc2fe8ed9297a1e1c34688d304221ec43898123001e43d2119c6050fd6052c11f8233018e421c0ce83f507fa0ecc2fe82c5086a01b4188845d08ae11843378315279e035cacb8ffd04f212ca18ac0c7047e052c0ce83fd07ea08cc2fe82c5187a421c21a806d23a20c4422e80c711f6488c73f43118bfa181418884ff01ae16f2188c5fd018e3ddc7f288fa858b38c48c883110cdd) (ReplayFast.packedGroup 6 0x2ee3dd83e1202209441db8d47250e03cc05d934d1441078e269856683c307543dd83b727de094c1ee82bf2852078c0f0862d02da505c65a8e268b8f0f743dd83b7057e0e8c129942906ce54046db8a35024601e484c44fd81ce337a0ffc2571a99023e065836903aa406449c82530ca6023c0ff92a2818f0afc1b4884702da4ec205fc0bf1a5a1b7c28e81cb29e102fe12883db0776409c51980bf018e0e8c15780fb14710e1e091863d125601e47288c2886fb081c3154277a482541c5e8419d812204b20afc86b1fe251945c0415d82ba057c0258b25033a0df45c4419d82ba09dc5b8815f00962c941d38a6912a206744b08b61171659bc43988971b8a2e020afcf7112a2057c2e3815d04ee2dc40ce81a715e617a41e195c30c1a036c46788050c422c946878cb7254e2d844f88c33169d057e0ce895107c217f40ae827716e2258438481a716c23dc45c58af3070e0d6c1d485e912fa263c80d849314322d3c0ad8b830b123fc49089271032e10d427e80db02be32e4159495b9fce2e024a8c15d171a057413b8b711ee22e2c47bc3a9078a179c9d589f3143221b448b8ff912ba58d23fdc257072617740c68cab01ea07122a2ca491c4d12464b087f488f723dcb374387877e0f0c5f5427784ee05745c481b300962c941becb8b11822e0213bc15d04ee06cc4b7431592b6231213bc1a90fca05745c6815d0366012c38d819d051e179c4b28af317162c943198a6884e3437c376415d92d22f6c13b896902ba0df418a83870922179453f88c3119e226c402847b0a8a09c44a886208a8b3264532449194d609c45ca438786fa25a413b815d0b960e1c2f28a7f118a224c0d48b7b14ce1b34a06438786fa25a453580b50a8a2e5a18ac37d04ee25a42e58315139629dc1388bb486fb25a413b804b02ba172c5978b271fc223147fc81a9193e2c8a178cb7314ce1fec5be427792d2012c1be82770fca2fb42f28a6b05e22dca13bc37d0b960c541c383a704ee17944e587d716dd0e1e18a837d12d2012c2e58b2116661dc4ae7431592d2012c4c4838706290df64b4815d0b960674a67896101b62aac1be82770bca29fc46488211396502c53b437d82e2012c1ef85cb14be2ccc59389e10f72179cae7847111861db444d84910a0222e41be963295570574a6780db033a25844b4804b1312299c5bf8b2313c202d49844989835205720afc2510176057c6fe4969834e0572478c3bf13151f5e1df90b6892317fc0d2858701b63e121c3c5e50bce338a0afc09b025905760ae838715e2057c0258a5b15d24fcc57f415f82ba057c57e838715e22bd457f85e508e70ea4b3f415f82be05740ce838715e22584577835b077e2bfc4b492970da22ba20afc15d070e2c0457f8af102be0c5a1c3c15d070e1f940d9804b14b62ba457f8afd016a137c2a2438782ba2c042f381b30096296c5748d6315fd077e3798af482bf134c57a415d83be23c43eb85cb154217a430688c911de20844628ff9112621240258ab5155635546b68d1124ee29d44c48b6d016a184c0af815d04de1244247811d08e600fc1c34d6d8bd218344618ff10096297c59090a1164d35567e986f10e4d32c60a3952d0565327e41b8b3091e3077c0d98d7083bf06743eb85e90fca25840ef804b17b62fb20efc7d7033a25843f285e912d22fb42698b97164e4aec48a880511e2077c5b148f18fca23c25f6c5cb0c1a0c54467880517da34441d3966f16d92fb65988d8b164125a60ce85fd14a61e0c3be8cb092bf0d645cb47d78c0a2fb40dd8bed0fae17a42e5895f16fe2ed49de88c51ff220dc5db495f8fae171c3eb89691186245c467880507a22fb44af8c9f254a355448b92a5164d35563108b7299470d4c14f8b20993f233c40283d1165e18845bd495f8fae2fb44b488c31fe2410c06d819d122e4b64378906d071e23147fc85cb0196409c3608c9f254a257a64fcbb32b1a2dea5f6c7d70bd2172c0d9804b154218345f688c5176a29dc59988930d9a02d46b64bed8fae06cc025819d0bd2172c302860d1186231427f8ff9122e1bac55a92a5155635541fe8fab21e62d8a4b4c5e90b96171c30647d792d21f5c9c7495f87a217a430688cf100a23147fc9399172e257c5b947d792d217a40ce87d716fe2fb45db83c31186231446783a91fe23fe4402966f032e4aec5b780db1b3a2cca3ebc19d12d2172c64f825f0fae17a43068d731946230a64fc9690b9635ec2698b2709a625a40ce85e9193e2e5c5b9875b16c535ee1e885e9033a18349cc88c3118a233c7fc88051ae6423418a895f166135ce1e885e90c1a233c40288c51ff24e6420f895f0ee22db24b4c1b312d135b695c8b9892d3012c2f4896914ee2edc5998d6389c234424b4c04b033a17a42e5896917b6344453a8d5f172d25a61e885cb14be2cc427089e12732230c46287711ff22c8443b8d63053d1f5e2698b9725761b441d78909135625a43eb8efc9ac70d9c58f4d598e0e52ea6aac3fd053d35361ec90ea9a770eec06590270dca343e1dd825101963fa2301c2510c05340e1ec83bb04a2032c8138fe91a5a14740e5944299f7054c0a68cf181e603d40114c9f87b20eec1288cb7193e180c0798003018d336e48492ba9973505490880b903f608241b98c5517e532de1ec83bb04a2032c49b8d2d1fd2122a658c51d126d)) (q (ReplayFast.packedGroup 6 0x2eda178c585296502d604780b106b202d45928b710fc62e341e2862110d6245c93f8b850bee21b47fc8b8b272a2e0c2ca8507278232aa05ac0b5164606d417840b5836a1f8c05a8b331662297c14789490d86262a05ac1b50fc622540da83c50c4221b47fc92bb14ea02d40d5895f15fd225653b93f3176d2096412886b2aa259bc53187d114c920967f88917276620ec3b881f914c91d4e4358ff128ca2e621f4cd3d16b50d6604780b10a2e0d645928b7116761f8c3a943598fc60fa458e8a61016a2d2459e835919690fa63f183e916fe299c59189c916e50fa63f1882507d22ccc52f894d131520960d587e3104a2ccc5748a5f282620c482a946b164d20963f18825074e2edc5708afe904b1f8c53b8a5b128e29aa411c35b10451d4e5c68cf51701145e0da808e83a73fc485e8b72811f02c45c3808f03a6145c5d781b314e220943f28bb11726017c5ab85d310ee242448b92490ea52096058808f03a6145c5d78b870ba606cc538805f16ae09441ea8afb0fca18e45d84517811e06a45c38b43011e02c457d851714e21f945d8941310624154a358b928a2f06cc04741d3811e074c5ab805f036629c20e9c08f170e2cb45d781b314e21d5c0e98911112a52645c943e98ba6145a047cb79170e02c40478a7100be2d5c1f48baf0ba625543ab93f315f6267c5968753817e2da21f4cb7901622e1c0478a7100be2d5c1b083a516860f041f4886d1ff256145d7408f96f2023c4128251175e174c1d4895b01ee13ec4ae86f117622e4c1e285f10ea60b9c91393e692b72de45d78afb0786340c3a94825811e2de459683a7175e174c95d8909122a2014b378b6907b2069c57d8955155a2d5c1a993e70772268c15f829f03f2459c5d8862d03ba1aa4122475396f22da43a9882513321d5c5ab408f834e2de45a183c115f6256c5968baf0ba625545ab808f104b2de43a9901b104a2e72047cb79019650540478b9d27ce406a4adcb7916860f0451d8bae926318b424146f586ca06ac57346e5967214e63698b7283130dd46a68372816702cc0c48b4885bf0d9458d426f88da1a14232415f96720d94582413392620d8c5dd40b38dee1bd45cc40b182be256c5d68b87175e1b2405886eb165a4aec488884b03660ff4538805f016a2d5c71f826f1eb2060416a8ec68163256c5d78b87175a057c5458a7100be2d5caa7890901622ec40d483f515f6538c5a182512aa502c64ad8b87175a2a2c5388baf0d92017c5ab954f122222542e980b1015e4ae45c940b192b6057c0d48afb07fa2e1c5d68a8b14e2138c5d786c900be2d5caa7891111de49dc58a87571042243c42d89091fe20eb41d987b70ba602c40598b4313c614e41908b690de23f4c5d240b3975e1d5c1d68251080642747f482bb039a1b9416f870b06ae557c5b440b182fe138c93b8ff1076625ec8268289168609340708cbf079a218c08d8191016602c40998de4951706cc0af4a698eae0d8c7ae49e3861e0d5c15e8abf05be0734857495b836e057a40ec1c516a5057e4ad815f16fa2ebc40e8cb7176606d453a8b8b0786278c59880b5295e2e5a4f1c1b514ea2e2c5d987bb172e37542f980e3168e278c806836116b520765d98b7d036a207234cc6990861207665b8a7517162db440e8b31016a474c5cb481d971629d4271881d17162d1c6ea8b96903b0eec5b683bf103a3fc4448d41d172d057e0af87f48a2f0f046b3415f92b6145c0da815e8f833fc485e8b9482bf1f045348cab07520f0c0af83ee90cb0eec20147c18f761f04539889116d60f7464f93f3165e174c1d483c312aa2d6415f900b168a35dca668ad30bde1d3c4328b9e9123327c1df85d307520d6cb37901b133221ac5cf874f0eae3fc45ac93ad10cb2b2c5d347c187524b5c48a8805210a1f044328a8b112232d60d58aea951723c49f9898b83562ba2448c7c1112223c60d58a5a912309441d492d7122a201493483f10de2557c6de887c90cb06ac4788aee8f830f0c4c5451792b62de40da8b7b16e21b242e98a6709c62194591851703562bc44488b3901c232fc66380af0de23f4c3678321105a3fe4aa787c1169a1d54a0a8b7491230eec27186c90f7609446a68b4d2a9e2424488889b11de49dc5858a432abe036c3788b730be62a2a432c2f116e1145e3e48b7b14ce2d7c1e485171fe242845b9451782fe138c36485d30f6e2244484954f0f822d345b985f308e2507495c9291105a02bc43294150a2e2dd24adc95b17622dfc5c68bb5176e262c1e18c9983562c024adcc9912b62ebc0da8cb5196f06ac57f4cb594ea2fae0828b96903b094440e886b11d64e8461983f116322d6c1a981d520324f2405786c1023a1cac04086972799256e64c8beb12b62de43e48a67020a2dca4adc95b193132ae0d58af297d72fac0da8b7897d732645f581b5170d32665c48bad036a29cc64c8c9f83562bf264ccbb316f6260c4a686c292b70ea45f5895a988b06bc5784bed8ede4ba25f5c6c90ba60f146a74bdb97522f465db950916d92aae2e6958c8243505409082b325fe081442b80b906664842542c36b0acd29fe2728a8494930eb48334a3984ae008a510c653031927ce0d986ce817f0f6c1dd8251017d278626f967693130da4622496f8a5e194a4b4d5bd282925961db93ee92bb1c2427d495182ba1b3a2b3c3d71269) (q (ReplayFast.packedGroup 6 0x5054057811d010241ca143ca670b1e136c30788c910420a1ca0a80af13f10a1e26d860f118a3fe467382f084f3181418d895b02ba293c4548b7319ce179420641e194ce09e414e8b730b1e153426d80e512b2078410586050b3a4c2c05782870e6e3dda4acc58f0a9a52341b98605261635740578081282a16748748b0a853b09e42c785e316e60a741058ce7081b182c4628ff905e32df45ba840d16450a76a468373053909e630283e30636293c178827906e625644ad829d853a2ae4a8c8a96853b136c072829c92b7057445495b8853b183c6ae930b118a02040578ff9282a0a7461849599892546466149578ee62b0a48fc1a7123d25265638b80928f179c627491f84ce06a45bf8a67140a2dca48ec23d14bd23c62e19516917749045af485f964608f45bd48238b162e8a35bc425084627d22d6c58f168114ee47b8ba902fa163cb234267834e099a192c5e317b10bc61f194cf1fa6255c3c38171207e0da407842d984a62062133c267166a0b641338a6085b3099c5a383a90b9a2cf426d85e5216e313c1df8b3f04162cda133c26714c6099c16c88cf100a42145ad42d984ce2d6c2e682d884cf099c192804b0d9e178c1e08a750b9a012c78382f0864b2a9c53a83c10b9a0fbc5698873112e5924367815d115229b2178c8f70a6229dc1b28a5d06b62a545324267864a293c2f1804b0a760f0441185ad1e3a2edc5cb84db04ce03945f8964d0de24c2c5d9836506b6505c0578b1905e22db2192c3c10c0a0c9418d85e30d6e208e2e683a90b1e42d235bc5e3078216b45cb8b311742136c42f45ad841650540578b9716da136c0728822864b14ec1dc83c102ba177c35b87b70b9a0ea484289d512ce21ac43688730d821d3c424889707e622a477e88cd0c1e16b42688ad31a1a31cc3dd83e3049e218c15d83a328be12d4057818106491ade1e086b7172e2cc445d8ba090bf0e9c42f48bb874e136c2f2885f8b9242da35bc8a902b914ee1e08a050a76293c02586b727c622ea35bcf7111ee05f435b453b940a1814478831b10be14ec45d485f9ee223dc5c5885f166114ee1e0820b0a7617341d4908521724eac43684d111a316247fc88d08a772cc429d8b6c91e328140ae88a911773bf49d58b969153055451f48958ef24e6242fc4e113951dde1d38b308d631b84a6942e78bce0efc1d485cd252e4fa44cc82e70c9a21ac43986b1122e225cb1a83f30e7e1ddc45d42d987e62d4216ac4f9019e1b846cf8a0a856f3b1c16a82d91e2a0adc7ca426987560f34134426184c238d2412c7850efe071c3ba47f7879a49f2167c2bd075621b416788592ac10b464f582b0859f1edc435886d10c63fe4634426d89f256ca0f3d12903cd09a612786cb0f6e09b41678269243509b63db92d305a2407413647758966426c2118cd88eb70e4490446f580f605da04bc0970122008a28fcf5d1e9e3b5c75f8f510a3e3d7a372c0db02da389a361d11d096518f61b382bf2c1e1abc84586830c7918e628388408bdf026c27a812c8bdb0ff4784425984b240ea0f3d11d03ce12da2c2c47900450d461d182a306a115861ce82c309150a66126829923e114e61b095be8a4725b44bb441fa00615821acc5030a450c7e28188a924990b8e1e28a2924fd02d62f592f081631d5428192be811f02d404787e901610b7e59e8b372142298214bc76f165505f63b78ba8816b023c05880b5052e05f45b8907516fa1f8c5bf81b514ce174c16f841f24be038c5b942df84a20f6431c82e3169905f60be87e3171a2e2c65585f50eb62d84ab1858482fb06d418f82df02fa14e42f681b5063e0b7c0be85d3078a0ea405f86f52036581c6e5900706b117b60da831f05be05f447885ed0a7306ac29c8aee8bdb0f14128955f244e1bc406d925903562bd20bec28f0bea05f42c2875b14ca2564361458584a20f64aa9886b0b0a2ab20bec5d32ac617d41d4825112aa1d6c4128b4b16c651943fb817d10590b7e18f85d30fc629dc5cc8c9928ca25544168ff116ba3fe443594bf2b1a2ab43a786c106a6342416f431f8fc629d45cb84d708e232dc5db83c514ea0c7c07186f124a1161643e82e3876e0b8a1acc74f06b114e62e983c50eb60d6c4cc85ed20361d3c3ab83598bde1b3a18fc251176e0c7c5b683d92ac6554c58c886b0c8d0c7e2fa83c30ee20d6c92f92ab01b6247449182b310be20140f78775063d0a5e04780b1052e2e2c5c08b3b16e24214435891724aa1f8c5c64297811e02c414b835914ce2ce45b987e3123e2dfa28bc53916fd0d6662287e3060b1b945bf4297811e02c405a851706b20a5c1828cb50b0a0c142e9908510d6245c1e296070e9e372c569927f0d9e06ac2f7caed15962bda2c2ccb7060b0c144a78b470d862982182c305129a0b12182ca75163203841b294a4852f0d6414b83c5196e174cb038d4f0e9e1b040d58dcb15a62bb4a1a8af6852f0f142fa8297168e29842e989550eb62cd459b83b703aa0afc1b483050e9e52fc4848ff1283a2cf214bc2970ba60ea44a693b510ee4e543e387c514c629b43609436852f17d41e28a7501c2504ca5288311aee0d4c1b0885306f62d6c14b81d503de1ab41224359912a16141ac89470752174c1e187e31aee53342f7874f0eaa1d5c3678ba315962d724a3cd6514d522563f18c988b0b1f8c5a443598fc6) (ReplayFast.packedGroup 6 0x6561b382bf0762178c2a68f1d11e2230c4628ff1115609dc1e68321032a29d456d8a6d02b60d640918145285d09de52d8aff01622bdc5798cef090104762e781b303c2057c106811d04ee230c2478bc317a1123e5e18afe84ef3fc448b883d04ee2c0208ec11d0366173a08ec5cf0fca04721bcca5714e904760f0820d02be25644ad834711863fc441e811d015e50521a3cf712c9104764ad85151ee2178c57e8aef14b62bfc57984e50e96163c3b986c92cfe21a41a3811d261623141bc88f310c2015c4498ee90d8e21ec247495b91e2230c7f8883d15fa296c57f8af715e613942404959841a057c0f080b1107a3fc4461892f8c324982478ca2f0bc6153478e860b0b9a2e8241ed3ad1aa62992058c5e315fa296c57f84e50b1e17346e0860f15d223149f193cf115602c457b4737a7c60d9c15f83d3076250540aa88f1231a000c20b883d1af9173e0f0815f041a1cdc2e7892f0b1e0092497c9590b9e18142c7892f05be3dc24acc5cf0a9a3c74012854d1e3a2e842e4892f8b824c022e7c5e30b1e2bfc1e085ce8e6f057c0f08af1041a0f345be85cd0b1e1cda454cb5f2a122dfa2aec3b90ab91b5616f8bf88b17178c2e4858b216a00943bb46998c0a2dec5918b7d2cea139426f85cd047a299c5b889131a96225c497860a881b2d84a848b8c853b033c5cd420d881a27cc206829d03660832295c5cd0bd214aa2decbb32a4e2e5a295c60b118a3fe411e8b94841b10340af81e10a560574454815f0fca08341628a76841b1f9436a85e925f63fc4461820d134d14ae0ae88a90b7a17341e686990a564cf4637908709b63bf234cc5cd0d32251e50f8a6a8b7b012c1e685e90b7a065c7f888c312e6349c685952718f5247e53d8a890b6a30ea483cc0f150e25e45e3429d881a057c0f0829d0366057c0f0890684cf2ba457f8af704ce2c02483c7e51912296a14ec1b30539237e57a88c115fd0a760258ae902ba22a414e44fd847a2f0214ed5c9053a13f46078979150d13f61d785e517aa313c60b429d98562a3c608829d1831103627e815f03c2103457c877b8b96078c5c8440d89fa10345c245e1a0c62a8a27ec15d081b10342f0815f09fa1b3c1e685e90c0a352c706877b267a182c07388c51ff234149ca8d128ef717342e48d1e89fb10342f0815f0d9e0f346a58ce52bae172427e933c8e9b2e5c3698bb68dab17342e4877b0da634a2206c605081a1fba2dec0e701c22b62206c1e102be10342f086d50c0a1d3416f88cd0b7a2f7c4838efc919b17342e48ba08b7b17a4980860b01ce16f236acf450bc210340af81e10c0a0b7c36a874d8e9a293a36acce7079a17a436a80e72b724cf236acce119ba30ec63545e1881a057c0f085e10d9e2fec6a58c152c021724605860b118a3fe49ca8c208bc3178430282de8d3713cc95e84190ebe4c1c34d45e195e218149c785e10e9a1fba2f0d5c90daa178457b474d8bfa1eec1dc8d41019a13e469586e124ca282c795925714f225b41cc83010e9a28b438284828bc323342f0860a919b23144678ff9100a4e542b58bcc8f8317342e48d268a5714ac0738ad68e9718349de8a7e8dab17342e48c188d331394403440d83c2057c36a8699081a032ca0a874b0f822e5485e882d1ff22ecc9ca8b9e8f830f342f48dd11dfa1dec85a83a9172d1dee2e685c91a151d2e0659415079a339cadc8737a67a039c5b9440d8d3210342f487370e962e145958ba70b96137c3bd474b879a17a46a58f1d0f821d2c68e47c19ba22e423a5c5c9216a0e9c595473798da285c674440d881a0f342f4815d1a961d2c1e685e91ba23bf439b8873112e233452a8d0a881b17a40ae8d4b19ce56e4206474b8f8221ac461862117be295463c47378c422c9a34ccaf90c0a057416f95c915e21a648428afe8d3321b44398ff9112e183c5e785e509b229544668d268cab2af454684d9150d057e0af8b348b8f12fc59e45ad963a230459e42df9a9606ea0afc1e102be06cc2e38aeb05be25445308b3b09c228dc3f28b4885bf171c5a38a6115d6181416f8b1d00964f8c81893cf0b5a30042ce8b3f083e0c043aa8eae85bf2d1c2f483af189e2cfc0aa87370b9a17a430588c3118a3fc47fc963f0e9e340416f45c78caa25445758a61168a2cec2f18cef277a172c51b88c3118a2d247f88ff9275a2cdc5a386990d9233ac2e346558e96012c52793e3279e16b42f18655028a182c46288ab168e0d6459f474b95d617a434cca61168a2c746e08b468cab17342e48ca882bf078436a8b390e9605745a08aeb1676178c34c83c30b96182c4628ff9168e19542988aab25761d3c1a9815f0d82342458e474b9672352c5758b47167e17a41d48c4e8e6f28fc2d646d583c24e3a34dc1c715a900962e680248d3315342d641e183520782133c3af128d07860f082671671152631893a685971d2c165429d81ca0a720f0c26703c206a45a644cd8b1e1dbc69f4475848a36b4ad6431b93d239aca0b429d89b21bdc2f2859112e6230c464884f113623bc6ee84cd1ad20a6c8118729099601a434d869908ea372444383c711be378c36a41e1834e0782143c6a7290909e62df827883c306a40f042798bb610642a4420d87e63bf20f0c91f04ce18143fa87bb04f22dcc0f082870d622a647b8820d291a299c5be8b712c9212044648b751042)))) (q (q (ReplayFast.packedGroup 6 0x82447f94eb0446468483f918a844717f41f08f3d21ce088c39b84450586442c62a420987c2259c73f93cb0a96111c64582b282170afc7668c2904ae09cc4b7407f80fe181406387470a5206ec1fe810b0d9e065c10494eb2c6e3c9c4ad4209818e14a430281bb07fa01fc08586cf032e1d1c10486e92c6e3c9cb0c4209818e14a430281bb07fa01fc08586cf032e0ec4166804907c20acc15787db073a1cdc87241978bc6283c30588c3118a3fc47fc84fd275a2c22085c605018e1d1c0dd83fd07620b3402483e10bfa065c08594eb2c6e5154793918b2bf9042e3a38cd5021617f41f091a112ba1ba448e85832c6e08243ea8c550e6d042e2fe83e105660abc3ea839d18521cdc3299637086a4f2c2c1407f8a520b3402483e10c0a031c0dd83fd0b3a17f40858747032e01fca758f3d105222f2085c27d2a4101fe2948605018e06ec1fe859d032e1d1c03f86e906fe1adc268860f118a212411e85e902fe0b3402483e10762257448e820900aa46844b3810b15b6297c135852b15b10dfe845827d88b61154629865727bd09ae1fe88bd039a07a433186690992131426085bd04fa1404a2991f5015e0e2c1bf826a89933d44702822b1edd042e1fe874712ce038c48383fd0e8e259c23f82cd009222f40f486630cd2199c4bb8c551a861dac264810b045644e46f58e03110e00e49be49778c1e232447782cd00920f8437882a30faa09f417e94530a3e02bc7f6822b0e522e5211ec605018e1d1c294859d00fe1ba40dd81970caa184c48f82cd00920f843a383fd018e0ec44ae891d041208f44b3491f923e2a3a4b3c9c71e4e37b211ec3fd047a241e845845b18a606046c8423d818e0ec43a383fd12ba46841668049117a07a433186690cce18a411e90ff18aa16f46a184c50215184e4838c10847b183c46488ef0bfa0b3402483e1018e051c2c386f10546514c17e80af0a3e3fb4115872915f9082e76e90811bde116c1158ee0832f031c105860f118623147f88ff909fa17a452e8613032e0f245b58c2f047a311a309c0e3186a14ac62b407f8c0a031c166804919aa17f43a385df03760ff41d883e105660abc3ea839d1a8630a439b8653086a259c507820b0c1e230c4628ff11ff213f452e861302b601fc2c3845d08ae48024b3cf3d0cde117462846138bd2184c62180e3032513f65df84fd1771257e8528023212a095c6dc495d80f20ce483b8c2892930a8c0fd8a068b931724668492f925e2cca49ccd79025924be5c68d11176d22ee6508f76912716cc94948299e66462a240c9eb28c5031607b83df29d205bc0b4879b018a0d621a3c39d07264972105d0d9144a2a720edc8bb16fd02de6f88e61016e388a0d1c949172d031e0d182bf112612041a3854d059a01243028c1f034e0ee410581a91e3a1e4c6a680c703360a8446f8ead0c1e0d4c46288cf1ff220147b883f105e1031e1dc87931a9a095c06389390fdd068e2408893068e1534166804907be1814414895d183e06a42ee9415034e1e4c626892f01f2068c887913503b61fbc5298a4d287211f43d694551c5d25764148893059a012430281a906e6215ca6d4959947237f2414c89309020d1c2a682cd009218140d4879312b2307c1dc81a712ba03e407d81a30336194c3f78a53287241744af830b03b6443c414495f87be0e74176886892bb15341ef8d591e8a18043848a531c4e515c159931b0316232c51a822f127d237e56688df1de525660d48893059a01241b983b912b203e407d81a30ca63d1452995c729b1256ea0895fc92b3224c16680491e8a24e6300870914a657a4713491d9bfa0e7412b8d431051237e26d8acc8dd301bc04e44818902224c1668049068e15343028747282a237c31a8a112421152e0378e311bfa152c49c4481859a01244ac80fb01f2181444983df03360ee43a38653035218d451181430f2616fc503891d0542120481f84f30fde277436e873b0cb657da240c2cd009225641ef80fb01f21d1c30281a911260ee451186350336194c0a1851103460d1c2a6859d0dd212044ad87ef14a60c6ca1c879120ba5154185823b09e611aa4adc7471446194c1dc88e092b30b3402483470a9a181444988df8352237c497ce270fdd237e0d4879319aa1d1c2ef83b907be067c0b686c711be247415980790ca6008c0c6813f0b8a28f439d8d8901060c0a48ec7090fdd237e66a87470bbe0ee439982b300f2194c46f802291e31d1c50348df831a04fc80948ab8d4a1aac01348938c0a21ee0d487f4907b18fc284883c90d30e74161863f056121863dd87ea907b206c554863e8e9707f435282488e6f583ca9046c7873a2a4a35bc3fd1e7a22f48d08ebd08cd173e28385db108211dc35b45bdaa8e3e4470744cd93ce15fa1a3c1a7068d123e12883b7269912061b98c28883f01ec18d435984ae20621a3c2cd00921b3c1a3815c82af141c0ab434787be36d43a3863519aa1e6a13bc5bd1661065630c860c823b2bf446f8ae88093173c106815f03c2047402481b30a520d9c15f83d304ee065446188f10e6e0d1a13bcaff099a2c020cacff124520c8453b40498b9e1f9402440b1883e488a024c11d0b9e08340af81e103660122051cab5171101264978367057e0ec40ca8ecd282a055442b8049014646340ea80d90162230c4628ff11ff20c84539891d14e9) (q (ReplayFast.packedGroup 6 0x182c4628ff90382099c178930101b6233c40287090c0a0c442ae8cd50ca608141594267818e00cc1668049051e1c6c3f2813483832bfc574951f15ed04d64668267184605fc305834f118a1ee41e88ff9250a4e6c13a933d0cee05f414b83af13561f140e086c50c9a1cfc31188f911ca1bec26191f5026a155c9268504860f233401980c7059a012418387e512c20dfc2f4860b118a233c7fc880505e20c462f4831106b659bc556877686ff2bc457f8af71d322bd2183c8cd018e0b34024860504ce17a430588c31fe2245c1a7912320864ecc0ad80db0eda0dfc2ae8cd50ca60c1c466931706210dfe06382670bd20d3c46681b302450d3e5db8b3318762e8a091c5e90c16230c48b8ff107a2448c82193b325b2056c3b6812317ba4c3425f840b14c90c465b68b6518762c82183c3d9040a40fa180c5cd0bce182c4628ff9018e18149d58bc5075e493436a42efa10e357c77e42238446178c7b88bb315fe2cc45be8b8b074e0f0c26f90b685d713645cb40b787a202da16bc15d081a2e1213ec8a916ed042e9e18b728067031c019815d1ee2088c2f19649118a233c7fc8805047a042c34c80a30ab22cc441b8b24821700cc7b880c7044659244628ff911863fc411e93ad04d60afc166804907b2178c1b39229021624bc5c681b31541042e0198f71018e088cb2488c51ff2230c7f8823d275a09ac1b383b9057e178c0ae82cd00921814766856704ae215c31e810b0b3a50bc7988653256639b403d846884d72d8459092bb16d908f65628af28447057457c8b85174e2cac6c18ba8841730fc464419d87860f245af40f389ea067205ec25701e611e405e80ac841303d42b041fd8bc6302a0cbc1b30fe9042e15f83b1070d00ce30287f5036600ca077c3e10faa1df424040b787922dba03fc6110e1d00ce0198605018e0554a0a82cd009206ec43087eb00fe1b3c2c782cd009200cc30280c7037650540aa886107620f541fe87eb00fe03043a380b701de008c9bc9211141205e2077c1fb012609243a586ab10d203bc3af9112816f0b3402480330c0a031c0dd941502aa21841d883d507fa1fac03f86cf01821d1c5e5885702160b0c511942129f205e40cb90ff107a1d842118c5304f20c242a38f3d0cc64684afb84d10992147c105855b19e501fe2ed85070bfa2104ab684770ec21d7c4b6863f127900ce29482cd0092181406381bb07fa0ec43a3807f016e00cc78e85fd2b9217a45ef90870b12085c2ef83e10f763bf426d80e303fa0c4447f90a503f6227c1559379212a0e8c0c6856f05d60bbc1119675047a02041048987049508f62f48abb28561722111c7c10f3e2daa104c20900b2088c6d087a71ea6127c7a742239efe390c78c849f234a3d9c413880a84133b6c8408ee505ae3b3a0fec7470bbe0ec41f087bb19aa07f40fd89491446194ca17893c83fb0acc38587d503ba143431f88ab27a907762fe85810afa21040ad842908de38b205bc3e1057e282476681f91346262412b8017285d00ce063803302f21b3c302859d00fe1d1c2ef852903760ec4166804907c202dc0ee81fd113e4cbc52084ea83bb031c852860503760ec4166804907c21eec0ee806b0046257c12b87db05610776063860503760ff436781790b3a0ec4166804907c2092412189d303ba21a4275942f03020b34024828f0c0a16747aa8f3b1c123db471d867f005e403a05bc0c7006605e403f86050e8e06ec1fe83b1059a012466a80b703f6288c10440b78c0a031c166804919aa00cc0bc807f0e8e14a40dd83fd07620f84157839d016e024c104c0230ca628d40a1874311c102de16680490a520acc38587db0066206c06381790d9e18142ce807f042e06ec1fe83b108fe092445582090302539c86480b684130b34024852907c20abc1ce82b30de2178c2ef80c7031a0c1c3a790c308de125c11188bb15b6182c52f88c3118a3fc47fc93ad2c7e2b02019c52900fe181406385df03760ff41d882cd00920f843dd8209047a23fc18881fb113e4de41d1818d05fa0bbc01982391eaa3e0c3d28f8680673d5476f8e091e2200cc7c3423d841214a42fe807f0c0a031c3a385df03760ff41d882cd00920f843dd8cd504fa0b3402483e1018e0acc157870b049a0e7413580810126031c011865325ba53040c6815b039a02bc11e426b8faa1bc42fe824904861aac455850d0a46430c2c0857d0e9e0c04237815b088a088c45d85e904d5082629485fd00fe181406385df03760ff4166804904120c440fd82ab212a051c2b1884086230c4435593d486230ec41f087bb10d2459c1d1896d054a24f2104c5290bfa01fc30280c70e8e06ec1fe83b1059a01241f087bb19aa082413ec1fb1292194c511942f028d082630280c7059a012466a807f0e8e177c29481bb07fa0ec41f082b3055e1f54126839d041202042308093048a194c01181cd031a4b74057815b047b09f42da8adb047a247a13ec6191fd9082616680490a520acc385824904861aac22d84491156148c180820884d72b6c3058275118a0ddc1e48ff9062108f652f860b04ea23141bb959e841318647a982091ed5088e32a86130c1e3d4c2f288c31136131c104cf391c0e3e041a78ec080ff1814063874703760ec41fe8529059a0124085807f210e571478e95c90b1218140dd83fd0762042c77e84db01c6) (ReplayFast.packedGroup 6 0x152c01281e30216057a0f1c54b092e0e941e1838682432d043bd82d48217078c5a840bb8a960094192810b171a2dfc5ae85cb074a02ec4f08bb48177152c5c680bb166635ac5db40bb8a9617a40ae8bab004a2d741d280bb1a062dba085c54b02422dc42e5820902162dea104c02502422d3426f8b710a962df41d682df0242152c26f950916be340c1924121804a05740908b4f1a7a2e12090c02502420824111cb5914262d6a104c121092e0c942a585e9031e0e94297831104ca088c5098ab504122422188d50917a20a7e5098b6a84cb0e942a585e92ac6423443588c3266e4ef41af8b168243125c19280250a9605740908b5516b654241d48b4b0622099466d8b1e8243125c192815d053e2ea4090854b02ba340c49b8b670d8213d214fc34f06490996132829f06a60d9a1a7c3a5051e152c1a784d3172e25ac3a84311892e0c942a58d03126e2f4436083112b190826a84826506ce0824651434faa12172c1e887b90bd205fc306939911863fc41328fdf06ce155c1a991f5053e11c45b143258a9615742a5834f06090b7e591832505bd0d3e2a58559092e152c1a783cf02ba14ea1e7c4970a9605745a087b90bd205fc1e78b3d0c1a4e6423888c311723fc42ab8fde8abb2e345a481e3173115662d48b3a8a5f05745d3852f05a9152e0d3802515da057457c82f315fd14e65ba837f16f914be5898ba88a572c4c5be452996820bcc5a3452385e62df21e7cbd316750f1e02481e115d90cc61e78c93078e3312174c2e90661147e3ea85808a0b17a41e1853889fb430caad44f587521d22136c6e1141609b40678f2c89bf05745bb44c187b24bb21d8c3b10c790bb635182ec87031d5c1c044b191f6023a16ac15d170909b616a826c893f237c047434f87860d3a24bcf71011d01261668048841b0b3410642cb82820b2a16cc0c305b1123e1dd93cf031a17748ee828289030f8449a432b85560caa211c5dd20090cc61d48a18822b0cc408a440d8ba22b4a176c39d05d907c618781f088170d5c15e8d3321410ffe46488c711de1ffc3948ed30f550e2e2f48dc1100e18ca1b3c5e706cd0b861708996870f178c2c78d9886ff325c5174367878a124a1a7c3d1079a324a133c26728c90d1e15e835725150c963688311921209944d541e38b96078a183c479096109967f88917186e448a05dc3550175098e1b083a5057a218c12683010de21c9c394826504c61e8c964430187c2051c15c876d03de351215bc2b71eb10bc6347890485df3b747bb85511ed50a1e312828685af49047f18c32852f27ac35f427d875e2852105cbb316622c641058b8a84eb1d546dd420b8d9a137c10586068197163c06542679fe61562104c3a71c8103be2fe8a530e12500c39d86a701dd048e035937881970f240b089cd0b4209d2063c4db01c631ba05dc161131d01ce03989da816f18046e9403397923de2012c025059a012407a803307b20944652403381ea00941db82cd009209440638605016e00cc93280bb02ba3dc46118969126e1b04065819d04fa2f6c94b83a90f8e24244898ff1122e225c7ef860b242a4ecc09140cb82ba2be45789601041100ce01282cd009203d412882670066032c69d8865203218bc3858c5484cf181405b87f084132c044c88aee81eb031c30281bb016f009416689d1009100ce3dd83e120220edc20183b704a2033c05e848f05123fa41048022804b03d414b80f50066009405b8f7102ba0b3402483250e12031c30582671186231446782bf0fca3fc47fc8805047a0b5c16f8aad124a3f7c98083530e9e056c06d8d472a6a14bcaf8921128fa0d1c6d442df928a2dc216bcb7d0ab22cc214bc58f0243057416b8ba8816f02dc2c78297004a03d40ae80c7059a012457c8951175607040908908852f02dc2c780f51ee205740638af912a22eac5d481b311ee09f205bc0f502ba031c6118025059a012430280b71ee2182c46188c5122e3fe411e82970376070416f8121171a4aec5994121922e3fc41ec955310760a8c09042dfac962eda0e0cb8517524aec59540b781ea05740638c231ee2182c46188c51fe23fe411e826b016e4eb40e08baa85af05741928b85165626c45c8426782ba0c9430588c3118a3fc47fc823d034609ac9d682de804b03d40ae832519ee031c78e860b118a3fe416b826705e2068c16f80250786162c5d042df82ba2e145d483ff1655099e07a815d1e3a099a16bc15d064a33dc78e860b118a3fe411e41c182ba0b5c2e5860b2736230c88089171c3d048e4118baa81eb031c30280f505be048c2c789f30066048c07a85890a0e30242ed869a81eb048c01982cd00923c7427980f5026b1c242fe81470efa1e0c0e393f70e761a9c4b640f5824604d446680c72b920b3402486051dfe0bbc05e855d019a194c07a80f2826b00cc09188cd018e57243f28eff03660bba091c605026a031c16f80330fca181409a80c705be070409a8123052f0b3402482bf06ce0a5c2e68bb72a6e2fca14bc367057e0b3402485e90c16230c462829f1ff22edc59994a12c7d048e05b81230b9a06cc53a930d172d048e05b81b3024629dc9868b98838318140198135018e070458087e505bd07060638ae915fe0ebc2e685e7262e0c043058aef118a0afc1b38ff929421f1209ac8cd060e00cc1668049051e031c38d8135064a))) (q (ReplayFast.packedGroup 6 0x23147fc8aab0d8224943a788c91042178c1d48c4f01ea18040ca80bd03c21c249fb894b07c62d445a98b0709b6176c97f81f928ae1aa407c82b1029607140e0958e826b078c13180bd01ea07840ca815d169e298c9f9819d163d03d607a80bb032a0b540fe84f9017a04d45aa41fd817a057c1e3826303fa078a130cbff0b0107f62f483c1017a0c9417441e3817a2d6a0cac025017a2d6405e826103fa02ec0f1819483fb02f40ca826304c20f8405e80cb0f7618140258a4f04a20eec2f18265279e00240dd81fd0a4d09965ad8473169d082e05e8a6283c70f843dd85df0416078a131c0cb017a2d32130c0bd078e012405e815f04c22d646e88b5084c302f406580491699082e1f085df019a0eec49393b70c0609448138cfb24f20abc19592a683c70eec0f189268413370459141fd87c618049e78865276e053431a825d109a1b1a0f1c2510012149a0e9c52b16e1073623b896c838302bc06086e50231048626d87d6817b04842e680bd0776070405d8d41028a21d405d81a7075a17340658af125c217a44898c4f112e2dd45b98fe1053a2dea0e0c0bd02420bcc5274121817a032c5be83a506c204845a381c10176074c57f831d10ca180c9e7886d0576073416e41d38176032c30282090fe9070605e8121168e09440658b7d06c20e9453a804b149e163c3228bb31a8e036c2828aff033b0eec63e4121817a032c5be820b034e0f04aa08873112e293c27a9260817b048405e85cd019618141798757033a25544cf81a715f2078c2488aee833b02f4970890f10b62454484875705e6048405d80cd075a1edc16680cb0c0a2c8c5bb81c1034e1244578836f0a422d7c0ce817f057a558413088668383032c0e081a715e107060e98b38824302f49708915100a0c4405e92e11226225c0658a671b8a2dca07ac0cb271d02f605e81a7017a032c5be836107e221ac436887311363fe444b80f502ba125cb2481c081eb29d430087bb06f22e5c930860f07e61b3c2c485a3119a15146478479084102f60658b7d06c20e94598860515fe05fc2f483c3063a14144c7886b10da21c443980db02b63fc4424885911de225c0fe8a750176082c5a380bd04ca169407a8ba90bfa12445b682bd071a0934180870917660484131860e81eb0b5407a926084cb25cc5d080cb16fa0d841d282cd070e124c5d485890bfa141c2c09271080a108a105c0cb04da2df20fec0cb16fa0f0c44840cb8366032a0eec3d706fe1c341be4195804a2c7c5ad8b5911822d42090c2eb176503d619084d90241032e0d480f50fca032c0ca827704a2298c5ad8b5915da2d4407189e50d821b249fc8b4e832b06a406587e5004a2d6c58f8a6316b2286c57640cb8352077452785e3032a125c3f284b10c1a2324477882111863fc426f832105e6178c13b87bb15fe032c5b6856d150a036c58c9277199204620eec277032a125c3f284b102ba1b3c2f1860d118a3fe411e88c31fe24eb41358a850a5217741799605041506561da82cd04ee1f941eb87bb032a012c52793cf01ae09440fe8009209a0a0c30c85270d824ee49df837f04ca292406541958fca06540ee83ff09ca14bc2f4811c8a5f173418ac3150c190ffe52f88c114d507763f285df0a521b3c0ca827716622bfc53a83ab0bd213941ff81dd11863fc45428b6d21422e5a0eec5e90c1e18342c488cd0a0e28fc95e8b97028a1d3c071840b03ba1e1c5b643ff966217f42ef83b5059a1f941eb835f1632410434e95210cb24af44668ba10c1a16443ac83fe832b2ecc57e85cd0bd24b844898897032914a613b87e50bc6137c19084e505e62bfc065926104ca230c7f88a8516620ed416684d186be2c640e783630bd91026aaf81f912510dfe12883b31f8a413213bc1a904ed0c861798bb284ef09dc0d9804b064214a40af432184ee06cc02586cf0bc601243f283210b9a0dfc268882b09ca102457644d18fca06cc02586cf06fe251c52d437f8b9a2d6453983ad06fd0c8613b81b300961b3c3f28bb315fe29d419084e51fe2230c930437f82122d6457e837f100e354c4d38b9f09a212c4468882c8a47137c531427783521f9408e8523079a09dc2e681b30c3202c46374523968a16b45a344f585e60de226fc2f314e9134e17689bc88e3071c66543cf81ea298a1b3cff12cc10d7e894922b031905de0368176869f12ac40c40c9824a001204ac0c901290c461b083f085ab06cc16a40cb81962bfa16ac025017613e42f182d5169a0c445ae80cd034e2d6c57683a9069e036c192815f017a1c246a3812d05660e4c0378c4f103a35021a7c5cd0b1e4c02192c0e716a10c4601282d5169a2d6c182c5cd11ed0b7e1828af085ab148c2a681a71e8a0b5429482f30e1202ec06683a50bc62bfc2c780cb06c214141e182650926036c46687fb1a8d0b560d382f304db0e9457f85c10a0909961798b6c841303dc1ef84f909f609440678a0b04da290c3838939055d078e5758dcd15e104861798b968217042c5ae40bb836602ea085c2f3176d02ee01280bb169a148c26f40bb804a152c0ae812116aa02ec0658b4a817702ec0858121004a2d6c5a7854b0bd20ea4b3f8b590e1205745aa84970786163c99e853101b64bfc43e4121874a125c2a583c3070e05744be8ba88217152c0ae8121092e152c1e1802502162d3c1d283868217) (q (ReplayFast.packedGroup 6 0x946764317804a164a18ac02509dd0c4601284ec860b00945ce4301804a329a179c02518050bae0128be685d300945bc42e7804a3192170c02516ad0b760128ba485af00945b442d5804a2ec2167c02517590b160128bae85770094640429f804a31d214ec02518e109de0128b1484db009462d426b804a3102134c025187109960128bbc84c7009462e4261804a316211fc02509cd08f60128d14845b00946834223804a29c2106c0251929082e0128cfc841300945c941fd804a309a0f1c4d3028d0786a13843508c5076e36f957e83a70944abc902683831e1c13041a3915a064a0cec419147e04dc83b85791ced06560e5817d93d60ad20afc7bd0f7e009a047c025011d057632e9358829b0e3c768413582fe09a2090c0251a2e564465d411d823a08fc8778fbd0f423f7208ec74f117e43bc7ec87a71f7d042e7008f53022238d207bc10f1cf1032e2fe851e818f0eec4dc8de7050503160628f570f4e3e0a062c7a50f463d5205fc3a505c102f6071834681470efc05140bb8ba20c7a051c3ad07d634e42d382ce80bf009402f40958ede255a025c02519a5012607c8cd4804b0314012804916b6173402588f71699012e012804916b6173406280bb03522bb41e880c716a10126025871b018a02ec0248095014602f42e680bf1142032c26d8049051e2d8c4b5835505cd032e2f3860d1396233c4cd8b20817f031405180bd012a02ec084815d0d9e0b5c5b084e1062d02f605180c5012a2db41d2847a814702ec04a80bd09b6028c06289f716c502f606580a3817604245be8379012a06a457f804907aa2db406280a316620eac88140a3818a0f2c02580bb0212012452788a10ef2125c9cc4095818a02540518305018a0f142f380bb02122cc4310886b10e63fc448b889725560de405d80c50eda179c084860d0c1e23342c480bd0d9e2e5c40889b515fd02f6062854d02f9028e06280bb014603dc0d480bf09b62bd402480bb021202f436780f7076a031404a80a3017e54dc05d84db02ba177c062804925c2242448789111fe2245c422885b10964ecc41d8b27161e07bc11640bf8b9a02fa07bc0bb01ee136c5b940f78146032e2e680c5017f179c18a40bd85e6028e04a80c5004a02ec084804916fa2cc41da80a30d9e05740d485df15fe54dc26840a3817604241bc80c5146e304a04ac04907b2012c06285e70176042412888a1017e125c24f860d11862314aa98ff925c22bfa025c0c501760124147804b012a0474051835502422ecc4c182e681470a7c5b640958176042405e8619176602545978983017603142f3810b014502f604a804b018a179c05d84e5017a17346e08b210fbe1bcc59340bd818a02ec2f38095014606a405e40958096031401280bb0212293c06584e5012a2d6c5a585cd07962252065c0bb0212293c02580c516f62daca8480ca812b02ec0848a4f018a179c024809509ca03dc06b81350b9a0eb4833860d0d82230c826891703b504d605d8109149e02545be8bd1182503de2f384970c1a230c48b924116da2c4c5b0404b818a012c07b811c824303141d28fe714262e5a08ec025044503de05d81090c32012c06280f7062e2eca07bc3a5018a3f9c18b8b96809702ec0848619017603142f3804b014603dc5d98983165e042e2e6838b019503de05d80c50bce012c05181a9023a04145938dc1172d02f65f58afe81472df41048b7a8097028c01280bb0212012402580f5017a2d3207ac3d90776094469693cf01ae41341bf82831fd2081c001804f091607ac315800911d20dac8dc92ee817b028c9e780d701760424527804907b203142f38605017a2df45bd81bb276e05341d684e50c6a419c66a86c102da540cabe40a3818a179c01280bb0212125c258860d118a3fe4051863b01ed028e24b80c50bce02ec08484b10c1a23147fc80f50146042c42f8b7c821703d424b80c50bce02ec08484b10c1a23147fc810b092e179c08484b10c1a23147fc8105034503d605d81090962125c0628025009204845a6939d01e904860248251092e03142f380bb021212c430688c307b20484aa981a915fa2bfc5898af28243074c5bd410b835208f207bcb5b16b226bc5a740f583522bb2065c1a915f9031605d8095004a2edc07b8913112e37145cc40bd804a14e45a640bb817a06cc05d40bd812a29dc1e78a750bce4b842e688f71212244c53381a91fe2245c44b8a5b20864b6430684bf14d5012602481a9017702547a24049817a012405d8aff0b9a06cc47b8af081770314024c0bd009202ec065894f02be06cc3a88b38819701245a340bb8176012607a80cb017a1b4c02480950366145c9da810a81eb02f40658049012a2d740d9897d16fd02f605e8aeb017a03d43fe80bd018903d652d80bd817a298407a83d1168e17340638b3c81eb02ec05ec0f5041a02f46a9882d1ff203dc369810b812a2d44970874c81ef02545db92e116b903d601285231aa620cc490964b004a025408540cb812a1d32062c095160102f6162809514ed02ee5a48095804a065405e80f50c0207845298709019602ec27c82d501ee26a4713907d16aa025406240cb832a02f407a81e101961b3c4b0826303c6298c09085e516a104861d485cd16a204845a540cb84c6078c2e680cb2c92233c4028cb303c61734b2488cf100a098c1058647026a) (ReplayFast.packedGroup 6 0x129c11189051e861e1c3c0833b004e041c35d83f50fdd041e39d8151059e137c0834017a0c61a4c00b816b1209005e029821b20c60cfc00b91dd000601f401180a71b564f3c1dc911c899b15c42bb9388802f014c3348003002e029c6d582fd077607b2256c07d004633c4054822304f217121efc3df011d127613f8daa867f0a9c19f906287bf000c029844108760f7c4e28109087a002c117807d0dfa177c24e83fb0772017c01080a7031a06ac254853f054e418cad8811c893b000c02984190cd2110421d800b045e0f7c08581ed093a34849e744a987720bf40c6449d8d26110421d89c5021201f4011849d09521fe4080938903f2413429044a9887624144e2449d8a1e14442978de887bf014c1ef808f093612ac03e80a100460424349866901ae3e9c88e8a231422017c96e8143035614bc288889f212d0f7e029843b087a002c11784410dfa22ec07b87a907bd0fce88687210e463e4a1efce831c16043c7bc42798d2601f44a0426f8e760b3c83485f7144d086e20c808e81ef3d4c07b8e0083d709bc23641a58d261a1c233416f9eae3d4c3908f5a82d316fc2878be30045058e0bc837f1dc5049e8d98905055d03ee0d9822281df0f6415882b304ae049c2914095847e0e34452800126f9012e04a8a6e809313cc0d487ef0c02294ca1c852b22320dbc02581a707e61b3c02480fb001e107452588cb0b7e28c407740fb83521fbc3008a53287214ac88c836f00961c240d383f301f6389c03981a90fde069c1f9804b0c0214ac1b78a5328724464015804901f6389c2ef8023026e06341c98d4681f701240d386cf01f6066c31a80ef0832142c51840ef8b3a0e947d18fb50aa23bb2015c1a9005617ec30087ee805706ac279802b095603bc0b1856714a61cd467c416381de06a401584ab093a12b436e84f302c6071c0af85c50a1206ac2ce41638c361a8438387ef0f26294c02585c50d22119c15980410c6a142c2ce40ef835200ac255849d095a1b7436b84f30bfe323403093070b321fba030c6dd00c2071a015c1a9035600ac077804b0fdd03be01580ef0352210a077c43309e603ba025c60113d2294a015c1ab0056058c27981a70446017c1b183710302012c3dd86010e12294c9fb873b287244642ef8f5d0d421eb413c83a480971e3c0254163805612a406986a70d42069c1ef816311fe05bc0b4895882c713342ff854d034e0f7c0c781a504ba462c287857f0b32165c111805f06e2060437783a506c607ac70d8f1f1d963bb410d8162895313342ff84f3034e11ac2338c870b32165c24d84a90446017c1b886ef074a0d8c6d88565144e0972266c5ff034e0f7c0208e71023e0692015c4f30d5a500c39d87070ada1614015856f0bfe16640cd84cc8b0b17fc1ef81a502de05a42d7406182be562a015c5ff01f20aac6d681c90c6a143c2c38e1700560604030456d89e616140d594030f1e15b4025c04b1ebd1616279940303520dbc0d5960c8ae73e240e3456f8352069c239836e8adb06a41ff456783521fba10dcf470436386a1aece1906ca0d745af45638e5e0ad22b0c7350965157605182d68ab3034c2d7816d030248122abc8a1011d0fee1dc8a2087eb0fd41fd454b878215ac9e88de282af17e43dd8595191e05a40b781570b0913ee2fa83d11fe2245c89187cf2c96056c3b68c4b0d9d13de23f808e87ef13dc047407995a24952014c4fb0106152c236802906fa057a014c333010613ec23580290ae215dc23680790a9641ec047841d22f60fdc0b481c90c6a0d621fbc33300f241dc2ef818d07ee0ee41b7454b89f600a40418d1889f70ccc11a91aa86fb106c047420b84160df2014d1b3010600a4235419f87c24ad2014c083066601e411a94ff29da28ac0bc8cd71a6a04fc27d81af08c6137c16780290e760e849a1819f2711151604e807108c502d62818909121e4a7405a44f989f2023a29dc25f0d9654ca28fc3b329e6411432b851e8a730384a5441fd8eae07f2298c7d5056514be03b8e6a8a57069c239452981560e8a175c1a905d50b461f0863f05a1148e1ce944e8a3f422c3154517a3c23c4a12cc2af04b20aca282cf8f0e423e6227ac7310fd50d8e170836304ed13bea9b82d489db3e2c38f8f8c89d30b8416792cb068d06660cc92a489cf121c892915f06291396123824b066a4e421e3c51b078d13861b7951c89bf06b438d87f484df09bc35744db9fa2136c7e087231f75136e7e884db0e423ee226dc71f1fa1136614a85c689a31b8c26844d38d7212d2268c41b224d0d26316834889630f74316903f19fd0c2e18582bf06e5127e4e08fa4892f0f7449843cba3ba0c2c33083ca81cf039c93187f6892706d416744918a0e143c0ac448b8ae63bdc2e2447b875e51da239c05f0445108e0af85c488431894709407fa10601fa1cfc39f00060c0a202c32104120b547298346847b1634182420b9caa08f426b820a87ff0fcc04782e9058a0d8417081a71a960d5418283c308190fce174822306c20f5e02f82e086fb0df43758f7a879f12f418f43cb80a2109a1c8c3912a290f1e89e83ab91660c5a012c02517ad0e960128cbc871b0094630438b804a26b21c3c02526d10dfe012947e86fb009463f4379804a4522191c02506450d560128afa868f00945964325804a318a190c02516850c7e01284e8863b))))) (q (q (q (ReplayFast.packedGroup 6 0x140008f130ce609b401e8e29224a03b443c871b0a2e1c5c0788efb22c229143b98f1a807b003478782611e160de42148467000a047c000c06b06f23c4c3398649042e026c04c8223007a037c46c88d720b21c5c8928e290142008c00090bb1e2e55cc18c828f03e63bea000d1251c52085c4ba800100ce01a440a90c51d9e3bec78a847f027a44d41dd827b1b560e8c0d0817881bf085c1bc8f130ce6192434f851709ba10bc03380691d9e3bec11a82ab1e120854797403d8ce61924443888d20b2237434f84e30b3a1454208400d84c20de421484671e163c3c789854d001a085c04d80930132088c06f8131110e41648928e290142008c3fc803c826319cc218842b0002135c26e89fc807b143c1bc8f130ce610a43248887111a416446e869f0a2e1c8c2718f15218a00f475d81372372161a06fc22306f23c4c33986491cca270c8c18887111a060482c88dd1d761a7c01e84e3218900362cb854d04c20de421484671e2619cc7858f0f061a399403189c32406221c4478e2923b201040cb8efb062206fc111809d19ae017c036815906c63b3c75d8f09007a04c41b8800d061e037c0fb431184c20de421484670a9a3c2c7878f13061a39940319203025238a20cbcf130dd204241c5871b032d0c362a683791e2619cc08f8e29224a480c43c806921963bec21580f109763c5a130c3791e26115c6fa82611e12092c115827684c3115c6fa843d1e1a01741bc8f130ce60ec42a685970862223c8ec881306221354130824705560c3427283691e361e5c29142619bea01741bc80f11df64a0c1309161061e0dc413187551e320bec75d803100be021a26acdf51e1e39940878223071604b439194311e290c4622b8df5087a3c3402e83791e2619cc2a684311112229c2cb8f0f23c23c5c16784bb0e760c44a1881111c510ec622b843d06f25164047437986f211846fa437986f2116c78743798c36112478683790d4a144422a8f0b006a017416783b1021e138c26e805f1cca1354217888720b2105420986510a2a148e3778f1889ab25d433d86790cfe3c6c78b8efb0faa0aac18687f30e220cec35d83f4879f416420a43b18a220b3c2248f0d06f2085c22a8f0b006a017404390e11016202478b905921960f3c78d867b086210bc2a684d52376104a18fd0e3063d0de630d85110a461fd41fe83b11e120de413b452386c646fc784451188923c3422a8f0b0e361ab42888e650a461cc478b84bb278a2224453823f090a1cd478a45238cf219fc78b80f11df5144638d805d021e12f41c383111e2a228c39690cb1e2e19e421744fb89f621aa24fc985093e3e7c2ad8fb6893f154424f449da04253ba10dc49d0435142e11a823708d509d62e8827489eb151423644ed839e0d1a275c47305c1137e1168d650601133627890be895b2b7c9ca44a9914e08fa24ec49d1a6e3f6a0a6c3992a460532253c5d5263d12762a8854f1df103d64c680f4824f424c09343a1874218221a4c3dd0691039e2f980e6838317f40e043f3872e0fca143c4f3050d0f3e3ea84f4873f043c1e74387806a0e1a064c12b01910576343815c866332441984395872a0e7a21dc14d0c3d0ade16682b686a30f641a8432b87c20caa1f9cd950d8d0f7e0af87ac869f057c4f642fd9ea63d643918f56854f166423542a184be1b0c606426f89d615442a78ee684373f347e58ef10b06154c36741079db613ac2a98f7481d309441d983d5074502ae35e85c4802f508c1b7400b8876002c220801700a704b4066808e802f1a4c33480530dfa000c21d83df01d2096c03e800b0446441413c843d002e418c10d8427020e1ad4013906908fa1be43c080ab0ebe4c0c24e81ec820f041c2e2425b8e7609fc539421ba20a41a4075802708ee289c011825b069e0542075c6f90f02430c981847917fd03a600b869301d61c4c34980eb07be088c00b80e881d703ac1ef822304f219a4029910508761a4c03e84770d664c9c25a90690a1e16ba075c3df044609e43348053220a005c349807d084e03ac99381078a0e41a2075c71301d31f8c38c401787be014c001843b0016005c0478693088201f42558499094e04b41ac822301d6008a00bc08f0cd2014c00186fd07be002c00b82a9054601f400193f919aa23c488e40b980ae03a200bc43b0d26110403e873b04fe0b3c5399105025a02e4047827f093609ba005c3df00a610ec37e80170556041c39d827f059e29cc678801700a61bf403e800b045e10ec1ef82ab03f2041c39d81b5043509fe88683f309d9086e010822301fe29cc0d88e4909b5041e3498905043647742539431002e0a8415383df0006014c3348693099a041c2dc84ad05fa07b413f8dbe85fb0b0417e92dc820f129c24c80030b8a143481e84a9223903ae8348279144d005e10d91dd07be002c117800300a61a4c37e866920c6005c08384df0932142c2ba85110bfe03ac2e289ef03d9144600180530a16086c8ee84df093219a437e83df002e041c831869326ca029c288827f207a1b84696899d0a1a0f742e282790fe11446005800323ba12642ba9063045e447420b883907ba1fb4349806104f21fba285c6931209137e001866900a61bf41ef821b23ba005c083843b087a1a4c48290630d2601f4907833f91264a7c25a858108ee2802083d063087610f4349807d0bae) (q (ReplayFast.packedGroup 6 0x368c2ea91a7263e0bec6c04065806e3c4c32c800d1bea10fc7858035012a0004788905d0a2a0c5c45b8813010a04242398d80806f00340008f110d2e1ea43ce8f091e36019401b80011e221e7478d87a31e3200346fa808f01923c2c332841920b901960008f110f3a3c6c3d18f190f523c2434b8095001a3c340cb846880c7416427b8414806f085c130402f806200bc01b8eba807310e478d4037830238a2006c03908b23c4c0008f1100ce00dc767803908823c3422c8f1300c63c3c0008f110052023c77d847f00d200343d18f190f3a3c6c19b9116806f00e42208f0d08b23c4c339809500023c4401b87a311163c6445a8665062e1e7428a905d1e3500e604a80631e1e00047888f0b0072113478987a90c921e8c3ce8f091e323c6c8f291db1d9e3bec33a8065078e3aec02182fb025e3c54242872301be085c04d869f11b2235c46d90590e2e229c208905703e608fc18a8515061e0a3c072815906de39940d480fc81bf00047888039089a3c4c3d18f190f523c2404a8f0b078e470475d40399e1a0004031846300720004788867b0cf219fc78d8f171df608e48ed8f090f4e419478c40398002018c2318f0d1e1602547878f1101be38a401c848702f63b3c01b88871112223c82c88a723b2105409586430c9e3c548228f1709762e4411f871b180d05ee78580631e1e38a4243803900023c44036817b110e4164209851b1d76023c0218137030a0c1c011417b812a018c787842b086212f425d80691cca3c5c77d82ab23cd037e78680df111622d4785809500023c44792851b062d04ae000806308c6085c12082391e12413c77d40df812a018c78780011e2200dc2158ecf097a2844732406380023c4422f8f1300c6019e3d48f0880c704ac047847f08be3c4c2298f0b088e3c3403182351df602540008f110c9201a43398431110e4164208913d0f46145475d8f1905f61bba031c47f08be3c4c2238f0d0ce605ec43c90cb00c6037c218806700d23b3c1998efa81bf0004788854f0aa2037c78d4063888e3c340008f1100c615342a894f51d9d018e22f8f13088e3c34339843100ce018c76788ff1cc905ee22f8f1308a63c2c32480011e22104489e85150a323aec78c82fb2b2d02562a680011e220254789826d0f3a1e8c3d48f1b1e323c240bd91511df6484c047847f09e23c3c00282f11e1a01a4006417b8a9a000404a8f111e261e7478d87a91e1209b42c68305011e10642ed817b1d9e1544786868f088e509a0bdc06d066e05ec75b8a0c812b0004788809503ee113410a8f0c812b0004788854d04f60004788808f09e23c3c23f858d0a9a025476785511e1a113421f8df51e16016401a84131106204c1888084812b0004788808f09e216342a6828d1e321e9c7848337010605e43c791431df61f8c78b819b1cca0acc04a829526222cfa146c68309e215343a091a70cb2009c3f184771ac2529c909809483ef09b40008f110b1a1534182808f0832176c186868306323b3c1468f0907fe1e9c78c91a703161f941a281f6863309b40008f11011e11fc2c6830508323c2c6fa80350826220c409854d0aa201647868085088a3c3c188c10f13a63992146c28d066e55bc2a0430d80023c442a6827b9e36482c2a78ecf1e1a01ec989426d9bea0004788858d0a9a3c4c3ce87a30f523c6c78c8f0922a23bec123928300b6023c58880c908323c2a130cc67250508562a88ecf0a9a117c8538004812b1a0c2a680011e22037404a8df5089a117c0028f0d0aa2429c7674095842e3c5c341854d00023c4410a8f0d0aa23b3c04780951e1611442558f0f229a38a204ac03500ba00047888da101123c6440487410e2e02543c842159e2e1a0c22291b3120a3c3c77d8e65056613620fbc2431e0102561878345012906fe21480011e223c3c235865b0342222c45a83170f4e14540d2d05d1e310686218842d0cf219fc25e8f171df6399439887d523dd065e21480011e22199482e8515062e22c486584310ce619e433f8f131e2e3bec228850b20c904c608480850dde00c417d8eba81db00042148081081e11a43418f111e021abc78c851922ca21fc45a83170f4e15342a88f092872037e19b8ece80a719640008f110d5e3c043188f1b0a9e45d444588b5062e14543b1400186f23c4c000845d1bea113c78584431e1a017402980c9806a19248e6808f101611fc1e74095a2c23bea029c00106f23c4c30b869d059e00f6279808e8003186c000400da3c23c5c25d838c80030de40008f0d0896003401e824b04ed00f61308f0b00023c342258df5006a0de4789803d11b2416427b90c4807b00f400680011e1a0de478982611e16192478780531e3615a429791e12bb63c5a029c3791e2609847858649001a19c434f871b236900f673283791e26098478580011e1a112c6fa800d1e1e13dc250400d80023c342258df504c23c3c1bc8f1312ea085c941822b034a3c240068e65021e014c111400da342456c03e8f0f01e21c748f082cf07f21fbc4b09068800309847858f0f06f210a4233800d000a000401e8095023e38a204ac00106f23c4c24380c901e2478478b84bb012903261bc8f13224a21e438b8039000219cc77d866f00d20324273810923a211cc147959b06e103261bc8efb1e26192487880c9044500f678782611e160de42148467001a) (ReplayFast.packedGroup 6 0x1a5c5738af501ea17ac26180bb15ed037e52d807315e202f40c2808f06aa001c0588aff15ea13741d4840d07de2bdc43888ef01ce1a5c34e80f515cd001e03980bd030a001c5758aff15e20f041aa808f09e2103457b841901be2ba406b93cf27c612cc0a28aed0d820e0206fc54b15e9001e05e818514b6001c26e8af4800f01cc57f8a5b15e202f40c286cf01be1a74573869706aa023c07a8af7272a140c2e8858d095a2444410811b0232001c06440f589e2166c20c889908c611b403880990b5e008c85f80a906b1037e047807306aa2bfc52d8af10d9e039c06f88f5100a23cc4018a5b15e2163457b811907e202bc1b087b081cf023c57f80bd030a1cac36086cb27ea2ba206fc4f111da23cc7fc8803272a2bdc2cd8fcf1d46274c08d80811bf102f63f1835480e706dc024c0e7017a012403981a906fe0b141a381850d960b5c16e81631bb610843c8886e8093039c16b80bd05ba08243f282d500920c8420287d301ea088a024c2d705ba023c02480de8333066418240e781ce06cc23940e7817a0b140738131034206cc1908209068e088c65787e5059d068607381310fca039c09882e1041202f41a382c505ba17ac0c284e9184a06a413b890906aa0dac7f8848081cf039c16e419985c20d1c0478217039e3a2c00640e78332592c07341998412248441981a903660d544088222817b0b140d980bc81eb06b41aa40bd85ba02f416a82090352088c1aa80e30a7902f61d982dd0412023c3f281850366088c23982e1017a1d5c0d4835501c603d406b832102061bdc7448e870a92122205ec2d704460b8405e80e783520d5206fd50906a9020e1d7827480e706dc10481b30352061411184dd02b60d54162807306421fdc37b80e7105a168c7fc887709d501ce0c281a102b60d5411180e3033204c418983f310ca0c4c1f982c504460d54071817907a6061404783470d963fac74286f11c22128c25c82b5010601cc15986e70726037c72883332a5d06861aa822301c60c4c0d041a581c6068626e8e7e832f11dc9a240e581ca2f920c2c185036e0b3a0c2c197030a2bf20cbcbb309262dec1e183a914e657ac1b3886a830b06ac167417b87523f9a098c2d5193204b616a81b5176e03f45bf8a7707521d4caf5412b836a0b52059c0b302063a1a07ec1b705a903be57a8af115d21f8458040ed871e463a06fc27705c2023c1a381e70115026e25d84bd1d2d02562ed852c8117073c0064089853a0b9c15d83250ba63732042c733282d020e1b581f901dd019e28383a080cb04fc2bc405ba79e023a02cc05900b6154c2ad8e9e80b74e4c72e40599d423ac42a88e6280570284080802b01fd014e06b808e803f007c84e40399d3631dc74a4037808201141c8402f938a04b4111401d8faa4e02006c01d001a37d40008f1100b2016c02e8ecf1df63c340178f0901063c4c3ce8038805f00346fa805b1df60174786869300b23b3c0008f110f4e1e8478c8ed51e35007604a800d1bea000478880371e2600bc78d87a10f323c2478c801d011e11fc0298f0b08a210fc20c8f0f1e1a45d416e8889111e160c4538813073e04c47328223022228447144053811e11fc00e80371e260004788802f1e361e6478c86590f423c240068df5081e00d40298f0f00ca0424042880b101a41644538413062a145438d86ef03d60db43fa405380023c440178f1b0f323c643d08f09006e3c4c04a800d1bea111439c8f0d26ae014c77d82171109019600e822300023c440178f1b0f423c2401b8f1308e608241fe83750063137435682ce803b0004788802f1e3602540068df50062145418b88b1219645d400e403180620076786808f001a37d401b8f13087e3c2c01a84450d0a0004788802f1e361e6478c87a11e1211fc0328217046e022477d880b101219f482c8717082600740fa851b1d9e0c3c75d813700f605d40d889de80cb175c7878f0b00023c4478d87991e32196404a800d1bea07ac8b4871b1e2a12bc25983870212043c3678e6514224c0a018c0011e2200bc78d87991e3200dc7898095001a37d42149175011e2224447847f09e2229c4098f0f08ca0e7c20e8e650062085c8328f17097645345c88e291422160a018c0011e2200bc78d87991e321e847848095001a37d4044808b0062042475d86cf05f644542c1402f806e3c4c00680011e22037c047802f0d5a1a9c279806708ca3c2420c87a7034900be04780371e26026c20c802f1ac23c62017c00d1bea037c78680371e26026c32d809500ca1a0c35780011e221e9c78482371df600bc442409b801a37d406f8f0d00ca00dc789809500023c4478580351b4203b40448f190d56417440785150135037e03280371e2602540068df500023c4421f8f0b006a36840448f19101e22d418b85151ac1019601b8f130d0600346fa80011e22085c0338f090f4e087c78c8efb0cb21d0401380df087e46848ad806506820cec4f591670ec6049c6c082ff094d037e01b8f1300023c4410b80671e121e9c78c8f010e7202540068f0d037e037a033c0671e1a023c23f80371e26025406f865b08a2465c787871b0e62068478b8889097612a206fcf0d001a37d40008f0b08ca1ce40764067806e3c4c04a800d1bea0004788843f1e16019c78c91650a320eaa04dc8b5062d019e01b8f13087e01946b086590d06))) (q (ReplayFast.packedGroup 6 0x57dc1054037821200dc05d86ab0bbe106c23a84b680c70b3c084810b013a22ac23a82fc80af1e1c02f8109154a0a04977820506c600dc0df873d01ed00be236865703d500060db8049021206dc239802f0b2e018c10b8001005e06dc1d286ef0116113c22d8e8900ae3d9c0648f8e80c700040db810908e6029c03183a50dde022e744810f1efd000601781b70116029c13b81b703521624084847301820ed404785df20620d7c0d6800081830d8c1678277058a0b8418285d10d3a046a031c1b7021211cc053802f0dde0e941b1854d006e113c221845b06e23e6c7de8fa30c9200d4339805d0862018c44340a78b2e00ba045c02f0b2e06dc02f8081021206a4047808b0bbe0ed40d493cf031a034c86a807507fa029a045cd211c4203fa018c077212900be017803107a606dc08483b50352017c162808f06aa022c06b83fd01d2040c0ee84ef21a5022e04785df036e017c0178031010204241da808b06be078a045c5df076a06a41b5808b199a06342d780d300ea029e97990d681170dac045804f223a4bacad690d70259022e1b591ed048500be01883d3036e0ed40d4805f058a023c1aa85df07fa00bc16780a7018206340a4808b05b203a424881c10fd503a604785df031a017c170801302a6013c182852707224aa4126825112120c8407085aa81170b840d48355011e0b141a3813506423354074804f001a022c0e78a09016d03a61a382e109222ffc0e09535016e079404540c180be0b84047818101ae034c25283470d960ada053c1a5041100be01883fd036e023c02f80810fca00f401780f701ae034c0608363080a2ffc9874031811e06dc02f8109076a06a42ef80312b4e23fc852810307aa03f416781190f7617f486e80a701fe01dc2bf849101d104660db80fd059e06a41aa8209020a04c207ec1a9021200c408181b70fca0b141ea805f06aa0b5c1709587026100c60db81a90062046407e8354823306dc1fe82cf03ce05240c0811883cf017c16b835705c10526040876a8233177c0db83b5035203a60c680af06aa0b5c8e982088063017c040802f0302035c51f811908ca11ac88e80e9021e39941048031039d046651f8081117600bc06b85df086610d42d7811908da106c24d911d02be289c2bb82c90ed20524787835504120b840718ec105b63aa20a4c10f1cca3a0c7448e571cb608a40a44119810210fc074810f1cae046428d830481d30b141aa820905c20c14071875d0dde3aa205dc03d09fd00de08481a9006e099401e87eb01760d8c1fe966501ae077429c832081770b3c131826b0eae09a41b180ba806f08f401b83fd058a0b840478a6923c64f3a01bc23d06c604240d483fd006e1ce4a38823f1eba07f4175403787fa363c1da88bd0cde117403786e91eaa34949db80370b6616c40fb80e903cd08fe28f832108be03844dd933b1cf108f61b181ad076a00341fe835f25ce17741d24237863e10ba0e6c147039a15d2116c0a90142418210ac50f156d08361df8c1a837713ecaa840fd837613e4111820901fa0b5c8508833124249220ddc3f709f2063c3f281ba810b02142b341f595fe2bdc1718af080e708340fa8072841b0b1404283ff05d20c144a1835483ef08f470641f583ea0b12012c02512c20c8a0fac7e507fe07dc1068085004a08dc1d4821503ea4d8c1164237a0360c02116d01b0459085604287e503ee083401283a907fe0fb44368ff90f8a174426f8af6841b1f9417441f78fca0ba43f28961010a0c1419183ff203507d63aa8af683e71164a24823283cf456c55140ab817e02aa0d3c1ab0a56069a0dfce351ea6043473c41a78356023c0df81a72b66078e00681cf835a09da0dfc1ab011e06a417482c5010a04c43f888a1064201e410441ad89da0b820d3c1ab035200f404287f0820f09bc083404b80963d7a0d0c5d723ad058ea3e8416825b435484a84b682371d5c57141199c06043c73d40e786c24cdc4aa886b0b3e4ffa043c057010d037e23680df09650396185837481bf416c35a9344817f14a42e240bd863a0a741798d51041902ee1fe853a816f04b4a9b82768147107c4c9831a810b21ec0d387e5011e02dc23982e101be0be416b83570f76180464784790b9e02ec3ab822305d202f404284b300a6028c1a3408586ae1eec3008c8f08f2173c042876d017e16243d7899b120502fe283906b028a02fa06fc473060a02dc05d82e1075a1f941ff82e9272a245440288fd0642258461982d6816f088c10480bb0f6e023c03982dd05d2017c2f582e10eae02f401e80b7060a167437793950a0617442c684ad1bae242445c840f08de57da05bc08f0bb602ec1118073017a106430884af1c9e51b40478479044601cc17483ff0412014c1a380df016e505c19086f101c9037e05d807300a627a411182e900be0b843ab83ff011e0d1c05182d70efe18b43c286a7126630f42ac40bd85d2017c170875707fe023c37086d70dba1ecc1a3862d0ab902ee0d582c4800f001c06d807315e20d542fc808f01620f8406f83bf15de02ec57483bb04a2035c43284d11a5a18fc0f140bb80e62bc405e818515fe037c1df8aef0d9602ec4888871272a309486783f115ee2bb43a78d6e817701cc57880bd030a023c1aa800701622bfc36586cf14b6037c1c1838507521edc42588ef11aa043407392770e4e) (q (ReplayFast.packedGroup 6 0x14340f242658226414206cd06d056a4c6c1c980d90331098e724849e84c3024c235424b897e3a3a124c4bb098a3a42121c149236508fe61685f31a3508f60e381e4845b406c56e422981fe12d20edcaf7151e076c54142239506598c84741bd837a3ae434f404f826e013c011422180b61b3a10cc51322f5053e0a2814f141908561b2900684271ad437642118836014a105d5352d0a54d46a4834c84130f6412c420386ea40fc1b941fd8da62be20fbc0ff20d6150c09b802283df0d4c122835c80b302c402c41e7a20e06d20f2c02703960a5a00ec1650b7e4c0c35c801d0afd078e8af919e83bb03fc81241db841a2a020e9c429034906c628381b083a30924005824a839f08847bc4001845a00020e1c215000106ee0dd8000837336bc00041a18342000206fc0df000106deb2e800081eb03d400041b5956e00020d8ce590001055e0ab8000835f09e400041ad854e00020d5c4d1000106a64408000834b291c000419f998200020ccd657000106468308000831b1f2400041658bee00020acc595000105362cd80008293166400041458baa000209cc7e3000104d62fc8000825b17ec000412383560002090c7e90001046e3f38000823306c4000411789e20002089c5d9000103fe2eb800081fb187400040fb833e0002079c7ed000217e47e99485092d03a6000868d0bae273c269802681c300045ff821481a3190427e40cf8566033c83685ef01e60f6410940cd8c2a0002064c90523660aca060c1b9000102f625d8679046d02de00085d70d0245ac308871280ff00042eb868100fd0226586800080e706bc000405b836a0002029d1270001002602d8009077609440c08283009e0222007c0010bee41dc05b40098aae00643f68001001e07e40da83bb03561eec1f0840305960ce4004965700a60bb4039906d0c3602ea039c0010bf21eec4714053800217e43dd88e3028d002600080530776100c1f085f90f76003c0fd81f904a2002496a8de703a6051a029c0010776100c2fc800f03f20cac9e792d5028d003e0008019077609442ec800f00d6023c45080d7279e1fb43dd85f907c2100c9fa805300120b2c09c93891e0601cc296815880a7000404788a100d6014c00783bb0f7617e420193f505961b8c9c4807303d502ee00085f70bb22adc01885c4816f12442c0405380a601ae30d800080a700040da800f077609440d5806b093a014c0a640a780e239aa035c3bb00d6014c84e406b800208ec001806b1e0600640da80bb0d9e003c05b83bb04a206ac0498e6b017a0abc1f080a6817b0ab48528203017901ae00081b5077606ac159812300d6595a05ec521093d01ae000812300d603fc6909095099a023a053c521014d02ee000800f016e06d41dd8251035617642fb805b008612442bf858100e24b540b28283204e000c8dc85c5212a0aca05bc001036a0eec12881ab02f201942bc85f7026e4294b2b82b3055e0e6c47140a78d9e05e43c7849e801f003c02d408b856214bc157403f807e0742039c0010bb212540e1400f84a20f641dd8d2d0032003c047955f114240dc31f87ec801f000412883d9077634b400c81b503560dd40458011001e034402780730516023c37180ff057224a43f6408b811e0eec06b808984a249ec81340859bfe0002039d03903961b7c8134019836e000600c80010fe9009600689bb043208946fd40198032000600080fa80330ba416280190002088c27c83e701160b54039808f019a352c01280850b7642fa042c001044613e4039882507ba120c397946c804b0ffc042837f02f20dbc76b401987ce0ffc1d4808b05aa021401283ed10d621747f885fd0002088c039801906aa023c16b82090be64d8c9fe832101b61c2465882bd1a960b8200cc3e701160b541ff83a9010a00941f6886d1ff221ac4278001044613e403985070bfa1edc3dd83dd1fa625843c385dd0de21c04382872f0b8a029ca0a8321016e1dd4044847d13fe0dd400c8e791b1a0e24108886305223cd205bc00104463f4c2fe87bb0a0e17742e280a70de20f7404286f9058e1d3ca6685d3016e02ac1dd80bc816f1774283966b23ae109429a81c08113000411184f901160b5403980850eea009c0ed80bd25760222053c0cd2159022e1f3890c80c711b475e928280bf12ec25e8f5b01e239e202bc24720c611aa024c2d90f3500de700950d1cf10006000808506a90006162805f05c20eb410480e30002039c174400180021f940008d7505aa0b14047805f05c200dc16b820910221b4c41683211ff2228405b92a9033100dea8d80e304110006162820910f60d541678001020a0b52000c3d7075a1edc104887b06aa038c0bf82cf09ba1fd40248757006e0d1c7f58c2500021bc4484890f12223f4c42d882105ae4b1408b82bd079220d201bc05705ae21ec1aa80370fe9015e43d808f07ae1d5c1d683550412102c0a293ce806f01243f585fd07fa017c00083b51fa61e1c37880370642038402b8aa503de0a6c42888551ff220cc85e85250241015e1e680e1059e1fac7e986f10f0e21841fe805f02b6064441688311ff22084429891902260a6488f80af07ea0a7c7f482890e8a45e495e8120806f04243f58fd310c20ff402f83b5035209cc38583f5133a18fc02b8dab02e6365450895a7212a3fa401b806306c61aac23a8245223a) (ReplayFast.packedGroup 6 0xcc845865b00d61192046cf511ea602f47ad403380fe01640028015022e11fc2338227011a132402e818502de1d9c1158033022202f47c6408d842e035c75e407f800a00540428117042e3f1c0239199033e052485589a121a203a400d821908cd016608b8217000a005402c805f00fa01ac7e3407d9c1e381c25d8e0480bf0d945b94059800a3802023c2171e7a485c0124035842e0d740238117000a005423f82171c023d447a9805d006a3d6c25d8679046e042c07b818502de1c7ca088f5926e2009201ac1171ea600547a880051c0211fc10b8fc70292016422a807f1e9e190c32e9439006a10540128f5f10f2017c33d90cb27890166700805d1ea6085c1138f3d1eae24b402f82fd0719011e10b835d022e001400a8e011ea23d4c0238f5b23324a248688f3c808f017423f84bb0cf208dc0878b6303e22cf2002c217034e016c0024037825607f45a0400580d601f401b86cf042e335c0bb804723a204e400a800524b60162002c21700fa005408b803701123d24374846319ae05dc02391d103761b3c0468ebd000a326c49d8273043a0462046c03700fa085c04481210d9e005408b8f490dd2118c20c8287008e04e46bf80270d2a1db4058813124be07d2044c11708b2030201bc21700fa011c08b8015006e01ac2318419030a016c66b81770a2603fc110810705de02240cf936e811309fc0669389107e366a01bc21700fa00542308037232e022402d808c8113085c495805b1ce100de2308047042e01f404086250cb2195c32e8211232201b404881810d9e02243c5811b030e039418480b1026600da044c217023e011c00a805880fb085c08b80150112116403580c100fa195c1088e4f23e606d203ec07d232e47cc8ca855481831a84353828c811301ac0238217022e00542318f490112106420d83fd0242046c06087150ec61ba41358185039e0314282408980b6049400a8217022e118c20d8f491ce2160c0da889301121b841344089802a085c08b8f490dd2011c8e8808908c5049600a8217022e118c7a48047023e04a40c086e9279e022675e80b11591010e021841d00823d2452593cf032e12ca023c05b0112011c10b80150dd20274a75845708360acc03681cb0c7e058c3678125020d058e159841b0c7e072c00a858304b20f648174125841252d208ccf3709763cfa044c217002a045c044806b08c5022608b8459021a01fc04482b313021a1c1ec817c8113047c2aa85bf08ee009c34184610112049436790a7020d043632b84b3023e464403782b300da195cafb84610d4e024400e881b011b041c367407f839618fc03f407da32e160a000c0011fed011615983d905620e7412b901f13b10056046841b042e01f412e8275008a045c07f810d004e11dc25a8015042e110445e8281236646847e987ec821b1a4c0468217088201f412e8275008a4a0a046c21700fa097413a8045011a1a2c349866f032216ec3128477042e0ff49ba8097892e0dca046c07d0322014c10b825d04ea011432f808d012e112c9414097832211e408b80ff042e078433783fd012d02360c88053042e46cc8d08149143a02348dc811c811b045c0c88149143a11b495e84790b863f4c3f68163023206cc7fb808d1c963a540868a731566141213ac685087e0374029425d80fa045c12e843f0ac1097603e825d083609e4219869304e909e607f802708ee11c213ac25d0832106c03e811704f24a7c3da827484f3048410b825d088201146f9837306ea0afcb128419083601f43b1841d0932071c347843704f200842899389025a1bd410189d9073202b4145c05b020509e610b8df32c4a008c13c80cd271109e61b9813f02761d6c072425d824201f40228053038e585421b819108f203fc10b866f012f0fec1ba407d808a0a2c1488279022e0a2c022829108da126c20d8537042e089c07f9283035e46cc03e869322b61e548f48097144e09749bc8cd48523085c08b84410896010409484f484f3052413c428b80320a2a146c0ff05190a2e21f8685008a045c07f821705160a3601386110dae1aba145c449087e113408b82170cb2195c35395f71c9e0a2c0128181030e0392145c479042e46cc8d080d303821fb213cd1b32505025e0b28d19086a057c557407381fe009c81e9668808b085c02282910516085c6d293cf1d79011610b82910516045c1468625086610dc37f827926e206442df847900d611b4022809d2442025ca4880730582050c172832f02f109e608b805300d609e2146c217022e0a3414880270cc6014c03581e104f10a3607f828c8523045c07f8685087e1974013828d88ee18449b885548517016c10b828d00d60a2a146c0711c610a2e08b846d00163cf2144c0271afe07a2140c44125050056330801484f7106c0af4279a32211b2113c279001a08941138e0a84f30034a4f8e0084ef20440dd427581fe057c8348027003611dca8542739ede1544770426f8a260772136c6372ae108563148e24837709b409081390246016c11081bb16e62e3c5cb82e3173106ee3678a6b16e62bd45cb8b992a1206ec4a683a916c62d4459e82150fa22c3a136c0cd00d604e4136826f0246016c283808f15ea2e641e193c1037621ac5a8862127c62c9a137c26d02722e3c5cb8b990ba21d54b03426d82422dca135c16f030909a655887ec83cb)))) (q (q (ReplayFast.packedGroup 6 0x16c002801500d600f4235846d03a20d4c0b180331a622a9c9ee960a82c7048409c82de8107246c4918ff9100a0484041411f8272109caa5811e82531ef40948a3282bb01ac00a8139007a033c1148be12329054602d812114be3924606414b9cde0f2c848414580b6461209ac0cd007a0184afb4133807a11dc36b8228816702cc0bc4043822e010a096c06d03ed04ae0028fc6825305247b0409b87b2026a017c005005d04960e88004823f00f40f9411b81fe11c208cc6ab0295044600291c881c30084070410f82923462085c015052504260a49306820f005499140f7828a18e2079c6b1000903c60a6889881d305344d940e5828a4caa06ed2ff0009034e07f861081a3001435740cf807a1cea064c159036103160ac81b68183356400240bf8dc2014a05ec1450a8102d607f80b4816705340ce409b83f20ee44c48369057e07fc4238bfe8113016c04483d107862b3a044c05b15060f14548408381062df4591951f16e9020e3108b31272a2ca203ec019024621ac4368ff11ff209dc03ccaf115ee4e5457f407187e253f4485405980320634a8d8b5e804f016c1168ae4802b1ab4002c121011e016c0d38079007a00140139021002a052404480590086118c374841b1c65016602d844100e210cc39e81c700a5009e02d8079114200140b281a7022600f40a480271a324c8c235846d086a09ec20d85730e76018c0e585c503ba45ec0758031138a0fec1b9835d0542297a013c005007a069c0a4816500f2044c35086a70e6a1cc40af80630b8a009c232841d00b1018e2df81e480b3016c0028165034e00f40ee917b0afe407c0318058804f016c0a4816500f200c421f82b323422874013401580b600140d3811300f2335c8108015088201c42d78d2500a60e3c1c98562802b016c0a487bd02ca14340ee81a7007a15fc0218bff2795001602d80791142069c01e86cf016600143148631017a005439880c900fa335c22c8fd50b5e158203ec0b3037604e401e8085001a01f4112809b026207d44db8b7d1646020c5ba409b80b604e452f8a6702620e9c8034015807a01e445081a70166001431480bd0136005205ed5b30e8e07a2059c0a5016606ea04dc0791142069c0dd809b014a02ce5738b0b04ce2c0a052c05b14b9026e03c88a1000a18a4318922100b6069c81081bb007a01aca13937308821ba400689fb159212f479b821d1edd016601e837306ba016204bcf291e1d023608983fa80f3069c0488121027206ec09882df011a0d94a528aff00f22baa048c05b016102360988ae70da62c12026c05b0b8616fc8bd962d009a029203fcb7d0d962c8a03ac0990126008a005c1170015018e07f91d7096a2ffc19f87892605017e28e86df0db2034202ec5070272008409b816b147e44441ca848a80b306ec02c8f9d04923eb202cc09b04963e8202ac329017d012e32581bc808b12fc0dd403788da029c2314033827204c2013c68702be0f6415a931b032a0e74286878106962ffc15a8393073a1cd408980ab01a6014a00ac00b000a085c941806b08d64c8c00a4025819a190200ac0ff035e46cc07591a08017085c00282150c6218a400a80270066002c75e8d2f006e468c012820e806f11ac0a4800505860edc3de86370c6218a410b803700fe40341a7840300ea0d743c782a901ee033c0254037865a0dca019c467048607aa013c015042e001410a87bd044e0dd41b9833305860cd401387ed006a0d4417a86f9236601ac2354027800a468c012c7ed026a25fa00ac06b002a001410b82151e7a0dcc3de86370c6200948d180f2804b0dd41db8251031100560028217042a018a002c217002a00140358019004e045c042846508d6196c20e803702123f1c357908b00663074012895306e6015475e8059008a040c058938480b30dcc09683db040605b40b3817104dd01561b980ff2aba01541ed896512e2080a02ac10902063212023c0d700e500de02d8019004e29ac01b8a6714e605ec53a4037826200140358015022e11ac232865b004e006410b81351f8e1abc019862f012d009610b8375296e0092013c217034e00140358015007a11ac35084650cb609e424d823d02be009c0e3841d010a006407f847f042e00dc0b28a270e62577c1448151008e008c1ba813300aa009499d80f7011900de0358005002a00f423586a108ca196c13c849b083a021410b80372bbe011e01381c70e621afc14481812bb100de002801500d600f423584650cb6107410b902b003204cc1ba81390d421e2c13c849b047a06ec023802511a6127c01b4047800a0054035803d08ca107410b902b003204cc1ba813908d61a843c5865b04f2126c11e86cf093e234c0124035826a5792019c059006a045c00280150066011c02e8207040a01fc02f818480ff085c03f4047822e001400a847f042e011c346820500fe085c02380f11f8e057422a800d1bda08947a98f511e9e078c1cf407f88ce2a6c113405f842e057406e8407001a08948bb8f5280bb0f6479e802509820ac432e868313d500ce02c8035022e001400a847f042e01fc0198f3d21ce009432e86af0c5e1a0c04882bf21320d241ed805d0212043c059818480bb001408b803321ce01fc02c801508fe017402f821f023102460128f3d042e04cca63810b00bb3d4402e808c8067001400a8117042e) (q (ReplayFast.packedGroup 6 0xc00980a1001e009c286808f002a00f40d0811b0e5e2652013c0cd001a000c009819b0142003c03581130b8a15fc3de84330236023a009c05b003e0402007c05b003e02a4080400380b6000c006801f02464252001c0cd000a07e40358113001e004c0708a270866000c99a804c801f00140fc83d9003e003c011825705621cbc00680a1007a0684047400f80d60054002803d0022026423690a3048d003601480c1001a044c02680290182003c397800d06fa0334089806308450036013801f001a023a013c0cd0b8616fc014800f0e061cbc0358113002a04e4002803d01360f640fc922701da0e7412b80ab01ea1bbc37c81cb083619ac08c846d04762ffc105401f80d60054002803d086a0982006c0150052001407a8cd5114216fc237800f0e5e1bc40dd81230a9a01ac0908139007a007c076804508da118c029809900ea10a40c08051059a288c0a1815b0af601540f795e30e9e009c006803b0096167c2f8823f17ee26645fe404b80760484267889d1ff201e201dc5f30345009e02d8121027202240ed8a51004e2b3a006c1bb01c62bdc00a800d0076015c02e851b1ec900ee01d879d1d920f1c7b4403b80d6001410b871b1d863cec01d86750095015600a8005007a01ac236823b00a9017603580151f05015e00a8ec480ab01ac00a880080a3001401e801500d611b404c812102720dbc377824503da385c08e4045824200540029155083a106c04681ed2ab1007e00a800501ea335445085c30e5e048401e82a9054623c41b785210dde007c8aa911d037e054200fc2a305521cbc0358015000a00f42368053046201d40c3866b2aae072a007c05b005201ac0908015000a00f406780dd056607ec028846d046a003c51e801f19aa03d404685210dde06fc5598e891f5e01147e1401f819a1ad42e18123022601547a08068801f016c0028029056600f400a806b019e01442368231046a026423181fb0182044c09a800f0302061c06480d9072e0e6c18185750dde0472007c0cd000a00f400a806b00a211b404c80dd0182048c09c89bf003e01d404693550a1e1e34007826480a3033406081130cc2057c2b980550b8a141c286842728620654028838f033101560028a3d042600e68258008805306ec01e80390212044c014804d826a023a014c03900aa0134002803d002a01ac2368099021200a437880cf147a06a4ad6809680ab0134002803d002a01ac01c846d013204240f080290de2033c0898181011e04d40328479011a56b2026c0290de2042c0474039819a016c01486f1002a033c33081230122013401c8113007a015c2b98055088201742e285070a1a50c4aef81a9138a2acc744405d8cc228f497e821304a6123a02ac0cd00521bc400a80cf0cc2048c048804d0ae600e409c8005007a06b4119848d00aa03140d2953f00ba446a02bc4330052048c0488056809b00f40af89a50866356a01cc0cd00b6005401486f1019e19840918113030201440c18039009a0154213849900c210cc0588057807a39f425d8e7e80ab033433081130832141c138404d819a005406786610226042c1418067084d00e600a80290de2033c01c805d00a900e6028806b002a4c74ad682f7015900a60358015000a00a4049805700be08ec01c911d009a06a498e80ad815a3a52026c0cd0006044c0268a270b8a16bc28391dc815b016c09180b08073016c014800500be08ec02b80930132048c058803d021201ac00a8139015a0604064808f0b5e333401c40ad82723a1c38c86270d721aec0f680ad0119017e014805f0866110404bc065011d01a6035813902ea385c9814065819a00140498099024201ac0898015027204d423c84770e32033c0e38a3d01d60234270405f819a015c0028029012602642a6806b002a085c01e871b08c6017c2bf80c50b06070c2df850d023e16bc08d866d0d121a4404b8f7318be01a4218888f111a476446e921f077a12f4759864b0d3d017e066801500d600f4231800501260264089805f0832106c032816b17fe446c07585af034209e43978bf480cb033400280930132048c0358121002a04e40ba80650bc200842be824518ee24fc1b7405f80b60054035803d08c6001404980990246048408f81a5223653940ba907706de58b40d44057819a001401480930132048c0908113027200f41dd805700be3004063813f027a05ac1d083e5050a02ac3978129134a11046e3405f8052001404980990226000c0ea805f00ba04543778c9d011d01760668113000a0264049800300be16fc0ea823b00ae0eec0358441232a0cf40a591dd015601741a1414b819a035c71c938902b9015e066800501260264035811300ae000c0ea81d900be16fc981911929a204562df806b017a045406b80be822b0334089801504aa04540108f4125fa1ae406741158776379c293819880bf03345138a9e80af03341dd80050126026403581131802031c010850f03860e84219828525fa017a014c0cd00d6044c00a8005007a043c235846d086a07440b183bb00520154600824700ae0cd41938a1d1b4e450421d805f0296066202ac0cd077600a4002801500d600f4235846d03a210d409081d7045e19a400b8da7022a05a42c04029819a001400a806b007a11ac23681d10242044c2b88029048e555400b8003065e01545ff41638246) (ReplayFast.packedGroup 6 0x200ac0030e29004e00187ec8023000c0c2400f96fa01fc591847b16e9003606b80388017000c040800a800300040474005a01a0022000c1230006016c000841914e6003c0098a5f154e0034af5886d1ff2007c36588e714d9000603581170026001406f80010022060451f40118002045c035800508ca10d400b801301be0054afb80310f0e00449814015819a016c035800f002e045c009800501be02bc000846508da297c3dd80ff0d82195c6c38c83039a0052002c0030002004c0028433086a008402981910d82376c32f8479257a016c0078013154e048c046800d156657ac4368ff90f8629d2010c435001e005c0358041232200842df8479038201d4078802a804303343dd80ff144e16ba002c00300b601ac0078001002e045c0098a5f08c6006c05780050d8204446ed86570842320c11c82d1002900160668e4f01a615fc2be896d0d5647ca000c0cd0026005c03581170042008c231800507c25154013801b23220904355823905a2578409181790001006e029819703210006066805b0042000400b806b0046045c231800507c251540138043013a090411c85310035009e08b8093021a0342002c013000a003a011c00300b6008403581170026029c22694270842096a010c00f00260014001805b022e01ac2368a73001e004c00b8a5f07ce037c98a84650146002c05286ab00f602bc8d983e100420d4c1f8808b10da0934ace8a748043000c02d8017001e004c52f8a73000e29d41e18bef2b2a432453189d70699006e977805b14de01ac00783e71c9205e424f4013819a005c035811700361064009801d00421f6467c945503161e4428480bc8043006c20c806b022e00842a3818101290086009801b083201ac08b8021284e4f8c2a44021819a016c03580170042505c0a3811700361064009874f001e0f9c00e869701ae392425986c10006016c0078a7307e221ac43688711fe23fe44778a7d219e1c9437b8ad88043000c02d806b022e006c20c80130046003c1f38017003a29bc3ee8037016e4194128863f0a12049c074808504824e1c131401d803a0082011c6250cb2509a010c0cd07ba106408b8d7f090625fc24b878519f240f432c81b8803b106408b800301ae505404a80090a9209b43894013819a006c00b87bb0a0e28fc0ee801d0f0e004c0e2401d819a006c08b92bd147e141c20c806b003a06040599415096604bc2c0401d80b60334001800f07ce005c00d81171c924af451f89df0f7601ac647850703ba106428a825f08fe29cc0c783e30042009c3ea801d00762fa4200802302ae0514096804f0eca00b4501802f2346085c14780291c2a00fc6fb40298052391c746809f0172205c0434029807e104c7338e2b10f2027c8d680b8804f141ca0b8ab101ca196426d40218a0e053c09b8d571b02032c09784da8037035c0668017003635fc0d580328037035c066805b002e1eec013806b0faa1f74014811703561d8c03994550d16118c01e88930afa29bc00d8ab3043604dc9e7401b80360084046403d819a016c00b87bb00d603fc24c9389144e04ec09f814114de086c66791a9156500a600191a32ab640443774027800601ac00b8117004e00a406b84b3035616dc8d189f10011008e06a80c300460724a2e403b800606ac8cc80d5018618d43cd40299afe035c0d5803a804f000c02d80270db6106c00b8123279e424401d89f10e26040c34580288077033400b8033892e00c6007802b80b600aa013c0cd00b6106c00b800f004e35fc24b802b94da29d41068a64804f106c08b80270c6e18bc02340278006016c00b87dd083a045c013868b0e2600ac019803100ee4de411440338006009c00b841d0fba1a2c3898251120210d4093402b814618d402440278006033402d801700d61f743ea841d022e1eec01480270c6a066c38991a30b065154289846b03ba01d4a75402980b6005c03587dd0faa107420d8117001e0f9c16c8901005201d4037806d09620d741018583093e29ba014c0cd000611ac09594550e2609449bd402780b64fd4081401f80b629d200bc00300b6048c539800f0262296c53592811246201452c8a74802b016c5304013829205cca2e401182d616ba007c05b0032299a006c05b14b50016001805b14e629d45308a5f0782093c365856b2ca2320c43685d1015e0b4c536941514c5000e02d8005027204c400186cf17da016c006800500061b3c09c83e90261003602d800500061b3c09c808f02620f149568923100a18840798b30800b016c0908a670376063402d80e300061b3c09c853d0261000e02d800d000623fc066805b024600142838003001a01ac06285250a6602ea002c05b001a023c00880050882048c000400580b600140088099001e003400f800311fe06ec06d806b0386160c011876d002a00cc02d81bb0242004a00ac0f9006604e40908331010652e2009c5f124be088c09c813100b201f4038401180b60334007800d003e000c047802b11fe048403580150272001401e810f08d611b40e8810704f6106c1b7857304f2033c0d088931c3a0b0c15682a5004646240a1400f80b6023c006801f000600ac09988ff00d6048400a8139021602fc4b181e70882005c0924003801a000c0098011001e028400280270402023c066806b022603ac08d402780b600340018103001a))) (q (ReplayFast.packedGroup 5 0x1884323808f15ce2ba400680fd00070a2c001400f801e004e1e28130801f21ac48b87cd0261002e005854d0246000400c80070025002e091800b0442003c00881310032000400a8dcf011e2bc457a8aff00362bbc002803f15d1006e0008019041a0d6c57b80431f61005614580911d55003e0058011001e04c400086f101f62bd437b8aea801f000400c80110f421e749398af0801700643e580128007000457a8011002a008c57540018052009c00d82210032011c01085f3031e000c0bc8025032620bc0258001115e1db495b40038442023c00880190f76002c08b800f000a035c0d58002801f00440258b7d0eaa17443db858d011e011c0bf800f164601fc05a80af0059006e01380290032011c010801f0022023c0a6800b022e007420c8b7d164601fc01c802d0de202bc01a801b19f100ae03580fd1d45007e013822100520064089818f02f2009400f8001808e00842f981931fe221ac008801700022d7c3b980fd1de90006023800112160fc200fc18f02f250e4526801e804b011c0b08b5f00022db200fc76d0f76011c01085f3032620bc3ec88af005e007c01980250a0200ac2af8589011e045c656402f808e00842f9819310624154237803b006e10a40174037808e00842f98037099500ee0238021006e38b2017c0470042063c25d808f010a045c23c80411cbd009e00880290076011c00b801901fa012c0058b7d0ba2009c0078b2304fa24243788ff11fa600bc5af4027811e006406b81ab1562000c00489f101f5000e0258b7d0eaa011c00b8021031e0a2c59c8ea90046000c3b1400b811e011c00b8019004217cc1e180011fea0124013803d06f6035c0d5800b06a6242c8608b1908122d1a025c04716ea00045d0403b8052023c0ac80f708f2106495e8a3f030207140aa8053025e00ea01bc017002100a6023813100520042016c047006e00b440f838306ee4c12024cd230eee3fd2023c019011e2dcc0238b9707860ea4af5840d10da3fe45c78031822e10640a680490302055404a803100a501260a68419022e03a42a38e4f0e9e1b048674047972e063c00c8b73011e0f0c1d4840d171e4f8c0048b510122039a021c7bb0a0e052495e8a3f0086054c0e089de807f1b2c00b87871fa61bc401f827d11d6168c2cf85d11136131c0e98af6808b1eec00940019b860002021c0cd03b9010602d8ff6807f4fec000400780b6001a01ec9b70001000e00191a2807703345f440399fd6000201bcc05000100ce06683de8063000c837402fa1420002016d4af000100ae0669454805304140004027a73e0002011cea7000100860718000803f03342e2401789ba) (q (ReplayFast.packedGroup 2 0xa2c0d5802b1562002a002c001001a2bfc04780030f76002400293e315de083457b400d8002000c047800715ea2bfc1d4801115d200fc57783bf06b60fac80d886d15ee3fe4018400381fa00640008045001a04c43b88aef0022000c00280ee801b000400c8af10002003400881df0261003600780010026) (ReplayFast.packedGroup 0 0x48c00c800115e20004001808f0022001c57a8017001a035c07e80050122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39760 : (runProg 6 (evenMask 217) (s39760,get4 s39760 0) p39760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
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
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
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
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h78 h80 h88 h100 h103 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s39760 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z4478,Z971,Z971⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5279,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z141,Z3639,Z141,Z141⟩,⟨Z1140,Z4772,Z1140,Z1140⟩,⟨Z1930,(R Z5501 u126 126),Z1930,Z1930⟩,⟨(R u113 Z2602 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3863,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1353,(R (R Z4936 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨Z2815,Z7494,Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4104 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1473 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,Z6408,Z2238,Z2238⟩,⟨Z3041,(R (R Z7665 u24 24) u88 88),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z998,(R Z4592 u103 103),Z998,Z998⟩,⟨(R u100 Z1753 100),(R Z5301 u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2495 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,Z4802,Z1186,Z1186⟩,⟨Z1963,(R Z5562 u103 103),Z1963,Z1963⟩,⟨(R u100 Z2660 100),Z7143,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u80 Z381 80),Z3885,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1383,(R (R Z4954 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2157,Z5843,Z2157,Z2157⟩,⟨Z2846,Z7524,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z758 80),Z4204,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3062 60),Z7701,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1035,Z4660,Z1035,Z1035⟩,⟨(R u100 Z1848 100),Z5347,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2521 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3756,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1286 93),(R Z4847 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1990,(R Z5645 u126 126),Z1990,Z1990⟩,⟨Z2734,(R (R Z7230 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4054 u12 12) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z4973 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2183,Z6004,Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R (R Z7575 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4280,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5206 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2323 109),Z6564,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3179 u64 64),Z7723,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3578,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1101,(R (R Z4737 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u100 Z1864 100),Z5414,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2554 113),Z7061,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3813,Z308,Z308⟩,⟨Z1330,Z4897,Z1330,Z1330⟩,⟨Z2045,(R (R Z5730 u103 103) u126 126),Z2045,Z2045⟩,⟨Z2776,(R (R Z7337 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z531,(R (R Z4079 u12 12) u76 76),Z531,Z531⟩,⟨(R u60 Z1426 60),(R (R Z4993 u12 12) u76 76),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z6184,Z2217,Z2217⟩,⟨Z2992,(R (R Z7643 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z926,(R Z4364 u126 126),Z926,Z926⟩,⟨(R u93 Z1594 93),(R Z5239 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z6664,Z2382,Z2382⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,Z4492,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5285 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z6822 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3645,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1145 u88 88),Z4777,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z5521,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨Z1357,(R (R Z4940 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R Z5819 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2822,(R (R Z7501 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R (R Z4113 u12 12) u76 76) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨Z3045,(R (R Z7671 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,Z4608,Z1005,Z1005⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3704,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,Z4814,Z1192,Z1192⟩,⟨Z1968,(R Z5570 u126 126),Z1968,Z1968⟩,⟨Z2667,Z7149,Z2667,Z2667⟩⟩,⟨⟨(R u80 Z390 80),Z3984,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1389,(R (R Z4959 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2166,(R Z5852 u126 126),Z2166,Z2166⟩,⟨(R (R Z2865 u24 24) u64 64),Z7535,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4222 u103 103),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2303 45),Z6508,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3072 60),Z7706,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R Z4686 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u100 Z1852 100),(R Z5365 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2525 49),Z6985,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z3761,Z286,Z286⟩,⟨(R u93 Z1299 93),Z4852,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1999,(R Z5681 u103 103),Z1999,Z1999⟩,⟨Z2748,(R (R Z7236 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4061 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1408,(R (R Z4978 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2187,Z6024,Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z7605,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4308 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5216,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),Z6596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z7773,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z4742 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u100 Z1868 100),Z5449,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2558 113),Z7086,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z321,Z3823,Z321,Z321⟩,⟨Z1337,(R (R Z4922 u12 12) u76 76),Z1337,Z1337⟩,⟨(R Z2052 u36 36),Z5739,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2783,Z7344,Z2783,Z2783⟩⟩,⟨⟨Z551,(R (R Z4088 u12 12) u76 76),Z551,Z551⟩,⟨Z1441,(R (R Z4997 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2223,Z6208,Z2223,Z2223⟩,⟨(R Z2997 u126 126),(R (R Z7650 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z932,(R Z4391 u103 103),Z932,Z932⟩,⟨(R (R Z1627 u16 16) u24 24),Z5246,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2386 45),Z6704,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z985,Z4512,Z985,Z985⟩,⟨(R Z1733 u36 36),(R (R Z5290 u103 103) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6826 u24 24) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u100 Z174 100),Z3671,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1160,Z4783,Z1160,Z1160⟩,⟨Z1948,Z5531,Z1948,Z1948⟩,⟨(R u113 Z2616 113),Z7120,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3877,Z366,Z366⟩,⟨Z1368,(R (R Z4945 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u109 Z2128 109),(R Z5824 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2835,(R (R Z7505 u24 24) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4118 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1485 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2254 60),(R (R Z6456 u24 24) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3049 u124 124),(R (R Z7676 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R Z4624 u103 103),Z1018,Z1018⟩,⟨(R Z1789 u36 36),Z5316,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2512 113),Z6957,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z251,Z3725,Z251,Z251⟩,⟨(R Z1196 u88 88),Z4827,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1972,(R Z5586 u126 126),Z1972,Z1972⟩,⟨(R u49 Z2682 49),Z7156,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4020 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1393,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1393,Z1393⟩,⟨Z2174,(R Z5858 u126 126),Z2174,Z2174⟩,⟨(R u128 Z2871 128),Z7562,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4234,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2313 109),Z6524,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7710,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),Z4706,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1856 100),Z5389,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2530 49),Z7016,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3767,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1311,(R Z4868 u103 103),Z1311,Z1311⟩,⟨Z2030,(R Z5691 u126 126),Z2030,Z2030⟩,⟨Z2754,Z7310,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4066 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1412,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1412,Z1412⟩,⟨Z2198,Z6060,Z2198,Z2198⟩,⟨Z2953,(R (R Z7634 u24 24) u88 88),Z2953,Z2953⟩⟩,⟨⟨Z906,Z4322,Z906,Z906⟩,⟨(R u29 Z1569 29),Z5223,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2335 45),Z6632,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),Z7800,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1119 u24 24),(R (R Z4746 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1873 45),Z5476,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2577 49),Z7093,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z325,Z3830,Z325,Z325⟩,⟨Z1344,(R (R Z4926 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u100 Z2067 100),(R (R Z5794 u103 103) u126 126),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2787,Z7367,Z2787,Z2787⟩⟩,⟨⟨Z557,(R (R (R Z4092 u12 12) u76 76) u103 103),Z557,Z557⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5003 u12 12) u76 76),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2230,Z6252,Z2230,Z2230⟩,⟨(R u60 Z3006 60),(R (R Z7655 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z941,(R Z4416 u126 126),Z941,Z941⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5252,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2396 45),Z6772,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 (R Z3314 u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z4527,Z991,Z991⟩,⟨(R u100 Z1749 100),(R Z5296 u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u80 Z2479 80),Z6833,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u100 Z183 100),Z3679,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1170 u24 24),(R Z4791 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R Z5557 u126 126),Z1956,Z1956⟩,⟨(R u60 Z2633 60),Z7125,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3881,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1375,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1375,Z1375⟩,⟨Z2150,(R Z5831 u103 103),Z2150,Z2150⟩,⟨(R Z2839 u103 103),(R (R Z7509 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z750,Z4194,Z750,Z750⟩,⟨(R u93 Z1490 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 Z2273 100),(R (R Z6468 u24 24) u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3055 60),(R (R Z7682 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4644 u103 103) u126 126),Z1025,Z1025⟩,⟨(R Z1817 u103 103),Z5322,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2516 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3733,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1200,Z4838,Z1200,Z1200⟩,⟨Z1976,(R Z5623 u126 126),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R (R Z4968 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2178,Z5964,Z2178,Z2178⟩,⟨(R u128 Z2883 128),(R (R Z7570 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 Z823 80),(R Z4248 u126 126),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5193,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2318 109),Z6548,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7718,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3564,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R Z4732 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1860 100),Z5398,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2550 113),Z7054,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z3794,Z296,Z296⟩,⟨Z1323,(R (R Z4881 u103 103) u126 126),Z1323,Z1323⟩,⟨Z2038,(R Z5707 u126 126),Z2038,Z2038⟩,⟨Z2764,(R (R Z7333 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4073 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1418,(R (R Z4987 u12 12) u76 76),Z1418,Z1418⟩,⟨Z2206,(R (R Z6124 u24 24) u88 88),Z2206,Z2206⟩,⟨(R u60 Z2962 60),(R (R Z7638 u24 24) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z922,Z4350,Z922,Z922⟩,⟨(R u93 Z1590 93),Z5231,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6644,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u128 Z3244 128),Z7821,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,Z4768,Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5490,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R (R Z7107 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3856,Z340,Z340⟩,⟨Z1348,(R (R Z4931 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2072,Z5802,Z2072,Z2072⟩,⟨Z2807,Z7395,Z2807,Z2807⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4100 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2234,Z6276,Z2234,Z2234⟩,⟨Z3018,(R (R Z7661 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z967,(R Z4438 u103 103),Z967,Z967⟩,⟨(R u128 Z1645 128),Z5261,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u109 Z2411 109),Z6800,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,(R Z4482 u103 103),Z972,Z972⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2433 u103 103),(R (R Z6819 u24 24) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z147,Z3641,Z147,Z147⟩,⟨(R Z1142 u88 88),Z4773,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z5502,Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3864,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1354,(R (R Z4937 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z5816 u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,Z7495,Z2817,Z2817⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4105 u12 12) u76 76),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u29 Z1474 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,Z6416,Z2239,Z2239⟩,⟨Z3042,(R (R Z7667 u24 24) u88 88),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨Z1755,Z5302,Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z6925,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,(R Z4805 u103 103),Z1187,Z1187⟩,⟨Z1964,(R (R Z5564 u103 103) u126 126),Z1964,Z1964⟩,⟨Z2661,Z7145,Z2661,Z2661⟩⟩,⟨⟨Z383,Z3886,Z383,Z383⟩,⟨Z1384,(R (R Z4955 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2159,(R Z5845 u126 126),Z2159,Z2159⟩,⟨Z2852,Z7527,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z759 80),Z4206,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5041 u12 12) u76 76),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2299 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3066 60),Z7702,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3506,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),(R Z4666 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1849 100),(R Z5355 u103 103),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2522,(R (R Z6979 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨(R u93 Z1287 93),Z4848,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1993,(R Z5655 u103 103),Z1993,Z1993⟩,⟨Z2742,(R (R Z7231 u24 24) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4055 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1405,(R (R Z4974 u12 12) u76 76),Z1405,Z1405⟩,⟨Z2184,Z6008,Z2184,Z2184⟩,⟨(R u113 Z2927 113),(R (R Z7576 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4293,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),Z5207,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2325 109),Z6572,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),Z7727,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3589,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1102,(R (R Z4738 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u100 Z1865 100),Z5426,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2555 113),Z7066,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z309,Z3818,Z309,Z309⟩,⟨Z1333,(R Z4899 u126 126),Z1333,Z1333⟩,⟨Z2046,(R Z5731 u103 103),Z2046,Z2046⟩,⟨Z2779,(R (R Z7338 u24 24) u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4080 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u60 Z1428 60),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2218,(R (R Z6188 u24 24) u88 88),Z2218,Z2218⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7644 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z927,Z4366,Z927,Z927⟩,⟨(R u93 Z1595 93),Z5240,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z6680,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z982,Z4498,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6823 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3647,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1146,Z4779,Z1146,Z1146⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨(R u113 Z2613 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3874,Z354,Z354⟩,⟨Z1358,(R (R Z4941 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u109 Z2116 109),(R (R Z5821 u103 103) u126 126),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2828,(R (R Z7502 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R (R Z4114 u12 12) u76 76) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1481 29),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2243,Z6444,Z2243,Z2243⟩,⟨(R Z3046 u124 124),(R (R Z7673 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R Z4616 u126 126),Z1009,Z1009⟩,⟨(R Z1786 u36 36),(R Z5308 u126 126),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2509 113),Z6948,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,(R Z4818 u103 103),Z1193,Z1193⟩,⟨Z1969,Z5571,Z1969,Z1969⟩,⟨(R u100 Z2670 100),Z7150,(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R u80 Z397 80),Z3992,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1390,(R (R Z4960 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2170,Z5853,Z2170,Z2170⟩,⟨(R (R Z2866 u24 24) u64 64),Z7548,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4224 u103 103),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2304 45),Z6512,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7707,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R Z4688 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u100 Z1853 100),Z5366,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2526 49),Z6986,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u78 Z287 78),Z3762,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1304,Z4853,Z1304,Z1304⟩,⟨Z2001,(R Z5682 u103 103),Z2001,Z2001⟩,⟨Z2749,Z7245,Z2749,Z2749⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4062 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1409,(R (R Z4979 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2188,Z6036,Z2188,Z2188⟩,⟨(R u113 Z2939 113),Z7608,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4312,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5217,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,Z7779,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z4743 u12 12) u76 76) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u100 Z1869 100),(R Z5456 u103 103),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2574,Z7088,Z2574,Z2574⟩⟩,⟨⟨Z322,Z3826,Z322,Z322⟩,⟨Z1341,(R (R Z4923 u12 12) u76 76),Z1341,Z1341⟩,⟨(R Z2053 u36 36),(R Z5790 u103 103),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2784 u126 126),Z7346,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z554,(R (R (R Z4089 u12 12) u76 76) u103 103),Z554,Z554⟩,⟨Z1444,(R (R Z4998 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7652 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z933,(R Z4392 u103 103),Z933,Z933⟩,⟨(R (R Z1628 u24 24) u64 64),Z5249,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2393 45),(R (R Z6719 u24 24) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z986,Z4519,Z986,Z986⟩,⟨(R Z1734 u36 36),(R Z5291 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u80 Z2470 80),(R (R Z6827 u24 24) u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u100 Z177 100),Z3672,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1161,Z4784,Z1161,Z1161⟩,⟨Z1950,Z5541,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z7121,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3878,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,(R (R Z4946 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2133,(R (R Z5826 u103 103) u126 126),Z2133,Z2133⟩,⟨(R Z2836 u103 103),(R (R Z7506 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4119 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z6457 u24 24) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3050 u124 124),(R (R Z7678 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R Z4628 u103 103),Z1019,Z1019⟩,⟨(R u100 Z1799 100),Z5318,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2513 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z260,Z3726,Z260,Z260⟩,⟨(R Z1197 u88 88),Z4831,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,Z5601,Z1973,Z1973⟩,⟨(R u113 Z2708 113),Z7159,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4022,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,(R (R Z4965 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2175,(R Z5864 u126 126),Z2175,Z2175⟩,⟨(R u128 Z2874 128),Z7564,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4236,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7712,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z4708,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1857 100),(R Z5392 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2531 49),Z7019,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3769,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1316,Z4872,Z1316,Z1316⟩,⟨Z2032,Z5693,Z2032,Z2032⟩,⟨Z2757,Z7311,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4068 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,(R (R Z4984 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨(R u60 Z2957 60),(R (R Z7635 u24 24) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z907,Z4336,Z907,Z907⟩,⟨(R u93 Z1580 93),Z5228,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2337 45),Z6636,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7801,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3618,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,(R (R Z4747 u12 12) u76 76),Z1120,Z1120⟩,⟨(R u45 Z1880 45),(R Z5481 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2578 49),(R (R Z7095 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z3831,Z329,Z329⟩,⟨Z1345,(R (R Z4928 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u100 Z2068 100),Z5797,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2795,Z7370,Z2795,Z2795⟩⟩,⟨⟨Z558,(R (R Z4094 u12 12) u76 76),Z558,Z558⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z5004 u12 12) u76 76) u103 103),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2231,Z6260,Z2231,Z2231⟩,⟨(R u60 Z3009 60),(R (R Z7656 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z959,Z4420,Z959,Z959⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5253,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2397 45),Z6793,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R Z4546 u126 126),Z992,Z992⟩,⟨(R u100 Z1750 100),Z5297,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6836,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R u100 Z186 100),Z3680,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1171 u24 24),Z4794,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1957,Z5558,Z1957,Z1957⟩,⟨(R u60 Z2639 60),Z7126,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3882,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1376,(R (R Z4951 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2151,(R (R Z5837 u103 103) u126 126),Z2151,Z2151⟩,⟨Z2840,(R (R Z7510 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z755 80),Z4196,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1492 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u100 Z2279 100),(R (R Z6472 u24 24) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3056 60),Z7694,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z4646 u103 103),Z1029,Z1029⟩,⟨(R u100 Z1845 100),Z5326,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2517 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z276,Z3735,Z276,Z276⟩,⟨Z1254,Z4840,Z1254,Z1254⟩,⟨Z1983,(R Z5627 u103 103),Z1983,Z1983⟩,⟨(R u113 Z2720 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4042 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R Z4970 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2179,(R (R Z5984 u24 24) u88 88),Z2179,Z2179⟩,⟨(R Z2889 u88 88),(R (R Z7571 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4250,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5194,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2319 109),Z6552,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7719,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1088 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1861 100),Z5403,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2551 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨Z1327,(R Z4887 u126 126),Z1327,Z1327⟩,⟨Z2039,(R Z5717 u103 103),Z2039,Z2039⟩,⟨Z2770,(R (R Z7334 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z512,(R (R Z4074 u12 12) u76 76),Z512,Z512⟩,⟨(R u60 Z1420 60),(R (R (R Z4989 u12 12) u76 76) u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨Z2964,(R (R Z7639 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z923,Z4352,Z923,Z923⟩,⟨(R u93 Z1591 93),(R Z5233 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6648,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3245 128),Z7830,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,Z4769,Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R Z5492 u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),(R (R Z7108 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3859,Z343,Z343⟩,⟨Z1349,(R (R Z4932 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u100 Z2073 100),(R Z5805 u126 126),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2810,(R (R Z7489 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4101 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5008 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,Z6288,Z2235,Z2235⟩,⟨Z3025,(R (R Z7662 u24 24) u88 88),Z3025,Z3025⟩⟩,⟨⟨Z968,(R Z4440 u103 103),Z968,Z968⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5262,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u109 Z2412 109),(R (R Z6806 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R Z4483 u103 103),Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5283 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R Z6820 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3642,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1143 u88 88),Z4775,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1936,Z5512,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3866,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1355,(R (R Z4938 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2107,(R Z5817 u103 103),Z2107,Z2107⟩,⟨Z2818,Z7498,Z2818,Z2818⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4106 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1475 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6424,Z2240,Z2240⟩,⟨Z3043,(R (R Z7668 u24 24) u88 88),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,Z4602,Z1003,Z1003⟩,⟨Z1756,Z5303,Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6927,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,Z4808,Z1190,Z1190⟩,⟨Z1966,(R Z5565 u103 103),Z1966,Z1966⟩,⟨(R u100 Z2664 100),Z7146,(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z3974 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1385,(R (R Z4957 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2164,Z5846,Z2164,Z2164⟩,⟨(R (R Z2862 u24 24) u64 64),Z7528,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4208,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1501 29),(R (R Z5042 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z6496,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3067 60),Z7703,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),(R Z4668 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u100 Z1850 100),Z5358,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2523 49),(R (R Z6980 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u78 Z284 78),Z3759,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u93 Z1292 93),Z4850,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1996,Z5662,Z1996,Z1996⟩,⟨Z2743,(R (R Z7232 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨Z459,(R (R Z4056 u12 12) u76 76),Z459,Z459⟩,⟨Z1406,(R (R Z4975 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2185,Z6012,Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z7582,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4294,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),Z5211,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6576,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3181 u64 64),Z7730,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3591,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,(R (R Z4739 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u100 Z1866 100),Z5438,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2556 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1335,(R Z4903 u126 126),Z1335,Z1335⟩,⟨Z2050,Z5732,Z2050,Z2050⟩,⟨(R Z2781 u126 126),(R (R Z7340 u24 24) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4085 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z4995 u12 12) u76 76),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2219,Z6192,Z2219,Z2219⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7646 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z930,Z4368,Z930,Z930⟩,⟨Z1604,Z5241,Z1604,Z1604⟩,⟨(R u45 Z2384 45),Z6692,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z983,(R Z4506 u126 126),Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5287 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6824 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3649,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1147 u88 88),Z4780,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1946,Z5525,Z1946,Z1946⟩,⟨(R u113 Z2614 113),Z7118,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3875,Z357,Z357⟩,⟨Z1359,(R (R Z4943 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u109 Z2121 109),(R Z5822 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R (R Z7503 u24 24) u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1483 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2245 60),(R (R Z6449 u24 24) u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3047 u124 124),(R (R Z7674 u24 24) u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨(R Z1011 u24 24),Z4620,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1787 u36 36),(R Z5312 u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2510 113),Z6949,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3710,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1194,Z4820,Z1194,Z1194⟩,⟨Z1970,Z5572,Z1970,Z1970⟩,⟨(R u100 Z2673 100),Z7152,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3996,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1391,(R (R Z4961 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2171,(R Z5855 u126 126),Z2171,Z2171⟩,⟨Z2867,Z7550,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z811 80),Z4228,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1507 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2305 45),Z6516,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7708,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z4696,Z1042,Z1042⟩,⟨(R u100 Z1854 100),(R Z5371 u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2527 49),Z6987,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u78 Z288 78),Z3763,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1307,(R Z4857 u126 126),Z1307,Z1307⟩,⟨Z2002,(R (R Z5685 u103 103) u126 126),Z2002,Z2002⟩,⟨Z2750,Z7307,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4064 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1410,(R (R Z4980 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2189,Z6052,Z2189,Z2189⟩,⟨Z2942,Z7609,Z2942,Z2942⟩⟩,⟨⟨Z883,Z4314,Z883,Z883⟩,⟨(R u29 Z1567 29),(R Z5220 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2332 45),Z6616,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3233 u64 64),Z7794,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),(R (R Z4744 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u100 Z1870 100),Z5458,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2575,Z7091,Z2575,Z2575⟩⟩,⟨⟨Z323,Z3827,Z323,Z323⟩,⟨Z1342,(R (R Z4924 u12 12) u76 76),Z1342,Z1342⟩,⟨(R Z2055 u36 36),(R Z5791 u103 103),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2785 u126 126),Z7350,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z555,(R (R (R Z4090 u12 12) u76 76) u103 103),Z555,Z555⟩,⟨Z1450,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1450,Z1450⟩,⟨Z2225,Z6244,Z2225,Z2225⟩,⟨Z2999,(R (R Z7653 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z934,Z4396,Z934,Z934⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5250 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2394 45),(R (R Z6736 u24 24) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,(R Z4522 u103 103),Z988,Z988⟩,⟨(R Z1735 u36 36),Z5292,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6829,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z179,Z3675,Z179,Z179⟩,⟨Z1167,Z4785,Z1167,Z1167⟩,⟨Z1953,Z5554,Z1953,Z1953⟩,⟨Z2626,Z7122,Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),Z3879,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1370,(R (R Z4947 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2136,(R Z5828 u103 103),Z2136,Z2136⟩,⟨(R Z2837 u103 103),(R (R Z7507 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4120 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2269,(R (R Z6460 u24 24) u88 88),Z2269,Z2269⟩,⟨Z3051,(R (R Z7679 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z4636 u103 103),Z1023,Z1023⟩,⟨(R u100 Z1800 100),(R Z5319 u103 103),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2514 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3729,Z263,Z263⟩,⟨(R Z1198 u88 88),Z4834,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1974,(R Z5606 u126 126),Z1974,Z1974⟩,⟨(R u113 Z2713 113),Z7160,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,(R (R Z4966 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2176,(R Z5868 u126 126),Z2176,Z2176⟩,⟨(R u128 Z2877 128),(R (R Z7567 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4240,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5053 u12 12) u76 76),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2315 109),Z6536,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7715,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z88,Z88⟩,⟨(R u93 Z1077 93),(R Z4716 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1858 100),(R Z5393 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2532 49),Z7024,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1321,(R Z4874 u126 126),Z1321,Z1321⟩,⟨Z2033,Z5698,Z2033,Z2033⟩,⟨Z2759,(R (R Z7320 u24 24) u88 88),Z2759,Z2759⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4070 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1414,(R (R Z4985 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2203,Z6092,Z2203,Z2203⟩,⟨(R u60 Z2958 60),(R (R Z7636 u24 24) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z920,(R Z4338 u103 103),Z920,Z920⟩,⟨(R u93 Z1581 93),Z5229,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6640,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3242 128),Z7805,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4749 u12 12) u76 76) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1885 45),(R Z5483 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2579 49),Z7099,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z332,Z3832,Z332,Z332⟩,⟨Z1346,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1346,Z1346⟩,⟨(R u100 Z2069 100),Z5798,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2796,Z7375,Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4096 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5005 u12 12) u76 76),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2232,Z6268,Z2232,Z2232⟩,⟨Z3011,(R (R Z7658 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z960,Z4427,Z960,Z960⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5256 u126 126),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2398 45),(R (R Z6794 u24 24) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,Z4550,Z993,Z993⟩,⟨(R u100 Z1751 100),Z5298,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6889 u24 24) u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z188 u76 76),Z3682,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1172 u24 24),Z4795,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1960,(R Z5560 u103 103),Z1960,Z1960⟩,⟨(R u60 Z2646 60),Z7137,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3883,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1380,(R (R Z4952 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2152,Z5839,Z2152,Z2152⟩,⟨Z2841,Z7516,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z756 80),Z4200,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6476 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),Z7697,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1030,(R Z4648 u103 103),Z1030,Z1030⟩,⟨(R u100 Z1846 100),Z5335,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2518 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z277,Z3737,Z277,Z277⟩,⟨(R u29 Z1255 29),(R Z4841 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1984,Z5633,Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z7213,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4044 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1402,Z1402⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨Z2893,(R (R Z7572 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4252,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5203,Z1553,Z1553⟩,⟨(R u109 Z2320 109),Z6556,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7720,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z4735 u12 12) u76 76),Z1091,Z1091⟩,⟨(R u100 Z1862 100),(R Z5410 u126 126),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2552 113),Z7059,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z302,Z3799,Z302,Z302⟩,⟨Z1328,Z4888,Z1328,Z1328⟩,⟨Z2040,(R Z5725 u103 103),Z2040,Z2040⟩,⟨Z2772,(R (R Z7335 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z524,(R (R Z4075 u12 12) u76 76),Z524,Z524⟩,⟨(R u60 Z1422 60),(R (R Z4990 u12 12) u76 76),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2210,Z6140,Z2210,Z2210⟩,⟨Z2965,(R (R Z7640 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z924,Z4356,Z924,Z924⟩,⟨(R u93 Z1592 93),Z5234,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6656,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3246 128),Z7840,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z4770,Z1138,Z1138⟩,⟨(R Z1920 u103 103),(R Z5497 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z347,Z3860,Z347,Z347⟩,⟨Z1350,(R (R Z4933 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u100 Z2075 100),Z5807,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2811,Z7490,Z2811,Z2811⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4102 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),(R (R (R Z5010 u12 12) u76 76) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2236,(R (R Z6356 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3037,(R (R Z7663 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z969,Z4442,Z969,Z969⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5267,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u109 Z2420 109),Z6807,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z980,(R Z4484 u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6821 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z164 u36 36),Z3644,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1144 u88 88),(R Z4776 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1937,Z5520,Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R (R Z7114 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3868,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1356,(R (R Z4939 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u109 Z2110 109),(R Z5818 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,Z7499,Z2820,Z2820⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4108 u12 12) u76 76),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6432,Z2241,Z2241⟩,⟨Z3044,(R (R Z7670 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4604,Z1004,Z1004⟩,⟨Z1763,(R Z5305 u126 126),Z1763,Z1763⟩,⟨(R u113 Z2507 113),Z6946,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,(R Z4811 u126 126),Z1191,Z1191⟩,⟨Z1967,Z5567,Z1967,Z1967⟩,⟨(R u100 Z2666 100),Z7148,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z3975 u12 12) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1388,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1388,Z1388⟩,⟨Z2165,(R Z5848 u126 126),Z2165,Z2165⟩,⟨(R (R Z2864 u24 24) u64 64),Z7529,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4220,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u29 Z1502 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6500,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3068 60),Z7705,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4672,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u100 Z1851 100),(R Z5361 u126 126),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2524 49),Z6982,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R u93 Z1293 93),(R Z4851 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1998,Z5675,Z1998,Z1998⟩,⟨Z2746,(R (R Z7233 u24 24) u88 88),Z2746,Z2746⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4058 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1407,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1407,Z1407⟩,⟨Z2186,Z6016,Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z7585,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4296,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5214 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,Z6588,Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7769,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1113,(R (R Z4740 u12 12) u76 76),Z1113,Z1113⟩,⟨(R u100 Z1867 100),(R Z5441 u126 126),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2557 113),Z7084,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3821,Z320,Z320⟩,⟨Z1336,(R (R Z4921 u12 12) u76 76),Z1336,Z1336⟩,⟨(R Z2051 u36 36),(R Z5736 u126 126),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R Z2782 u126 126),(R (R Z7341 u24 24) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z550,(R (R Z4086 u12 12) u76 76),Z550,Z550⟩,⟨Z1440,(R (R Z4996 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2222,Z6196,Z2222,Z2222⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7649 u24 24) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z931,Z4388,Z931,Z931⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u45 Z2385 45),Z6696,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z984,Z4510,Z984,Z984⟩,⟨Z1712,(R Z5288 u103 103),Z1712,Z1712⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6825 u24 24) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z173,Z3651,Z173,Z173⟩,⟨Z1148,(R Z4782 u126 126),Z1148,Z1148⟩,⟨Z1947,Z5527,Z1947,Z1947⟩,⟨(R u113 Z2615 113),Z7119,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,⟨Z1360,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2122 109),(R Z5823 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2834 u103 103),(R (R Z7504 u24 24) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z724,(R (R (R Z4116 u12 12) u76 76) u126 126),Z724,Z724⟩,⟨(R u93 Z1484 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R (R Z6452 u24 24) u88 88),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3048 u124 124),(R (R Z7675 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R Z4623 u103 103),Z1017,Z1017⟩,⟨(R Z1788 u36 36),Z5315,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2511 113),Z6952,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3719,Z247,Z247⟩,⟨(R Z1195 u88 88),(R Z4824 u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1971,(R Z5575 u126 126),Z1971,Z1971⟩,⟨(R Z2676 u124 124),Z7155,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,⟨Z1392,(R (R Z4962 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2173,Z5856,Z2173,Z2173⟩,⟨(R u128 Z2868 128),Z7553,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u80 Z812 80),Z4232,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5049 u12 12) u76 76) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z6520,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7709,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R Z4702 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1855 100),Z5385,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2528 49),Z6989,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1309,Z4858,Z1309,Z1309⟩,⟨Z2003,Z5688,Z2003,Z2003⟩,⟨Z2751,(R (R Z7308 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z495,(R (R Z4065 u12 12) u76 76),Z495,Z495⟩,⟨Z1411,(R (R Z4982 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2197,(R (R Z6056 u24 24) u88 88),Z2197,Z2197⟩,⟨Z2946,(R (R Z7633 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z894,Z4316,Z894,Z894⟩,⟨(R u29 Z1568 29),Z5222,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z6624,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),Z7797,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1118 u24 24),(R (R Z4745 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨(R u49 Z2576 49),Z7092,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z324,Z3829,Z324,Z324⟩,⟨Z1343,(R (R Z4925 u12 12) u76 76),Z1343,Z1343⟩,⟨(R Z2056 u36 36),(R Z5792 u103 103),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2786 u126 126),Z7351,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z556,(R (R (R Z4091 u12 12) u76 76) u103 103),Z556,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5001 u12 12) u76 76),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2229,(R (R Z6248 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u60 Z3005 60),(R (R Z7654 u24 24) u88 88),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z936,Z4404,Z936,Z936⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5251,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z6767 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,(R Z4523 u103 103),Z989,Z989⟩,⟨(R Z1736 u36 36),Z5294,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u128 Z2478 128),Z6832,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R u100 Z180 100),Z3677,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1169 u24 24),Z4788,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1954,Z5555,Z1954,Z1954⟩,⟨Z2628,Z7124,Z2628,Z2628⟩⟩,⟨⟨(R Z376 u24 24),Z3880,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1374,(R (R Z4948 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2144,(R (R Z5830 u103 103) u126 126),Z2144,Z2144⟩,⟨(R Z2838 u103 103),(R (R Z7508 u24 24) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),Z4192,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u100 Z2270 100),(R (R Z6464 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3054 60),(R (R Z7680 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R (R Z4642 u103 103) u126 126),Z1024,Z1024⟩,⟨(R u100 Z1801 100),Z5320,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2515 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3732,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1199 u88 88),(R Z4836 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z5621,Z1975,Z1975⟩,⟨(R u113 Z2714 113),Z7161,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z4967 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2177,Z5910,Z2177,Z2177⟩,⟨(R u128 Z2880 128),(R (R Z7569 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R Z4246 u126 126),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6544,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7716,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R Z4730 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1859 100),(R (R Z5395 u103 103) u126 126),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2549 113),(R (R Z7041 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3793,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1322,(R Z4879 u103 103),Z1322,Z1322⟩,⟨Z2034,Z5701,Z2034,Z2034⟩,⟨Z2763,(R (R Z7332 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z505,(R (R Z4071 u12 12) u76 76),Z505,Z505⟩,⟨(R u60 Z1417 60),(R (R Z4986 u12 12) u76 76),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨(R u60 Z2959 60),(R (R Z7637 u24 24) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z921,(R Z4340 u103 103),Z921,Z921⟩,⟨(R u93 Z1583 93),Z5230,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2357 109),Z6641,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3243 128),Z7820,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R (R Z4750 u12 12) u76 76),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5489,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),Z7103,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨Z1347,(R (R Z4930 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2070,(R Z5800 u126 126),Z2070,Z2070⟩,⟨Z2797,Z7380,Z2797,Z2797⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4099 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2233,Z6272,Z2233,Z2233⟩,⟨Z3017,(R (R Z7660 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z962,Z4434,Z962,Z962⟩,⟨(R u80 Z1644 80),Z5257,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2409 109),Z6795,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3393,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z997,(R Z4591 u103 103),Z997,Z997⟩,⟨(R u100 Z1752 100),Z5299,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2490 49),Z6918,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),(R Z4797 u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,(R Z5561 u103 103),Z1962,Z1962⟩,⟨(R Z2651 u36 36),Z7138,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1382,(R (R Z4953 u12 12) u76 76),Z1382,Z1382⟩,⟨Z2156,(R Z5841 u126 126),Z2156,Z2156⟩,⟨Z2843,Z7519,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z757 80),Z4202,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1495 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2297 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),Z7698,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨(R u100 Z1847 100),Z5336,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2519 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3739,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1281 93),Z4844,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,Z5638,Z1987,Z1987⟩,⟨Z2731,(R (R Z7227 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z447 65),Z4046,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R (R Z4972 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2182,Z5992,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R (R Z7574 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4256,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5204,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2322 109),Z6560,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7721,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3575,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z4736 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u100 Z1863 100),Z5411,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2553 113),Z7060,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z303,Z3811,Z303,Z303⟩,⟨Z1329,(R Z4896 u126 126),Z1329,Z1329⟩,⟨Z2044,(R Z5726 u103 103),Z2044,Z2044⟩,⟨Z2773,(R (R Z7336 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z529,(R (R Z4078 u12 12) u76 76),Z529,Z529⟩,⟨Z1424,(R (R Z4991 u12 12) u76 76),Z1424,Z1424⟩,⟨Z2212,Z6156,Z2212,Z2212⟩,⟨Z2982,(R (R Z7641 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z925,(R Z4362 u126 126),Z925,Z925⟩,⟨(R u93 Z1593 93),Z5238,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6660,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3254⟩⟩,⟨⟨⟨Z139,Z3637,Z139,Z139⟩,⟨Z1139,Z4771,Z1139,Z1139⟩,⟨Z1924,Z5499,Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3861,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1352,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1352,Z1352⟩,⟨(R Z2080 u103 103),(R Z5809 u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2812,Z7491,Z2812,Z2812⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4103 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5011 u12 12) u76 76),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2237,(R (R Z6404 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3038,(R (R Z7664 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z970,(R Z4462 u126 126),Z970,Z970⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6812,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39760 ok39760)
