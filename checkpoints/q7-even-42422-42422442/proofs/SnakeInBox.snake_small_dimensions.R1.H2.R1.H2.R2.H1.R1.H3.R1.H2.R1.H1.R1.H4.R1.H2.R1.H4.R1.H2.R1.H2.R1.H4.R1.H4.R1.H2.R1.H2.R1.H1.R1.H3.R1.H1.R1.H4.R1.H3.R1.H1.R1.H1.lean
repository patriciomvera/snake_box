import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s14762 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 81372987424776) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 1417261) (lf 1558312546783019034) (lf 100065759117336)) (node (node (lf 112709673787531) (lf 11141038118) (lf 112709673787531) (lf 112709673787531)) (lf 64325255864341) (lf 7315497005) (lf 9371810767442782191646)) (node (lf 29139004465171) (lf 4362592303) (lf 3424537) (lf 105565330604086)) (node (lf 1269907) (lf 936859236700815496) (lf 3506559) (lf 1130493676355878932))) (node (node (node (lf 13221568645) (lf 738665109437841416) (lf 13221568645) (lf 13221568645)) (lf 97318524477583) (lf 14832804045) (lf 139648178307096)) (node (node (lf 7527046286980976582794) (lf 13288407110) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 855784546461073558) (lf 139654017630382) (lf 7896026213243641315372)) (node (lf 117108525670533) (lf 17114325151) (lf 3506491) (lf 117660629778496)) (node (lf 999886538786652302) (lf 8707854107422429315212) (lf 9371657637358869921808) (lf 2056296))) (node (node (node (lf 10134610055) (lf 891787499989942280) (lf 10134610055) (lf 10134610055)) (lf 3288719405) (lf 1594336947366314084) (lf 7896026204447548293148)) (node (node (lf 26939175854093) (lf 91266444886054) (lf 26939175854093) (lf 26939175854093)) (lf 94905178124558540946620442) (lf 69826975031351) (lf 7084369475098456277038)) (node (lf 100615985504407) (lf 117111747289221) (lf 3424597) (lf 139651667968076)) (node (lf 100617059360903) (lf 1008921229187940496) (lf 105562780467216) (lf 1130534359494672422))) (node (node (node (lf 900803498022609030) (lf 7674728322658879438870) (lf 900803498022609030) (lf 900803498022609030)) (lf 105564995961004) (lf 15906676901) (lf 9371909845535072895004)) (node (node (lf 114910844559501) (lf 107760059220036) (lf 114910844559501) (lf 114910844559501)) (lf 9224227824150015983770) (lf 17047486656) (lf 139649654702126)) (node (lf 1253401) (lf 40136939708425) (lf 3482023) (lf 1130494775062216712)) (node (lf 7046832165) (lf 14430134423) (lf 6715326495137909162008) (lf 16845291576)))) (node (node (node (node (lf 1138823) (lf 675614717875765256) (lf 1138823) (lf 1138823)) (lf 130304007577765) (lf 2056413) (lf 105563317338136)) (node (node (lf 95117487743109) (lf 11812126768) (lf 95117487743109) (lf 95117487743109)) (lf 103915996881045) (lf 130307833233580) (lf 1294366)) (node (lf 46732801155093) (lf 8523341879) (lf 3490077) (lf 9371864823832450269238)) (node (lf 1279055281468424212) (lf 44535388921925) (lf 7084234350616960499728) (lf 137998776467478))) (node (node (node (lf 11074183301) (lf 747672311913824264) (lf 11074183301) (lf 11074183301)) (lf 131403384971407) (lf 15101321375) (lf 6715389547731715719196)) (node (node (lf 25840603750411) (lf 13959594064) (lf 25840603750411) (lf 25840603750411)) (lf 104465886920854) (lf 7449944145) (lf 7896071249239915102252)) (node (lf 7822230220957885309074) (lf 1441187619047702584) (lf 3440961) (lf 117660629778496)) (node (lf 3557138469) (lf 6510223437) (lf 95667175669776) (lf 16846274670))) (node (node (node (lf 13355901063) (lf 129751768203276) (lf 13355901063) (lf 13355901063)) (lf 4362477615) (lf 1925351) (lf 105563585773596)) (node (node (lf 44533509398543) (lf 8707800048277673082928) (lf 44533509398543) (lf 44533509398543)) (lf 1548443) (lf 13798732086115580952630) (lf 7379562416274619760686)) (node (lf 100615985488019) (lf 1026937276696404100) (lf 3375457) (lf 1753174)) (node (lf 126456052375686) (lf 16309215443) (lf 112159850332176) (lf 1130512369932877872))) (node (node (node (lf 11476787339) (lf 96768029491236) (lf 11476787339) (lf 11476787339)) (lf 105564995944592) (lf 7047274535) (lf 9371720695450234617886)) (node (node (lf 7674638247921714299016) (lf 114357128986704) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074925) (lf 3260675) (lf 9371765743541136310324)) (node (lf 31337759285257) (lf 57729796874309) (lf 3162487) (lf 1130512367248523272)) (node (lf 3825606665) (lf 1761493) (lf 9371657641756916432920) (lf 1130533261996294212)))) (node (node (node (node (lf 1409392645) (lf 9127264264) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488486540) (lf 2056415) (lf 117657945423896)) (node (node (lf 112711552868493) (lf 852024) (lf 112711552868493) (lf 112711552868493)) (lf 99517749035156) (lf 1957999) (lf 139648580960286)) (node (lf 99516071190675) (lf 12953575607) (lf 3522847) (lf 117659958689846)) (node (lf 990895282651873428) (lf 112713566560397) (lf 85771570872336) (lf 16845766704))) (node (node (node (lf 4764803079) (lf 882780298319167496) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715651750) (lf 1843297) (lf 9371720694350722990108)) (node (node (lf 87420906365063) (lf 15838658668) (lf 87420906365063) (lf 87420906365063)) (lf 4362543159) (lf 7315726385) (lf 117659287601196)) (node (lf 30238650343447) (lf 12953575601) (lf 3547567) (lf 116561655005256)) (node (lf 125906229436549) (lf 6510223377) (lf 9371756716550672252944) (lf 137999716089892))) (node (node (node (lf 4899151881) (lf 130851414065166) (lf 4899151881) (lf 4899151881)) (lf 4362477585) (lf 7852597349) (lf 109961632350236)) (node (node (lf 10035389090457605750792) (lf 8781713125362212110384) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1564827) (lf 2056427) (lf 109962840309806)) (node (lf 118208171532423) (lf 12027736550504451858438) (lf 3490145) (lf 117661971955796)) (node (lf 2617548809) (lf 64327135043605) (lf 1179664) (lf 1130533260654116912))) (node (node (node (lf 24740957921293) (lf 11006705700) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 16040911015) (lf 98966650126366)) (node (lf 1543675923) (lf 12953559213) (lf 3547567) (lf 109963242962996)) (node (lf 84122774184073) (lf 12101532530700077023240) (lf 3342711) (lf 1130533257969762312)) (node (lf 1400875) (lf 1843413) (lf 95667712540696) (lf 1130534361642156102)))) (node (node (node (node (lf 4630814725) (lf 9127657480) (lf 4630814725) (lf 4630814725)) (lf 61026184060943) (lf 2056395) (lf 116558433779736)) (node (node (lf 112711552966797) (lf 114362363281476) (lf 112711552966797) (lf 112711552966797)) (lf 65424767508503) (lf 139654017663206) (lf 98967589650476)) (node (lf 86321931657349) (lf 12819292319) (lf 3359023) (lf 7822320312737077985344)) (node (lf 1288063580369010702) (lf 8707854109071898132676) (lf 7084261372214724771856) (lf 16845946950))) (node (node (node (lf 9597689991) (lf 7674728314962298044424) (lf 9597689991) (lf 9597689991)) (lf 8781505959233624260750) (lf 23623114832) (lf 7896017197248293535772)) (node (node (lf 96217938911367) (lf 90166933258276) (lf 96217938911367) (lf 96217938911367)) (lf 35737953542169) (lf 7986913395) (lf 9371909854331165917228)) (node (lf 47832447049751) (lf 11953940565910847266820) (lf 3211591) (lf 1671244)) (node (lf 125356406513796) (lf 123159329734856) (lf 100065222246416) (lf 1130512369261789222))) (node (node (node (lf 684626317392527492) (lf 108861718052886) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751783085) (lf 7852564549) (lf 1277980)) (node (node (lf 114908697059465) (lf 7674737355146901635140) (lf 114908697059465) (lf 114908697059465)) (lf 2056371) (lf 1148555359906676926) (lf 117659421818926)) (node (lf 7896026205551489900690) (lf 1035945575462789254) (lf 3342691) (lf 1130485978969063432)) (node (lf 7046832167) (lf 990909030104334484) (lf 5829873772398985314328) (lf 10402725944))) (node (node (node (lf 42334217805837) (lf 11140530214) (lf 42334217805837) (lf 42334217805837)) (lf 1089971177462849682) (lf 16040960235) (lf 100066161770526)) (node (lf 12013723795) (lf 12684992669) (lf 3457297) (lf 1474612)) (node (lf 237595) (lf 14027399365) (lf 3416479) (lf 1130512367516958732)) (node (lf 15772000427) (lf 1843353) (lf 98966247473176) (lf 138004682096744))))) (node (node (node (node (node (lf 1106053) (lf 82472499068936) (lf 1106053) (lf 1106053)) (lf 97318390292645) (lf 1827037) (lf 100065759117336)) (node (node (lf 95118293049483) (lf 114361021104176) (lf 95118293049483) (lf 95118293049483)) (lf 64324987297813) (lf 130307900154029) (lf 109961766567966)) (node (lf 46731190509587) (lf 4362592287) (lf 3375389) (lf 9371810780636921724982)) (node (lf 1269899) (lf 13758980235) (lf 3539327) (lf 137998641856532))) (node (node (node (lf 10000375941) (lf 738665112659066888) (lf 10000375941) (lf 10000375941)) (lf 131403519221927) (lf 14832803997) (lf 86871887822876)) (node (node (lf 7527046286980976582788) (lf 13959495760) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 104465887019174) (lf 7449976937) (lf 100067101294636)) (node (lf 117110136348821) (lf 1581121) (lf 3350935) (lf 1572928)) (node (lf 999903581552459926) (lf 8707854109071898083468) (lf 94567664025616) (lf 15838961772))) (node (node (node (lf 11208351879) (lf 936823496263729160) (lf 11208351879) (lf 11208351879)) (lf 4362477615) (lf 1892581) (lf 100066027552796)) (node (node (lf 44531361898509) (lf 936845484885475376) (lf 44531361898509) (lf 44531361898509)) (lf 1564861) (lf 13798732086116386390102) (lf 100067235512366)) (node (lf 118208171548823) (lf 1026937276964864197) (lf 3424599) (lf 117661971955796)) (node (lf 127005875364007) (lf 5839167571) (lf 7527172381168909221904) (lf 137999850324006))) (node (node (node (lf 900803498022609028) (lf 882787997316579350) (lf 900803498022609028) (lf 900803498022609028)) (lf 97318457409680) (lf 15369543845) (lf 139648446742556)) (node (node (lf 114910844559497) (lf 936857581124190278) (lf 114910844559497) (lf 114910844559497)) (lf 4362575925) (lf 3162371) (lf 7084369478396991160372)) (node (lf 13745439023113) (lf 57729796874311) (lf 3178869) (lf 1130500272620437512)) (node (lf 3825508361) (lf 14430036119) (lf 7084261376612771282968) (lf 1130512371275055172)))) (node (node (node (node (lf 1204359) (lf 90169080578056) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 1810587) (lf 105563317338136)) (node (node (lf 112709673787525) (lf 13153894456) (lf 112709673787525) (lf 112709673787525)) (lf 846776247694688404) (lf 130307833036972) (lf 139648580960286)) (node (lf 29139004465157) (lf 4228243487) (lf 3359007) (lf 1490998)) (node (lf 1279055281468424204) (lf 42336231399437) (lf 7526956208386795044880) (lf 11007123492))) (node (node (node (lf 13221666949) (lf 792708304966385672) (lf 13221666949) (lf 13221666949)) (lf 105015105872015) (lf 17114587351) (lf 94568469331996)) (node (node (lf 9961448974183116652550) (lf 13959610448) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 855784546461073558) (lf 7449944113) (lf 105564659515436)) (node (lf 7822230218758660702340) (lf 1441187619047702576) (lf 3473729) (lf 9371909865326282195008)) (node (lf 10773348927599370608644) (lf 53331750395921) (lf 7084360451406527102992) (lf 90170355810340))) (node (node (node (lf 13356032135) (lf 130851279847436) (lf 13356032135) (lf 13356032135)) (lf 3288702993) (lf 1990887) (lf 7896071240443822080028)) (node (node (lf 44533509398541) (lf 8781587024572645507120) (lf 44533509398541) (lf 44533509398541)) (lf 2056381) (lf 1040507) (lf 105564793733166)) (node (lf 118208171532435) (lf 1026937276964839556) (lf 3408225) (lf 139652339056726)) (node (lf 1035927981531652230) (lf 14430134419) (lf 112159850332176) (lf 1130517867491098672))) (node (node (node (lf 13624270987) (lf 11006312484) (lf 13624270987) (lf 13624270987)) (lf 3691421747) (lf 7986798663) (lf 95668115193886)) (node (node (lf 936845489248256140) (lf 8781713142954398154832) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094074909) (lf 3318163) (lf 105565196386356)) (node (lf 1261038683667218452) (lf 44535120437257) (lf 3211639) (lf 1130517864806744072)) (node (lf 7046897713) (lf 1843415) (lf 7084324427007554584600) (lf 1130517868967493702)))) (node (node (node (node (lf 4630618117) (lf 107761266884616) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 1826971) (lf 123155503644696)) (node (node (lf 95118293049477) (lf 15972810808) (lf 95118293049477) (lf 95118293049477)) (lf 846776247694688404) (lf 8523735087) (lf 95669054717996)) (node (lf 99516339626131) (lf 12953575599) (lf 3178789) (lf 9371909859828724056118)) (node (lf 990895282651873420) (lf 130306155323589) (lf 85771570872336) (lf 1269816))) (node (node (node (lf 1543626759) (lf 936823494652919816) (lf 1543626759) (lf 1543626759)) (lf 8781442908838841073806) (lf 23623114832) (lf 95667980976156)) (node (node (lf 96216999387271) (lf 15972876398) (lf 96216999387271) (lf 96216999387271)) (lf 35737953558553) (lf 7315529777) (lf 1409068)) (node (lf 47830836387863) (lf 106115624304816) (lf 3195205) (lf 1638472)) (node (lf 98967590576260) (lf 114912724066449) (lf 7084369458605781860368) (lf 1130500274633703462))) (node (node (node (lf 84122371432583) (lf 9932570644) (lf 84122371432583) (lf 84122371432583)) (lf 532529) (lf 7047258181) (lf 112160655638556)) (node (node (lf 10035389090457605734408) (lf 936856480001851448) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 2056383) (lf 2089087) (lf 109962840309806)) (node (lf 118209782210711) (lf 126458200129735) (lf 3514795) (lf 139652204838996)) (node (lf 7046750245) (lf 1531287650685304900) (lf 139647641436176) (lf 138001863180344))) (node (node (node (lf 42333143965709) (lf 129753378816036) (lf 42333143965709) (lf 42333143965709)) (lf 16308936883) (lf 15503777959) (lf 9371756724247253647390)) (node (lf 10134659219) (lf 12953559197) (lf 3178765) (lf 109963242962996)) (node (lf 10268893321) (lf 114912455614661) (lf 3449251) (lf 1130534357481406472)) (node (lf 3154485291) (lf 1745097) (lf 95667712540696) (lf 138002668781648)))) (node (node (node (node (lf 9463472261) (lf 130851011411976) (lf 9463472261) (lf 9463472261)) (lf 61026049777679) (lf 9224371956932425629850) (lf 9371900836136794882072)) (node (node (lf 6346382602072256233604) (lf 13154189380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 65424633159703) (lf 1144045712696983726) (lf 7896017206044386557996)) (node (lf 99516339658901) (lf 17114325175) (lf 3277107) (lf 112163071557696)) (node (lf 10551816850382935736334) (lf 8117504253868195217548) (lf 7379409277394614468624) (lf 13959913552))) (node (node (node (lf 10134560903) (lf 882780300735184904) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 23623114832) (lf 98966515908636)) (node (node (lf 783705509597364358) (lf 792724797640802342) (lf 783705509597364358) (lf 783705509597364358)) (lf 3825639449) (lf 137455262646450) (lf 139649520484396)) (node (lf 84023517546404981246148614) (lf 11953940565911115702276) (lf 3293511) (lf 139651667968076)) (node (lf 1026919682631049348) (lf 1008921229187940496) (lf 9371765723749927010320) (lf 1130517866820010022))) (node (node (node (lf 7379382255801213173892) (lf 114359276273686) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318524526737) (lf 7852564517) (lf 139648446742556)) (node (node (lf 114910844559503) (lf 891820485338775620) (lf 114910844559503) (lf 114910844559503)) (lf 1400987) (lf 2089185) (lf 1425454)) (node (lf 7896026202252887867526) (lf 1646665) (lf 3285391) (lf 10402988040)) (node (lf 3825524745) (lf 1761367) (lf 85772107743256) (lf 16845176888))) (node (node (node (lf 81000834017446539126980612) (lf 114360350015526) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1482805) (lf 16040943819) (lf 9371765731446508404766)) (node (lf 14161207443) (lf 864795044384964764) (lf 3522833) (lf 9371909858729212428340)) (node (lf 253979) (lf 114912455598217) (lf 3359103) (lf 137998105378828)) (node (lf 11745452171) (lf 1646745) (lf 7896017195049270280216) (lf 16845275240))))) (node (node (node (node (node (lf 1138821) (lf 7231799291609604079624) (lf 1138821) (lf 1138821)) (lf 103915728511141) (lf 1810643) (lf 9371765728147973521432)) (node (node (lf 112710479093899) (lf 11812012080) (lf 112710479093899) (lf 112710479093899)) (lf 93089501971846011145191444) (lf 130307497500845) (lf 109961766567966)) (node (lf 29139004497941) (lf 8523358271) (lf 3391773) (lf 7896107283534492270646)) (node (lf 10478020865789331144716) (lf 128656552321162) (lf 5829855753602429288464) (lf 137998642348052))) (node (node (node (lf 11074117765) (lf 6494001586253917896712) (lf 11074117765) (lf 11074117765)) (lf 131403519221903) (lf 14832738461) (lf 86871887822876)) (node (node (lf 1171471) (lf 129756331606096) (lf 1171471) (lf 1171471)) (lf 104465887019158) (lf 7449976913) (lf 9371765739143089799212)) (node (lf 117110136283269) (lf 11806208975238779568176) (lf 3375425) (lf 139650862661696)) (node (lf 999903581552459918) (lf 1712209) (lf 7379481334988652527632) (lf 16846258284))) (node (node (node (lf 13355835527) (lf 936823497203253256) (lf 13355835527) (lf 13355835527)) (lf 3288719377) (lf 1925349) (lf 9371765730346996776988)) (node (node (lf 26939175854089) (lf 96764003024944) (lf 26939175854089) (lf 26939175854089)) (lf 1548467) (lf 13798732086116386258998) (lf 100067235512366)) (node (lf 100615582834823) (lf 954875284611965060) (lf 3359067) (lf 1736788)) (node (lf 100067236438150) (lf 14430150867) (lf 109960827043856) (lf 138000520904752))) (node (node (node (lf 1006739467) (lf 936831192845123606) (lf 1006739467) (lf 1006739467)) (lf 864788446912544912) (lf 1892455) (lf 7084324430306089467934)) (node (node (lf 792713258540826760) (lf 1062963868517335120) (lf 792713258540826760) (lf 792713258540826760)) (lf 4362575917) (lf 3187075) (lf 100067638165556)) (node (lf 31337759301653) (lf 44535120453641) (lf 3195253) (lf 85221278416904)) (node (lf 7046897701) (lf 999917328870719638) (lf 86871619387416) (lf 1130517868833275972)))) (node (node (node (node (lf 1204363) (lf 91268592222216) (lf 1204363) (lf 1204363)) (lf 6936768500368374268044) (lf 1827027) (lf 112160387203096)) (node (node (lf 95118293082253) (lf 13288128568) (lf 95118293082253) (lf 95118293082253)) (lf 103366241173668) (lf 1067481769849749676) (lf 117658348077086)) (node (lf 46732801187861) (lf 8523341871) (lf 3440927) (lf 139650191573046)) (node (lf 846763051944411276) (lf 44535388872717) (lf 83572547584016) (lf 16845684774))) (node (node (node (lf 13221798021) (lf 7674638242969750470664) (lf 13221798021) (lf 13221798021)) (lf 131403384938639) (lf 14967038111) (lf 7895981168451274506268)) (node (node (lf 87420906365067) (lf 15972810856) (lf 87420906365067) (lf 87420906365067)) (lf 35737953558581) (lf 7449747505) (lf 9371810775139363586092)) (node (lf 7822230220957885309060) (lf 1441187619047669808) (lf 3506497) (lf 139650862661696)) (node (lf 99517413499013) (lf 6510223433) (lf 98965710602256) (lf 137999715598372))) (node (node (node (lf 1677860873) (lf 96766553096206) (lf 1677860873) (lf 1677860873)) (lf 35737416605713) (lf 1990891) (lf 105563585773596)) (node (node (lf 44533509398537) (lf 1062946276331290672) (lf 44533509398537) (lf 44533509398537)) (lf 1564851) (lf 2089211) (lf 7896071250339426730030)) (node (lf 118209782145171) (lf 1630279) (lf 3440993) (lf 1835104)) (node (lf 3288653861) (lf 1089988771796639890) (lf 9371864802941729341456) (lf 96767425970224))) (node (node (node (lf 7453250302387237781643) (lf 108862657576996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289920813158069854226) (lf 6912794663) (lf 95668115193886)) (node (node (lf 936845489248256136) (lf 1071986461069115496) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094009373) (lf 3449251) (lf 7896071253637961613364)) (node (lf 1261038683667218440) (lf 57729259970569) (lf 3252619) (lf 85221278810120)) (node (lf 7046832137) (lf 1761481) (lf 94568200896536) (lf 138001997692998)))) (node (node (node (node (lf 2483200005) (lf 108860778528776) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 1728715) (lf 1245208)) (node (node (lf 112710479093893) (lf 966712) (lf 112710479093893) (lf 112710479093893)) (lf 103366241058964) (lf 140203773485231) (lf 7895990184446622285868)) (node (lf 117108525670547) (lf 12953575583) (lf 3195173) (lf 139650191573046)) (node (lf 8117414155484147122316) (lf 130306155323533) (lf 6641539514444890226704) (lf 2056248))) (node (node (node (lf 4764917767) (lf 74773770469384) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715651726) (lf 23623114832) (lf 95667980976156)) (node (node (lf 96217938927759) (lf 747687701855387684) (lf 96217938927759) (lf 96217938927759)) (lf 3825655833) (lf 7047094321) (lf 139649520484396)) (node (lf 47832447000599) (lf 46734412161093) (lf 3227973) (lf 139651399532616)) (node (lf 125356406571173) (lf 123709085556881) (lf 7379517363785671557136) (lf 137999849816102))) (node (node (node (lf 84122371432581) (lf 114359142055956) (lf 84122371432581) (lf 84122371432581)) (lf 401425) (lf 7852630117) (lf 116558702215196)) (node (node (lf 97316511015053) (lf 107759119401016) (lf 97316511015053) (lf 97316511015053)) (lf 1466539) (lf 1720444884832141374) (lf 112161863598126)) (node (lf 118209782145159) (lf 117661167575174) (lf 3539297) (lf 139652339056726)) (node (lf 3825606695) (lf 1531270608053633044) (lf 116557896908816) (lf 138001997414456))) (node (node (node (lf 42334217707533) (lf 11006820388) (lf 42334217707533) (lf 42334217707533)) (lf 12282388627) (lf 860233) (lf 7084369466302363254814)) (node (lf 12013707411) (lf 12685058221) (lf 3244301) (lf 112162266251316)) (node (lf 10268876937) (lf 114912455614601) (lf 3187075) (lf 137997837041672)) (node (lf 11745468587) (lf 1745049) (lf 6715425574329711493144) (lf 1130534362313244752)))) (node (node (node (node (lf 10000343173) (lf 9127772168) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122169894) (lf 15101305037) (lf 117657945423896)) (node (node (lf 7526974222789667537028) (lf 130855037943876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 100617327796375) (lf 131407344877742) (lf 98967589650476)) (node (lf 99516071190661) (lf 12819226783) (lf 3522869) (lf 9371864829330008408128)) (node (lf 105014031999119) (lf 8707800064226900869260) (lf 86871082516496) (lf 16846028880))) (node (node (node (lf 11208302727) (lf 882780301674709000) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 1843409) (lf 9371756723147742019612)) (node (node (lf 783713206178758790) (lf 7674638259462424887334) (lf 783713206178758790) (lf 783713206178758790)) (lf 4362543129) (lf 13724904574675183108148) (lf 7896017207143898185774)) (node (lf 87421443301523) (lf 117111747322053) (lf 3457353) (lf 116561923440716)) (node (lf 1368103) (lf 123159329734800) (lf 7379562399781945344016) (lf 137999850209318))) (node (node (node (lf 900799099506311300) (lf 10067181590) (lf 900799099506311300) (lf 900799099506311300)) (lf 106114751783057) (lf 6778560549) (lf 116558702215196)) (node (node (lf 97316510998665) (lf 936856481612562500) (lf 97316510998665) (lf 97316510998665)) (lf 2056363) (lf 2089153) (lf 139649654702126)) (node (lf 7896026205551489900678) (lf 44535120453701) (lf 3375473) (lf 16845438984)) (node (lf 7046897703) (lf 65426780905495) (lf 85772107743256) (lf 138004547862584))) (node (node (node (lf 86321394720907) (lf 11140923430) (lf 86321394720907) (lf 86321394720907)) (lf 31339638464533) (lf 16040943787) (lf 105563719991326)) (node (lf 7748434236364146507923) (lf 1564735) (lf 3326231) (lf 139650057355316)) (node (lf 1286299) (lf 13490495625) (lf 3383707) (lf 1130512367651176462)) (node (lf 15772016811) (lf 1008923978503880856) (lf 98966247473176) (lf 16845291624))))) (node (node (node (node (node (lf 1204357) (lf 7674521149379438624776) (lf 1204357) (lf 1204357)) (lf 97318390243469) (lf 1810635) (lf 7379562404179991855128)) (node (node (lf 86321394720901) (lf 130853695766576) (lf 86321394720901) (lf 86321394720901)) (lf 99517816152213) (lf 130307833233612) (lf 112160789856286)) (node (lf 46731190542357) (lf 4228309023) (lf 3440925) (lf 109963377180726)) (node (lf 1279038238836817932) (lf 1679437) (lf 6346364587667236257808) (lf 10403102742))) (node (node (node (lf 13221601413) (lf 747672308692598792) (lf 13221601413) (lf 13221601413)) (lf 96218744414351) (lf 1008927826794610844) (lf 9371657643955939688476)) (node (node (lf 25840603766799) (lf 130855843250256) (lf 25840603766799) (lf 25840603766799)) (lf 100617260679318) (lf 7449976881) (lf 105564659515436)) (node (lf 7822122132367603810436) (lf 11806208975238779568176) (lf 3408193) (lf 116561118134336)) (node (lf 8191210140077751713934) (lf 53331750395977) (lf 95667175669776) (lf 15973179502))) (node (node (node (lf 11208417415) (lf 74774710386696) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 1990885) (lf 7379562406379015110684)) (node (node (lf 44531361898505) (lf 936845486496284720) (lf 44531361898505) (lf 44531361898505)) (lf 1548459) (lf 13798700558169410289718) (lf 9371765740242601426990)) (node (lf 118209782161559) (lf 1026932878649892996) (lf 3318163) (lf 139652204838996)) (node (lf 126455515504774) (lf 14295916691) (lf 109960827043856) (lf 1130511270421233712))) (node (node (node (lf 9597722763) (lf 91270471270436) (lf 9597722763) (lf 9597722763)) (lf 105564995960976) (lf 7986815079) (lf 94568603549726)) (node (node (lf 936828446616682632) (lf 1071971067906293840) (lf 936828446616682632) (lf 936828446616682632)) (lf 4362575901) (lf 3227907) (lf 100067638165556)) (node (lf 31337759301641) (lf 57729259986953) (lf 3309941) (lf 137997836550152)) (node (lf 7046733833) (lf 15101255893) (lf 86871619387416) (lf 138001863475268)))) (node (node (node (node (lf 80273610948740) (lf 96766150443016) (lf 80273610948740) (lf 80273610948740)) (lf 8707709976289488486564) (lf 1827019) (lf 112160387203096)) (node (node (lf 112710479126669) (lf 13959299128) (lf 112710479126669) (lf 112710479126669)) (lf 103366241173652) (lf 130307430383788) (lf 9371909846634584522782)) (node (lf 86321931657363) (lf 8523341855) (lf 3490079) (lf 116560447045686)) (node (lf 990878240020267148) (lf 59928551661581) (lf 83572547584016) (lf 11812429872))) (node (node (node (lf 1105927) (lf 792708308187611144) (lf 1105927) (lf 1105927)) (lf 7010555477762724118670) (lf 17114587295) (lf 94568469331996)) (node (node (lf 96216999387275) (lf 966760) (lf 96216999387275) (lf 96216999387275)) (lf 3825655861) (lf 7315726417) (lf 116559775957036)) (node (lf 1237015) (lf 1441187618913452080) (lf 3522881) (lf 112163608428616)) (node (lf 125906229502117) (lf 53331750363153) (lf 98965710602256) (lf 90170356203556))) (node (node (node (lf 4899086345) (lf 114358739402766) (lf 4899086345) (lf 4899086345)) (lf 4362477613) (lf 133056612319460) (lf 9371810766343270563868)) (node (node (lf 10035389090457605750796) (lf 1071953475720249392) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1564843) (lf 2056435) (lf 9371810776238875213870)) (node (lf 100615985488007) (lf 1468229558448218118) (lf 3473761) (lf 2080894)) (node (lf 3825524773) (lf 1744981) (lf 116557896908816) (lf 138000521297968))) (node (node (node (lf 1155085) (lf 114360215797796) (lf 1155085) (lf 1155085)) (lf 12282405043) (lf 16040911047) (lf 9371729702649489375262)) (node (lf 936845489248239752) (lf 12953559221) (lf 3482023) (lf 9371810779537410097204)) (node (lf 1261038683667202056) (lf 57729796874249) (lf 3309943) (lf 137997836943368)) (node (lf 7046897673) (lf 1761433) (lf 94568200896536) (lf 1130533262130511942)))) (node (node (node (node (lf 4630683653) (lf 114358336749576) (lf 4630683653) (lf 4630683653)) (lf 26941189316623) (lf 2056403) (lf 139648178307096)) (node (node (lf 112711552835717) (lf 108864805060676) (lf 112711552835717) (lf 112711552835717)) (lf 1499191) (lf 140203773452463) (lf 95669054717996)) (node (lf 117110136283283) (lf 12819292335) (lf 3326247) (lf 109964048269376)) (node (lf 1288063580369010710) (lf 121509793800333) (lf 6715326490739862650896) (lf 16845930564))) (node (node (node (lf 4765048839) (lf 7305793433487435923464) (lf 4765048839) (lf 4765048839)) (lf 8781505959783715618958) (lf 2883681) (lf 98966515908636)) (node (node (lf 96217938911371) (lf 747687705076613156) (lf 96217938911371) (lf 96217938911371)) (lf 4362543157) (lf 1657385143260282928) (lf 117659287601196)) (node (lf 47830836371475) (lf 11953940561512800755716) (lf 3293509) (lf 139651399532616)) (node (lf 125355869642884) (lf 123709085524113) (lf 100065222246416) (lf 1130511269750145062))) (node (node (node (lf 110511187435657) (lf 10066788374) (lf 110511187435657) (lf 110511187435657)) (lf 4362477585) (lf 7315693637) (lf 117658213859356)) (node (node (lf 97316511015049) (lf 114356189265976) (lf 97316511015049) (lf 97316511015049)) (lf 1466523) (lf 1720444884832075838) (lf 116559910174766)) (node (lf 7895918115861830975622) (lf 126457260597382) (lf 3162467) (lf 1130481580922486792)) (node (lf 3288653833) (lf 14295802005) (lf 139647641436176) (lf 138002668585016))) (node (node (node (lf 24740957888517) (lf 96768163708966) (lf 24740957888517) (lf 24740957888517)) (lf 16308953267) (lf 7449976939) (lf 100066161770526)) (node (lf 14161191059) (lf 12685058205) (lf 3244303) (lf 117659824472116)) (node (lf 84122707067016) (lf 13490512009) (lf 3219847) (lf 137997837058056)) (node (lf 11611234443) (lf 1843401) (lf 7084360455804573614104) (lf 138004547862632)))) (node (node (node (node (lf 11074084997) (lf 6125057697579801018376) (lf 11074084997) (lf 11074084997)) (lf 97318524510375) (lf 15101304989) (lf 9371909843336049639448)) (node (node (lf 7527046280383705464964) (lf 114362497499206) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015642742935) (lf 139654017663150) (lf 100067101294636)) (node (lf 99516339626117) (lf 17114325167) (lf 3359035) (lf 116561118134336)) (node (lf 855771350710796430) (lf 8707854109071898132620) (lf 86871082516496) (lf 1269864))) (node (node (node (lf 13355786375) (lf 7674737322161552801800) (lf 13355786375) (lf 13355786375)) (lf 26941189365777) (lf 942183) (lf 100066027552796)) (node (node (lf 1187857) (lf 792724800862027814) (lf 1187857) (lf 1187857)) (lf 516157) (lf 69826975260759) (lf 98967723868206)) (node (lf 87421443301511) (lf 125907840344261) (lf 3391829) (lf 117661435084876)) (node (lf 10847144912193109417990) (lf 123159329702032) (lf 105562780467216) (lf 1130533259983028262))) (node (node (node (lf 900803497552822404) (lf 130851950936086) (lf 900803497552822404) (lf 900803497552822404)) (lf 106114751766673) (lf 15906676933) (lf 117658213859356)) (node (node (lf 114908697043081) (lf 936856482552086596) (lf 114908697043081) (lf 114908697043081)) (lf 2056347) (lf 1843393) (lf 117659421818926)) (node (lf 7896026205551422750854) (lf 57729259987013) (lf 3457393) (lf 738675560167014408)) (node (lf 7046750217) (lf 1540295949585891350) (lf 6641539518842936737816) (lf 16845275192))) (node (node (node (lf 95117487743115) (lf 130853024677926) (lf 95117487743115) (lf 95117487743115)) (lf 64325255864357) (lf 1941613) (lf 105563719991326)) (node (lf 1220629) (lf 4362592311) (lf 3408153) (lf 105565330604086)) (node (lf 1302683) (lf 14027399305) (lf 3441023) (lf 10403086356)) (node (lf 1053937981860438154) (lf 680011) (lf 7084369463003828371480) (lf 78074452492296))))))
set_option maxRecDepth 524288 in
private def p14762 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x238e125804f01a5237604a8194908706641ffc50b086d01c6176807103150e2646e884306c2238a11bc3ff07120f52119c237059e08ca4d0c2f7134126ae047818e9353010c0e249a78926269618784d693470c4c12e83329343046c0c6455d875215724cfc461036d24c61898930923f029448f499d808e07124cdc08f122d24c612e832e81130704498407f811201fa4ccc1f504b60c7c11a49978926135a03fc07f001d2656137828e9327117c1a4499191ea135a4c7c4610371263608d828e931702340c649898086003a2aec55d09ad261e188833292f70c744bd4985820a06224c1c2d5041d048e091819093030c4c11a497f898213524bec2e900f20616086818492f702d42a94979816a08d24bbc08d032513fe28284fe92eb00a40d9419b861e066c4b9c12f054925c620f819292df01241aa496d803e06da47ec04111f903d607a827892ab255411681530179148e022852286730f4419c45458086151249dc44b12750cc619882e092cf118c4b3496b885a23ea4b4c02706890d2e231802d069511f6188832e83ff11f40ff40f781ee0f324b3c02d0691259613782a4925f05cc497496384de0c5c152435788860d5a4b0c443036d257e23181b892bb118c0db495b840e06da4acc03900b1255e08d83a385ee10940c8439d873a101c1d14955845a072e23881ca92a703cc48189048a8b08b42a2495184de0a2a4a7c0fd001d253618d82e0929714144794949858e064a4a3c3210ac310bc47d44e7822e03f222cc0130ac10ce622c83388157139c055492d85e60642487c315033d243613880fc89ef00f402e44e789ee139a20ac4150735241e01e85468b0700fc1aa41a7885e069a2bec38300d915d618b890e8ac30e34496455b88be0d1a2acc07d001d154e21488fa8aa3107c17b81928a8f088c2a2c471038d0d6623983588a7b05f42c1419982f6066229dc4251219062e0bc818a830b05e40c2418782f2061a0cdc17b0335065e0bd81968a630c7448344d58996135226bc4cb09ad13ee29884fa8a6f154c2a8451b8a8e14ea27cc5610a7913a62b084f8880315f4200426d8ab609b2271c57509c511062ac844088031514200426d8a3609b2000c4e90001139e273800089c7138c000434f82fa14da01bc037069d04a618a812892230c4c48840fd830203f225dc4cf097506360be818c831f05f40c7419582fa06520d0c17f0341069e0bf81a6833f05fc0cf494585aa0b3c1514943827a003a481c0ad001d148e23783568a430c5c48145098042017a160c5090582154c29045178a46145a4a0c175003a1c1249fc383073d0df6010837d0551248621589208e0b00f402f457985320f74382448b884a122a1e9c3d30a9614fe2bc853e927b11641e884bc8ad305d42b4451f8afa147c16044fd8a4613f249dc44d093915a600e805e8a6f108c0c744c78a7614dc2634397872e0e4420d45378a8e15ba275c4eb0a6d13262ba8568898b11e424e41fd83fa0b8221fc4c9087e131249cc321085e068a093c3d7024d246e025891a8adb11ac1ee8350855305cc01d805e854f0a9c16682a889ef15b427b4295808a0d5a148c295058a0a420aec2e305ca1a720acc15d0016056249bc937127221c40f188909273079c0f7886a926f206440881e5101524d601281b292670c0c296448f85760abc15b85fe891700340428582888b123c222848a8377118c0dd41a585920b0c21481a492630c5c150490581e6055a465c0f30255231e033809e910b232446584a3118d15de0bf8905083504b6189812c832705f40c9409d80ce02722b2c5770ac907de0fb800e88db0c4c199434f88da0d3a3efc26f05c10f86238844e81f703ec1f083cc8f0b0dbc1b187688ae71f7c13e87848a8315cc2a0486986fa00841a441e186020c9a0e6c86903c221f40e6887083c307840ec886690d321a444281d310ed24be01d805a925b114c1b48336814703cc09340a18142001405144a186321282296c52d086d24ae0bd83070262065a494c4390a5b0cac205c5510aa614b20d1c17f034504b60fa8259046904a620584030349018e094800702590186031800300c1249e0158344924b10e426b892391ea1522488c259122114062b9850092430c7c26c491984de0a8a2b3c02b0255136626684d889d713ac2b3451588c600b41a345118aee1452036c18300d913c6288843909e21552285c9190a15247e2488234923b13340e5847109b1246e2398356923315f42a4411582420454007491782fa245a1e2c3c507b113d62b684f4922b05f448a451d89e21472299c5770a65150e282854a89db13b42a14917884a24561798192865b109419649138abe15ee23c84888abb157425b455f8886111424c455d8af615f42ae44ef89de157a488c2f10665243e15582d50471243604a8192921707d410849098a4e14162bc8504920f02e40d2490581f6068a1efc3c307bd240e137890183ea0bd4170418982f2062247fc2f7023606422c1c193031e0bdc09544a182fe05040d1449f893e112425045578b060c9c297c4f10a5d13962728557088114662be851891fb03cc00748fb82fe069247cc52511ef15f4285450f8b02154c28748f58afa15ea197c2ef06650cb60be809905f2064a0c8c17d03210afe19782bf065923ce0bc82e7031123c60bd8303032d23be15982ff0659) (ReplayFast.packedGroup 6 0x78c0e981e7103d078e41081df1169074641181d1039e078c40f41d19182074441a4823917222dc0ed882285270bd4013802b0525209641588bb117e07bc412482b918a20bc0ee882a918b077c0ed88c4808701040218a3694eb0bdc0be8a7393fe0b82538c219042e21fa3d1c08f0f4529be1818a6d8872142c0cc4a6b8616210a4fac30113f6199a4c7c40501f9002600489f4923f23d447b81f504b60c5c48f490980f224244fd4975842200a44c74935926a25d40c64a69812604640c641ff800a07fa514c8911451299e00f8058830b0bac0c24a65884a046453245578aae25da0cac2f90329048621182f90126048252ec31714b91ebe3d782211375299604a818e94c30294530433d88420e8419e839e81771184243400b801a002c05d433d867a0efa531c8f711ea247a530c12f092215d2114c31b09b1087616282a480d308a403441bd837a087252fc1c1045d297647b88f512e60b5448f4a5b877e21ba52cc2eb021a062252bc2ff0651247e187891e93d70c1c4f5495f805a257a51cc03901752246003800b00b1203e51c8890804b0094011828a818f031c40749ed892a27b252ac4710931294e051828e94a30a3c014828c949f0024001809e949b0c3c0cb49dd861e277227bc01b09ed292e187819894630c7451880b90076067a463ca45118d08ce0fd80850af9053e24880a5046502260a780888363047c0d882908913118424441fd89a207f2524c14f0292003a523ca43008e08ba4f3c4cf13cd291601180250521290e11a822f08e20722033c32100cd07fe00180ba80d301a40ff4a4193e6016a46ec42505ee23724fdc2e5065514ee09182f702fa10944ab853b091627ec4f14a1f8632287a4b9c30f11ee25ca500c28d08c22802516c31511f5207e413881f03ca20a243cca2d102221e40ef8890947f05dc1f7815e89ff13fc0b74a3d85ce28ee08381889473074c43c4145828a022224dc4710935061e0398186946b103c041806c8a1b07a40f681d7118112ee51a850c87930f2425d483f86be20fa51bc26f054128d6280816c93e700ec4f94a338346010447d4a3180b228c400e818c910f10340d1487790ee213410d88869463006c02c4a2f90ce1d9c0f5876e90cf1d8c3e281ef0f9d20361e6841a8a1f0c3c4bb81390a1d202e40581e303b6219a405c80d039e202a516ca2d03ba076c40c4a2d90fa07bc4064287850e0b82515c1e510cd28a601d815a8f5706bc3d54a27862a0cca512c235045e11c4511c03d0391072e01e81ca9443007414849fd863e27f250fc1530549286e1378a150a42133c50d4a1d84e203cc1454a1b84de148418b84d1038527f624b849513f91586190842f0ac1286616782128a1f143c0cb4a178a4e0caa48fc9a5123e06624b9c973032d07e626881f905c1285617a81af0519284e07f8188928704fc4a1419581320652503ca07031128460c082711201281605c8a04941f06b408e829091bb047c46e4a0d814e0c2c0cc406791f6019c4fb4a0b885e1282504c113023e003a503c9090655247647c81988ac324740218560838f11c402381c6940b02dc0074a038222003a2bbc1a30aee056a25dc273097513ae275833894030a341478029036d27fe138800e93fb2404139844e832b10940ca49fb8226003a4fcc1930322008c46349e784e60b82149c9e705250dee1bd892a93ef068c47d8041017527d6006815a93e700e40d349f1807a07124f7c42f064213624f6c497089d256e012895a82470bdc09149eb8272065a4f4c2bd057d070e22781c30545279e16a821293cb0a1c10949e385ee0642125c07504952496265892492ab011c4aa448b800a122a4cbc30d132d261617b898c92ff0bac4c2407985da01e24bbc30912fd0ce600b83388adb0be44bb41238846048a01ac0350ad914ee0be853a8a6305fc298495d805a25721acc04b06b106ee01681ba93c30c544db49df875210e2090c1210329135618784d493bb23dc47a8197053213524edc08d134127662a4843693af04c447849d5863209bc4e4c1410549271e15882be933f04cc0cb412d899610e44928549092223dc09680a50331262621b8983924613523e6c40b08711ebe0a08319054108c6118823500ce26223d5c2f513060a323d1c42503251e7e039818a834f0c840d3478f88de12623adc21b0eb51db621884e08eb70a6c361439388a60cda1b9c373072614520dac7a3036a1d6c4e389c90f991d96012879e8ebf00b44cf41b58f460b2416b875f08c2267c1048029051e06d23afc78f0f561d943af876c8f571eac3c787ae817b02f407341278056049a275c4eb12791f66238822309891d6e3c7875a8f571f640f387aa8f5f07bc3d7475f83ca07bc3af47af8eda078c3d7479f88c2082c0db478f8f261e7c0f281eb0f161e3c4e9c01f133d27461d686d0933f08244cf49cf800602f24e6c04301790dee47c8328824f06040be8126868f117c010837b068d272e1068444939307a43ec49c783da1e3a018c03106a111e623c83e0938b06b4106434787260d1a4e1c065018201ea4e0c303065101e603c818a937f052c0a8800e8497092c02680d2937b0c642168153034526ee18c8141033d26e62168143034126de2168143034526d618c814f033d26ce03889b18a8610da4d7c071135b150c21c40cf8876033c27dc4fb0aa9)) (q (ReplayFast.packedGroup 6 0x1e3c3d4403f8f3a128c006c037007e1f8c3f784890f921fb400684ab0fe100360248769105e08043b2877900261fb424487c9001a02ec1c383930a6a13d44e1877d0a8a07643dc40498fda12243e484d1099a12ac3f88a5503ae1ee201fc0490fee118424480c90f9e1ef40eb876f003e00fc1ba881f105606e2024c1d5068e0324230891b06ea07b201bc2a9066e0aac024804501760d343fb803709661f3a01bc0bb0fee0a543de8457001a13342af803712b614e43bd853304150d3619b834d052a012402280bb095e1efc0ee87dc869b0cdc1a684d105ba0b4c2668499093e11c4117434d8a8a0d1e1a387b303d61ed21a3c1d903ba1f1219bc7a90092011425280bb09521fda155c7e700921f9402284b50f8e0aac25787e8855713442308209091906ce0d986d08177134405d42a980921e72105c013066d07b63b881ed0fa101263d080490fc207bc0ee81eb0eee1f0c1bf880b01c61e42024c20b00920b2c16984cd0f5210f42708333052a0a6e3ca81dd0f19082e1548049069a003420882d305b2105c3fc87db0536082c3c483e5054a15e2154c04906fe0aa43fc829b8ede1f6c14d81db0f790aa602482a909a2133452a87a885530dfc3c681dd03be1d9a14dc4d1099a295214ac4d1099a088c24d420b803e0dfc15440498f42133421e84e10092082a10dc2cb05a60cca105c4a30f49012616582d30091075624487a4837f038c03041b389261cd2022c41908120e6c3b28398801b1e84022800d01b31e641b3875c8093122419940398f0a1dac1b387ea801b011400680390fda00f40ba40398072257c006803d00920d7c3d040498fce1edc0ee87d2807301141ad80d9007206cc024804b0a2906ce06c8045037e118c0d941bf808a00e44e980d9003e0d6c20c8409036e081c1cf8515036729e43f6404994f2012206fca790f4100e6022800d01b20b4c16e8039007a08bc266849f01be1fac3e484ad0fe1037e16982dd045e133424f80df05a60b7411787cf099a127c0d987bb095a1f020d9c4cd093e1fe40ea84ad0fad037e1b187f481b301141ad82dd0596036403080df01c61e643d0835f0f2e25741a3821082eb1ee40ee87d481b30b2c16c8175051d01263f3835d0fe500361ad801f00ba012400682cb05b215a406c807f051e06ca06cc01f06b6106416e805d009215a416582d900da035c14780d88093007c1ad82d9082e012400740d985ba0b2c0d981b908c20842024c2a90ad203f2022c04506b611d43f3851501b21d7c02587f7009211543fd40d984162572025c41908121d7c501839e809311d402287e706b629dc23787f906e61fdc23b87fd12ce0f3c232895f04f61fec25c84bd09ca158a022c4d105ba133c16982d90f420db402580c9089e11bc06c8049008a00fc3ac82ab04721d5c3b087770eb61dca06cc7a106da012c064835b06d2036426784d1089e11bc3b98a7b0ec207643b140d981920b7420c82d9082e007c40f81b7055215a407e800f00fe01b406b80d90f9607643dd404b8f420db41ad84610886114c14a8357005e0124025803f0eb21d843b887750eae11a43c7877308ee086c3bb84b90536110428b81be90570b7420c82d9082e036406f806d001e20ac15480fc89d712e427540c989a2133c0644a7d92ce0f5c147433986be0ce2105ca770f9e11bc3fc8a7d0ef6082c25387f694fb29dc23787f90f9e0b74165806f04220dcc25687f2871f128c4584337871e0cda244c4d109111e3e26884cd0f1d29ee26884a30ee21226104848892df0f8c4b747f58f9612ac3fa4a7994f20d8c1b487e294f31fac1af87e494ef13442678463089d202e01e880a94d712042e54a2f85e60632275c28109d51056210841507b127f621b840b14ad249624989248a6f0c0c494445b899a27f20d5c537086d005600a845b0355282617a890103f212721cec08f0739280e103895c803300640d549238872248c26a45c3875a0ec42e1413182620c1c0f34991849e27ea4c1c31d085e251c0d1813d140925b6127832692a70ab419347ff835221ba27bc30d1311122e0be848a88ff0b9c3ff42db81ba13da0dac2db036a11fc1648210825b0c3c09640418082254a360c3090d8122f645e8436929b0c1418082ff0d8d213e176818a8fff0bb435546818cea25dc34040a7814e29aa285c303133d11ce0238904819b142c21c40c988e6113a063c5030a0a23dc2a58199019210e2062c0c7018a1ffc066884e85270a4c1a248c585ce24a2461c2ed031123064c18438917b26442a4482d918620b40ed88bc917f0b34161828c91770c1449448678876102c15f409f801a001c04f41e983d2219a04eca45013911b6177846c917309c408b828e89cf0f1c273482592ce081c1ce41e9945e07a40f687da8a1b143441248b780de20a6173818a904f223c45181ef102d0a4e01682928a1b143441481d903d6209a414c50d1052075441a48b585ee27fc504828e909b04bc0f3408b8116003a273c27109cd20be230896c901f0c0c19546c992ba0f62062c0c7018a032440b45a5901e21aa122c5a504a2091436445a58b7a090c2d240238046280a22fc50500f10d0e22f834290570074501805e90470b9c172862e904304e40f3481f807e202e00f805c8a17142c0cb40c7909a031c44141e787fe065a0f1c4cd04de25320e8c1d11016) (q (ReplayFast.packedGroup 6 0xdcc46c46c1860a0c34360476181061d82397c3af07561cba3b0c093137d17d6203806c84a309444e34147828e258a1e5c2e30be90646041876082570be420283cb09c60644049812a8ecb0b3c51981f68ec70eac3434575838215d23b0c093001d1d7e09789628ebb0ae4272475b857605b23acc047019513c62788a0c8c830c740fa82f9089a03342118a05128628d447d40cd827a043c0664085810a245a31cc2eb0315113617c8a6884c70bcc1318a2688971904157863887a3080c10282e086f7112c22683d08467281411940cb942214840ad40c7891a1b62061c2b306f5030606380c30182032c537408591ee293409782a7038225cc13a808488e709bc3d7445d893211cc22e40f981f21cd23abc249060224a239ac04702b51bd62a489de868f0d1c4ef45df84b211b224dc12f09310256178849a810b021404a800e811f0a84047842514ca043c2ef46f1860a010a0a1c1431372046408785fa89470be44c54143828626dc4dc84a3059a0b0c0588191131e1562368c3cb0296044c486460d85f2063206cc5fb01b1177e0c982c30bf6067c06f813f0bbe250a2fdc0b11205108e18e8a05033d04562e183190846067c47d8149081e15642a381148b8702c44da434f8b86251a08ac115069d177e20785468b8702c42e1439b862a0e6c49645c584be11f22e1c0ad022a0a822bcc26f143d15de29784568ae7013415d816e8acf0bbc3ef43d784920e620eac1d50a860f5a2a3c559129201b229cc2e512d9142606e81fb00d9138e17c8192894706340c782c30737100c0d1438f85ee1e8a1bfc92b11f223ba0f5c30d0735077e078803309c502ae01980650155033606681a283a70dfc45888af03d622241c7888103be074c40e89d310e90e3e0f5838f111107ae0f588ae86ff22bc1bf84b111110dfe2b388af094622040ef881d06fe14e2251c8af0ae6151c251438f915e22541c785088ae722bc01e85731039159e2b3881d0ae622ba2b3c8af0ace21d40f288948acf15dc44088af0ace07ac4444567901622bc48385668aef22bc0ee88948ae707bc44a45679166038c2b344a3894622ca2b3c4a9115514e625788aa83d707ac44a450983de20721c7c907116622540f2887513a60e3a13bc277054903660d0819f0806036227dc0070006056a00fc01f0e09131e4d8897e873f0b9c296404585c60e7a00bc0170089012e1b4804a88bb0c4448c401988ba006200ac283002911e6519857685270d0c14942098412209223bc3030a710d361a6843688930c7c170441985f211da061c2e706060e6419580c31239105e1738a0688130b8c02143d785d61e7a1cdc3b112490b76282897e829f292c0a789a485830b044be42db87ee0d2216cca05128d0b4e1d685c4859729ac2d1429b8752183211ac23508f208ba01ac299006909fe006828c84fb0c0411e890884370c7405a819e841710bc10541e1847a0782068c4fb01a107a609781c591ee23c20e1c4290aa623f40d141bf84fa177a06fc8fb01b30b0c0c9405f889209bc2258443038500d601a83dd098d00e61eb8566806f1e8414d8039006e003416c82cb051609fc378403992820e6a01bc05f0f42246c01b80d905a60b6401e81c502e60df40df80de806f00e401e891b006e10f41fc850901bd00de16582d3066600da01cc7a11236133401c843d0436138202fc91b001a0b7420c82cb099a0b6420b828d00be08841cd803d05b615a4036827f081207a42e1440986fa00844a7439b801a24da0f4c43d09c2268c1df405f83d20b4c1658333001a0b64146803d0ad209fc00682dd08320b2c20484cd09c210f41fc805f0042006c106839b0af215cc3d241c5854a07122fac2ad14ad15ce37a84810d3909fe006827f0f5a1ec4140878084ff15cc13f82830f05177e0b285f50bbe04e42fd45c381be1bc22bcc00d05ba106416584090736272a0b8c74b09261b6201dc01d007605c402d40c786060b9c0c58505018e285a1cfc2b9073d010e12b83b11251009618b81f504de14845088183036a0094007804314bd022e040808a8ab3021c2ac416390ae20440b18852807f0eb401f456384a6271a29cc24d13f5145e05a89ba89ff09bc4b944e58762095c43344d19296152a194c2e305720ca2267c31d12f112f61d6848c893b10b405d404985ce012224dc25f144d1226052848889330c444b2448d861a2492244ca7110ed11de046820c88df0bb451d446985e6261a232c36306de20da05dc0b50175115e181899088ab0c041954453858e268a220c2f30665102e02b83b887a312744f743cf816a251a1cfc50b11f227021ccc2e70a6d0e4e4d68a5886f3094c29b43758752170a1b9c36710710d6e51d810709fd0d5e09981e6869b102c194434788be152a19dc4350a8625fa19bc3bd11490aae177899485530c844db42a1884a26aa14ac26f06360a92105c32113ed07b61378311054107661d8843883af0c6c48c41d5875610e20dcc31512d505d618e89b6819b100c0c840c9860e033205dc31d11f5012e1b6883e80930c14194404587a20cea01fc3a90e5d00de26684e0801b00344af82cb05b200dc1bc8a7c806f00344af846305960b6414783d7069621a402581e8801b00dc3d2800d074a011405d40378f4212bc006c7a1007e1e7401b80490fe2003401b84b10f920a540ba4049807e) (ReplayFast.packedGroup 6 0x25d451740cf886e150c237403985e2097c4c34015847e00e40678014847f00e401d86d4819f137439d403987521b6c01c8015091a0f8c06784dd018a1aea067c075047e13c406780a503721a221f1c48d043313742eb41cb8876152c28280790b2500e61f680388297220c10c81ca807310ac00a8449086219b426e8315085a06e40d1814b0772127c1f185fb114e00e40d9442b802a112426e86e1089210ac21c854911ee29340978015089210c4188897309320b14228898704be24d41dc888f10de07944514451842e18d21ddc3bb0bd1112600a84dd091a1d3a215c5f302621b120e5c0a50396220a10bc5f306761afa0e5c21703950f96338833b0c490f8624085ee8777189c19d86728727191403c86a486eb19a403c862685131b1c098866e83ef0594268415183ee05420d7c4b3035d00d61d88034850f0a2414343398622159a198c0c50e91017e18b805e86530c0c0f3402585ea0092169c301060a0c0c3374015802a0fb401f42bf85660cc20aac1310e0100560aa80150be210e4142c5550a5e094c4f441558d96005600a81550509005600a82d2850b0ce400ac723002a0c0c14284390a92155447b852f032e04bc2f989d706521b1414a86be850b1c8c30a8155887215542978392802b0054344411f82fa0c6c2158229099a09bc0f1811f022628240fb847102aa28da0e5c0ed114e072c43d40df83e60afa00ac7390e46005406f86db0e9e0dd435940df8db6005439186b306ce14ac4f784ef09220a1200ac723077600544de80df0c2a1be438582b905c627f21ddc6db06a219621c9c24313d10d9e180836686eb0b9411e88ba86cf08f44fd4361886e150c51e435185ce1d5a19cc48d0c2d0cc61738a5685a71234392428589020a12160c601055a17e20f0c2e503c1037e21686d101be021c03e85fb137e068206fc42d0da20a4c06c89bf0bf6037a15fc2ed02f209ac160429385ee047c0c64285848212da06fc8fb059e17d406f418b88fe062a0ddc86b0376222a062c01512220fb4062801509ba169c169843b0a9223d44cb85d2807700ec4cb42558b3e269c2eb4209875217320e7c5a5039e077451541cf90e2073c43e40c5802a244400a83ed07de0bc42188209130e018443c89a9018909160b3880084130fa41f683ef00c2082421883c106ea209a104c431077e0824030893681a70954069420f874a29b20fcc88f102e076c43d41d9910a06bc47284ab11d506be25384b111cd03161df80c483570844230820c832307040aa82a682a3003c0c8806c820f124c345402f801a0bc41018330803310d4142851d0aa900561f481510b7e1db41f68015005e24841e489ed035e07d40a882f50862041c1df886f00321214107822310f6073c447401989a609ec10083db0526074c45488990972006428984c90986119c4514107875e1c5a01dc1ab0b0100be01781510b7d00be1f483ef07da0ec421884e1005e054421d854911ee1da433e402f82a200bc2188947127207fc1d883bf014600ec42a86470e32041c303414784de0c5c0a38965051e2944051415187da00541f783c902a20bd421884e108560b4c1df879b111e163415985b704de08a418d81d7142a07e41f0415187d205420e2c2ff0ced054e17f83010d8505460a883ef03b2152c28288f30e8a041c30a415183b21554297854911ee00540178153038a18cc31181510ebe23c20e2c54911ee28343124153802a1554297802f0af20546128863e8257198c4cb8634802f091c22a401587da0054169802f002a16442d683e90726173a00ac3e9002a0ebc3994015886200bc10083db077e138426981d302560e1c1f78063114622a442a845108ce12e4261856b0a66144400b80151132259c437412b886200bc1df84e103a6134c10083db07de018c45188a9111e215423384b90502130c2b585110aca005449e886f0a2a226204cc6fd0ea62964331403b928e27bc29182a9113e228c01c83671482205a01cc89f11460d7c1b388990042205a01ac3a90b9100c626681f5089100be1f783e9006a00c43b6832d08620ef421584d307b6074c1f682d31152228c44784b908ce130c2b5856f0a66146c0ee887b12360f9444f812b005e0a4c44c4035825e00c42188039065a0ef404c83ed07c60b4c01d8034813310c419683bd03a600c417c818d01260fb41f182d312d224bc42a8817113e22641b088a909d6223a01cc76d0062133417c817d08620c840a5876102a227bc1f682d3077e10ec2aa852f038a00ec01c811f03ee0b84143820d0ece1f640e8403980760f8c4f7815102a6052c19080390b82026415f83730ac2091215fc1f51486018411d8373057e0ac42da41c58ec2183201ac927113e205c44c843b06c215242de81c50b3500c61f4876d09a60be421883db07da00d41f1832d03a61cbc1dd889f08d622a445184b9098615ac2b785330a3600bc44c892712d20632017c35f06720d440188855005e15a440b40998a8a026201ac3ed086200d448d832d0e5e0eec04cc87b11460774447403587da1db423d809912d210c41f683bb0e5e216c44c889f03a611ac45488a3111e12e41af803488f710ac27183e4848b099c122882c870b11ec03583848ed3283436544e3880a138a3b3c2d513c9120e2428483089d0e26182832881a3034421d4287801a0a1a1b9c3890096)))) (q (q (ReplayFast.packedGroup 6 0x4740074227863e096c0fa8277054a27b4162827507c5087e0d6800e800309b40004217849209042f542138c2e1804260861083ef0bdc4f18113032715640c941ed849e095c2c341eb8696084a020c4cd064210bc02089391466251c00484fb14ea01a44f741e59272170c4a381490ab20a4c2fd41dd93de075c238826f02fe0c6c2668a0883ab0c242608988803f007c39c41cb8afe13b41ef41a7850e061e0fd800e82db0ae4171832482d30704482402f8a06141c017840082570ea4127853680830be4046804082530c840bf84cd03ea284412d80b50a42069c39a822e803f007c069c285086d010649c894709f601040c640d1832219fa00fc72309ba007a04ac1fb08cd01ce18e8226809b0c8c3b6401f8862007c19184e0805f150411b401f8eda0254218801f005e175c1d5844508d60cda017c01500e61d242eb804d005e10dc2a6850100ea1c32026c4370a9a1404068804d00ea05a409582bb0dd103461d584370a9e13a4179804d02da261c11d80d301a201bc0528129122905b602684370a9a1404348813302da0aec37e4169809a01d433d86e902661d6a03ac13500e901ce2eb83ab086a153c274865b00e6034e02680d2803f025400f82f302fa10c42e883ab0396075418a8187077a28c440b8441111e228c0b4885503ba079443d886f043e0a1c49a412b825605ba0eac1cb0ba200543a481b1075610dc2a784e90496199a0e5c911030e1742017c2f3130e05f4017418783d61b6a095c16d01fe04bc1cd40a184b211a2017c26f005e0a3200fc095025610dc2a5801f0756164c28280790b45007e04a822b025602840e58187088a007c3174187886e152447a89770a9614142158187135e03fc15586a28397072c2d1412b875208ac219854911ea25dc09581ed0b72190c2ef81d483db1234362412b85e204ac12c8986825707b4219854911ea04ac219854b0a0a061c07f82ab03d6085a0f6c1f70bbe07b42c941f7891a16a20eac1d50dcd07b619d85ae812b02543a741158e4210cc063c54911ea07da04ac723012a0bcc00a80c7022a0ea44ef848d0a9223d40f6897713461b0a0f6c3a9091a0bcc4d186d8822b04541d4848d0db5045612e80b50229031e06389df0a9223dc47a81ed036225dc33c41ed802a1a344958710818f0bcc00a82dd0752123406381b10cd9031e1d480c6812b07b414487250cb60d1c04a86ba85130a240f68723062a0ce41ba825d08a6089a1bac4370a9223d44cb89770d850ce632c84370a96141419c825d08fa24442154339886e0d1c2a488f5132e00e434b4289802a1d2c0f6817f002a0a2432583a9068e10e424686a90a961b3412d8505063a02d405d821b03ea25fc208822f0eb21bb2144c1ed002a0a241d489df091a152c28286d905be1ac403c865685bf097418a81f5044d0a261d4848d0cae277c2a58505068e25fc144825d08fa244434d42898d7a171434a41ed802a07b416f872d06721a4421b819108aa24441444339886e152c282833906ea0ea412f847d07750ce621b854b0a0a0644331834712fe1bf437085df0d750b7e39586610d1e277c1a385490a961ae447b850504be24ac4bf871308fa1bea0f6c01503da08ac1d4848d0866152447a8977036219e4336825d08fa0f9216ec25d130d08ae00a8748822b0c6447d819f08060452113c0b5148e086a0fec9770c7d04562e181150292156429e80e5003a063a0fbc9770dfd07b6390867d03630c3c1ab419186160d5a012ca1b05be00920a6c30505fe1c2202fc31702fa0bdc02f826f0792258c0c881fd089e053414781b1001e0a340fd8286829f0b9c1818437069a07dc0f34075809a0ad40b640158e72005401a807482770ce411381ec80eb00540628431088a01d41de8481114901d600a8484803f01d42408848802b007c21680bb002901262828392803f007c16e85e4803f0b7400f83a907c1007e16e801f09ba0a6c02484390aaa14bc30584570bdd012616e801f002a0a6c26e825b1242125423081d30092125c0fa84390a96141418f860b14de0294117844900de20a42ee40498872152c282854911ee134c1ed8297087e182c2b88a6f11e213f4019813b01e223cc2ee401f85ba08ac00f83a90872155429780c50b1a17b423b8608803f0b7431082dd029e1554297830f0456007c2f689910c11007e16e814f0a921554297822b002a10c40fa825b123e01240468419003e0fb41dc40498c12176c30089dd009108ae1d482dd04560f860628431077a11141f088a48457185c14d814f0a920054189825d14c607d4220845f0bdd053e14d8438803f23dc47a8a63029e08ac07483ed003d117e21c854b08be177216ec2dd006a0b7423d84390a9e13a41258485818a1aca23dc43105ba0ef4062844505962292235c4810d75119e18b87de88c30be4046825b1216121c17c81f5011a06aa20cc1f508310b764ef828505ba1c8a228c54313bd112651180e485bb0054189825d08820b72215c97f00f21a7216ec01504ba10ac312845113be177c2a582dd0ce110ae26e842b0cc60d1c4ef86bb0a96177c282897f0df910ae189844908560b544ef854911ee25cc495864288930c4c37a88f714c624ac16a81f512e6112222ac5490a9623dc282892b072511461a3866688930d1c351442b94c61bd21f1c07f035508fe179808d0832) (q (ReplayFast.packedGroup 6 0xc74218819f11f60ef45148411120203e40fc409d802a10c404e81290bbe138204ec17f1436032c05c80b7013a048445a409d85ea07d404e89c5022d032e0bf8a1b0195026e13d80d1001205fc50d82f500c20c7404d8123024a22e450241258862251c0db412384f603440048061063a05fc50d809b022f0bd40fa831d02fe032c05b80b9140a29cc273800d1439028e2108116813710841a08125078a0f6427d88868013002413d80d1079e09ec068800912621db2044c9b10311002610580610246028c134806104f6034421882ef11720594502894704f60344030843102ca0fa417788b9140a022418e8a2d0846103c004815b0136011c19e8a0105aa08e2051c13b00c209ec068843102ca028c12181a6814710c40308165084209ec06881b9058e028c5028117878e045c10b41b984f60344030843102ca22e40d3c2d909c105961a08125148a0fcc1df841481130bbc18e817f04de0224155828d14a2069a09dc27b059a0342030c0610415032e0fa80a3863a291c0cf406184f60344218806104de022429d80a309c210bc4a381d7045a08a2051c26f063a05fc17782ab14a20a34051800d0276067a030c06104f6034426683cf127210bc29880cb128e137415f8269039901660b2805881970c740bf80c50195018613d80d10862018449884e080c309ec068843103de01840dbc25909c1018613d80d1063a06dc4488061033e108c05c816480c301841f68a28836f09ec068831d03de06dc122819e836f07bc0dc827b01a20c7413482ef036e280416a827109f603e45028239922608e20dbc1ef04d20bbc13d80d1037213ec004831b05da02e40db42ed8a760bb218dc43107f906de13d80d1063a23ec2078403001213ec0db833f0742026c29d804710f106de27d81b7126d06e613d80d104d206e4122c22110f107be218827b01a211b4270416594ce28820b1c16303de059412241ef90ba07bc4014187830e290a038c54b0a0a152447a80710d4625dc35d430987520ec42c542ed93fe294a16ec0ed072a0392166c2ef063a0cca15fc22d13dd0aee12d81f505ea27120c8c3b10ba5034636d80d10322137401d8620842f1b241484191809a1b6c0c880d1002e013410b83db04831174155421781a2005c02684dd0cf2075434841dd876216e2068c04d0db6005c0ee80d10c12179c194803b025e04e431082950c050346068821703220c04124839f0c49085e196801e83bb013436d80170482064410b82410616182c0ee852c8483090421b85550a5e27d433f42b383ce04bc30e813109321c420cbc30d004504762a585050a9223dc176884f031201bc0cb404d823a013436d42b1886e152c28281310e1e1a8c237864284ef167c33389b30c49065636d801709ba00ec348411f8bde053c317411d8e921b6c00b8723023a0fbc344843109c20fa412482b1023e09dc32c411f85ea09240ca811f0c2a0dfc38542b18d660b9449940cf8d56182c39380cf0c990aa61d68682848309241208664832f03fc0cb429387f600fa144c3b10191065e1778197033204bc0528177051e014c02a82d50afa27fa064c139019106361768a1281eb0b941278932802f005c36d406782fe113417c80cd0942019c3b2818d05c227bc49d80f4850b26cc34c427d89ba1c8a00bc017009b137402641cd8a1a07344f98a6684db01d4385425393661aba00bc0170e45008e120802283cb100c1368a2c81b326f4390404d80761d3a020c4a30ada1134087840701b1005e00b86f88047124c240855c802f010400b804d023a0794011843104fa094c319427d87ea008c0bf84cd085e251c49c813d13de109c49d83851019094e4ea894d04a60e7a0f2c01f0be504761f78014809b005c08e89d5009a251c49c8561015a250c02a8878823b005c020811d071e18ca08ec041009a10bc08e84370aaa14bc2f882bf0d85078e1d486528083005c0268041128e24e40568943141e24e44a380ad12860154505856106460984286404183c60054020801f0c1e17741d4835083c7078c19682850cb1078e0f180150082007c13e85da80830794020427d8c1e09f42f741e3871e0c0412481e2850b0924180839e84ef1d141b0861484870524273420b803e1852011c8ff1342021c03e8022839713040e58976837b090c15881f080d724e409e8947055210bc266817f084a0fd4105806b08360dec1e640838c6225dc3144017837a1be400b80830ba2275413b86350d8a09ce17f827284ef0c0432c827385ce010a00bc04d04e6005c2d48697136618d200bc5d1009a09cc00b40938cc61aec03885d68107046c4d089e30126020c2018943034228e40bb4273928e09b64ab88c71341078e411852c837b06f430a41dd85ca17ba0dec6f90ba21b6c02681bd03ba1394159870a837b0134217830104ae0ec40bf801705ee10ec2a485550a3214bc4c888ef0d46078c11484910379005e1d888230f9a005a125c2f3126908de26284430af503f60d48872817b0b1407e4005800a000c05e4235800a273a0f5c34303d5008e4a184050806068c0d082cd016217ec01180fc845f0c642e1819f01d60524045415185aa09cc11a407384b607d403940d9811a17ec06c813f02a1063e08c818e83e30c142ab41bd83e206f44a240738a2e01ca0e3c26f1309047618d891912ca071c26c41118222) (ReplayFast.packedGroup 6 0xc632b81e3086615242aa88f50a5e00c40fe86450c9e0ab417f853880f301d410d80b504ba04fc09e808b01c9017615681e0809b0e942194019822a000437787030d5a09ac08682e903520abc00c40338c9215242aa88f50a5e00c41728033060a0c9c0fe844a806719141e5863c8063020c31640158a9223d44bb85b8800f04e40e54001806209ec00386db002a000400b84370aaa14bc1b3867c8063000413d800703290056000827b000e005c3334001800200c400a8032800300c400a827b0012000400386db009a0f6c21b85550a5e0d9c0e3807c802b09ec0048001000e1b6c02684dd038e0c2c0f3813900761c52000c015000200c4019c27b000e1b6c185804d03ce10dc09781390aaa0a54019401589ba0006018827b000e1b6c026801500ba0a5c21b85550a5e0d9c32684370aaa14bc1b3854b0a0a07cc23f818b00ee1cb418581e7026e210c05484cb000213da02ec27b000e013436d8031002a0c2c0f3843702721554019c52f06ce1c0200ac007002a1b6c185849b03cd005613d8007009a10dc2a585050db60c2c0f381390062002400a864300f2047401d87408063001c36d830b006200cc4268294806700c43b68437062209bc0578548806309ec00386db009a0c2c02e4001897e000200dc00d12a100560188642800f00241fa8015000e002401981c7010e006c4988015000e19fa00dc01b002a001c0048033038e021e33384370aaa14bc0e289908037005400380090066006c33f407d8e5201f43818307104101f60638436800f001c07a80330012001c0e380ab0e920c0c02ec1e702721a8a003c009002a00cc08d82f700ba26841f781c700fa021c4c689ff00a6001c0bb405d801200cc02e84dd07de1d240e3809a80bb0024019801501561d2400d8269086e152447b89eb0e5a2974380401b823628bc4ab8a4f013e071c51f801b07f6017204dc43700e3152447b89eb0dfd00ce3598071002a1a22000c4370a9205ec0f388430a3e00cc0004071886e155429780710136164c49884570c99026e21b85550a5e152c282854911ee01c410a884f118601dc04d85d50206115c2e080970431026e21b85550a5e115c498872280e30274315809d013610dc2a480c1014602ac3a4807104de02cc18b89730d5902ce1378313015f25cc35d407180e210da055c3ef0011028e04d809d01821374353409d9366196204dc0bf002a09da04bca4d0156292a04ac26f028a0444049c1830129001e49b8879008e057c0e4800712c101d610d813f027a02ec2078517016a0c7402a89430a12061a00ac009002a01d400a8947002a27bc112822d0a1901d60b98938802b00543b640598e1e25dc3a94025886e0f0c1e94015863a0024197847309ba0024498801503ca23fa00ac00913c2009400a863f126200c62dc81dd135e1a8a012c931032210e42a58505012500560ea87488013016413d80d100ea096c012805904f6034403a80610012026c018829b0872152447b8015012e187203ac05904f6034421885df00ea286c012841309c2075c111822880eb01641988061001201d418484390a9223dc04bc5e713d6180a03ac27b01a201642ef833100c200241968075012e17fc1448588812f163c06085dc80eb178c2c285e104e61762030c05904f6034400f809b0062031417a800900c209bc14a81d702d20a3a030c27b01a2016400f809b00620cb403a4031899a0c7c50882f504b6024403081b5006101d6004827b01a201642ef8331018a056404b823b00ea04cc42b82bd02a901d621b854d0aaa140429789e90cea01d42cc4097801201640628159066209ec06885df0136133418f8a11003e0bd40fa809d00de025c1188497014604cc3c389e708b6120c3d540a3886e152c282867f1052189204ec31f05ea07d40da8211035608340188151035a0a1c4ac816280c30bd40fa825b012201b415d821103560184007409b80b209ec06885df0ed9020645e884314c2079a02cc00900b2020400f85e70bde182c30782e50255020602c80090456020413d80d10626007c30780af0de9020600f85e680bf0ec42e840598c2a017c04080a30746044c04e88dd05ee05f404d827b01a210c402c81fb001e07040eb84e0813704c404d8700815f23dc4f5860304de13744b9862081471854040805f0e92266c04e8009086e04c42a68501048209b42dc405f8102027413d80d100be04c438540818c2a02e405980af016e028c326865f010218ba051c009015e053c067872d02621c040eb8295008e028c0ab40b7861e02dc061864d0102197a061c14f03621ca205cc0af0012034c33f40b3813a02cc05c811f1046053c18180c308ae198c321852503d20a5205cc0af07d2033a059c09d015e09ec068830f0166193431788230186115c3218525062e13fa059c09d015e053c39140af89ba185404e80af01661aec18780b786ae1ada059c09d016e198c21b81310a9602cc38a40b7815e02741878357056502be04e827b01a202bc1f482b081670aac282818c815f0bbc1f48146813b0024344409b860610dc1ab85550aee1a82040c50b11f2115a036c1fb015e0e0c040806c80c302cc0a8405984de09fc2334009886209ec06880610012026c00f809d04b60c2405b80b904420ef402c81f8816f002413d80d100c2026c04e825b003e0c2400a817f1436))) (q (ReplayFast.packedGroup 6 0xe1c181804105ce009405f80570476105c19585250a4e23dc28288f1033220a4008806500aa01ea02bc0250082003c3b68031070e001c03783a501220c0c173807d00ae03a4052819911ee149419582490db501f61d6873280df29bc1cc84390a92152c47b850511e220a4479801100ca270c02ac1df09e500c6149800700620c7c0fa825b008210c45378439014a15242a5899911ee14144788829025e01bc1fd83b900a703a40298227144900c6149804107ae1b6a007c00700aa096c11d800f0cfa01fc02080311189003e3918055000e003c3b68a0b07ea0fec020800704b608ec03e89d10602105c08683ad0e6101ce249872480ab015400380730d1101563b680550cfa0104335835100ff0fec1544055800e251c49c8a0b015a02c409e894300fe1c8c02a80ef074a001c007804101030fd403ec4390a961554282852f14b20f2c38740798d0e0e9c341406189261b2a02cc14b14d9010602080070cb2097c4ed8441059e0162020c7230cb2001c046832d13b6010437c82e308621ce41d48a6f0a6e029411d80608083196400380410d1101d6171837880c3039420580ea809f1554297804f0c8501764b481ea80b3097c11f404f85c6020a024c00d07a10096100800680470584030401f84f6034200ac161003d003e0398016800f0fd4359874507f60fbc003802300ea1374179800f00021d2421b85490a9e23dc47a84f90092009400a804f13d6029c02c86d30e6e1c1c1878a4d09aa24d404083dd03520d64436405980ea13740128015086e153c274800108620ebc179893500b20f043ff405980f2245a027c00700ea003c00084310d0a0eb40274015886e152447a8075001e167c2e382550bae0cd42d480150b960c4c04240498e9219c42d786f3075e1bf40248a4d07ba248a027c2f3126a01f452d402380460ba432c810d01110126027847506e1008e00380010c7626cc2d7400787de01242408075000e008c1c384450002092c07e402380ea1374000800f009219c4003807500b2008c36d405985e6268a011c30b00461bf2024c00700ea266c39c400780ea000402e8087000e137405f8059086e152c28280490131016633183fb061e0c4432883ad097a10cc31a854904ba268c47b88f5058a0b1c0cd84d7014a12444c0400780ea137400384370a92152c47a850514b201643a840078cbe190c33180070cb9021e03a84dd00ba02fc000863b00921bf2012c4370a9614fc1e18001004a0f541408283037501d639180750d65020e17f895280fb06a4338407980de238a03bc2e30de101d607a805c80d70c141a64069820e19aa02ec00f0d11012621b803b0a9223dc526854b0a0a230c427807701e2010e47b809680630c04335401994b21c7a007c3f50062003c50584dd0032000436d872302ba091c0a9852c8033174400c800f127204f44a385fb00aa0c842178a330ab2137401880171416010c02483a504c203ba024c4330aaa1acc38587230a5e0172021c6db0063006400783cf0086251c50584dd13de089402480690d661c2c39182e9006101a600086f8809300d421883bd088a16fc16588c9049e168a021c08f008601aa007c00f00321d3c03480490ba201d41d5873880eb10cc2a488f512ee1c2c2508141063226ec201821d13f101a600c874f001e010c03482630e4501a60218001060a05742e8852d049a091c34b404987de1d22021ca65008604f4119894280870c7421181a3021e033420680bc801f010c35780190086003c0478747061a008c39e400f801e1b5a021c019001e050c04780430e96026c39f404380320124021870b0e9e130427b40438032012400786c30086006400786cb05e60c5406686dd039604bc1cd890f023217ea021c0190286010c358800f0d26012434f800f002e0b8c0de86b4808700640a187490092003c00b80430e1608f4171809d0e9d010e024800f0086005a024c4a10b860c6420189c9058a09d40c9404385c6093c36e809d0d85003e05d821b016a100c207813f027a15642a3818f001d00c617f8042803301240188253006200642e740498caa00c600c8659005e00c2019c3b10b7d00c600085ad00020a1200cc019006200cc191809e8063006432c83cf006100ce00c8947127204f41908a0b079e13340bf800113de01a449d827905f60b8200cc74500321964018c017005f26c452c401980ea02d4018801900f2020c12e808701da29641d289ac803300c410d813d027e05d428b80b500ea0064017807d086e00cc2a5830505fe012203ec14d00670b9c21b852d0a9608ec28288b701c90066000808b01ce03941d2823b087200642a588c50a0a0c1417f8a590dd100c603e821b027a04fc0ba8517016a01d40008033006218da019c0010116039c07283a5047600cc21c409f89ba1c7a04ec2ad03e1026e36f81970d6d021e4f080010ded020e041874f010e0ea439c4087899604341e18179086615242a584010a0a14fc0c283d507161ce2041c001002e086c28b812f0106072c372408380021bf2017c02f0e4a021c06c800101061c6c35386c109961bfc06f86ca810f05d43904083802e05d4376402f81060004375810d09960f0c0bc80870e361a9c017897c810f10cc2a5871b0d4e14144be408380021c7435686ef08a225f203ec21b0a2e04bc03e89e10cbd01f633181cb0c85) (q (ReplayFast.packedGroup 6 0x1a002c00709b6004c002874f09260042009c0050036096c12f84db002a01a416982bd07ee0fac0d9817100a204cc25d899e800b136c12d849f000a22743d3801f1126004c45380e30045004e44987a704b6080400980239036076c43f899d053a0a7c0248936802702fc06e80d70025007e002825b093e227400d820110be224c05f81671036038c06e80d7114e004e425885100260e34032807b09ea14d422c88ac801b0ddc2c1400587ee0fc400280210012259c38281ce800b10f4006825b07e2259c0028091083a039c11a8993127e008a002c34512d20012006c0090852003407080db076a0edc2a981a1034a14541678019063201742ad83e709f50036214801f126e10a40bf800d040e080c1028463005a257c00f80e7015a02c42fd8a73033a139c16d402381ce27340e8401f81ae0df40d0401d8582123c2fb401b8012185200cc2c31431005e00b83730096119200bc373002e0dac1ae8840802f20ec1b288da802b018403986ce802325ec36d400f835e076425684b511d90006000861280130fe4003c74d0003001c000803b0bbe00a2003c6f9000e007c00d8009003a001c007803b002e0754008849d0c4900460078656801300740038009017e005400880bf0032005601d821505d6022421b810b020215242a5804300a9004600781310c7d002600e80070022002400a82eb005e022421b81050a92181430d88f713d6011200ec007003a007e21b854b0a0a25fc01f401d8076001c01c8011001210c400e801f0046014c24e83b3004a0ff2011c00f0c49007e01d8007003a097400d8a5d13b1007600e801b001e10dc0208554803b001c00cc0110031006e0038015098e00d200cc00f0bb5005e007863e800f00a40038017086e152c282897f0076163c4d989110bdd005e0078658800f0fd40034015801e005a003c00f086e152c282800712fe0134019800705d6005402b84370a96141400c8007801e00cc32e8007001e10dc2a685010a9614140268593021215ca003c05f000e003c01d89110c99005601d8911000d003e00a800f00461be200ac01b076210ec2a685010052003c00a8425125a03fc2b9401b805201642e8400f8c2a003c00d801d00f200c401d80070c82013c00f8305076223042608678803f01ac01d800703ea0be400f817d00cd01ae03b803080cf046c4a8800d08cd00c61d88031009e00ec0038641001210e42a488f512221a02018c03b000e1904050867c803b002400d803b000e1904345401b80f2003c00d80070076002421883b1025a138200dc04f00360a2400487148037007401d800705f205f400480310dfa046c00d852080630c0c204401d800e00ec004801d01421c9200ec04f000e00ec48880090e3a1c0c1d580c8801f00fc2c6817d0076001c02786411222003c00e8067060a01ac2ca832d1436165c2608031118101ae027801d0a1e00ec0be80071222003c2d78a1b0b71019e2d585991436143c2d9401d8076001c488800f009e19040be80090b6216841968a1b0039003e2e0800f00bf0b8c02bc2b700d5013e0038011066101062978040809b177452c8618808b0fa430f403b8db600ec01940358022002430b403380121d3a014c0090ed900762dd82090191005e004865a801f174c004c437002e00740048033099a000418f8a110052137400785550a5e00d4128870a806b155429785630b7100ce00b801d0002002402b84cd002e0074000831f1422002401484dd001e00cc01a867c806700cc21c4035801e01c4198402985ea024c04a826f12a2051410f401f802a19c432085fc802f005c008801f003b007437c4017803a1b6c00b806c803b00742638034803b1854014827d003a282c26e800f00be020200eca0b09ba003c00e859104ae0ec40278438806b007432c40318ec61672014c03f04fa0114344401d806a00e413e8067003a0d3c1f4806e803b09f403382b9006a00e4008827b00ea24e4150848b11960074014802b00621d2449c894713de25540e8403180720a8407f893901e604bc217832114660cb405d801107b6056c0b580310a0208dc2a6804d073901d613e806705720b8c34483030699019e01f803584fa17443ae803500ce185201ac035018a09f434480f50d6500d601a8748808b017c03a403584fa00d400380450bce1d742cf4045800e0b8c022830303da14b201ac32d04fa00d403a868880cf0c84217827b099a001c320806680f30cb4003406f8d1201143a4406d8ba2029c3444059933600e202bca0f130501562828638804b009412e80bb081e100c10d806d0b86261c0a48a49058e022c1a084cf12260e82029c0b504ba08ba020c3890c9100fe0088614807300441054031885e08a2012c03905bd0046003800f04be0bc419982fd002202440128031074a03ac05288428063001c007825f05e213744d1833300621b6c01c89f1004a0bf4536849f091100c60128007001e097c1788333059e0044048821105fa0b7407780a5041d0096003800f04be0bc4513868880230fec008800f000e097c178833305fa10c44d18039077200fc02c86da8023001c007825f09ba0bc44d1849f144e01a41fd843100f20ee4453400f8e46003c003876d00620e1c0488011004a0e941ff831f03ea096c18188f1033204bc052805313310096020802500dd00463b6800f0062) (ReplayFast.packedGroup 5 0x46000c00e8007002e25bc01c8005003a013c001800700120004269801706b200941538212800f000c00e804f001a00ba002c04b02ce013440b40038046007c004804f002a006c0148005000613ec0d081a3063a07fa001c0490012013c00e803f002a001c00d8029000a00dc001896700220d244c983450522002c2af8013146614c400c8265001d004e02d80128017009c223802907220e5c23c80fb079a0c7400581a0800f00a401b89670056249c1a48993088e001c07b8396800f009c49f8007058622fc01880628037005400e8029063200d40d14015801200140278749003a000c01a81d300360f74446889f11420a6401688150042016c01e82a7002a180200dc85910ba00cc42d4005800a0074024801f0036264c01d855f001d00fe01f8009024e00740248967009e05fc0ac82c905ae0a2c3c3877f0f1606fc3c9403f83020b4416b817f009e002401f8157008e0a8a01fc2d105ae0a92001c04f009200740014035809200fc1be8967126d004e0098034807f25bc01740398072011401f802d10c100ee011801b0691000e1aa83530886000a01cc807100a00e440440078386001a018c971000d00a62148006804f10740034025804a009c4228039108d009e01f803b11d10096470883d005a237a011c43d000d00761fb80068027004c00e401b800a008401380ee80270af40124005800e0fc4018804f00221c84027803100461a3400380410052154406a80430606006c02780310022001411d801309b61acc4fd852511ee23d43aa8a4d1256269409784910aea1c42014c04f00621bdc0298303003608ec08482b902da14a4280816f003600a4003404180a201540028823003600c4027800707ee01043a84055809e00c432b4053809e00c43a1405180620044390804f87d6001a026c81300722062025c04d009600ec01c8834809b234c419803f11ad012e418802d11a90116432803b10c5010e20f81f680530fdc01440318036001411d80430062142c35988f705ca0112024c3f1000d0116292880e8087008c3444041857a0102011c0230022004a018c0110e4500be0188043113600bc4504043807200cc44b4031913e226401888a28003185c26d8000806b223444780351021009600e848f0049000e0018348808300a41ad403f86da1cca01dc36b0e6500e61b48732806b0d94399403386c61cca018c35f0e6500be1ae8732805b0dbc399401384c20014133400f801e076400981d9095212bc468402980a21cca00bc381002e1cca012c2b50dc5008e4bd8006803f136c0034015826604d433b4013919a1294467401189be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14762 : (runProg 6 (evenMask 217) (s14762,get4 s14762 0) p14762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h62 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have u20 := (R (R (R (R (R Z5395 u39 39) u62 62) u84 84) u103 103) u126 126)
  have good : Claims4 f s14762 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6749 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1095,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R Z4994 u39 39) u103 103)⟩,⟨⟨Z277,(R (R (R Z7421 u16 16) u80 80) u123 123),Z277,Z277⟩,Z1323,(R u56 Z2750 56),Z5267⟩,⟨Z465,(R u29 Z1555 29),Z3434,(R (R Z5661 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z1867 u116 116),Z3885,Z6180⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6795 u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,(R u109 Z2360 109),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨Z297,(R (R (R Z7455 u16 16) u80 80) u116 116),Z297,Z297⟩,(R Z1407 u92 92),(R (R Z2838 u103 103) u120 120),Z5448⟩,⟨Z503,(R u93 Z1595 93),Z3595,(R (R Z5726 u39 39) u103 103)⟩,⟨(R Z772 u80 80),Z1975,Z4783,(R (R (R Z6328 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z6850 u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1205 56),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5132⟩,⟨⟨Z356,(R (R Z7582 u92 92) u116 116),Z356,Z356⟩,(R u29 Z1483 29),Z3018,Z5521⟩,⟨Z544,Z1756,Z3710,(R (R Z5816 u62 62) u126 126)⟩,⟨Z979,(R Z2082 u120 120),(R (R Z4857 u62 62) u126 126),Z6436⟩⟩,⟨⟨⟨(R Z192 u84 84),Z7354,(R Z192 u84 84),(R Z192 u84 84)⟩,(R (R Z1249 u84 84) u120 120),(R u113 Z2555 113),Z5182⟩,⟨⟨Z395,(R (R Z7757 u116 116) u123 123),Z395,Z395⟩,(R u93 Z1499 93),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R Z5586 u62 62) u126 126)⟩,⟨Z565,Z1822,Z3830,Z5980⟩,⟨(R u20 Z1002 20),(R u108 Z2219 108),Z4925,(R (R Z6528 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6773 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1134,(R u109 Z2316 109),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨Z285,(R (R (R Z7432 u16 16) u80 80) u123 123),Z285,Z285⟩,Z1350,(R (R Z2782 u120 120) u126 126),(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126)⟩,⟨Z475,(R u29 Z1566 29),Z3456,Z5679⟩,⟨(R (R Z694 u16 16) u46 46),Z1925,Z4740,(R Z6272 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6812 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,(R u109 Z2412 109),Z5090⟩,⟨⟨Z314,(R (R (R Z7465 u16 16) u80 80) u122 122),Z314,Z314⟩,(R (R Z1411 u92 92) u123 123),(R u56 Z2846 56),Z5458⟩,⟨Z508,(R (R Z1629 u16 16) u64 64),Z3616,(R (R Z5741 u62 62) u126 126)⟩,⟨(R u20 Z894 20),(R u56 Z2044 56),(R (R Z4824 u62 62) u126 126),(R (R Z6336 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6941 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1210 56),(R u113 Z2511 113),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z363,Z7662,Z363,Z363⟩,(R u93 Z1487 93),(R Z3024 u60 60),Z5532⟩,⟨Z550,(R Z1762 u97 97),Z3758,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2121 109),(R (R Z4868 u39 39) u103 103),Z6460⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7399 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1253 u84 84) u120 120),(R u49 Z2579 49),Z5221⟩,⟨⟨Z402,(R (R Z7806 u116 116) u123 123),Z402,Z402⟩,(R u29 Z1505 29),Z3323,Z5597⟩,⟨Z579,Z1830,Z3850,Z5996⟩,⟨(R u20 Z1006 20),(R u124 (R u108 Z2271 108) 124),Z4936,Z6552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1145,(R u109 Z2320 109),(R (R Z5030 u39 39) u103 103)⟩,⟨⟨Z289,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z289,Z289⟩,(R (R Z1357 u92 92) u122 122),Z2787,(R (R Z5312 u62 62) u126 126)⟩,⟨Z488,(R u93 Z1580 93),Z3467,(R (R Z5696 u62 62) u126 126)⟩,⟨(R Z720 u80 80),Z1957,(R (R Z4760 u39 39) u103 103),(R (R Z6304 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6829 u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1196,Z2435,Z5101⟩,⟨⟨Z331,(R (R (R Z7481 u16 16) u80 80) u123 123),Z331,Z331⟩,(R u20 Z1418 20),(R u56 Z2853 56),(R (R Z5482 u39 39) u103 103)⟩,⟨Z518,(R u128 Z1641 128),Z3620,(R (R Z5761 u39 39) u103 103)⟩,⟨Z929,(R u56 Z2050 56),Z4837,(R Z6392 u122 122)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z7078 u16 16) u80 80),(R u20 Z161 20),(R u20 Z161 20)⟩,(R u20 Z1218 20),(R u49 Z2524 49),(R (R Z5155 u62 62) u126 126)⟩,⟨⟨(R Z378 u16 16),Z7678,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1491 93),(R u109 (R u93 Z3151 93) 109),(R (R Z5543 u39 39) u103 103)⟩,⟨Z556,(R Z1789 u33 33),Z3762,(R (R Z5841 u62 62) u126 126)⟩,⟨(R u20 Z992 20),Z2156,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z6476⟩⟩,⟨⟨⟨Z261,(R (R (R Z7405 u16 16) u80 80) u116 116),Z261,Z261⟩,(R u93 Z1286 93),(R u113 Z2614 113),(R (R Z5245 u62 62) u126 126)⟩,⟨(R u1 Z408 1),(R u93 Z1528 93),Z3339,(R (R Z5609 u39 39) u103 103)⟩,⟨Z593,(R Z1843 u44 44),Z3857,Z6012⟩,⟨Z1042,(R u124 (R u108 Z2280 108) 124),(R (R Z4971 u39 39) u103 103),Z6588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1158,(R u109 Z2325 109),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z293,(R (R Z7445 u16 16) u80 80),Z293,Z293⟩,Z1370,(R (R Z2834 u103 103) u120 120),(R (R Z5435 u39 39) u103 103)⟩,⟨Z496,(R u93 Z1591 93),Z3536,Z5710⟩,⟨(R (R Z748 u16 16) u47 47),Z1971,Z4773,(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6840,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5121⟩,⟨⟨Z343,(R (R Z7516 u92 92) u116 116),Z343,Z343⟩,Z1425,(R u49 Z2895 49),Z5498⟩,⟨Z531,(R Z1736 u33 33),Z3644,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z2077 u103 103) u120 120),(R (R Z4847 u62 62) u126 126),Z6416⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z7298 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1229,(R u49 Z2530 49),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126)⟩,⟨⟨Z386,Z7733,Z386,Z386⟩,(R u93 Z1495 93),(R Z3263 u123 123),(R (R Z5560 u39 39) u103 103)⟩,⟨Z561,(R Z1815 u97 97),Z3774,Z5968⟩,⟨(R u20 Z996 20),(R Z2187 u122 122),Z4904,(R (R Z6510 u92 92) u116 116)⟩⟩,⟨⟨⟨Z267,(R (R (R Z7412 u16 16) u80 80) u92 92),Z267,Z267⟩,(R Z1304 u81 81),(R u113 Z2708 113),(R (R Z5256 u62 62) u126 126)⟩,⟨(R u65 Z446 65),(R u93 Z1534 93),Z3395,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u108 Z1855 108),Z3875,Z6068⟩,⟨(R u93 Z1077 93),(R u124 (R u108 Z2287 108) 124),(R (R Z4983 u39 39) u103 103),(R Z6660 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6764 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1122,(R u109 Z2313 109),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z281,(R (R Z7426 u16 16) u80 80),Z281,Z281⟩,Z1327,Z2770,(R (R Z5269 u39 39) u103 103)⟩,⟨Z466,(R u29 Z1556 29),Z3451,Z5662⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z1906 109),Z3886,(R Z6192 u92 92)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6800 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1181,(R u109 Z2362 109),(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z299,(R (R (R Z7462 u16 16) u80 80) u116 116),Z299,Z299⟩,(R (R Z1408 u92 92) u123 123),(R u56 Z2841 56),(R (R Z5452 u62 62) u126 126)⟩,⟨Z504,Z1606,Z3613,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R Z773 u80 80),Z1976,(R (R Z4811 u62 62) u126 126),(R (R Z6330 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6857 u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1206 20),(R u113 Z2506 113),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨Z357,(R Z7635 u92 92),Z357,Z357⟩,(R u93 Z1484 93),(R Z3020 u60 60),(R (R Z5524 u39 39) u103 103)⟩,⟨Z545,(R Z1759 u97 97),Z3719,(R (R Z5817 u39 39) u103 103)⟩,⟨Z980,(R u45 Z2084 45),Z4859,(R Z6444 u123 123)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z7356 u116 116),(R Z193 u84 84),(R Z193 u84 84)⟩,(R (R Z1250 u84 84) u120 120),(R u113 Z2558 113),(R (R Z5192 u62 62) u126 126)⟩,⟨⟨Z398,(R Z7770 u116 116),Z398,Z398⟩,(R u29 Z1501 29),Z3317,Z5587⟩,⟨Z567,Z1824,Z3842,Z5984⟩,⟨(R u20 Z1003 20),(R u108 Z2224 108),Z4926,Z6536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6779 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1140,(R u109 Z2317 109),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z286,(R (R (R Z7434 u16 16) u80 80) u92 92),Z286,Z286⟩,(R Z1354 u92 92),(R (R Z2784 u120 120) u126 126),(R (R Z5291 u39 39) u103 103)⟩,⟨Z476,(R u29 Z1567 29),Z3460,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z695 u16 16) u46 46),Z1931,Z4742,(R (R Z6294 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6818 u92 92),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1191,(R u109 Z2420 109),(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R Z323 u39 39),(R (R (R Z7466 u16 16) u80 80) u123 123),(R Z323 u39 39),(R Z323 u39 39)⟩,(R Z1412 u123 123),(R u56 Z2847 56),(R (R Z5462 u62 62) u126 126)⟩,⟨Z509,(R (R Z1630 u16 16) u64 64),Z3617,Z5742⟩,⟨(R Z908 u17 17),Z2045,Z4827,(R Z6358 u92 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6942 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z1213 20),(R u113 Z2512 113),Z5142⟩,⟨⟨Z369,Z7663,Z369,Z369⟩,(R u93 Z1488 93),(R u45 (R u29 Z3121 29) 45),(R (R Z5534 u39 39) u103 103)⟩,⟨Z551,(R Z1763 u97 97),Z3759,(R (R Z5827 u39 39) u103 103)⟩,⟨(R Z988 u81 81),(R u109 Z2122 109),(R (R Z4874 u62 62) u126 126),Z6464⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1255 29),(R u49 Z2589 49),(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R Z403 u80 80),Z7808,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u29 Z1506 29),Z3326,(R (R Z5600 u39 39) u103 103)⟩,⟨(R (R Z588 u16 16) u44 44),Z1831,Z3852,Z6000⟩,⟨(R u20 Z1007 20),(R u124 (R u108 Z2274 108) 124),Z4955,Z6572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6783 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1146,(R u109 Z2321 109),(R (R Z5031 u39 39) u103 103)⟩,⟨⟨Z290,(R (R (R Z7440 u16 16) u80 80) u92 92),Z290,Z290⟩,(R Z1358 u122 122),(R u56 Z2796 56),(R (R Z5423 u39 39) u103 103)⟩,⟨Z491,(R u93 Z1581 93),Z3488,Z5697⟩,⟨(R Z721 u80 80),Z1962,(R (R Z4766 u62 62) u126 126),(R (R (R Z6306 u16 16) u80 80) u92 92)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6831 u92 92),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1197,(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z332,(R (R (R Z7484 u16 16) u80 80) u123 123),Z332,Z332⟩,Z1419,(R u56 Z2856 56),(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126)⟩,⟨Z519,(R (R Z1653 u80 80) u92 92),Z3633,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z930 u81 81) u84 84),Z2069,Z4838,Z6404⟩⟩,⟨⟨⟨Z172,(R (R (R Z7191 u16 16) u80 80) u92 92),Z172,Z172⟩,(R u56 (R u20 Z1219 20) 56),(R u49 Z2525 49),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨(R Z379 u16 16),(R Z7689 u92 92),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u93 Z1492 93),Z3211,(R (R Z5549 u62 62) u126 126)⟩,⟨Z557,(R (R Z1812 u97 97) u103 103),Z3763,(R (R Z5852 u62 62) u126 126)⟩,⟨(R u20 Z993 20),(R (R Z2157 u44 44) u46 46),(R (R Z4882 u39 39) u103 103),(R Z6496 u92 92)⟩⟩,⟨⟨⟨Z262,(R (R Z7406 u16 16) u80 80),Z262,Z262⟩,(R u93 Z1287 93),(R u113 Z2617 113),Z5246⟩,⟨(R u65 Z434 65),(R u93 Z1529 93),Z3372,(R (R Z5615 u62 62) u126 126)⟩,⟨(R u108 Z600 108),Z1845,Z3861,Z6016⟩,⟨(R u29 Z1044 29),(R u124 (R u108 Z2282 108) 124),(R (R Z4977 u62 62) u126 126),(R Z6608 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z6789 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1167,(R u109 Z2328 109),Z5041⟩,⟨⟨Z294,(R (R (R Z7447 u16 16) u80 80) u116 116),Z294,Z294⟩,Z1380,(R Z2835 u120 120),Z5437⟩,⟨Z497,(R u93 Z1592 93),Z3559,(R (R Z5717 u39 39) u103 103)⟩,⟨(R Z750 u47 47),Z1972,Z4774,(R (R Z6318 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6842 u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z5125 u62 62) u126 126)⟩,⟨⟨(R Z349 u103 103),(R Z7567 u92 92),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u20 Z1427 20),(R (R Z2942 u122 122) u123 123),(R (R Z5508 u62 62) u126 126)⟩,⟨Z536,(R Z1737 u33 33),Z3649,(R (R Z5795 u39 39) u103 103)⟩,⟨(R Z934 u81 81),(R Z2078 u103 103),Z4848,Z6420⟩⟩,⟨⟨⟨Z189,(R (R Z7299 u16 16) u80 80),Z189,Z189⟩,Z1230,(R u49 Z2531 49),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨Z389,(R Z7735 u116 116),Z389,Z389⟩,(R u93 Z1496 93),(R u128 (R u124 Z3296 124) 128),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126)⟩,⟨Z562,Z1818,Z3823,(R (R Z5970 u16 16) u80 80)⟩,⟨(R u20 Z997 20),Z2189,(R (R Z4913 u39 39) u103 103),(R (R Z6512 u92 92) u116 116)⟩⟩,⟨⟨⟨Z270,(R (R Z7415 u16 16) u80 80),Z270,Z270⟩,Z1307,(R u113 Z2719 113),Z5257⟩,⟨(R u65 Z447 65),(R Z1552 u126 126),Z3399,Z5642⟩,⟨(R u45 (R u29 Z634 29) 45),Z1857,Z3880,(R Z6080 u116 116)⟩,⟨(R u93 Z1082 93),(R u124 (R u108 Z2288 108) 124),Z4985,(R (R Z6664 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6769,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1132,(R u109 Z2314 109),Z5001⟩,⟨⟨Z282,(R (R (R Z7428 u16 16) u80 80) u116 116),Z282,Z282⟩,Z1328,Z2779,(R (R Z5275 u62 62) u126 126)⟩,⟨Z471,(R u29 Z1557 29),Z3452,Z5666⟩,⟨(R Z692 u16 16),(R (R Z1920 u97 97) u103 103),Z4734,(R Z6224 u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6806,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1184,(R u109 Z2364 109),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨Z300,(R (R Z7463 u16 16) u80 80),Z300,Z300⟩,(R (R Z1409 u92 92) u123 123),(R u56 Z2843 56),Z5453⟩,⟨Z505,(R Z1627 u16 16),Z3614,(R (R Z5731 u39 39) u103 103)⟩,⟨(R Z774 u80 80),Z2030,Z4816,(R (R Z6332 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6861 u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z1207 20),(R u113 Z2507 113),Z5137⟩,⟨⟨Z359,(R (R Z7637 u92 92) u116 116),Z359,Z359⟩,(R u93 Z1485 93),(R Z3022 u60 60),(R (R Z5530 u62 62) u126 126)⟩,⟨Z546,(R Z1760 u97 97),Z3733,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z983 u81 81) u84 84),(R u109 Z2110 109),(R (R Z4860 u39 39) u103 103),(R Z6452 u92 92)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7371 u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1251 u120 120),Z2575,Z5211⟩,⟨⟨(R Z400 u80 80),(R Z7803 u116 116),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u29 Z1502 29),Z3318,(R (R Z5590 u39 39) u103 103)⟩,⟨Z568,Z1825,Z3843,(R Z5986 u92 92)⟩,⟨(R u20 Z1004 20),(R Z2241 u123 123),(R (R Z4929 u39 39) u103 103),Z6540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6780 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1142,(R u109 Z2318 109),(R (R Z5021 u39 39) u103 103)⟩,⟨⟨Z287,(R (R (R Z7435 u16 16) u80 80) u92 92),Z287,Z287⟩,(R (R Z1355 u92 92) u122 122),(R Z2785 u126 126),(R (R Z5301 u62 62) u126 126)⟩,⟨Z478,(R u29 Z1568 29),Z3463,(R (R Z5686 u39 39) u103 103)⟩,⟨(R Z718 u80 80),Z1937,(R (R Z4743 u39 39) u103 103),(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6821,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,(R u109 Z2421 109),Z5096⟩,⟨⟨Z328,(R (R (R Z7475 u16 16) u80 80) u116 116),Z328,Z328⟩,Z1414,(R u56 Z2850 56),Z5463⟩,⟨Z511,(R (R Z1631 u16 16) u64 64),Z3618,(R (R Z5752 u62 62) u126 126)⟩,⟨Z926,(R u56 Z2047 56),(R (R Z4830 u39 39) u103 103),(R Z6360 u92 92)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z7070 u16 16) u80 80),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1215,(R u113 Z2515 113),(R (R Z5146 u62 62) u126 126)⟩,⟨⟨Z372,(R Z7673 u116 116),Z372,Z372⟩,(R u93 Z1489 93),(R u109 (R u93 Z3147 93) 109),Z5536⟩,⟨Z554,Z1765,Z3760,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u20 Z990 20),(R Z2133 u97 97),Z4875,(R Z6470 u116 116)⟩⟩,⟨⟨⟨Z244,(R (R Z7402 u16 16) u80 80),Z244,Z244⟩,(R Z1278 u17 17),(R u49 Z2591 49),(R (R Z5233 u62 62) u126 126)⟩,⟨⟨(R Z404 u80 80),(R Z7833 u116 116),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u29 Z1508 29),Z3333,Z5602⟩,⟨(R (R Z590 u16 16) u44 44),Z1834,Z3854,(R Z6006 u116 116)⟩,⟨(R u20 Z1008 20),(R u124 (R u108 Z2276 108) 124),(R (R Z4958 u39 39) u103 103),(R Z6580 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z6784 u16 16) u80 80),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1148,(R u109 Z2322 109),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126)⟩,⟨⟨Z291,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z291,Z291⟩,(R (R Z1359 u92 92) u122 122),Z2828,Z5425⟩,⟨Z492,(R u93 Z1582 93),Z3489,(R (R Z5707 u62 62) u126 126)⟩,⟨Z722,Z1966,Z4771,(R (R (R Z6308 u16 16) u80 80) u92 92)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6833 u92 92) u116 116),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1198,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨Z334,(R Z7490 u92 92),Z334,Z334⟩,(R u20 Z1421 20),(R u56 Z2859 56),(R (R Z5487 u39 39) u103 103)⟩,⟨Z522,Z1723,Z3635,(R (R Z5767 u39 39) u103 103)⟩,⟨(R (R Z931 u81 81) u84 84),Z2071,Z4839,(R Z6408 u92 92)⟩⟩,⟨⟨⟨Z178,(R (R Z7194 u16 16) u80 80),Z178,Z178⟩,(R u56 (R u20 Z1220 20) 56),(R u49 Z2527 49),(R (R Z5165 u39 39) u103 103)⟩,⟨⟨Z382,(R (R Z7691 u92 92) u116 116),Z382,Z382⟩,(R u93 Z1493 93),(R (R Z3234 u47 47) u64 64),(R (R Z5551 u39 39) u103 103)⟩,⟨Z558,(R (R Z1813 u97 97) u103 103),Z3764,(R (R Z5862 u62 62) u126 126)⟩,⟨(R u20 Z994 20),(R (R Z2158 u44 44) u46 46),(R (R Z4887 u62 62) u126 126),(R Z6500 u92 92)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7409 u16 16) u80 80) u123 123),Z263,Z263⟩,(R u93 Z1292 93),(R u56 (R u20 Z2647 20) 56),Z5247⟩,⟨(R u65 Z440 65),(R u93 Z1531 93),Z3375,(R (R Z5623 u62 62) u126 126)⟩,⟨(R u108 Z606 108),Z1851,Z3866,(R Z6020 u122 122)⟩,⟨(R u93 Z1070 93),(R u124 (R u108 Z2284 108) 124),Z4979,Z6616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1170,(R u109 Z2357 109),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨Z295,(R (R Z7449 u16 16) u80 80),Z295,Z295⟩,Z1400,(R (R Z2836 u103 103) u120 120),(R (R Z5441 u62 62) u126 126)⟩,⟨Z499,(R u93 Z1593 93),Z3570,Z5724⟩,⟨Z767,Z1973,(R (R Z4776 u39 39) u103 103),(R (R Z6320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6846 u123 123),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1203,(R u128 (R u108 Z2478 108) 128),Z5126⟩,⟨⟨(R Z352 u103 103),Z7570,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u20 Z1430 20),(R Z2970 u60 60),Z5515⟩,⟨Z539,Z1749,Z3656,(R (R Z5800 u62 62) u126 126)⟩,⟨Z936,(R (R Z2080 u103 103) u120 120),Z4849,(R Z6428 u116 116)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z7301 u16 16) u80 80) u116 116),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1235,(R u49 Z2532 49),(R (R Z5176 u62 62) u126 126)⟩,⟨⟨Z391,(R Z7742 u116 116),Z391,Z391⟩,(R u93 Z1497 93),(R u128 (R u124 Z3297 124) 128),(R (R Z5565 u39 39) u103 103)⟩,⟨Z563,Z1819,Z3826,(R (R Z5972 u16 16) u80 80)⟩,⟨(R u20 Z998 20),Z2209,(R (R Z4919 u62 62) u126 126),(R Z6516 u92 92)⟩⟩,⟨⟨⟨Z275,(R (R (R Z7417 u16 16) u80 80) u116 116),Z275,Z275⟩,Z1321,(R u113 Z2720 113),(R (R Z5260 u39 39) u103 103)⟩,⟨Z455,Z1553,Z3430,(R (R Z5652 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u108 Z1859 108),Z3881,Z6136⟩,⟨(R u93 Z1083 93),(R u108 Z2290 108),(R (R Z4989 u62 62) u126 126),(R (R Z6668 u116 116) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6771,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1133,(R u109 Z2315 109),Z5002⟩,⟨⟨Z284,(R (R Z7430 u16 16) u80 80),Z284,Z284⟩,Z1341,(R (R Z2781 u120 120) u126 126),(R (R Z5277 u39 39) u103 103)⟩,⟨Z472,(R u29 Z1565 29),Z3454,(R (R Z5670 u62 62) u126 126)⟩,⟨(R (R Z693 u16 16) u46 46),Z1924,Z4736,(R (R Z6234 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6807 u92 92),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1186,(R Z2381 u126 126),Z5072⟩,⟨⟨Z308,(R (R Z7464 u16 16) u80 80),Z308,Z308⟩,(R (R Z1410 u92 92) u123 123),(R u56 Z2844 56),(R (R Z5456 u39 39) u103 103)⟩,⟨Z507,(R Z1628 u64 64),Z3615,(R (R Z5736 u62 62) u126 126)⟩,⟨Z776,Z2041,(R (R Z4818 u39 39) u103 103),(R (R Z6334 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6872 u116 116) u123 123),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1209,(R u113 Z2508 113),Z5138⟩,⟨⟨Z360,(R Z7661 u116 116),Z360,Z360⟩,(R u93 Z1486 93),(R Z3023 u60 60),Z5531⟩,⟨Z548,(R Z1761 u97 97),Z3756,(R (R Z5822 u39 39) u103 103)⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2116 109),(R (R Z4866 u62 62) u126 126),Z6456⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7398 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1252 u84 84) u120 120),(R u49 Z2577 49),(R (R Z5220 u62 62) u126 126)⟩,⟨⟨(R Z401 u80 80),(R Z7804 u116 116),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u29 Z1503 29),Z3321,(R (R Z5596 u62 62) u126 126)⟩,⟨Z573,Z1828,Z3848,(R Z5988 u92 92)⟩,⟨(R u20 Z1005 20),(R u108 Z2269 108),(R (R Z4935 u62 62) u126 126),(R Z6548 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6781 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1143,(R u109 Z2319 109),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨Z288,(R (R (R Z7436 u16 16) u80 80) u92 92),Z288,Z288⟩,(R (R Z1356 u92 92) u122 122),(R (R Z2786 u120 120) u126 126),Z5302⟩,⟨Z486,(R u29 Z1569 29),Z3465,(R (R Z5691 u62 62) u126 126)⟩,⟨(R Z719 u80 80),Z1943,(R (R Z4749 u62 62) u126 126),(R (R Z6302 u16 16) u80 80)⟩⟩,⟨⟨⟨Z88,(R Z6823 u116 116),Z88,Z88⟩,Z1195,(R u109 Z2424 109),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨Z329,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z329,Z329⟩,(R u20 Z1415 20),(R u56 Z2852 56),(R (R Z5481 u39 39) u103 103)⟩,⟨Z512,(R (R Z1632 u16 16) u64 64),Z3619,(R (R Z5753 u39 39) u103 103)⟩,⟨Z927,Z2048,(R (R Z4836 u62 62) u126 126),(R Z6378 u116 116)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z7074 u16 16) u80 80),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u56 Z1216 56),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5147⟩,⟨⟨(R Z377 u16 16),(R Z7674 u116 116),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1490 93),(R u109 (R u93 Z3150 93) 109),Z5541⟩,⟨Z555,(R (R Z1788 u33 33) u39 39),Z3761,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u20 Z991 20),Z2136,(R (R Z4876 u39 39) u103 103),(R Z6472 u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7403 u16 16) u80 80),Z247,Z247⟩,(R u93 Z1281 93),(R u113 Z2613 113),Z5234⟩,⟨(R Z405 u80 80),(R u93 Z1527 93),Z3335,Z5607⟩,⟨(R (R Z591 u16 16) u44 44),Z1837,Z3856,(R Z6008 u116 116)⟩,⟨(R u20 Z1009 20),(R u124 (R u108 Z2278 108) 124),(R (R Z4964 u62 62) u126 126),Z6584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6785 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1154,(R u109 Z2323 109),(R (R Z5035 u39 39) u103 103)⟩,⟨⟨Z292,(R (R Z7444 u16 16) u80 80),Z292,Z292⟩,Z1360,Z2831,(R (R Z5429 u62 62) u126 126)⟩,⟨Z495,(R u93 Z1590 93),Z3506,(R (R Z5709 u39 39) u103 103)⟩,⟨(R (R Z747 u16 16) u47 47),Z1968,Z4772,(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6839,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1199,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z340,(R Z7495 u116 116),Z340,Z340⟩,(R u20 Z1424 20),(R (R u56 Z2864 56) u64 64),(R (R Z5497 u62 62) u126 126)⟩,⟨Z525,(R Z1735 u33 33),Z3639,(R (R Z5788 u62 62) u126 126)⟩,⟨(R (R Z932 u81 81) u84 84),Z2074,(R (R Z4841 u39 39) u103 103),Z6412⟩⟩,⟨⟨⟨Z185,(R (R (R Z7296 u16 16) u80 80) u92 92),Z185,Z185⟩,(R u56 Z1221 56),(R u49 Z2528 49),(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z385,(R (R Z7706 u92 92) u116 116),Z385,Z385⟩,(R u93 Z1494 93),(R (R Z3235 u47 47) u64 64),(R (R Z5559 u39 39) u103 103)⟩,⟨Z560,(R (R Z1814 u97 97) u103 103),Z3765,Z5960⟩,⟨(R u20 Z995 20),(R u108 Z2177 108),(R (R Z4903 u62 62) u126 126),(R Z6504 u92 92)⟩⟩,⟨⟨⟨Z264,(R (R Z7411 u16 16) u80 80),Z264,Z264⟩,(R u93 Z1293 93),(R u49 Z2682 49),(R (R Z5250 u39 39) u103 103)⟩,⟨(R u65 Z441 65),(R u93 Z1532 93),Z3385,(R (R Z5626 u39 39) u103 103)⟩,⟨(R (R Z612 u80 80) u92 92),(R u108 Z1853 108),Z3868,(R Z6024 u123 123)⟩,⟨(R u93 Z1076 93),(R u124 (R u108 Z2285 108) 124),Z4980,(R Z6656 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6793,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1175,(R u109 Z2359 109),Z5046⟩,⟨⟨Z296,(R (R Z7453 u16 16) u80 80),Z296,Z296⟩,Z1403,(R (R Z2837 u103 103) u120 120),(R (R Z5446 u39 39) u103 103)⟩,⟨Z502,(R u93 Z1594 93),Z3589,(R (R Z5725 u39 39) u103 103)⟩,⟨(R Z771 u80 80),Z1974,(R (R Z4782 u62 62) u126 126),(R (R (R Z6326 u16 16) u80 80) u116 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6848,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1204,(R u49 Z2496 49),(R (R Z5130 u39 39) u103 103)⟩,⟨⟨Z353,(R Z7572 u116 116),Z353,Z353⟩,(R u29 Z1468 29),Z3011,(R (R Z5519 u62 62) u126 126)⟩,⟨Z543,Z1750,Z3708,(R (R Z5805 u62 62) u126 126)⟩,⟨(R Z962 u17 17),(R (R Z2081 u103 103) u120 120),(R (R Z4851 u39 39) u103 103),Z6432⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7303 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1241,(R u113 Z2554 113),(R (R Z5181 u62 62) u126 126)⟩,⟨⟨Z392,(R Z7746 u123 123),Z392,Z392⟩,(R u93 Z1498 93),(R u128 (R u124 Z3309 124) 128),(R (R Z5575 u62 62) u126 126)⟩,⟨Z564,Z1821,Z3829,Z5974⟩,⟨(R u20 Z999 20),(R (R Z2212 u44 44) u47 47),Z4924,(R (R Z6524 u92 92) u122 122)⟩⟩,⟨⟨⟨Z276,(R (R Z7419 u16 16) u80 80),Z276,Z276⟩,Z1322,Z2734,(R (R Z5266 u62 62) u126 126)⟩,⟨Z459,(R u29 Z1554 29),Z3433,(R (R Z5655 u39 39) u103 103)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u108 Z1862 108),Z3883,(R (R Z6174 u16 16) u80 80)⟩,⟨(R Z1091 u81 81),(R u45 Z2306 45),Z4991,(R (R Z6733 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14762 ok14762)
