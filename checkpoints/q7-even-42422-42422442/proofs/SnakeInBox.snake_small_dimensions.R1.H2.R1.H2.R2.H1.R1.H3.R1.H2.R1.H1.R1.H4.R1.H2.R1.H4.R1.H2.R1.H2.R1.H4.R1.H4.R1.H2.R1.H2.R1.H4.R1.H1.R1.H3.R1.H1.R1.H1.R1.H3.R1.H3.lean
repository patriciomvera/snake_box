import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s23943 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 864786796906020910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 98963563118632) (lf 97318524477583) (lf 97318524477583)) (node (lf 65426915254343) (lf 85221278679048) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072827) (lf 9002902910864219226148) (lf 2072827) (lf 2072827))) (node (node (lf 1006739467) (lf 136347495497795) (lf 1006739467) (lf 1006739467)) (node (lf 135802505339063) (lf 94563637755948) (lf 135802505339063) (lf 135802505339063)) (node (lf 8929278100447367282850) (lf 1130511269750145062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 127556503011396) (lf 3522847) (lf 3522847))) (node (node (lf 712727) (lf 810742494416699408) (lf 712727) (lf 712727)) (node (lf 2056347) (lf 1116991671688069172) (lf 2056347) (lf 2056347)) (node (lf 15906726059) (lf 792714907404632072) (lf 15906726059) (lf 15906726059)) (lf 3408215)) (node (node (lf 1026919682631049378) (lf 1117010363385823248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681079912863791333380) (lf 9372081002112122585152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104933028021) (lf 9395961868) (lf 139104933028021) (lf 139104933028021)) (lf 95668450738192))) (node (node (node (lf 2483101701) (lf 107214463893556) (lf 2483101701) (lf 2483101701)) (node (lf 7717953587) (lf 136347495497768) (lf 7717953587) (lf 7717953587)) (node (lf 135254360244374) (lf 137998105247756) (lf 135254360244374) (lf 135254360244374)) (node (lf 2089087) (lf 101166210285606) (lf 2089087) (lf 2089087))) (node (node (lf 774704907278172292) (lf 7516880963) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1515577) (lf 810743597954924590) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 1130511270958104632) (lf 15906676901) (lf 15906676901)) (node (lf 3457325) (lf 134155988795496) (lf 3457325) (lf 3457325))) (node (node (lf 3825377289) (lf 95665028186128) (lf 3825377289) (lf 3825377289)) (node (lf 16980123837) (lf 864791191529979958) (lf 16980123837) (lf 16980123837)) (node (lf 130307833233580) (lf 7231871349203642138632) (lf 130307833233580) (lf 130307833233580)) (lf 3342691)) (node (node (lf 8486322024707295297670) (lf 7895981168451274506268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 136347495825480) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826975031351) (lf 6125057704176870785044) (lf 69826975031351) (lf 69826975031351)) (lf 136350381572112))) (node (node (node (lf 13221666949) (lf 100063074762787) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025196665124454420) (lf 138546787516456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1007711) (lf 1130512368053829652) (lf 1007711) (lf 1007711)) (node (lf 3326211) (lf 1062957276011003972) (lf 3326211) (lf 3326211))) (node (node (lf 9346855575561) (lf 138546787516483) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524816023593) (lf 963865983540887598) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 1107993270875504708) (lf 16577798375) (lf 16577798375)) (lf 3473729)) (node (node (lf 1279072875734867980) (lf 963870381587218448) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8523341871) (lf 963870383332311094) (lf 8523341871) (lf 8523341871)) (node (lf 17114718383) (lf 101164197019656) (lf 17114718383) (lf 17114718383)) (lf 3539313)) (node (node (lf 7181033515) (lf 85767007830044) (lf 7181033515) (lf 7181033515)) (node (lf 7181279307) (lf 1135043453861691468) (lf 7181279307) (lf 7181279307)) (node (lf 140204310192311) (lf 134150351650836) (lf 140204310192311) (lf 140204310192311)) (lf 85767007789084))) (node (node (node (lf 11208351879) (lf 1135012670153392192) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 9150404810258172526636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1040479) (lf 10403102742) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 9076689898154307928120) (lf 3522833) (lf 3522833))) (node (node (lf 5704491029) (lf 963856087935844368) (lf 5704491029) (lf 5704491029)) (node (lf 516139) (lf 9150404814656219037748) (lf 516139) (lf 516139)) (node (lf 66527500509225) (lf 1130537662727225452) (lf 66527500509225) (lf 66527500509225)) (lf 3424585)) (node (node (lf 352291) (lf 7516782608) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 963875879145537600) (lf 12953575609) (lf 12953575609)) (node (lf 68727329415253) (lf 9127526408) (lf 68727329415253) (lf 68727329415253)) (lf 3416479)) (node (node (lf 6936768500368374268044) (lf 9371909845535072895004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855441318030) (lf 1135043453861691504) (lf 130855441318030) (lf 130855441318030)) (node (lf 13872496543863466033208) (lf 127553416003606) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 13086818344)))) (node (node (node (node (lf 1335429) (lf 95668451049518) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 100060390408232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103366625961301253300994070) (lf 1130533257969762312) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 129753378816036) (lf 2072701) (lf 2072701))) (node (node (lf 1155085) (lf 139648916504648) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1135001672419475500) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 1130533259983028262) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 1044943972181147718) (lf 3309861) (lf 3309861))) (node (node (lf 118209782145159) (lf 94563100622864) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 1135006070466052148) (lf 4362575917) (lf 4362575917)) (node (lf 68726792478797) (lf 7231799291609604079624) (lf 68726792478797) (lf 68726792478797)) (lf 3359067)) (node (node (lf 30239724216359) (lf 138546787516432) (lf 30239724216359) (lf 30239724216359)) (node (lf 13222035588) (lf 136347495530568) (lf 13222035588) (lf 13222035588)) (node (lf 9298276040563618513076) (lf 792716007318929422) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 105557613084688))) (node (node (node (lf 4630618117) (lf 963869287243235380) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 117653516156968) (lf 12282388627) (lf 12282388627)) (node (lf 5973401685) (lf 10403037198) (lf 5973401685) (lf 5973401685)) (node (lf 140204310388927) (lf 11140792358) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 774704907278172292) (lf 139648916504660) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558569) (lf 819750797209681966) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455)) (lf 3424565)) (node (node (lf 1261038683465875464) (lf 98960878764048) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12684992669) (lf 100061195862070) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574827) (lf 91268592222216) (lf 69826572574827) (lf 69826572574827)) (lf 3309929)) (node (node (lf 31338833174537) (lf 7895990175650529263644) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 1144050653250650184) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905775538359) (lf 828759098391986196) (lf 136905775538359) (lf 136905775538359)) (lf 139646432993296))) (node (node (node (lf 4764803079) (lf 1135007172595253302) (lf 4764803079) (lf 4764803079)) (node (lf 99517816152213) (lf 9150368781461153497132) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 1098987172541661254) (lf 3514795) (lf 3514795))) (node (node (lf 149534722326536) (lf 1144050655733727352) (lf 149534722326536) (lf 149534722326536)) (node (lf 136901614297269) (lf 1116988373153251374) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040911047) (lf 1130537660177088582) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 103914386137229) (lf 1144014369366392848) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114341567) (lf 1135007169977909302) (lf 17114341567) (lf 17114341567)) (node (lf 202317723713644) (lf 8707745983091911983112) (lf 202317723713644) (lf 202317723713644)) (lf 3342709)) (node (node (lf 15772016811) (lf 1116978477548503068) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 1135024762163740756) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372063017957968232630) (lf 91269531746326) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 963856087936163868))) (node (node (node (lf 1122313) (lf 5100863523) (lf 1122313) (lf 1122313)) (node (lf 65424767508519) (lf 864785692092792876) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 96768030367780) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 9003056044246666379320) (lf 3490073) (lf 3490073))) (node (node (lf 99516339626131) (lf 1144000075715018768) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548467) (lf 864790092018352180) (lf 1548467) (lf 1548467)) (node (lf 108807751456828358694338600) (lf 1130538762373087342) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375437)) (node (node (lf 1400995) (lf 5637767184) (lf 1400995) (lf 1400995)) (node (lf 12953526449) (lf 1144019866924712000) (lf 12953526449) (lf 12953526449)) (node (lf 66528305913909) (lf 130851011411976) (lf 66528305913909) (lf 66528305913909)) (lf 3539325)) (node (node (lf 8707709974640019669132) (lf 94562832187432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 698139315229851656) (lf 14430134419) (lf 14430134419)) (node (lf 136905775554745) (lf 7231871364596804927524) (lf 136905775554745) (lf 136905775554745)) (lf 10939662376)))) (node (node (node (node (lf 1335431) (lf 1116988376039227438) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 105560632983592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038389123694614) (lf 698139315498287116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 882802295128490022) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 24740957921293) (lf 117653516156963) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802505322647) (lf 9150548925446248644652) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852564517) (lf 138001058758712) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 129755660517446) (lf 3260711) (lf 3260711))) (node (node (lf 963870385950048390) (lf 1116987273641295888) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 9371909858729212428340) (lf 4094074909) (lf 4094074909)) (node (lf 68727060930605) (lf 792723703497785352) (lf 68727060930605) (lf 68727060930605)) (lf 3539291)) (node (node (lf 88859811120682653817520134) (lf 1144052852273938448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 7516880968) (lf 1630279) (lf 1630279)) (node (lf 1135043461982748852) (lf 90169483231246) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 10939367440))) (node (node (node (lf 9463472261) (lf 1144013272338382900) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 117653516222504) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385289) (lf 1130485979774369812) (lf 5973385289) (lf 5973385289)) (node (lf 140204511707326) (lf 882806693846089784) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1140973575) (lf 1117010366271782998) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136297) (lf 9371810776238875213870) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047274535) (lf 1130537659237564472) (lf 7047274535) (lf 7047274535)) (lf 3359035)) (node (node (lf 1261056277933621256) (lf 98963563118608) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 4362592311) (lf 1135007169977581622) (lf 4362592311) (lf 4362592311)) (node (lf 69826572574767) (lf 96766150770696) (lf 69826572574767) (lf 69826572574767)) (lf 3211631)) (node (node (lf 57728185999397) (lf 7896017197248293535772) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 136347495596108) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905775440087) (lf 101165002326036) (lf 136905775440087) (lf 136905775440087)) (lf 783712101566103580))) (node (node (node (lf 2617434119) (lf 105557948653632) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 810742498443296812) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 738675561106538518) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 15570698344) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 85764591550480) (lf 10134659219) (lf 10134659219)) (node (lf 1116998273120780468) (lf 9371909855430677545006) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15503777959) (lf 127553751547992) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 157234323701774) (lf 963875879145439248) (lf 157234323701774) (lf 157234323701774)) (node (lf 1144019871287656622) (lf 105558217130048) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7986896947) (lf 8560181037701221892104) (lf 7986896947) (lf 7986896947)) (lf 3375481)) (node (node (lf 11068532865973856059428) (lf 963856087936237596) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 12249124504285601153036) (lf 1135043453861691476) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2039929) (lf 11812388886) (lf 2039929) (lf 2039929)) (lf 1144003926019784732))) (node (node (node (lf 40134926016521) (lf 10939433032) (lf 40134926016521) (lf 40134926016521)) (node (lf 93694038668630720082395158) (lf 9371810775139363586092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925351) (lf 1044925283906158628) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 134152767569976) (lf 3473693) (lf 3473693))) (node (node (lf 98966516703378) (lf 105557411561488) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564851) (lf 98961684234292) (lf 1564851) (lf 1564851)) (node (lf 136355080093924) (lf 16846340214) (lf 136355080093924) (lf 136355080093924)) (lf 3490125)) (node (node (lf 24741763391493) (lf 138546787221520) (lf 24741763391493) (lf 24741763391493)) (node (lf 614467) (lf 1135012667535818816) (lf 614467) (lf 614467)) (node (lf 112434676557187077582258228) (lf 82472767504396) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3441023)) (node (node (lf 61026049777679) (lf 95662343831592) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327403610133) (lf 747682759421771784) (lf 64327403610133) (lf 64327403610133)) (node (lf 1121531563521933496) (lf 1044931881579905060) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 783720904101576748)))) (node (node (node (node (lf 1597579) (lf 819754099167117364) (lf 1597579) (lf 1597579)) (node (lf 12886352046) (lf 5100863528) (lf 12886352046) (lf 12886352046)) (node (lf 135804116066455) (lf 828747552983023628) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105000128748) (lf 11812519974) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 42334217805837) (lf 136350381572172) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 9298276000423524368428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241477) (lf 138004279984232) (lf 15638241477) (lf 15638241477)) (node (lf 3162411) (lf 15838576728) (lf 3162411) (lf 3162411))) (node (node (lf 5972877333) (lf 95662343831568) (lf 5972877333) (lf 5972877333)) (node (lf 8389107741) (lf 9298276004821570879540) (lf 8389107741) (lf 8389107741)) (node (lf 139104127639725) (lf 9002749773083725561864) (lf 139104127639725) (lf 139104127639725)) (lf 3195235)) (node (node (lf 819750800901554310) (lf 85769423487004) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 117655261069384) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69827109511255) (lf 107761669537806) (lf 69827109511255) (lf 69827109511255)) (lf 117653515821072))) (node (node (node (lf 10000375941) (lf 100066497462326) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 117655261069352) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 138000521658388) (lf 761939) (lf 761939)) (node (lf 3219847) (lf 1107986675215024184) (lf 3219847) (lf 3219847))) (node (node (lf 9961448974183116652550) (lf 1144031961552699459) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 66524816023605) (lf 95665028399150) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986798663) (lf 138001863344196) (lf 7986798663) (lf 7986798663)) (lf 3350935)) (node (node (lf 1286173) (lf 864791188308672528) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1116992771199696950) (lf 4228309039) (lf 4228309039)) (node (lf 16040943791) (lf 11812274184) (lf 16040943791) (lf 16040943791)) (lf 3375473)) (node (node (lf 10920940896786378440712) (lf 7896026204447548293148) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101532526851584983048) (lf 1144031961552699468) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 140204310421687) (lf 8707908119275567382548) (lf 140204310421687) (lf 140204310421687)) (lf 864776894858919964))) (node (node (node (lf 10134560903) (lf 105558753960000) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 819749695013699628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241755165) (lf 1130511268676403222) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 9002893914660080746552) (lf 3375377) (lf 3375377))) (node (node (lf 7748434236364146507923) (lf 864776894657298448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 66528037642341) (lf 138005084799064) (lf 66528037642341) (lf 66528037642341)) (lf 3293511)) (node (node (lf 1581213) (lf 1144019866924613648) (lf 1581213) (lf 1581213)) (node (lf 1441187619047702584) (lf 1116998268757803072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577880275) (lf 1044909887320686600) (lf 16577880275) (lf 16577880275)) (lf 3187075)) (node (node (lf 130304007577771) (lf 963856087936303132) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958087) (lf 1144031961552912470) (lf 1958087) (lf 1958087)) (node (lf 66528440295513) (lf 101165136543766) (lf 66528440295513) (lf 66528440295513)) (lf 98966985670696))) (node (node (node (lf 9195012228) (lf 117658683621448) (lf 9195012228) (lf 9195012228)) (node (lf 93696104730989123407757334) (lf 94565516771372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 96768164585510) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 108864805060676) (lf 3408159) (lf 3408159))) (node (node (lf 1237015) (lf 117653515862032) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1144013269854912564) (lf 1466539) (lf 1466539)) (node (lf 7449960523) (lf 792711608869699592) (lf 7449960523) (lf 7449960523)) (lf 3424597)) (node (node (lf 88255274414894044026257412) (lf 136347495596048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 1135012667536048192) (lf 1663171) (lf 1663171)) (node (lf 139104933028083) (lf 1098975075497836556) (lf 139104933028083) (lf 139104933028083)) (lf 89620666875920)) (node (node (lf 11142328850567594852366) (lf 864790088797028392) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632852) (lf 828747552714588168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905574121656) (lf 828752497295687716) (lf 136905574121656) (lf 136905574121656)) (lf 94568939421740))))) (node (node (node (node (node (lf 1106053) (lf 864786790463569966) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 1116991671687872552) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106488855) (lf 137997836812296) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089211) (lf 108862657576996) (lf 2089211) (lf 2089211))) (node (node (lf 2885804043) (lf 138546787188771) (lf 2885804043) (lf 2885804043)) (node (lf 101717107859607) (lf 963864884029259820) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 129755526299716) (lf 3178789) (lf 3178789))) (node (node (lf 5838921751) (lf 819749693805658128) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 1135006070465986612) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1941613) (lf 6789068426640514777096) (lf 1941613) (lf 1941613)) (lf 3424599)) (node (node (lf 1026915284114751620) (lf 1135024762163740688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 5637767240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905641205941) (lf 127552744914956) (lf 136905641205941) (lf 136905641205941)) (lf 98966985670672))) (node (node (node (lf 4630585349) (lf 98966985867316) (lf 4630585349) (lf 4630585349)) (node (lf 7717969971) (lf 138546787188776) (lf 7717969971) (lf 7717969971)) (node (lf 1108003719927611542) (lf 10403020812) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093884496544902529086) (lf 107763280150566) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85771370446980) (lf 136347495596099) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737953558581) (lf 9150395804158429397038) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443547845) (lf 1130512370469748792) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 134156257230956) (lf 3359023) (lf 3359023))) (node (node (lf 5972860937) (lf 1116988373152940048) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 9150449851752004452406) (lf 12685058221) (lf 12685058221)) (node (lf 138554371817644) (lf 747672310840082440) (lf 138554371817644) (lf 138554371817644)) (lf 3178857)) (node (node (lf 31338833174565) (lf 9150359765465805717532) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 138546787516488) (lf 57729259987013) (lf 57729259987013)) (node (lf 113038991888536552793096246) (lf 6789140490831622602772) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 138549404860432))) (node (node (node (lf 13221798021) (lf 100066497790006) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593222676) (lf 1135043453861691432) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 680011) (lf 85222083985428) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 13154779204) (lf 3350935) (lf 3350935))) (node (node (lf 1224988445433233416) (lf 139648916504688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120705081) (lf 95665028431918) (lf 8120705081) (lf 8120705081)) (node (lf 15638257863) (lf 1130538759554515012) (lf 15638257863) (lf 15638257863)) (lf 3506497)) (node (node (lf 10478164998020038557708) (lf 100063074762768) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1040447) (lf 9150548930943806783542) (lf 1040447) (lf 1040447)) (node (lf 1144045712696983726) (lf 7305793433487435923464) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178869)) (node (node (lf 90068884478223274941366282) (lf 85767544700956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 1144050653250650188) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 135805189939383) (lf 90170020102166) (lf 135805189939383) (lf 135805189939383)) (lf 89620667334684))) (node (node (node (lf 11208417415) (lf 1135012667535679552) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 9297978762848117375020) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 10067337238) (lf 942181) (lf 942181)) (node (lf 3375385) (lf 108863999754296) (lf 3375385) (lf 3375385))) (node (node (lf 5704687637) (lf 85769423388688) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 9297978767246163886132) (lf 417835) (lf 417835)) (node (lf 108807751488355205487820872) (lf 15838961772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3457353)) (node (node (lf 417827) (lf 136347495497744) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 105560633081920) (lf 12953575601) (lf 12953575601)) (node (lf 68727329415221) (lf 8707908112678497615880) (lf 68727329415221) (lf 68727329415221)) (lf 3441021)) (node (node (lf 8707709976289488486564) (lf 1116978477548830748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1144050653250650224) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 129752439291926) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 10939367464)))) (node (node (node (node (lf 1597573) (lf 963865983540641827) (lf 1597573) (lf 1597573)) (node (lf 8781442908838841073806) (lf 100063074762792) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 1130537656016338952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 130852890460196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 42332338626571) (lf 139646433034307) (lf 42332338626571) (lf 42332338626571)) (node (lf 135801968418983) (lf 1144008871808434220) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 1130537658029604902) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 1107994367903858758) (lf 3326245) (lf 3326245))) (node (node (lf 100065692762246) (lf 94563637493776) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575901) (lf 963869283820683316) (lf 4362575901) (lf 4362575901)) (node (lf 68727060930661) (lf 7305586267904576503816) (lf 68727060930661) (lf 68727060930661)) (lf 3391835)) (node (node (lf 56628540153895) (lf 139646433361936) (lf 56628540153895) (lf 56628540153895)) (node (lf 125357547602052) (lf 138546787221576) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135043461982863540) (lf 6789077437138304417806) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 10939334672))) (node (node (node (lf 2483200005) (lf 98963563118627) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 7516815400) (lf 16308953267) (lf 16308953267)) (node (lf 5973401673) (lf 16845488142) (lf 5973401673) (lf 5973401673)) (node (lf 140204511772910) (lf 127554489745446) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 94568470126724) (lf 139646433132611) (lf 94568470126724) (lf 94568470126724)) (node (lf 4362543159) (lf 864786790799114286) (lf 4362543159) (lf 4362543159)) (node (lf 7449944167) (lf 1130531062167699512) (lf 7449944167) (lf 7449944167)) (lf 3522869)) (node (node (lf 1261056275651919880) (lf 98961147199504) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980091053) (lf 963870381587365942) (lf 16980091053) (lf 16980091053)) (node (lf 62129856929839) (lf 828759097586679816) (lf 62129856929839) (lf 62129856929839)) (lf 3342697)) (node (node (lf 57728185999399) (lf 9150368772665060474908) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 1144052852273938504) (lf 57729259986953) (lf 57729259986953)) (node (lf 140204444672231) (lf 1098975076034707476) (lf 140204444672231) (lf 140204444672231)) (lf 89620666974236))) (node (node (node (lf 1543626759) (lf 1135007169977540662) (lf 1543626759) (lf 1543626759)) (node (lf 103916265447573) (lf 7084360466799689891884) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 129754184122456) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 1144050653250650179) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 963865985285799982) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 846763051944411276) (lf 105557948629008) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 1144014369366868022) (lf 12819292335) (lf 12819292335)) (node (lf 202317723713640) (lf 9076680864566774104072) (lf 202317723713640) (lf 202317723713640)) (lf 3211639)) (node (node (lf 1417261) (lf 1134992876326420508) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 1144031961552699476) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9150697582724241866934) (lf 828759098526203926) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 85769423708188))) (node (node (node (lf 1140924421) (lf 10939367496) (lf 1140924421) (lf 1140924421)) (node (lf 65424767508503) (lf 864785693971841068) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990885) (lf 138000521789476) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 127555697705016) (lf 3375389) (lf 3375389))) (node (node (lf 99516339626117) (lf 94560953106448) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548459) (lf 9150449850652492824628) (lf 1548459) (lf 1548459)) (node (lf 136355080093924) (lf 16846274670) (lf 136355080093924) (lf 136355080093924)) (lf 3391821)) (node (node (lf 1466531) (lf 117653516156944) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 963875879145603136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 68727329300533) (lf 134149546344456) (lf 68727329300533) (lf 68727329300533)) (lf 3359103)) (node (node (lf 8707709976289488437388) (lf 94565516541992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1089988771729391762) (lf 1130484879457419272) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 747687704002871332) (lf 136905775456441) (lf 136905775456441)) (lf 136350381572136)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 1116998268757737512) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164807) (lf 1130484879725854732) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050675216444) (lf 1044931881714122790) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 42333143965709) (lf 117658683621452) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 9298122878036193493036) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778560549) (lf 138001864065092) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 134153707094086) (lf 3309863) (lf 3309863))) (node (node (lf 117659959222406) (lf 1135001672419213328) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107765) (lf 1116991671688364084) (lf 8389107765) (lf 8389107765)) (node (lf 62129722466349) (lf 6789140484234552836104) (lf 62129722466349) (lf 62129722466349)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 85766739132444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 136347495596104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2023543) (lf 792724803412082702) (lf 2023543) (lf 2023543)) (lf 5100822544))) (node (node (node (lf 10000343173) (lf 1144013269854871604) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 7516880936) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 1130493676355878932) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 101166881636408) (lf 3162371) (lf 3162371))) (node (node (lf 3154255887) (lf 1135024762163740707) (lf 3154255887) (lf 3154255887)) (node (lf 8120639543) (lf 95662612480046) (lf 8120639543) (lf 8120639543)) (node (lf 7986864231) (lf 12349300792) (lf 7986864231) (lf 7986864231)) (lf 3391803)) (node (node (lf 1286299) (lf 1116991671687872528) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 1144014369366540342) (lf 4362592303) (lf 4362592303)) (node (lf 13503521126143666995246) (lf 1044931879700856840) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3244399)) (node (node (lf 57727112224777) (lf 810733702350274588) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 117655261069388) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905775440055) (lf 882786896731209748) (lf 136905775440055) (lf 136905775440055)) (lf 810737553593761820))) (node (node (node (lf 4764917767) (lf 105564055633984) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 9150395803058917769260) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 1130494776001740822) (lf 8389369941) (lf 8389369941)) (node (lf 3211535) (lf 15839133804) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 774704900767711248) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 1116988373153480750) (lf 136352328261814) (lf 136352328261814)) (node (lf 9076870068535266164902) (lf 138004279394392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 157236471513110) (lf 105560632983568) (lf 157236471513110) (lf 157236471513110)) (node (lf 1581121) (lf 105558754000960) (lf 1581121) (lf 1581121)) (node (lf 16577896691) (lf 9002902895471056437256) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 11068532857727317475340) (lf 85769423781916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12249124504285601103884) (lf 1144050653250650196) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 66528440393833) (lf 7305739397988488773654) (lf 66528440393833) (lf 66528440393833)) (lf 1144000075715338268))) (node (node (node (lf 4899282953) (lf 5637734467) (lf 4899282953) (lf 4899282953)) (node (lf 93696104730989123407855654) (lf 94563100852268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990887) (lf 1130537657895387172) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 891820484265033796) (lf 3490077) (lf 3490077))) (node (node (lf 98966046916740) (lf 4832165904) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564843) (lf 963869282075738164) (lf 1564843) (lf 1564843)) (node (lf 16644907238) (lf 5460866824533992112136) (lf 16644907238) (lf 16644907238)) (lf 3539277)) (node (node (lf 29139809902597) (lf 139646433067024) (lf 29139809902597) (lf 29139809902597)) (node (lf 680003) (lf 963875880890449984) (lf 680003) (lf 680003)) (node (lf 112434528969722038816768052) (lf 8707601870102859120652) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3473791)) (node (node (lf 11142112669538808283150) (lf 95665028186152) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 1130494775062216712) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905708437688) (lf 1062946280089419812) (lf 136905708437688) (lf 136905708437688)) (lf 810742501865848876)))) (node (node (node (node (lf 1335443) (lf 864790095440904244) (lf 1335443) (lf 1335443)) (node (lf 12886352044) (lf 5637734440) (lf 12886352044) (lf 12886352044)) (node (lf 135254360342726) (lf 1130504670935449612) (lf 135254360342726) (lf 135254360342726)) (node (lf 139105000128700) (lf 7231952430489609371686) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 81000834017446539126980612) (lf 138546787221571) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241445) (lf 138005085290612) (lf 15638241445) (lf 15638241445)) (node (lf 3195179) (lf 15972810840) (lf 3195179) (lf 3195179))) (node (node (lf 3825393673) (lf 95662612267024) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 9372062981116543303732) (lf 12953559221) (lf 12953559221)) (node (lf 139104127590573) (lf 90169080578056) (lf 139104127590573) (lf 139104127590573)) (lf 3228003)) (node (node (lf 1035927981531652258) (lf 1116978477548240924) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503909063) (lf 1117010363385823304) (lf 15503909063) (lf 15503909063)) (node (lf 69827109511223) (lf 792716007721582612) (lf 69827109511223) (lf 69827109511223)) (lf 117653516083216))) (node (node (node (lf 11074117765) (lf 100060390514742) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 1117010363385823272) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 828747553519894548) (lf 761931) (lf 761931)) (node (lf 3227907) (lf 12349472824) (lf 3227907) (lf 3227907))) (node (node (lf 11745222795) (lf 136350381572208) (lf 11745222795) (lf 11745222795)) (node (lf 3825639465) (lf 1116988373153153070) (lf 3825639465) (lf 3825639465)) (node (lf 7986798631) (lf 1130533261996294212) (lf 7986798631) (lf 7986798631)) (lf 3375425)) (node (node (lf 1279055281468375052) (lf 100060390408208) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 516151) (lf 1135007169977614390) (lf 516151) (lf 516151)) (node (lf 17114718439) (lf 7231952413996934955016) (lf 17114718439) (lf 17114718439)) (lf 3408241)) (node (node (lf 10920940896786378424328) (lf 819740901605031964) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 12101532535098123534344) (lf 136347495825484) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 135805995245751) (lf 9003056024455457079316) (lf 135805995245751) (lf 135805995245751)) (lf 85766739091484))) (node (node (node (lf 11208302727) (lf 963875879145463872) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 819749695282135084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369885) (lf 1130531059885998102) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 107764488110136) (lf 3408145) (lf 3408145))) (node (node (lf 1220629) (lf 85766739034128) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 819754093060210740) (lf 499755) (lf 499755)) (node (lf 66528037642313) (lf 1269848) (lf 66528037642313) (lf 66528037642313)) (lf 3342663)) (node (node (lf 1573020) (lf 5100863504) (lf 1573020) (lf 1573020)) (node (lf 175926223028284) (lf 1135012667535720512) (lf 175926223028284) (lf 175926223028284)) (node (lf 16309182643) (lf 1062924286098604040) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 97318390243469) (lf 963856089681149980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630351) (lf 9298276023513268551766) (lf 1630351) (lf 1630351)) (node (lf 66528440295481) (lf 9076680872263355498518) (lf 66528440295481) (lf 66528440295481)) (lf 100066497314856))) (node (node (node (lf 9195012228) (lf 117653516124227) (lf 9195012228) (lf 9195012228)) (node (lf 101717107957927) (lf 1116987273641525292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 138000521805862) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 1044942872669519940) (lf 3440927) (lf 3440927))) (node (node (lf 188435) (lf 7516520464) (lf 188435) (lf 188435)) (node (lf 1466523) (lf 98961684267060) (lf 1466523) (lf 1466523)) (node (lf 109412288176133265261412394) (lf 78074452492296) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490133)) (node (node (lf 125906229502117) (lf 138546787287056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 1144019866925006912) (lf 1728707) (lf 1728707)) (node (lf 136905641320629) (lf 11812306956) (lf 136905641320629) (lf 136905641320629)) (lf 85766403489808)) (node (node (lf 11142328850567594819598) (lf 98960878764072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974708232082422267924) (lf 1130504670667014152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1024123) (lf 9002839860469435924516) (lf 1024123) (lf 1024123)) (lf 1135001675037114412))))) (node (node (node (node (node (lf 1138821) (lf 95668450951214) (lf 1138821) (lf 1138821)) (node (lf 131403519221903) (lf 1135006070465789992) (lf 131403519221903) (lf 131403519221903)) (node (lf 65426915254295) (lf 1044920334828765192) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056435) (lf 11006574628) (lf 2056435) (lf 2056435))) (node (node (lf 9597722763) (lf 138546787188803) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 94565516804140) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 137999850078246) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 130855037943876) (lf 3195173) (lf 3195173))) (node (node (lf 5838921751) (lf 864785690750451728) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 963869282075836468) (lf 1548349) (lf 1548349)) (node (lf 68727060930667) (lf 9002677715489687502856) (lf 68727060930667) (lf 68727060930667)) (lf 3473751)) (node (node (lf 1026919682161262724) (lf 1144031961552699408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943859833552900) (lf 117653516157000) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104664461493) (lf 129751768203276) (lf 139104664461493) (lf 139104664461493)) (lf 100066497314832))) (node (node (node (lf 1409392645) (lf 98966985932852) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 139646433034280) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603593) (lf 16845471756) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093884496544902398014) (lf 9002902911963730853926) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 94567463469188) (lf 138549404860500) (lf 94567463469188) (lf 94567463469188)) (node (lf 3825655861) (lf 819750794525327406) (lf 3825655861) (lf 3825655861)) (node (lf 16443547813) (lf 101165472350264) (lf 16443547813) (lf 16443547813)) (lf 3457327)) (node (node (lf 5973155861) (lf 1135002771930857488) (lf 5973155861) (lf 5973155861)) (node (lf 12685058205) (lf 9298023804341949300790) (lf 12685058205) (lf 12685058205)) (node (lf 138554371768492) (lf 8560036922513145774088) (lf 138554371768492) (lf 138554371768492)) (lf 3211625)) (node (node (lf 22542605918217) (lf 9371720694350722990108) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 139646433361992) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204444672243) (lf 8707601874500905631764) (lf 140204444672243) (lf 140204444672243)) (lf 138546787147792))) (node (node (node (lf 1543577607) (lf 100063074869302) (lf 1543577607) (lf 1543577607)) (node (lf 101716973740197) (lf 783720898263105580) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844770111562) (lf 1130531059751780372) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3449251) (lf 108863463030854) (lf 3449251) (lf 3449251))) (node (node (lf 149534722342924) (lf 139646433361987) (lf 149534722342924) (lf 149534722342924)) (node (lf 8120639529) (lf 1116988373153185838) (lf 8120639529) (lf 8120639529)) (node (lf 15638257831) (lf 13154607172) (lf 15638257831) (lf 15638257831)) (lf 3522881)) (node (node (lf 10537312397) (lf 1116992771199516688) (lf 10537312397) (lf 10537312397)) (node (lf 12953575607) (lf 9298122883533751631926) (lf 12953575607) (lf 12953575607)) (node (lf 62129856946281) (lf 882780299661443080) (lf 62129856946281) (lf 62129856946281)) (lf 3277173)) (node (node (lf 11745468587) (lf 963856087936204828) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 117655261069396) (lf 1925323) (lf 1925323)) (node (lf 9372063017957968363734) (lf 792724803948953622) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 85767544659996))) (node (node (node (lf 13355901063) (lf 1144019869408149568) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 864785691287486508) (lf 31339772796967) (lf 31339772796967)) (node (lf 106994141370981130044981282) (lf 16845553686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 1107986671322464312) (lf 3408153) (lf 3408153))) (node (node (lf 29139004465157) (lf 1116978477548142608) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751533025017898) (lf 864790089333997620) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 108807751488355205487820840) (lf 16846258284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3539273)) (node (node (lf 1351843) (lf 138546787188752) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 1116998268757835840) (lf 12953559225) (lf 12953559225)) (node (lf 68727597867093) (lf 127552476479496) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)) (node (node (lf 8707655931444491223180) (lf 9298275991627431346204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 9372081032898448162936) (lf 5839167571) (lf 5839167571)) (node (lf 13872496542763149099064) (lf 792724804888477732) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 10939433000)))) (node (node (node (node (lf 1138823) (lf 95668451278894) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 1144014369366392872) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511405016791359471638) (lf 10402988040) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329366077) (lf 134151425392676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944059559941) (lf 10939433036) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418967) (lf 1116987273641623596) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852630117) (lf 11141341222) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 13288276038) (lf 3162407) (lf 3162407))) (node (node (lf 117657878806662) (lf 963864884028997648) (lf 117657878806662) (lf 117657878806662)) (node (lf 8389140541) (lf 9150548929844295155764) (lf 8389140541) (lf 8389140541)) (node (lf 62129722662989) (lf 82472499068936) (lf 62129722662989) (lf 62129722662989)) (lf 3473755)) (node (node (lf 56628540203047) (lf 1135043453861691408) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357547602052) (lf 139646433067080) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117027414004498612) (lf 82472901722126) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13086818320))) (node (node (node (lf 4630683653) (lf 98966986162228) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 136347495530536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901719) (lf 698140415546802196) (lf 8120901719) (lf 8120901719)) (node (lf 1148555360443678910) (lf 129753513033766) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1171471) (lf 117655261069347) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 9150449847353957941294) (lf 66524816023607) (lf 66524816023607)) (node (lf 7986815079) (lf 1130533261190987832) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 1261056277933637652) (lf 98961684070416) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16980091037) (lf 100063074910262) (lf 16980091037) (lf 16980091037)) (node (lf 69826572574823) (lf 882802293115224072) (lf 69826572574823) (lf 69826572574823)) (lf 3359083)) (node (node (lf 57727112241161) (lf 810733699665920028) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 117653516222540) (lf 57730333745221) (lf 57730333745221)) (node (lf 140204444672215) (lf 11812372500) (lf 140204444672215) (lf 140204444672215)) (lf 774708756574732316))) (node (node (node (lf 2617368583) (lf 1144014371850010678) (lf 2617368583) (lf 2617368583)) (node (lf 101716973625493) (lf 810742495758942252) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395)) (node (lf 3383707) (lf 134152230699096) (lf 3383707) (lf 3383707))) (node (node (lf 3422740499) (lf 1144052854756982908) (lf 3422740499) (lf 3422740499)) (node (lf 136902151184565) (lf 9150548926545760272430) (lf 136902151184565) (lf 136902151184565)) (node (lf 16577781959) (lf 13288824902) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 4228046863) (lf 105558217064464) (lf 4228046863) (lf 4228046863)) (node (lf 17114325175) (lf 9298276005921082507318) (lf 17114325175) (lf 17114325175)) (node (lf 202317723697256) (lf 107761266884616) (lf 202317723697256) (lf 202317723697256)) (lf 3252619)) (node (node (lf 24741897609229) (lf 1144000075715379228) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249052438445024641036) (lf 136347495825492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9372063017957162926262) (lf 96767090294806) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1134996726765027356))) (node (node (node (lf 2751602697) (lf 5100863555) (lf 2751602697) (lf 2751602697)) (node (lf 30239992635415) (lf 9150449846254446313516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 828752501791981604) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 129754720993336) (lf 3391773) (lf 3391773))) (node (node (lf 810733704834072708) (lf 95660598951952) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548443) (lf 9371810779537410097204) (lf 1548443) (lf 1548443)) (node (lf 136355080093924) (lf 1130538762775740532) (lf 136355080093924) (lf 136355080093924)) (lf 3440973)) (node (node (lf 1351717) (lf 7516815376) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 105560633147456) (lf 565315) (lf 565315)) (node (lf 68727329169461) (lf 135249057988616) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 1433647) (lf 1135001672419213352) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 1130485978969063432) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238713) (lf 91270471270436) (lf 136905641238713) (lf 136905641238713)) (lf 138549404860456)))) (node (node (node (node (lf 1204363) (lf 1135002771931029550) (lf 1204363) (lf 1204363)) (node (lf 11879694508) (lf 1135012667535654952) (lf 11879694508) (lf 11879694508)) (node (lf 118211661586583) (lf 1130494775330652172) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050138345532) (lf 1062946280223637542) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 42334217707533) (lf 117653516156995) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010591510958326464662) (lf 9371909854331165917228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 138001998282822) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1062977062656868440) (lf 3326247) (lf 3326247))) (node (node (lf 1543675913) (lf 1144008871808172048) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 1135006070466281524) (lf 4094009373) (lf 4094009373)) (node (lf 68726792429645) (lf 7231862342004387381256) (lf 68726792429645) (lf 68726792429645)) (lf 3514795)) (node (node (lf 100617059360903) (lf 85767007567900) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 138546787287112) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69827109511283) (lf 11812323342) (lf 69827109511283) (lf 69827109511283)) (lf 10939432976))) (node (node (node (lf 11074084997) (lf 864791194952532022) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 136347495596072) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901705) (lf 747682760227078164) (lf 8120901705) (lf 8120901705)) (node (lf 3187075) (lf 1044936280431722552) (lf 3187075) (lf 3187075))) (node (node (lf 3154239499) (lf 1135024764781297750) (lf 3154239499) (lf 3154239499)) (node (lf 35737953542185) (lf 95663149350958) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449927751) (lf 16845832248) (lf 7449927751) (lf 7449927751)) (lf 3506491)) (node (node (lf 1269907) (lf 1135006070465789968) (lf 1269907) (lf 1269907)) (node (lf 532543) (lf 963870381587398710) (lf 532543) (lf 532543)) (node (lf 17114718443) (lf 1062946278210371592) (lf 17114718443) (lf 17114718443)) (lf 3285391)) (node (node (lf 57728185999369) (lf 9150395794262824747036) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532535098123534404) (lf 1117010363385823308) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136905775308983) (lf 9076689878363098628116) (lf 136905775308983) (lf 136905775308983)) (lf 819744752848519196))) (node (node (node (lf 4765048839) (lf 105558217089088) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 9297969755648862617644) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 828744803063103510) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 15973351534) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 810733698323546128) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261812) (lf 9298276001523035996206) (lf 136352328261812) (lf 136352328261812)) (node (lf 1908841) (lf 138004547862616) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 157236471513102) (lf 1116998268757737488) (lf 157236471513102) (lf 157236471513102)) (node (lf 1441187619047702584) (lf 963875879145504832) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443662547) (lf 9076689871766028861448) (lf 16443662547) (lf 16443662547)) (lf 3449251)) (node (node (lf 11068532865973856059404) (lf 1116978477548535836) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663175) (lf 1117010363386036310) (lf 1663175) (lf 1663175)) (node (lf 66528440393817) (lf 828744800714293270) (lf 66528440393817) (lf 66528440393817)) (lf 94568939094056))) (node (node (node (lf 79791760605864921497911300) (lf 13086916680) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407855638) (lf 94563637723180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 11007123492) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 8560181070686570725444) (lf 3522845) (lf 3522845))) (node (node (lf 810733704834072708) (lf 5100601360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 98963563282484) (lf 1564827) (lf 1564827)) (node (lf 16644907236) (lf 792710509358055432) (lf 16644907236) (lf 16644907236)) (lf 3375445)) (node (node (lf 88255274378863047984037892) (lf 117653516222480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298122889031309770816) (lf 1614019) (lf 1614019)) (node (lf 112434676543674628493180980) (lf 90169349013516) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3506559)) (node (node (lf 11142328850567594852390) (lf 1116988373152940072) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632900) (lf 96767426232328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933496) (lf 11812503588) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 819749701120606252)))) (node (node (node (node (lf 1597587) (lf 98960878764067) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 117653516124200) (lf 1466419) (lf 1466419)) (node (lf 118211594469526) (lf 1130512367516958732) (lf 118211594469526) (lf 118211594469526)) (node (lf 139105000063164) (lf 828753596807315494) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 95118293049483) (lf 139648916504652) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 810743595270570030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 1441947) (lf 16443613413) (lf 16443613413)) (node (lf 3309867) (lf 16375513176) (lf 3309867) (lf 3309867))) (node (node (lf 5972877321) (lf 95663149137936) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 864791188845625398) (lf 12953559213) (lf 12953559213)) (node (lf 138554371817700) (lf 792724803009429512) (lf 138554371817700) (lf 138554371817700)) (lf 3260771)) (node (node (lf 1035923583015338118) (lf 774704902646890524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430036103) (lf 1135024762163740744) (lf 14430036103) (lf 14430036103)) (node (lf 66528440148023) (lf 6789077440436839301140) (lf 66528440148023) (lf 66528440148023)) (lf 10939662352))) (node (node (node (lf 13221601413) (lf 100066497560630) (lf 13221601413) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 1135024762163740712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778323) (lf 1130504671472320532) (lf 778323) (lf 778323)) (node (lf 3293443) (lf 891820490170613828) (lf 3293443) (lf 3293443))) (node (node (lf 11745222791) (lf 136347495825475) (lf 11745222791) (lf 11745222791)) (node (lf 8120639541) (lf 1135002771931070510) (lf 8120639541) (lf 8120639541)) (node (lf 6912794663) (lf 1130534361507938372) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 1279072873654419468) (lf 100060658843664) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8523341879) (lf 100063075008566) (lf 8523341879) (lf 8523341879)) (node (lf 140203773452463) (lf 828737104132898824) (lf 140203773452463) (lf 140203773452463)) (lf 3457393)) (node (node (lf 1400875) (lf 864776895194464284) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123517960) (lf 138546787516492) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 140204310323415) (lf 127553281785876) (lf 140204310323415) (lf 140204310323415)) (lf 85766739353628))) (node (node (node (lf 13355786375) (lf 105564055928896) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 7896026213243641315372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 891813887195267128) (lf 3457297) (lf 3457297))) (node (node (lf 29139004465171) (lf 85767007469584) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007677) (lf 819754093328646196) (lf 1007677) (lf 1007677)) (node (lf 66528037642281) (lf 2056280) (lf 66528037642281) (lf 66528037642281)) (lf 3375433)) (node (node (lf 303139) (lf 5637734416) (lf 303139) (lf 303139)) (node (lf 175926223028280) (lf 1144019866924679232) (lf 175926223028280) (lf 175926223028280)) (node (lf 9224480056519836713138) (lf 1098953083654438920) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3375485)) (node (node (lf 130304007577765) (lf 9150548916650155622428) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958031) (lf 9372062999808240975958) (lf 1958031) (lf 1958031)) (node (lf 66528306077785) (lf 107762206408726) (lf 66528306077785) (lf 66528306077785)) (lf 105564055535656))) (node (node (node (lf 1122438) (lf 7516782659) (lf 1122438) (lf 1122438)) (node (lf 101717107957911) (lf 1135001672419442732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 828753601303609382) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 1107993268392230980) (lf 3473695) (lf 3473695))) (node (node (lf 188423) (lf 138546786926608) (lf 188423) (lf 188423)) (node (lf 2056371) (lf 963869282075770932) (lf 2056371) (lf 2056371)) (node (lf 16040960235) (lf 6051198663690790535176) (lf 16040960235) (lf 16040960235)) (lf 3539285)) (node (node (lf 125906229436549) (lf 139646433132560) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 9298276011418640646208) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104664576181) (lf 101164465455116) (lf 139104664576181) (lf 139104664576181)) (lf 10939072528)) (node (node (lf 97318524510375) (lf 98961147199528) (lf 97318524510375) (lf 97318524510375)) (node (lf 102762974726248130400518164) (lf 1130511267736879112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1040507) (lf 101166076067876) (lf 1040507) (lf 1040507)) (lf 810743601377476654))))) (node (node (node (node (node (lf 1204357) (lf 95668450983982) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 864791188308672552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 65426780905495) (lf 1130531058946473992) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 127554355527716) (lf 2056427) (lf 2056427))) (node (node (lf 7453250302387237781643) (lf 138551552344136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 1116987273641558060) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852597349) (lf 1044926383417786406) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 134153572876356) (lf 3260709) (lf 3260709))) (node (node (lf 118209782145171) (lf 94562832187408) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575925) (lf 98963563380788) (lf 4362575925) (lf 4362575925)) (node (lf 62129722712141) (lf 81372987424776) (lf 62129722712141) (lf 62129722712141)) (lf 3539287)) (node (node (lf 1368103) (lf 136347495825424) (lf 1368103) (lf 1368103)) (node (lf 15302435010) (lf 7516815432) (lf 15302435010) (lf 15302435010)) (node (lf 1135043461982863588) (lf 792714907807285262) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 105564055535632))) (node (node (node (lf 2483134469) (lf 98961684193332) (lf 2483134469) (lf 2483134469)) (node (lf 16308936883) (lf 5637767208) (lf 16308936883) (lf 16308936883)) (node (lf 66526426882133) (lf 1130537656418992142) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544365527102) (lf 108862791794726) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 94568470126730) (lf 138546787287107) (lf 94568470126730) (lf 94568470126730)) (node (lf 66524279136309) (lf 7896026214343152943150) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369543845) (lf 138001058037816) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 5973155849) (lf 864790088797028368) (lf 5973155849) (lf 5973155849)) (node (lf 16980091061) (lf 100060658991158) (lf 16980091061) (lf 16980091061)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999)) (lf 3260777)) (node (node (lf 57727112241189) (lf 783712101901647900) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 1135043453861691464) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905775538391) (lf 6789149498030877360148) (lf 136905775538391) (lf 136905775538391)) (lf 139648916504592))) (node (node (node (lf 2617319431) (lf 1116992774085738550) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025331) (lf 7895990184446622285868) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 1062958375522631750) (lf 3482023) (lf 3482023))) (node (node (lf 149534722342920) (lf 1135043453861691459) (lf 149534722342920) (lf 149534722342920)) (node (lf 106115288719541) (lf 963865983540953134) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577847527) (lf 16845930564) (lf 16577847527) (lf 16577847527)) (lf 3547567)) (node (node (lf 12684861589) (lf 1135007169977434128) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 1116992771199991862) (lf 12953575599) (lf 12953575599)) (node (lf 1657386792662171752) (lf 8560172030501967134728) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309941)) (node (node (lf 11745452171) (lf 85769423749148) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1117010363385823316) (lf 1663115) (lf 1663115)) (node (lf 9372063017957968363702) (lf 6789149499130388987926) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 963856087935901724))) (node (node (node (lf 13356032135) (lf 1144019866924638272) (lf 13356032135) (lf 13356032135)) (node (lf 31339772698647) (lf 864785691555921964) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 12348751928) (lf 3424537) (lf 3424537))) (node (node (lf 46732801187861) (lf 1134992876326060048) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 864790089602433076) (lf 1564861) (lf 1564861)) (node (lf 108807456308923179341512744) (lf 1130537662861443182) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162443)) (node (node (lf 1368227) (lf 139646433034256) (lf 1368227) (lf 1368227)) (node (lf 12953559217) (lf 1135012667535753280) (lf 12953559217) (lf 12953559217)) (node (lf 68727597867061) (lf 129751499767816) (lf 68727597867061) (lf 68727597867061)) (lf 3506557)) (node (node (lf 8707709976289488486540) (lf 9372062967922403770396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 136905775554793) (lf 6789149506826970382372) (lf 136905775554793) (lf 136905775554793)) (lf 5637693480)))) (node (node (node (node (lf 1204359) (lf 95665028358190) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 105557948629032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215052822) (lf 16845438984) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675347548) (lf 828759099599945766) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 42332338626565) (lf 5637767235) (lf 42332338626565) (lf 42332338626565)) (node (lf 135802505322663) (lf 963864885774172204) (lf 135802505322663) (lf 135802505322663)) (node (lf 7852564549) (lf 16845684774) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 127556637229126) (lf 3211559) (lf 3211559))) (node (node (lf 117659959222418) (lf 94565516541968) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074925) (lf 9298122882434240004148) (lf 4094074925) (lf 4094074925)) (node (lf 68727060930637) (lf 6125057697579801018376) (lf 68727060930637) (lf 68727060930637)) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 1144050653250650128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125357547602052) (lf 117653516222536) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135041812513980596) (lf 792723703900438542) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 5100560400))) (node (node (node (lf 4630814725) (lf 1135006073083625524) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 138546787221544) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 675621316220600340) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204511772862) (lf 134151559610406) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1140973579) (lf 117658683834454) (lf 1140973579) (lf 1140973579)) (node (lf 3825655849) (lf 9298023799943902789678) (lf 3825655849) (lf 3825655849)) (node (lf 7047274567) (lf 1130534360702631992) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 1261056277933637640) (lf 963869282075574288) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 62129856897071) (lf 891809492369981448) (lf 62129856897071) (lf 62129856897071)) (lf 3162479)) (node (node (lf 31338833158153) (lf 810733699934355484) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 7516880972) (lf 48933166948361) (lf 48933166948361)) (node (lf 140204444672183) (lf 7305739396888977145876) (lf 140204444672183) (lf 140204444672183)) (lf 783715955829489692))) (node (node (node (lf 4764852231) (lf 105564055601216) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025317) (lf 810742496027377708) (lf 134702591025317) (lf 134702591025317)) (node (lf 137453047988378) (lf 16845537300) (lf 137453047988378) (lf 137453047988378)) (node (lf 3326217) (lf 1441880) (lf 3326217) (lf 3326217))) (node (node (lf 5570224147) (lf 1144052852273938499) (lf 5570224147) (lf 5570224147)) (node (lf 105565532897460) (lf 9298122879135705120814) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577781927) (lf 16845946950) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 6375530511) (lf 105558753935376) (lf 6375530511) (lf 6375530511)) (node (lf 17114325167) (lf 9372062982216054931510) (lf 17114325167) (lf 17114325167)) (node (lf 7986913395) (lf 891787498916200456) (lf 7986913395) (lf 7986913395)) (lf 3277175)) (node (node (lf 59926403915789) (lf 85767544733724) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124496039062568972) (lf 138546787516500) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9372058511608756486326) (lf 1107982275423682582) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1134992876326379548))) (node (node (node (lf 4899086345) (lf 13086851144) (lf 4899086345) (lf 4899086345)) (node (lf 65424633159703) (lf 9298023798844391161900) (lf 65424633159703) (lf 65424633159703)) (node (lf 1876131) (lf 1130504672546062372) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 130854232637496) (lf 3440925) (lf 3440925))) (node (node (lf 85771907383428) (lf 98959536488464) (lf 85771907383428) (lf 85771907383428)) (node (lf 2056381) (lf 98961147363380) (lf 2056381) (lf 2056381)) (node (lf 15638249700) (lf 16846323828) (lf 15638249700) (lf 15638249700)) (lf 3457357)) (node (node (lf 29140078370853) (lf 136347495530512) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 1116998268757901376) (lf 581699) (lf 581699)) (node (lf 112434676557187077582389332) (lf 81373255860236) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408255)) (node (node (lf 25841409253391) (lf 864786790262095912) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437736) (lf 828759099465728036) (lf 136905708437736) (lf 136905708437736)) (lf 139648916504616)))) (node (node (node (node (lf 1335435) (lf 1144009973803499566) (lf 1335435) (lf 1335435)) (node (lf 105564995961004) (lf 1144019866924613672) (lf 105564995961004) (lf 105564995961004)) (node (lf 135804116164759) (lf 96766419492876) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852565098911132447113276) (lf 1107982276497424422) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 42333143932933) (lf 10939662412) (lf 42333143932933) (lf 42333143932933)) (node (lf 9076653869361651925158) (lf 1116987273641852972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443580645) (lf 16845766744) (lf 16443580645) (lf 16443580645)) (node (lf 3457321) (lf 15570108504) (lf 3457321) (lf 3457321))) (node (node (lf 3825393685) (lf 864786790262095888) (lf 3825393685) (lf 3825393685)) (node (lf 8389107757) (lf 1144013269855240244) (lf 8389107757) (lf 8389107757)) (node (lf 68726792233005) (lf 738665111585325064) (lf 68726792233005) (lf 68726792233005)) (lf 3162467)) (node (node (lf 127005875364007) (lf 963856087935942684) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 139646433132616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69827109511271) (lf 101164599672846) (lf 69827109511271) (lf 69827109511271)) (lf 5637693456))) (node (node (node (lf 13221568645) (lf 100060390408227) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864357) (lf 138546787287080) (lf 64325255864357) (lf 64325255864357)) (node (lf 778333) (lf 1130494775867523092) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 1062950678941237304) (lf 3195139) (lf 3195139))) (node (node (lf 3154239495) (lf 1135024762163740739) (lf 3154239495) (lf 3154239495)) (node (lf 4362543157) (lf 963865983540854830) (lf 4362543157) (lf 4362543157)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719)) (lf 3522875)) (node (node (lf 1269899) (lf 1144013269854748688) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 100063074943030) (lf 8523358271) (lf 8523358271)) (node (lf 140203773485231) (lf 1098975075229401096) (lf 140203773485231) (lf 140203773485231)) (lf 3342703)) (node (node (lf 10920724715757726105608) (lf 819740898920677404) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101460469257547055112) (lf 1135024762163740748) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140204310421719) (lf 9932832788) (lf 140204310421719) (lf 140204310421719)) (lf 864780749122306076))) (node (node (node (lf 9597689991) (lf 105564055699520) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 7084369473998944649260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369933) (lf 1130504671606538262) (lf 8389369933) (lf 8389369933)) (node (lf 3326223) (lf 16376004724) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 819740897712504848) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 9372062977818008420398) (lf 516157) (lf 516157)) (node (lf 66528037642343) (lf 138004682096728) (lf 66528037642343) (lf 66528037642343)) (lf 3260743)) (node (node (lf 1288081174635397134) (lf 1135012667535654928) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1441187619047702584) (lf 105560633049152) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443662515) (lf 108860778528776) (lf 16443662515) (lf 16443662515)) (lf 3539321)) (node (node (lf 11068532865973856010252) (lf 1144000075715411996) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1958091) (lf 1135024762163953750) (lf 1958091) (lf 1958091)) (node (lf 66528440393785) (lf 9076626829067826954262) (lf 66528440393785) (lf 66528440393785)) (lf 95668450738216))) (node (node (node (lf 9195012228) (lf 117653516124195) (lf 9195012228) (lf 9195012228)) (node (lf 93696104703966975552176150) (lf 963864884029227052) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1892515) (lf 16845668388) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 9076689904751377694788) (lf 3359007) (lf 3359007))) (node (node (lf 98966516703364) (lf 5637472272) (lf 98966516703364) (lf 98966516703364)) (node (lf 2056383) (lf 1135006070465953844) (lf 2056383) (lf 2056383)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939)) (lf 3391829)) (node (node (lf 88255274414891845003001860) (lf 7516880912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 1116998268758130752) (lf 1630403) (lf 1630403)) (node (lf 112434676557187076642734132) (lf 882802293383659532) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3539327)) (node (node (lf 11142328842320922066958) (lf 819754091852234792) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762089264516544363790356) (lf 138000521560072) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905708339384) (lf 7231952429390097743908) (lf 136905708339384) (lf 136905708339384)) (lf 94562832187427)))) (node (node (node (node (lf 7158066364012550996100) (lf 98966985834548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 7516782632) (lf 3691421747) (lf 3691421747)) (node (lf 135254360342678) (lf 85221547114508) (lf 135254360342678) (lf 135254360342678)) (node (lf 1139548161054703804) (lf 9002839861568947552294) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 95118293049477) (lf 117653516222531) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 7896017207143898185774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 2056368) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 16509747288) (lf 3391789) (lf 3391789))) (node (node (lf 5973155863) (lf 963865983540641808) (lf 5973155863) (lf 5973155863)) (node (lf 12953559197) (lf 864791189114060854) (lf 12953559197) (lf 12953559197)) (node (lf 1135037413930598572) (lf 6789149491433807593480) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309923)) (node (node (lf 1035927981061849222) (lf 774704903452196892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1144031961552699464) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826975162423) (lf 82473304375316) (lf 69826975162423) (lf 69826975162423)) (lf 7516741648))) (node (node (node (lf 11074183301) (lf 963870386754863158) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 136347495825448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778315) (lf 1130511268542185492) (lf 778315) (lf 778315)) (node (lf 3318163) (lf 107763951403076) (lf 3318163) (lf 3318163))) (node (node (lf 95667109314694) (lf 138549404860528) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362543145) (lf 1144009971320029230) (lf 4362543145) (lf 4362543145)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (lf 3440961)) (node (node (lf 1279072875734867988) (lf 100061195714576) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516143) (lf 1116992771199762486) (lf 516143) (lf 516143)) (node (lf 16040911023) (lf 9002839845076273135624) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 3154485291) (lf 864776895462899740) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 139646433361996) (lf 1663051) (lf 1663051)) (node (lf 140204310323383) (lf 129752305074196) (lf 140204310323383) (lf 140204310323383)) (lf 107212853280796))) (node (node (node (lf 10134610055) (lf 1116998271643877440) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 819749697698054188) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778327) (lf 1130538756467507222) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 9002902921859335503928) (lf 3490065) (lf 3490065))) (node (node (lf 3557007381) (lf 85767544340496) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 819754095744565300) (lf 516147) (lf 516147)) (node (lf 62129453998121) (lf 16846225512) (lf 62129453998121) (lf 62129453998121)) (lf 3408201)) (node (node (lf 319523) (lf 117653516124176) (lf 319523) (lf 319523)) (node (lf 175926223011896) (lf 105558754033728) (lf 175926223011896) (lf 175926223011896)) (node (lf 2007157) (lf 1107960283043397640) (lf 2007157) (lf 2007157)) (lf 3391869)) (node (node (lf 130304007577741) (lf 9298122869240100470812) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040681671) (lf 9372081014206750490710) (lf 16040681671) (lf 16040681671)) (node (lf 66527500640313) (lf 10067050518) (lf 66527500640313) (lf 66527500640313)) (lf 10939334696))) (node (node (node (lf 1122436) (lf 13087146056) (lf 1122436) (lf 1122436)) (node (lf 105015777091751) (lf 1144008871808401452) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990819) (lf 1130504672680280102) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 13154058308) (lf 3490079) (lf 3490079))) (node (node (lf 450583) (lf 139646432772112) (lf 450583) (lf 450583)) (node (lf 2056363) (lf 98963563315252) (lf 2056363) (lf 2056363)) (node (lf 15906726091) (lf 6124985639985762959368) (lf 15906726091) (lf 15906726091)) (lf 3359063)) (node (node (lf 810742502000967812) (lf 117655261069328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115943860034904130) (lf 9372062987713613070400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104933028069) (lf 107761535320076) (lf 139104933028069) (lf 139104933028069)) (lf 94568939094032)) (node (node (lf 105015240155303) (lf 98961684070440) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 107763145932836) (lf 1007723) (lf 1007723)) (lf 819750800632234030))))))
set_option maxRecDepth 524288 in
private def p23943 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5435a472b845e03ca369c05b0e551a5635c86948d1b057c1b7868d0da606447ca83969f9709ec1814f5980ae01e27a5c02d01563bfc78345db8356176c7ac8f0f9e9613a2149c16705263c3a7e4c44708451cae0b3872a8def1d8437b4f0786da1224783438d86ea0e327e3c69906a93e5e1b78f969f030f1428e43839f021712125c36d0705051e0a3824b01e13f160af81909f87121c2ee8f6a8b23059c2c84fc18176007a7cbc403072d164614185908e57133c7cb464f8c9e1cac2734f2b8a823caa7dfc37700ca10641cf438d80820e327dec1390e9b0d4c0ad47338e9a1cca39bc5330d2a1ae439b4fbb806e01e2358c76d0d620b927dcc36904353ede191825e9f6b059c2c84fb38b6a0a6a7d8c31d03c13ebe2da84209f5b00cc03b4fab806201e27d4c44708350e2e1ba803d07153e9e12882d49f4b07b42994f5982be3d62790c14502b508061008f208d271a4c36c4fa38826113a7d0c4b507293e7e2d284809f3b01247c3428f8aae0c0a145c28b051e0c0a38cc36904311b3e3ad871908c9067e0b3819e8c7f18fc36740a9802a02a27cdc15f008e3d6625d8f589f3313f42904f97850a067a7cac3ff04c604427bdcf7b0a393e4e33686789f2307241814f8f829203d27c6c0231ef13e2e0af84bd03213e262628f229f0f0dbc25c8401072d3e16001800f01dd3e0e36586d48d271c4c3494f659eca1b227c0c4790a853dfe2748f7d9e761c8a7bdc4790b0d3de61b6848f07da0e0a783c3ef07053b2e1ba8eca853b09bc783429b85360bc414e4f77892e17b42784f0782be3c1a7bac0351ee7017403d46558e9a19527b8c0070006042a7b7c00302193c1e2588051032109862d685af021d097613082e904b91aae75a81528b23019c783458b869e1aaa089c03100ee0034052410f8226003c087417f82ca00ec0bf4525858a0afc575446b8b2211ac2c545238a4a11a42914f6d8bf6115c04a861d0a2e07543b286a18e7e1a827b5c4af09d13da61a582949ecf0344086472b8d721caa7b2c7590da60e527b1c0d101e5021604280be8b9b021405245c98b9211cc2e643d3868e0f4a7b0c7770d6f0b9436386b68d5f1d543574f5f8b8e1714149841c9ebb02140514f5b826e04cc0514f5984d206427abc01109013d5625e839586de0e527a9c36f00aa0e5a343c6870e8b1cd43a24f51844a0c0a7a7c167099612027a6cf4d126a15944964f4d8ace15a44bd4f4b9d8e1c8a7a4ccb1046a312a7a3c7630df31d5437c4f45806e0e322acc4810c0a15642274f4385660b0c58e4f4182ba3c0c0bc475386660d5a322c6450ea53cfe186861087030db41c04f3d86de0e4a79dc7590da505d60ae81748c2317ec3084f3980b201e2307c5fb0c1d3cd63028f349e6f138447d41d983b20c0a79ac555089d02ae24483ad09d1029e06880ee800b029c00280aa9e67180c2e0862e9e630cec07f81529e2f0ccc78b461d862e145c30a443b8c060d2431784c70642187427e80f687a70714109820c879f0f3c21d83d28e77115c287873a9e5f180c1a486308817102c381867a81ef180430d861d0aa6127424040f181e2001c07b407f82ca00d4252824f030901f603f800300f93cb602c807c8c7301041c44637800218e431b46678eaa199a795c34f0c593ca624c83869e4f126c2774f25891605d2791c1670506067a790c167098a067278fc49709d93c7611583029e370ddc261839e9e33089414b4f17861a0d6a4d1c7590e451d1e1af89d5012a268a1c7c375071d1cbe3ac872e8c7f18fc3a3441587aa10542274f15894e010c1c5468b8e261b3a342c75b0d09034e06983028c87190c3454087826e021a782c1ff03fa0c0a33bcf050ced3c4e26484d104113c46293820c9e1f133c0cf40d781ae042a786c0d102151aae30185410c6106860b384d10341192e32586aa9e170c9c784c6010c391b2e3ad86ca9e0f13440cf46ff8eda1bfa34fc7610d3d3c163b6875c8e0719143814f038d9e1c4c34441e7863a079a780c6a90eaa19ba316c6030c593bfe365875b0e493bf62b383130c251dae3b585489df71aa43aa876289eb071410444f389e6119c27a4ef98ce61d9a77bc0890a06079a77ac4c70b8d1dae3b5876d0e711cf62a486478c8e1cf276ec3151db93bce759875c9dd70c447754ef1853e0be41084eef82d205ac18141e7838a079a776c68d0eb21b22766c5fb1d99193632686ad04e93bae2fd845b0ace184a767c3311d9d3ba6323865d01891a6635e866d8ec219b232fced506ad1926324865e8c6b18d434c81c29dcf0c341848a7c9dcb08fc35e86a78ec21a9a771c37906f6113a770c3e508153b7e1228ed89dbb116c28886149db7089476cc1c506460c0a76bc45b027d3b563af86bc9da7193437f840a9da307e417182749d9f087c13a4ecd88b6184a765c4a307193b263418ec78eb21a32762ceb106b93b0e3bb83570d8b192c36247178c6a1c5c23246a58e7e1a92760c1f90e721a8e3b686a29d7f034400f473b8a92185439d875f8ec21d7a75ec33506b63aee0aa8eb98d763ade3b686769d6b1dd433fc7150cfd3ace3b6876a9d631dac3b686ba9d5f0ccc756c30b06b6024436181410ce719243394eab81220504754c0c51d4f19b43b0865a86bf0d7c543809312210d7e048809912dd0d761af82d706b93a96155833106b9) (q (ReplayFast.packedGroup 6 0x424e19a8358a12302640a0508f86b21abc35f508d838e08322c2c57d0b0a1202845c06d0191422623984670b19075e223841e83a7075c16d81d2a10f3acc75b8343078e055429380ad07c13f267e483e0a10b0c5404881409c6738c471983af1a551ace2fd86b29e8f114c2b686171e8e4202841c32d0c3542061f2842907f141fe184905e84830b8c12042f3873a0f82107c5ad0c5d082e10782f30415409e2d68f2a8d671acc30a415781f202b40ab47718c4a1dc415c9026a0fb0d3c318507b86ae41e67588624a0ef159c2b48b94a0eb133c0cd507387d20362838c0951b0941be1908f08a0db1374511506b8a620f1e1a184610c4d021e1e38086a0d312840c1502581b640927fac61b1e1212747fa8520a0cf115c30a50658bc21dc43124f11815a3c42831c5af0c5d418603e84dd00da359282fc1bf03a941761968f088c3b115c30e50398ada40e282dc2df047d41662c0861a9f3312747cc5057887a0fe282ac5930535414e31e870ca05b11748165051866e1892827c4fd093a1472807c769201d4136189856d0c2540ce195834d1e1218bc31885192065412e15a8356a09314c431346b38d661d9a823c65f0c2541162309008a00f114c2f090070c25410e287835720833b5430a503f8656186a81ec6b9079540ee26e85e2a0730c4c77d8612a06f1abc33d50358996066a819c4c701ed40c60d28e12a05f19d437e47578d8a1d5a816c5990c4940ae0f084a1030940a626e854ca04f15a42f050258abe096a811c5310ed540860598d88a03f15942b38af0a03b0944235476b8ed6189a80dcf350b1940662cd85a117a9405e06f813e9df73bec11f501585e6078a809c4530aca184a808c43f07a1403e2b28ecc8ee319143b8500d8b421892805c10304e9402619e859b0c493fae7f583caa00b40141e6414381ce050a803c6450ec5401637786708d731ae43b350038ec619142f2429981f2164c14c5001859613ca0c0c49b03013ffe32e867c9ffb0d2c7e582109ff712642774ff9805e3f8c7818f789d7f017c75f4ff7897a063a7b2c3f31ec93fd623c858c9fe700ec0c14fe9807e3fa2395c4930e553e3e01c8f8e84ab00fc2528255030911a623c84690b19193e068824d01e501d632780749fe33bfc1c04fef807a0e227e1c1f11f853b2e0208eca9fdb0f447f5c6ef0dcd3fa624d8fe7849a06127f1c2371fc53f9624983809fc712440bb4395874a0e52328c22505310676268819c813718cc328809a9fc312940c24fdf844a0d2c14c46d18da2190c0bb4fdd87de092a7edc0351e71129e25381849ec33d843114fd983b6060a7ebc03500ed3f560e5821a8e5700bc39581769f8712c40d6818e9f2f014c7cb4fbf868a0daa393c5a30e1e1c9a7d0c1c909013e76238851c9f173bfc2714da187de36827c1c34d06053db635f835c9ecb123c1254f5f820203fc59546538ca602e2000c00101713c9601b875a9e0f089412c44f1898217ac2784def806e3dca3aac22901b119563aa8dee800319540004efd9f060e5a778c4af1ec91d3e02d874e9dbb017478d4ecf86963bc2755c0591e72001c086476d8912139a349c6931f111d663ac8f548ec3127c1c7475b89320e3a3acc6db0d2a063a3aacdf1035637923a7c2030996067239fc4d1073d1cee2678f5e8e6b17ec39d472d862a3aaa2edc4b10bb50e0e26383828e430c5c7b6471f874e3f0a38ec4bf09dd1c6e24a84ec8e2b0574792461d8bf6187221dc43b1e5d185e2fd861682f305740bc417782ba05da1bfc36d06fd0e161b683848e270a8c767419382be064a1cbc36f072d063e0af818e8c4717f431146258bfa1892388c5fb1db91bee2fd8efc8c2717ec309439986de0e6230ac5fb0c29189e2fe86268d8f0eb478346818d8e1a0233ac6c70ce9198636386608d671c5435946f18e2a1bea35cc7150de119a638a86688c831ae432046578d72195a31ec7130c791b6638986d88ddf1cfc37746e38e7e1b8a34bc73f0d2d197639f865c8dc31d5437046a98eaa1aa234ec7610d391a6e3b0869a8dd71d8437544fb8eda13ea35ac76d0d691ab63b686ac8e1f1cd43a7463b8eb618ea1e1c759078518ce3ac863289f71cb427d44658e421192386c71f08c91c2e38e84648e131c6c23244458e221112373c70d08891ad638484448d671c3c222469d8e1611121e1c6e707850b9635a82e48d371acc17241c38d3a070a31dc69b0385000631d80008c6718cc000463d8c7a0002320c6410001013e0278fa09f1301547c54f7f87523e727aac0551ea918e61ba86389e530dd47944f2380c63c8a793c4c51e4d036609a80d88abb18142ae462b8c0618aa317c6030c5d18c63018630833b059c0ce419b82ce066a0a5c133029506160b28184830305940c0418382ca060a0ccc16703310e261ba83888c37180430d46198c0218621cfc377073d08b60b5822c87d70dec1f5461f8c02187a766c3191d990e1e1ba83868527018c1494f4b899a3efa7a2c0631f11080603082009e670d3479941a180ce068278ac3751e290e4e257836f1efe0e4a787c3751e8907ae1d68f4a832312c40af8f0f032107960f282eb03d53f4e2a284e29f2b11141728f950e1d3c1e0168f069fa313f428e4fcf80b601da4d1c29102151a36257868d13463daa1c5c49f07153f3610c8ed904353b6e1a58eda9f2b) (ReplayFast.packedGroup 6 0x32665fb8c91036a32627b0c44d07c109961328f60a25344a4694515581de095a8a4c45b218203848a4515386323b5c807c675201d454626d854aa29f117c1a1900d020a1aaa8a6c33f2271452e8a38e6aa29340bc8405147a28606ac0d48d648493092418151458d5a19aa7b0c33904d207bc7b047678ece19cc86051439c4234a40d78deca283399c6ef811b1ac144fe3308740a06b149c3184eb5838a081c27a80ad0a4e3ad4856462da06a41d4316513d8dee199289dc05b033d44e629890ef1d6b3ad41e350e3a1c61da289bc3ed1cb544ce03e9132a26b048c733513380da34e2898c431026144be7b88f389dc310a4770512d81fe09d20d0c4611e61066683a81a10332018c210512b8166031a894cd1b034e3592893c06d1a81447e112817b1db6181488f50d186624342309c30d0c2544962e0862ca2471aec1ae51219af603046ca511f844a3b6c1a5860721ad447616d8354a23743dc877507fa0fe0c2434f910aa233128412f4f5788a23d5a87dd0fb1b25445e77180f6a22b164c795511381263aa2888c1c10a5607e2887c30b1b25443607c82948533430c14c8152a2171af41ad4f11878e3c44856417b864605ec2c1825883e73adc35181f30d6143be23090ee8c931924063510982f6160c12e4ee99dd219f2883d0fd06a9441622d8614a20708743585101867e05527e0c0bd1f8143fe22d831921fe04fa803c5650866401a874c0b3067e43a287fcef91d9917363508670810b021400185cc81d303a4075801ea1fb3ae40a850fb8d320d6a87cd0b921ef3ae41ad50f5866a0b0c85390b89db302cc0a8455d85f20bac12c4227844e1572334c6690d8517c62c185f084db0c8c76c8eef044e12020f9c1f304da05422dfc667025d16e62df85b88c93192436150f3841201841064fa19dde3e841814273843a0be4139818704210186030819ea1e31a641ae50ef8166055286ad0d504bd09161918244a1db429c79850eb8436394a0ddc1bb011205b40f44edf838a0c8c64e8edf03c109160f18245060514f629e84808b7316e424050e988be0552873c5270a9143960598f8a8e430c3430e87210ed20b84871c6c506b5438635e8c209fb300ec7ec50df820a437622f8152a1b71da43628c20a0cf143c833508588b64212388c71108b63be484250d9857e0d7286bc4810b52065c14b50d585f207a2869c1e503d2071410c45a98b5216cc240508b812a422a868c2ab06a90b761d182dc99a30ecc66850ab896242aa824c4a3070d405e1a09048995312ac6544c7d890e31f263cc49118f10e5602483949e8f0c4c7a34fdd8622405a7e1c05f021917fe0238fc2805b00b47ee44fb8bfe13ea0e1c161038518d60b086348c77058431d43c386e20f0a867c3152121430e23090c2a01b0cf480650b7864e42da857c319215d433602e8faa9fcb00bc7f24ff780aa3fda826c45320993fee2618ffaa1970ebc7c64f65805a3d9239fc0670e7d43261a18eb71d66118486181530b2603e420f509188b24242863c45906b21a6484850c58ed21b1478b50c386861892812c31908b619b43af813f204a3b32860c45301c20c6409f500d88ba403285fc45d066e166483c8c20a17b0c241aa4d9388b2364a610c2c306b9307e6108c1f089d3b4619d82b301fe054433e867b0d4a1abc768440b8816054a85dc1551ffe031a85cc45f0202054a811c337204542de2c0861ea16b0c3480950af88b605022d5c53b0b5618aa7e9c0b301893e7e1a4834f1556252c059834d163a0cbc07f81510cfa1974555894b01663e560638f8f80da283a7c5c0ff02a13dee0a086750ed218527b5c45901263d5e06286590cb63adc375901102a93bf62148b529b27024c0a04cf98b563e7a373c2e306620d5416fc26503e50b76257802309120b747b58433085a3bf412542dd80461c9439186cb1e76092c13cc429213509de13c82df04ed052616e86e6815300e40a480a91f1d33462448f8d0bba3e2a395c6850e5532a62428fd2994b363c6c981a519f1321e24e8f7a98fb12b42e984e898f308ec0bb47e1826a04dc3f087df003d31a62498c688da3124c01786d08eb301543ac4c69805e31a2368cf6504761b420bac02f092605d2636c0131ead31a61c08f0302e91d6625e8758980b038c07088d4980312241c04be997d232725facc7918d206945fa4be999c62fa45f890b318fa12540ee90a117f311c42904bf180fa30320c0c1dd03012fa667190af00fa2fa45f88c8721692fc65fc90b718092fa603e8f95007e2fc45fc8be9024a30025f8cbf119a2049c6544bf1836a30ec0918ca497df31b45f78bf103462fe263ecc75034a3232638cc7121723012636cc6d035e06a46334c6d98fa069463650b5995206cc6364c87836a42d2638d0bb190e069463850bb835a06cc63350b997e2069c5f750b7836206d45f750b5980a06bc63850b3892a41a626284ee9f2b0774834414d829a053c7ca47f18f5e02443f84ec99d9205d2858c0490d923cec1ca50af86d24292856c46102a942ae24281ad09cd42a622d83190c29429e75c8358833b019c0ce435f86be2392852c13302b5428e23090451d6a3cc2850c49509dd427e24f8f0e9e8f038c7a3490792b6236c04c8906a13b127c1c3509b80920e5a84cc4ad0bb213a284bcf4107014256483899d012629ca39bc737031d))) (q (ReplayFast.packedGroup 6 0x32a47be83948087010c1c44d4f9ce635146a78d58a487119c1cf4fa985e20b9c12c43e19f520f82920c0170141005600a8007014948fe0b2923e9d1301bc0974e7b86160502739ce731cf60e94744523f82d2078a6a7c3a31a9d39ce1d583b11ce5463e186918ea1ab1db477f8c008de3125c24d82588d871bc4361404380864352863c315218d48f619385850c3d452e1c780090901451e19a835a9f070f245394ebb866a3aea6f3c0351eb1344e30182251f05343e8a591471a26069c0d98d0e9a27344c0d68de6a1ab0c8c01e804121a9448e75b9122a1c73adc7984613861a438c30950b5a16a0c3432f523b888e0f8291cc309061a244a324c64906b948de159893883df0cfc0f75235a19e1a648d24ec3866e3b0c81645cd8132144c2e65233867e42e27ccd0831f324172918c49d0a4148be07c9198a3a347445f4522d82de37d2882c12d0cc61994356866d04ea0b646f841e5863219b43af90af220a02240f2522b885a04048d190b8a02f15a48a84ef3a02e3bcc833522988b23f720f7ceb70d5a1ac40a881ef04e1489e15e80f11b6148960999116a4170cec9055223869218ba910c4a50b1131b62978c6d0901487e252858e8e270cc4389521d8ada039c6824f6b867e02cc7b54c6d98da006405f521b8a3615fc30f4dab846e08d46d55037867640da0a1c31108aa050a902c49d0b1d43be04990311b2542ee03180d69a2302cc85d4341868243ba308c4ed1a210be61a582f8846348147d641cd861e073411b82310c2148667d6803324090cf619e846101fe46668cc8152a42f16d408651d986420d148ec521583e23862909c307047d484601f81e0a41f077c10b511b860e446a77dc30706b5185618686148c2f3bec30b4559899a1562906c0e32101482e33d86af2259482621a8130a40f06fc187869aa25b087c152912ca40b003c07946178626185a8c9c3432325480e152823ea403027c0a551ff8ebe419a8fec56d1ce147ee79a858ea3f30adc8788fdca3ef0cac2bc861aa3eb0a8c85351f386560c0a389c2a30e25454618891c32391152e29391508a5f005c00880be89af14bc26b854aa3e30a9413a51ef8ad242020f2c50303c93c067808fdca38b0c648e241fb84260d1c18e81faa3db036c11e51b7868646da8f5c22b052d46b619b91aca3d3005400380a29e233adc7598f10a3cf0a9411e51e5860e475a8f1c30b06b543ee18590faa3c30c4c83351dfa3923be482651dd856e3f1c7ee51db8b6a17da8ecc2cb06d5470e07391c29def3bdc35d51d7866e0ae41ac51d59d6e3acc85683c7015a149c10851d3832e3b3a8e8c50320dd44961a69124a123130c24045cda0be173484851a18d7642f2847d1a10cdd1ade84791ca8c231adc3b48610830b126c0c251cf8be6125c2fb4ef79d6e42b217cceb71d660a6417c8f1083f7071477b876f0cf23c420fbc1fb05c207da847c6750ed23baa389d08f0e25473624b858ea397116c7ee51c986221154073813ea073116c0739038a38f0cc41ac4ef78632116c336875f1ded3c461a18f10a38b45ac77c9066a1bf0cec86f4ef7a15e3bdc30a44a78086129a81bc10508be09d481b8152a3170c348c58354a3873c0411f4fe180763f822bbc46102a515c600b80090145118e2bb84630ae1470618481d08a7b14dc29e51bf89fe0f827f9c1451fe546f60068003014946ee230834302a546e60188fcea15b0d0c856513fa27e031a822ceb3208946de1ac8eb9034134ce6998210a36b06ac69451b38866399a8d8c49b092e09727ffcfff02a146be333867a82fb03ac0be825ca35b3b0c3134087838e021a7e0c16902ce0822105cfc1041545de250851ea11b0c6c8bb457b844a160c2bd90d69f23181c7c845398a7214fc240420b841642340ca801ea357132c0cf5059864e41628d4cfad1f56052a805c59d2015469e1f4844ea34b0c241ad51a38cf64686333812c9fe7096c7f98256853311841a18eb71d660a62831c34d20c5096e12b84a504b5466e8cd90eea33f01f469e516588be10a48b2519d88ae143c30b519b8cfe0b928ccc67b0cce04a28cbc43106fa0fd422183caa32b03540774f5781663d5a8c9d02d0eea19fc85c51918b9a07528c7c33706b54636162806d0261462e76a8ecca3131154070843307f9415e335866f1d661be482b8626a30f19bc333812aa30b136c2a6515381c2454a709c2c5025d349626685c69a3f0cfc351903503f10b7e33c867d0d361a9416f41b18362384a687cd1f1a1e06c46924ff187923fc28c1c66b06823adc8775181887a45fe37b83f8a2f316741f2840b88be102a8b7c53522dd40c675380c89be311548bc4d339f6a0f82688cd111be240c46994d119a2206b40d98de4a2fb01b40dc517b88aa0c2c8bcc0e1027d081e02b805b040d1cf639e86c0a2ef0d1c1b55015a02a0daa8acc06d22b1347669c8e19034a37d2688cd11034e34728bac0e1210145ce1a3821306d545c626585428b7318c431785350b7145be29d8584a2db024c09e516b8632364a2dfc5bf0cf53b5e18c8ed6a2d3036c094516781fe36322d3c3e70b4e15ec113516587ca102a355c34308c21aac1e351638a061cf275ac3431d6945861128294a2bf01bc21a812ea2bb34e46d681151ba1456e08c8dd09ef70c6422d8f7aa2b3062468e51578232341a890d1211a71) (q (ReplayFast.packedGroup 6 0x14140ae8fe50d923cec38b80611c42062c5b983ff06fd01860308fb520ea365c7318203009e39ba5b9c1a5097a350476e8e6286d709742f385eb0936125424c80ef05d228442c985b50b5e2dcc1b58a25056a399c6ad8b9686d7164c2f385eb0906126c24a849904ba03bc1748a110b6a16bc5b9830d066e0dac50e887710f60ad48258e5b1ce239b46fe86bb0ac6143c2828eb31fca188c364852d0e2d0dae2f385eb0936125424c80ef04ba0ba4508859306d52dce57c836b15e528465728a0f0576399c6ad8b5285d3120c50882e9163a283c11782af14150ba650785b5044a2d540bd825914ca0ba42888e991d22382420182931bc52846117848314160aac15f8593141216d42d78a1d06d62892505ce5b1cda37f42878511005e425a4f5cd5b1ccd0dfe1bf85b50b5e2e7a1bfcb2b0b5a2cca1b5c33708ba41e48c7425d81de2f3c12e8a1f057e2d5a12ecbcf093203bc12e8e7f06d60dfc15f8b6d084a2dca1bfc49901de2f3c12e8e7f06d616d41bf843116d90dfe1548daa86d728441b58a390b6a0aac505436b884a28ca12ecbcf0bd6126c2f3837f04ba12641b589eb1aba0e841d783ed1b5e354c68c926b034616d47da8d269b5f3eb402d805d1c4a068c7004d5d93d62f3c1bf85e70bd6126c07784c11aba089412c82ef05da3ea47e68e4e9abb381493481a3227638a24f5c36b179e10c44f5925f1ac127ae0778a11179e17ac2f3849b06fe3ea412e8033055635746d5436b86d60e841d78a3301de2f3c5b682a91b56179c2f5849b06fe09742da822504b20ba424c849b24b233d46ab436b8bce17ac24d849501de18641b5837f179e2db424182ab1b5608940bd82bf13d63a6428b925c9b570afc5054d5d80f6016402d9160979f2f3c2f385eb0932399c5c88d5ba26e39c25e7c37f0bce17ac24d825d0932399c72d926300660e841d78e631ee635021bfc37f140203bc57485eb093612645838bcf1ab644dc7334d5b960e2bd41548adf0b6a2c2c2128e7f1c0a35741f981a31ac236dc7148cf580663f3a5e7c37f15ea28040778ae90bce2f3c1548adf0b6a33d4585437f8bce17ac24a80ef0c320dac1bf8a1f16ae0ad48fe8b909a17396c11b8dfe9a13126424d8e051bfe380c1d78edd1a3533d62128e9c979f179c2f58e7086ff179c2f5849b092a1264077861906d60dfc5b68a33175e0ad47338e5b0bd612541d083af1cda0f246a08e63219a35f21bfc56d1c5e15b45088a2b06fa39fc72c8425054628e42da8a0a85d30b9c1748f4b0e7e0a521b5c0ef0bd62de45d18a4100e60afc8cf8431179d03be2f58cf51cce03bc2f385eb093612546ad837f06d64954218897a99eb03bc2f385eb093612546ad837f06d6495467a842b055e260c2da894699eb126c6ad8e05035e4982077c5e70bd6126c24a8d5b06fe0dac03880ef24c129f61d08e5f1b5e0fb453e41999c4e0e8471140ef8bce17ac24d84951ab60dfc03e836b00e2346c6a084c10bce17ac24d84950932356c1bf807d06d601c492a81a31a1216d48a1829300c206647da819f083a003400780032476056405180ef040633d48d890151a6a36ac0e78a549a13068c038914305261cfc685811f1a11342e1d0811f1a1534be69683a11a5d29f611d8b0886d74954783901506d629f49168af69e0f0d9c92a896500da01f46a082bb055e2bdc7838b309c5f3a747068e711d0e10940d1837d07422ecc717926d1d250dfe2f385eb093612646ad837f00fa3fe69348e2d07da35ac70681af1ce10dfe1bf8d5b093217ac03e8ff89c5b38b46a6526ba4d6346c0d18d40a4d7450c6a6873f0742355a7fccb9112ee01c49318d609d473fe4751436b86363ea41b54df3835e37ca933c02f0346499c717868907da1a2c1c2526782f2068c11b8e2ea4b3380c71381a31cc53d0601783ed046e4962716cdff035e396a1bfd26b1ab6126424d84830bd6179c716807d24ce1444287895b00da353468d8d411ad600bc1f6837f05763d0292ccf41070938b66ad8495093617ac92c4e099cda38240d18e2ca4b3496470481af1cd949b62da8fb4a4d7356c24d85eb00fa49a67338e05035e35826aece05035e399a6adc499092a126c2f585e71aba356a80ac31d2029499e03e9263a4c6499609383af1cb5498e6a68d410742047c6ab8f4b1a19498603e8d60a4bf0e9408d8e8d1e96377a92ece051d3a399c0178fe31e073c0c1c24ff99d320fb47414d5d9aba287c50c850f1d323a0c7368e091ff23a8a6aec07d1aba23d40378d610862289a6aecd5d24b70df42188e7e9abb3574519850f1d0535766ae83af24b2143c519525980fa359a6aec07d1ac2357403788fa9abb143c74c4d5b8bce125492a8499093617ac2e88a41144628bc92d88fd00fa01bc68b8d5b1a7a357492c8d44a4b749542188a36a4b3144c11b837d02ea495e34384629c07380c1d08dfe85d70bac17383d507b634cc10885b50e7d4956190861e9f273b5c7c98152a4373f747c990b89def3bdc1ae516d861a144482091a498f31b141ae42dd88b245b2024c04905b902ee195921a805700ac63c40878176021a346c0550d191ace18686b2a10f11848434771866e1dc2927c30b249d494e2da841aa4a30c540a0524f9f8e0502926cef90c39492e19a90b8a20302cc880524980ca0e7a923c4d109014916149841a872b) (ReplayFast.packedGroup 6 0x1c722edcc81194201542ed42038c0e180c101917096e730240ee8bf6949b293464f463399de331c3198c4e961f00fc7f34ae3995a06d46044a7d80c2337a526c1dd19c928462e98cee941706b464549eb824e325a4f4c1a91f35257e85890ca8b0f181430085868e3b0f2460f448f998e33747c68cee80c3123c1e186010c06018464f81dd1e4e1c745128a23143e2864298850f0eb2322238ec60100da25944b0895b0a1e3392348ca25143e14c44f8406189361c742478391078611240308ce90836335c2008a1d00da257a247cc0f1bce0e4424d871d1ec10f0e03e83c30d22123a366ccbb03ba324a348c691075a0ec4366805d18051b3603d8035180501ee03d8c0e8d231a4c3488f75180d1a4e0b2849b096d1a461d78cd28d170f6c61346878c0e18141bb92468d07100479e464f8c0a180c26785c48c7f00fc32746358c0a180c692463387463d922b0c6050c021582311c5dd0155183665f85dd1971182e66485d3199516be3028601049f093c90f4561849e48822acc6050c0617142e383ff04c612e2272cf43165e0aac5ac44bd8b3233c21e1cf150786333a25cc69301dd12de303860506ee4242180c607089a0c046618cb706ee15621c0c3c90701123e78a8cc683bb181c30081dd22ed118e242854509c90f0e66383a5181d0e663a28690870b12242438cbe85d70c8430d42e985d2262428b896c85d3144c288897085530fb4247857284bb100425c85a2840312c427441ef849a05fa0ccc335060e087c1aa81ef0d7502a6070908f1be1018627980610151064e15691c68317093c7f0417982f235840928d0682f3049c0908db682eb047c686417184c63c320a6c1231b6103be25e8f52819b019c054c4c109dd019e03e80278932009c73f80271ac217ac030802724be399a013c02700c2097424c84950936120c2f585e70ba2019c93280a91ad6346c6a0802f07da08dc92b8fe2815317ac24c806124ca3532033c0671ace0ebc7414067a4ca14442878d1b1ad635341f68175005e3c0a013c0610932126c2f584c1019a009c7169269075e0e849358d1b0b6a068c8a18d5700ce067a013c5e7092a126405480271cfe0db4066825d0936120c2608e051d3a3a640ae81a3005e08dc28785050a22393c71481790e9e44ec34186891d3616d43458edd070a3a342b084b50e2d009e06680a904ba126424d84830bd6179c26080ef0a2205347438dff1a16068c7218e23040246e43a78293227636646bf8e851bba16d402580271dba05e473c8683080612d479d8398829b02a412e80ef0a22143c06680610932126c24185eb0bce13041d0814d0b6a44ec92c92671bda3d2c86683db07b2062c6ba8d911b860144705802904ce07c425b83851dda064a0a6c3a109063b746848f411d2503be0308499092a126c2f584c11d0638241d0805b033e3a442da8edc819b02a403084990bd6399c72d83af1a8201842f385eb092a399c24c8e5b07420db42fd825d0936120c4f58e631bfa39b473883db1e963b74866815d005e143c28285110c1a182c6cb8dd907b216d46be8385009602047378fb50d9218cc71083c3019e03340f88635029902a6054806101de17ac0b8807d033235040388956833301f40b880a900c203bc24d85eb24d20abc2158b750b6a2c920b8c5eb02e20afc71d41718bce17ac24d849901de0184054821b02e23fe410c82eb13d6062c15a82a903460ba40198fcf033238a2174c061093217ac2f391b115c616d458784251cfe3a740bdc3f31b6d05c62f385eb0936126403081710906174417485e70bd603bc03080a902e2086c2e8821905d6126424d848302f6380c23180331f9e49640cc83a10346396a231c49b0932380c8d88b09056a29f472d42eb838a125424d90cd07b20bac0f4436b805e05e20bdce051cfe3a74733802f046e05ea174ce2d24d20ebc68d8d411ad600bc15a817b88c61a1c0bc417181de126c0e5817b05d2086c030825d0932125424d84830bd6179c2e881711c96390471b8df30742068c69a8e471c2a49b476e417182e205bc28981cf06d638cc0d78d2d1a6e0e1431f846286d716bc1c2836b0d9a39343a284628b5f38c46bb81a300623f3c708436b87420e14366874508c639248668d7885d3086c6fa418b9bfe38341f68e0482f703bc24c85e71faa393c72b83ed1c8502a624a85e70c31018612e80ef092a126c2f3806102f62d6c507905d216e02ec30f89bd15ca2d4c5328b5101ce05bc04c85131b4a02a46b9417b80c2097424c84950bce05ec51180bb143627a41748a1882f7179c2f5849b092a126412e806102f60ad403080ef0bd638ec10d80bb12ca01f4893417b890617441b590b70b5e288c154817b031516be7338e711cb637f46ad802f08c618fc125417ba16e164c2da85af044a2e745d5817b08ba0afc19b8ee720f50dae57b80bb15e2293457782e98a263a8a0c5cb31216e2b6a030c25d01de126424a849b090617ac2f382e914220dac03089fb14160aa456d406186d6179c2f5849b092a1264077825d05d2284418684830b26062c15a80611cb639c47368dfd066e0db42b1850f0a0a05748258fe50d761b2475987170a5a188a0c5ca090546396c7368dfd0a1e1444634406186d6097426085e70bd6126c24a849901de0ba45088483056a38ec72d8e711cda37f41b685630a1e)))) (q (q (ReplayFast.packedGroup 6 0x177c0d181b08c1b17f41a1919a8bb70bfc2ed460b86d2343a2ffc06d19e5177e70781a71c690de618d83788bb700a40f145cd81c20b722d7c3150b99161e77481548ac30c3483344eba4963ae484944e7a3fe1af2271c32b1e1112ae3368df0894b037c096448f867e3442244c45523dd11ee8e4902f07f111d609886670d7e0d62236d24b0202468a1c0c7570bc90dee196814a86f30b1c7df4377861a43d20f7c565061a411a0f3c699027d03d618690d080930894163801d868a0a52009c06d19ed002e1c0878d08da004c23a84eb003a002c43780490c0241647718875104204cc7ad87bf01ea024c0738c10809321bc43f847b08da0de41bd88870a3a143c6718ce5089d006610981e680270e041bb80130016006477181ef199e337466f80790f1a303c03680488033002c00c81330f7e1e3443780a30126308a242c21f2071113671f83a51c890f0e73983a907660ebc73a439587420e9c6a34385875a35421c0c1ef06ee0e047718cdb074233321c0c1ef06ee33741d08cce86eb1d9c85443019a9a0f246b3420d841a3b5a13fd24d219d092e125916a84f305840b1869a84bb116c81e90a8849f157c87f424d843e47c2125c093200908c619b8358841b3be485442038abe036c87f41ef86ea33146638ee283bb09fc7e541db89fa140410641ab88ce2fe20c5c48b09cd060e017824a82ff16c420d407f88063192014cf15005100d618c865f215100a601a80290d26337a014c029006b00d4667402980520f64675402980fe00a40bf8bf713d632420bfc02902fe01fc2558a4d0a8a303c0c186cb031629342428035078605940d581b509ce1c8c76381db197e1294343830113d232020edc3c3004630040938cd9094a11320d5cca1194e32c436382551879062e526817f005201fc60781830786062a0c1c4ab0a8a13dc24283c30e4a1cc427390ab036a077463f402982fe01fc2558a4d0a8a13dc24283c303061c9439186cb1d8e1cbc64f85af03ba06ac5fe8c0b00523d945f381db17d507767d2819c835716bc3658a4d090a0f0c0d585ff1902322c0148f65182a30dc0edc1db03dd06ae2d783c30d16062e365855f091d060e52684850786138c2e88561149a0f0c0c1818b0bba33c45e78c852156300a0c5cc0b19da42ac5e78c8a830717442b08a1082ff01fc2558a4d0a8a121401a83c3196e32545ff818302fe1b2c39290ab09c6320c2e88bcf0ac2182a0bfc3c3005230740ed818b02fe33241268f651881060e2558545090a0f0c17782fd194606d43b687250d9600a460e81db000a3fcc0bf407f806a3dd466740619ef23bfc311402980520e0201ac3c319ba00d453e84af00c209540c185d100fe02ac0f587231e763e5c61881ab189a0a4c7aa8c36835712bc341407f80c2337412a8c3f00fe046462c407f80c2337412a8c3f1fb6048c5fe406194fa12bc01a8cdd07860e1403f860d09d21c8c79d8f9718b201847ed827917f901fe66e8a7d006a0f0c024807f14360fb41f78c0b0462312a03fca7d006a337402484af078601fc1f68cb11816177c7ed80ab18ba1c8c79d8f9680ff00d4030c3c3143500d60308cdf006a33741c886050c06112403f85d10bba17640c18c0b19da06b439d8c8a830712942c3407f895e00d466e83c300fe2ff40d68c811926080c0ee8cbd197632a43918f3b1efe3e5c661829318b101fe03f84af00c2337401a86050c02060c127806119ba00d4257807f030606ac28184a103ba2c3c5b98123187106ae64f8cdd095e00d40d58ce112be30220d5ccdd006a12bc0d5825d1416302a12ec3c30c020fb45ca825d0a1e2e0a12eccd1181d06ae66e8203181e12bc1e181ab072a339a0d5c4af19a215141018cea830732645fd81dd035a2b8c63f8183196233442a28203195d060e1e184a504aa3f6461e8183183501fe0308cdd006a0f0c15081b50356177c64c8bfd17e62dcc03f84a504aa3f645f58be703070fbc1e48b8280ff2ff41508c0b07da047c5c98bed052617d201accdd00c20f0c01a825d094a09542c3807f030617442ed863f091218cc61e81ab186e30e40ee874f03b6311c6248c13195200a47f8463f8786018466e803504ba12942c3807f0bb612bc2e88ca10d9a06ac6408c930e9e32f465487231e763e5c62c82930d06330a319c25d00fe32d40928cdc8bb732ac79c811f18b5097666e806104ba176c3198fdb18b518ce08f8caa8bb708c46228fdb0232316a12eccdd006a0f0c257838504ba32fc2ed8f971e7231722edc3c30daa1b643658729005a312c1188cb10356177c6458c9b03ba1d3c6708ca919cd097638e825d0bb618fc1e184af19ba3e5c36a86cb046218ca31fccdd078612bc7cb86d90e5211241c880f9083a177430282f70c060bf414a85cf098e18fc0d58caf192232a40ee8cac8c7f047c63f45db8e3a00d42ed8f3918a606ac62b45db806a33741e18bc71fb6314c02a823118623bc4363425d8e3a0e1466e83c304ba1b5c1f683f11986316461f863f0bb51b5e38e825d19ba018436b4bc79e72316236bc5dd1fae0e44224841b00b2317c2008bc684bb0e4466e84490836177425780610786100c7cb86d70e1e09741f68bc78bde2f1a12eccc31902153c137825c8e3b016c7eb444d889a11240ee871c979f181430184cf050a171a118c035049a08c238eccd51fb2) (q (ReplayFast.packedGroup 6 0x16b4315406185923c6202ec0370711015602a805d149e143c528405d8a2e144457f4055960629542898b1480a701043ad40518c0e180424a851c809f0aac8db404d805201346378c73047230ca026cf49046e08ec61e402da2a62e5a015c02918f631ac0d28bf6804f00a463b886f009a333c0158cdf004e1e34627805d198e124c66e83a1005a1b2479d8053191e01540778f8707fe01440278cf080a721bc0268ccf0056337c0138cdd0f1a313c0148c7700ba331c24983a1005a1b2479d8061181e0fbc7a280530da631943438b8e80c300a463b81a51efe323c67880cd179d0176005804d199e00ac66f802710de12642788cf10f1a313c0148c770c0e18142248cdd0836100402e88790902131464781a5181e00dc79c811918c9017666e802b19be12640268ccf07523c3c6074027804e00ac66f804d199e017466e83a91e4a303a02eccc707423372027c6050c0613042e240278056337c0268ccf10de180c01383ff00a2013c647864f144a12f451040518bd633c42008cdc809f002c0158cdf00a233ac25f802707fe0134667886f005231dc30386050c02180c3ef8a23144a3ddc2408cef09061264663804f0d1e3e2413185a10b9e33c2028c04d199e01743ac40278056337c0268ccf10de28740138ceb096a014436d869500a6323c02a818f00bb07b4301869080a711247a2841c80a303bc1cb8c8f00a63d146324027801628740158cdf009a333c437802918ee181c3028601089212fc3ef8a231eee120467784830932331c3688c4f009e1b540778c8f1e8a33d42118027179d013e01786cb0d0a060c2b6817680570134667802918ee122c66e83a7005633c420085d900a20e4a015c86f005231dc01581a70366323c3698c0e80570184675804d199e33741d3886f0c0600ac5e78c8f0ab2119c02785c904c60a1c03f84b8809f0134667806119d633741d3802918ee12bc22483ff083a03bc796805d0042303a015c3a7095e00a463b848b0ba217a42748cef0e4a1c8c3428f3b00563e5c0278c4f18ca30ac068828700be1a340888c8f07fe1b4c84d8c0e80c301346678cdd074e12bc437802918ee1814301844900c2323c26580650e760a1436985e90b9e303c67783ff0366426c7be871e80cb002c3028607009a333c66e8061191e3d3c1d384d5089233c420d84010bb22e6c2f784a3171e331c1f78c4f0f1a2872030c3a7005231dc24581a700aa018467890991efa3e1a030c055005231dc0d383a7095e122c26385590ba208040c8872304c63cec3df405d805231dc30386010daa1b6434287290e2a062c0e585450a3e3392028c02918ee06cc030404d90de00a463b844900a2013402e8cdf034e323c39f8591083d0176026878d189e0144678886f005231dc177860105fa130c7bb8cef04be08ec02e8cc707e62c2441284b7092a339466e854f0922175415487490c862c1c288836a80bb002c627802918ee33bc11d82fd05de097c30386050932120466e83f11049013666e805119e20bdc17e8449009a331c02e8c65083e101439f8c8f053e09bc59583ad075e337c76e8c0e80bb0134663805d075e018603e8c0e80bb002c0288cf1009a017466f84c30c0e181403087df09010186663849719de0fb450d405d805231dc663802f10de181430084ad0bb20eb403081eb015633bc627872504a203443958039240a0bfa026c051009a13442618cdf053a01741d98c0f006e3ce202ec051009a1344261829d00ca323c0b8805d181d0a766788cdf0bb2323c17b82fd0892319420f829f080a09bc5a1811910ea17ba026c05119e200a463b84490bba337c245804d21321c8c763846318ca107c14e873f191d118e02885dd009a21bc032805d181e05c47918c8e82e300a463b8cf119be122c84c87231d8e12b402381231f8a05c4627405d80ca3eea026c05119e2177466f85d9095a21bc22483b3181e01741ec909f07b60e7c6758ce51856107c23185910e46323c76381f1009a063a2eec00b0c0e181424c914a80a3014466f80cd09e501467a58c6510de33740148c7710fe303c3698c8f034e12c402885dd075a331c1ec909f07b633ac6728c2b09ee15140f887368bbb3d2c632886f10fe303c3698c8f00a200a463b81a700ba122c2ee820103221c9413186850c6a17a4677802b104117764378f4b18ca337430085d10bba33bc08c901d189d21fe7a58c65023a337243acecb189d21be65a807d181e049c66e48219f5a313a3dfc4c70c0a180c77a85cf07fe0e5c1d380cd19bd1e360148c770f7e32d40d781a30f191efe005802918ee181c302844900fa303c0d981a519be323c0b38f45098a31942408f77093233bc6638cdd0dae0fb41d78cf1083e10145c7478d981e33d464742ff998e33940148c7705fe0bbc61281e9039e3e0a3b6d077203e2bda3b3c2b709d51d3e070813c8e633c5c397ceb906811c761cd8fc88daf13cc260802709dd1b360b781d28d8f1b1c15e82b714251b1e4fc82c314051a6e0038f6e8d330b041ae469382ba124c017905289f312cc22184f907ee0fd429980cb0a9e1cc43678637091a00941e7468b8616064a343c40719e11a0e18582308c7f0d1431f465f858e3c6232acd95242a395227ac347042613d2328c3151be118fe16386508c670d0c85c4623a25206940d98e2a8bbf01bc06441b18caa) (ReplayFast.packedGroup 6 0x1a1e008801b056e16e43d18687119a418c085884901fe30bc0cc858b10251a1e2308335056e0c1c0b381691df646dc26a86bb1092204c2eec34b23a916a619b85a88b730cd42d4c6872099120603c8480895701e40718481903620bc19a8453105a184c260850f0b51029619a85dd220d028e07080e30f6501e605185e9065e4174841832d0956002400d80f302b2052c044838b0b72120407187870012004400b80a500f2213c0ef806f1a0112062af80890a06038c34a879109021e2a34ac2b7060e0cbc1aa82b701c60cbc35e86bf0d4e199c909821f0c9e20e4435834b1eae2012327c06f226116e63ca8857056e0c1c1aa86c10cba177c43840a38ae2180423e846f02d205940ad832120de14840f080a306c608d4777457781f246ea255c64f09561b2c150816702d616e42da8577052d16e615088190b720c8432145778c9e12ac36582a105ce0cbc34a866b1d6e1b240b390631f6620c407c85768d9717a482e81590a06206c321881920c60d2c41887fd08c2408c41644ab904a193c15081670022006c41484ab0bd20564197810d0c860fc482a881889571ecc412864f054212ac34a866b1d6e437c40c90630c6620c234ac7b3104a193c150860102d205ac34a830322f6206c1a286c98b72206234ac64f054208d2255c2e7060a0c8440d83350d2a12ac33c469588be059c0b590df02a6443440c464f8012006c07980090022005c412864f065a41740a5838b0f06208c05281df103e01e4037837d1a59193e41287b301c236c4327832b014700240b48165002e056c051836903c1193e3d980e10c02002400b87f30f06056c050809106c20c846088eee8b7318d434a87b30b72006c00480ed0022042c07f864f1b391a562dc82350d2a1b243db86cb0da332d477746cb8022006c08580ff06c6372a364c6950b72006c11a8169002205ac65a83030d921f441a7810b0f5e03fc62a81988d930c1c8db469581be006c004863501da16e46d8469186224772346c16702ca343c3d546878ed21a163628efa8b73006c008810b0b71190e15282ab103516e600d80090c6a03b411a816702d205ac2dc864306060a94155881b01fe0d8c6cd4643986e099c61845b9854a18d432787b2846b0024008801b026618d407685b90216190c11a87b301fe30b4327c0e1104908d600d80110b72042c659816702ca193c11a8c5104ce319a327cc3504ce30b2321c01b002216e40858009026618d407687b51032037c61d8c2d023e310a2dcc2f502ce004400d816b0b7118d6004801b02d605948aa45e9826618041968eee8bbb02cc3fe45d580de48222e7d1d50d75172675d835c8b7b170479545b9852a485c14b45b7905e0adc43045a9904615b444645918b7a18aa2c2c09501262692174c2e91212243c28789128af70e546a1455983621f52006c00d0006028a29ec42722f114e6853815289e317ec229869c88871164070874f06fa19c433786ef0df20f3422183f689ab0cd487b910089071aec77d447192860564590884309aa2d24196848306d6420c1a7855f155202cc29c86591d6e13c45a38b3708e22cf229cc0c700de2cb2241cb4b09062cf426a8b490a722b7c82c8b47128610cc29e86bb0d8243243718447210e0e4459b8b2d00de0df41db453d89aa2d2482c8b4702b23084590453989aa2d240ac8b21066a0c1c15b8b3d20ba420c281855f06aa1af437586f7166e2cb427cc451232d13560ac8b21066a13545a382c3216a2cf226ac4d5167913c619a924b168216b4813862b1552131405980f902a113562298159164217ec19a8943108a210426a84f10a722d2c39884610a7a42b40a980b1015e2cb421885590d761af475990c90dd61bdc86183c707c62cdc34e837d09f115660ac82a9164114f6186833521ed14e62d683d90c5513c626a8335128613c45a585ad041e10841a780f915523c5c29ac0b321f913c618683351b560d6435d84e9a192111c84344d59682043c08084291bbd11c6228884306d611c41a78aa8899716f42db807e898b0f6421044c1861a41041ad4397a1020e5c85c44bd8b5a15e4023862a897310cc16180a883cf0c2c0f3868289072d040878101090512d6183845b23b912be82e9083072648c2248d1a302a5120e6ef8b3d08622cb2240c37d086236ca238c843019a2c841618433016611c4880843d165a0df403783f5018e198437e447181660cd433e8eb70d4a1aec1aa90bd05b6297c0fc852708e111ee193861a88e311c4197832b108618ac2c98f090a3202ac2de83f1168111c6421832b06d718bc1b5863088c70c2c161843b9f8e37c21f9c45501ce11ea1f8c10122c90e5e37c867a808f14ec29a807e804300840d280471d923f12135c26b04ce385a134cdcf04d237120b8c47105920894239846702e10e4e19591f701763c2428c807e86d7131c78484fd015504ee06f82b721e204ea17fc4fd099201fa061c0c31d4e0502154c30d228d0a761869013050b3b5407a403d807a0e2c1c784a30c3d002e0058ebe84db002c91e40e9801603a2105c00b041508ee005857a8473002c29c4237801614f2100c00b22dd07ae00585b88323002c136418f80163e820c5c00b223d060e0058cf882e3002c86b4111801616a207bc00b0b0903be0059032819b002c21d40ab801603da03fc00b0901007e005801e80cb))) (q (ReplayFast.packedGroup 6 0x17a43658079069e0d2c0d384711176428c46141a7803600441a5810b08fe0d3c23b85c70a7a0d7435d86bf1d66199c0d3828106ba1b0437186bb1d663adc1e38ef70342149c056884710723f2426d843500de0e441dd42818956464c851883e834f232442680ff22be222203cc01b002215c42f481a7069a042c297828108e203fc03c8d8c850315c40d3905d0a06184436585e9069a14f438f832d06ba1b0432390e700360044085853d0a5e0d4c0b3829105a209440a5920f1ba21954140429182ce38847378d971bb207c4140c0ff0ffd069e30883530e3e157c2b885e9065e1b2c1a8854305860d7435d8eb3090a164c14082910466376408e81a70c91121630886cb06a615c42f4832f0a860b0c1a88167090a1c8c14d47299186118403c85c88e4703e41ae86bb1d6e1c8c76c88168e470d7435d85779d6e15da2a1c8bb119244e440844858ae218441a9847d08ee150c297871f065a0044242821904a2052c7d5816702ca195468e87d6890b1b2c242871fa10615c2308c71f0d96217c2b885e90e46184438f885d0d96217c2b8905d21060cb42f480111002085c29780b3229a077c432814b069a20d478682b301fe362c392c25105a11c7e0ac85708c2315c40ac857121061c7c36586108e470d3c1a58865214620d2308c47708de059c00881650fba3eac308471f8ae20cb436580090022052c0ac885f00ee1f7403682c51f4e34aa364c33f100115c63a686cb0d92217c3db885d0ae211dc23784ed0fba137442980931b051b262b88601001205a4008816b06421b241b1830323a201dc606806f0fc11c5603b8d1c8db70cdc19988168db302cc36ad113221d04ee185813a8da70cd487d45dd82ce05a44118853113a225c44c830723ae0cd489c86bb0bba201a365d05900551b260b481650642078405f469590021e1c42e913910c91a1e0598ee88c8702cc2e4460d8616116409f460b8a621aaa2f3c74d103516de0b3831d06c6323c6468eee8ad7059c0b2860a8ac715ac2b1846484af05ac0b2832304ad168619182c90c6914f6161853c8b0305ac0b28fb68ab30f941f9420382d6059412c820304ad14f61558846895722c48068846887710b42ce85e086c303fc29e431f861610ea16fcd611bbe04546db426f905e038c452426b81fe09a621980a8846717843ab835c83630c940a541a78166430c40b40bf863e0d1411980bf05ce05ac0b282cd04b2095c1358581034e0d1c1a4832f02ce09a42f381b10ab21fbc3eb87ed037e11842fe831701fe3cc43be8dcb01660b7a135c0111e1902fe0d3831f068e0d141a48011003602fc23f831f06920d1423b85c7034e0d1c008801b0216059c137826b0b3620440c480ff1b8909be3f5859b04d703fc6e7426986c209ac1348dca84d709bc1358e0e86c338e41358dce834f08cc18f83450fb60b9c0b581650956069c1b08258895705946fa41a788ee12ac0d381a31c763ddc72844ab82ce3862119c233063e0d241a38345109a004400d80bf821603fc40b8011002e02fc81087a684670c7c255801b063e0d14008810b068e005c05f8009046601dc2db860d0efa02cc2d0460d82ce05940c48ca51bca02cc0b787828b6f0024008807702ce1dfc8ac87d48b4303fc6c44233863e0d1c0088017017e0d14004801b02ca1fd440c8785037e0c3c059860d1b1e03cc1198d8689570d141a387ff0ffa004400d810b01fe0d141a387ff054a0d846e543e18b42208a00ec0f900390c7e64f816902d60c7c19083e0890b11bc23f858c863f12ac24287fb063e1eb418d87f323be1fe22acc16702ca1562242c485095516862b38898890b0c7c24285a11af605940e78df48b430024920451f8312371a255c16902d60f82242c47d08de147c72943e1993a0c0a1b2c82d1176159c45f42358f421e8c2b3878281db11f4237816902ca15c428e81e8814b10541f040a385460d7203cc79d01662032026c13902b500ae03c846f001205a400d847f02d602940ac80ed0b1e00ac1b4836706c608d41818603009a20c4412882f0f660d0c23080a31f2603e407f801d103100ae00d8009014a056407681670022059424288250f06028c01587d900ee01b46818cfd034633fa015c00900220d841b287d900ee00aa242c009014a056403c801109560a841b08365059601dc2d0802b0fda1f9424287da8057059c0b4816b02ca2fd401583028b430024008807708de11fc2c7801b01da1f0c3bc87cd0f56028c2b68694895711bc23f80790b1e006c00480ed09561f0c3d580a30b4112ae06f85a109561fb22d0c2bb1b5112ae004801100ee1df43f287df00de4872240c45b243500760b3816b0039029624088250d0e0adc18380a5090201e4008801b114a1e5425588a920c616b408584c50c5512ae0b381690e6246dc8498809107a177435d424f81be093a052c01b0022043403c84ab0b6e1e0c40d88290202492c75b867f0d761dd405285a1218620c22d0c81b20c603d440c40a590360c342c985a11062418c3178819069e190c05245a1861a059c0b587310b42424c3fe881905423da22dbc5b70d0f120442b45b780f212ac18982b70b6e0d7435e875f20ce1d9c44945b78ece22ba255c82f0b6e218445a830709d512062558009003603cc237847f00f2163c00884810d0e21843c3856d00ee1f7434ac06d1a09) (q (ReplayFast.packedGroup 6 0x1b1486f835d10f60ab40c588808a3b0db41b8851c8b4310c43e2458981c611d212ec36d06e209722c0c2f505da06222b5d0591065150e1a781888a3b0c3422b851c87e715a41f9453d8d8a192c82d83548a3b143c81e906689e30ab485a425784ae1c0420444eda05e37c2265c66d22d512f63c4807f0f5112de196818885ff11841a190b908520bfa257c2c30d0512160c384dd22f911fe1b9837108b2024c7f6446f88be0dcc1b8842909e211ba222c37306e21114340815285ff19ec38182fe88fb0cd4186910a88ef0c34849446f8e020bfa202c2c3216910063bd91010b161ec21fec4570a1e1aca1fdc45b08ae1f021f0c50f21510976287825c8777167419d810508150e4e07083f686d7117c17f87070d020cb40c4832f21710d9e22f82ff0e0e1a043194365865a0d8e1a6818885ff0dcc1b7810108110bde2af82ea852f01b415d8130851f0c6c7a8426f87f610e41fe426d828a484407942679cd635940d48e2a84cb024c3439100849b3f748a2824c84af0dc41b9869c84770a941558aea847310142008dd2846f08dc69e81a51bf108de0d181a91a2d061601f81848037143c00d42359ba6375c2008dd48407080c06f80e31385080e4d680e115e1080600f852123ee14720f5c4fd237d079624e84ff003d002600482fe808f002402341cf8012132a0d3c0090725064600484ae8317002425e418980120daa0b8c00902e1002e004800a8307002425b416b801209b2074c00901d105a600486e682cf002411d4165801208e2088c009046d04360048200821700240f540f78012062a077c0090e2503b60048182819b002408840bf801203da055c00901dd01fe00480cc80f30024055401f801201fa00bc009003d0046147861a801301e400b8167001200440b2871480f302fc03c877c817f1fb405f87dd066a1df407687d5039e042a076c7210fc502fe3f6801702d2059405f80ed063a02240f1850302b23dec3d5410b861a005c0b284c106b6140c35e923f03ca0ca43d540ed802e05a40b28fb1017d02867988eb91d4901ee07f807783123722015c3070909007617a86308037115c26040178036162c00b401b834e007400d8865119a230c19a830d06b61af43af90671139006e0d3801d002e03b403d810d02d6006c0b28c7508fa11dc237847f014206443a6802b0b12179c430885f0ace383200dc017069605940048011003601dc0858d1b1b860474702410d834e00743f687dd066e04340e7c4570fc505ae23b846f02ce0024008816500ee13bc311407b802e069c0b3800900220bdc0e78c8f02d6069403d416b82ce05a43f687590fb903b610d801d802e069c23b846f001200441b483670426056403b801d09da15ac346877d0fda1f5438887e8802f11dc23780090022005c10c836906ce056403b801d09da15ac3be87d70fde45343f4401781da005c0d3816b04ae080c11a880084af03b40b380090022059441a836906ce14f43a487da846b069c00b80ed02d6080c3c380b301da11fc237847d08ee31b4008801b0216459a101c01100360da41b3853d0b6e042c659826718c105ae19a816b0f46204c42480b303e33a9407f90fc82d70cd4186810d086e114c3ca84d510110436186835b0d7a1d7c3a684c10c26140c2af86cb028a1604015836520ce0f82076c71902ce004400d816b01da0d3414a82970b820432076c46f08fa07c400b81a701da05641dd86db0a3a1b2c0a282570406150c2ee82c30e5239b46d8850f04dd080e3d187810f3a1e4411a830d218a4672076c017034e1d341dd836701d907c600b802b0592095c23e81a708de16840a2851d0d95073607f82ab220d028609983291ddd007631a802a802f069c23e847708de059c23f8c6d042e0da41b183670ece1e2c3d1877f0f0217ec18b833f002e14f43688eef0f4e323c13281f10f0a007435540178bf61dfc0048165002e04cc63a8cb301421de46118203039a1e0a3c5c21706ce0d8c1b48009002e1e2c3c68eef026602843f88c228f1b059c64781cf196a068c3eb478b88fe11bc23e847718da085c1b1836701661d9e6148c2b1ddd1b461b183670da11d662e7918e83df0b040f747578cce3db23a7c50f08ae0cdc260474980ee2fba365c16902ca0ca40f441a780f21df43a781a70f0e1b2c3d082c10012004403b8748834f18040d3474f86ce0cac10d474980f21e843c3877d0c0211dc237816702ca086c10c84ed065631c4777835d06960d3c35d8785208a1e9a39dcfb5248901c626f807107790006025808100011cde11490728c3f0cb430f427b892e125430c40d9850609ec06c420b8696082a11dc2c904750d8619d83608e570c1c3b3472388aa1d3a244c0e709110e561d483948e3f0c748b9465f868a197a2edc47113750bbe17785da839f00a463b41cd839e0732132c1f104c907ce19c81f28e27180488b46e78c024892139c2f104e51b2616c86e68d2b0c847fa420b9f82082a11dc34b04751956199907e808742740214611860e1c4a2f4c2b32015062e164818a8b8f0cec89641eb869a07aa2b8c349041d14f60b4816b0c060d24181452f8c0247ca255c34f0605121619a91f521bd111e762906a87bf0a8c10f921287771b2434a43518546431a15cc44707be106a148c45501ce0ae40f342818622364a0d3c36323a23bba03cc6110ae2) (ReplayFast.packedGroup 6 0x25ac833897e81cb056406ec0d5033624bc0f6898506861e644708311048225441ad86bb0d7a3adc33691bb215a25ac22c860d1cf603740728000848323840cd892f130a0dac4c1836f048224321b7c347038a084c788896b0cd648a21b5c1fb06dd0906190831120de186c4ba850311f2157c07391c902de19c433786a10d5209040e842f9a39225d20cdc98508c20d0c0cd8133064a0be44c1860120b2260485189410696089476d8f91060624340de81c702b2254461082c306121aec35e8ef7235a14e4759869f015a149c07c86250b263b3c0cb819502d602fc074850304be05b48e042f988c20d0c0ac8951231e0c3402786bb12820d2c112829905420be41b58980833726141a188e10336243418a837113060dcc4a8923512d50dce82c898112ea428c6f889410cda0bfa1b8c19b06df24341b6c27f12d50be616482cd128202844a8419b81aa07b41a1879903362544185835b0d761af475b866d237642b417c896b0c1a025c065800085f339ec22a89748337084c84682cd058e260485189408107111c48f81c508c217f419a81cb1dee02841ae89410d763b6c1a58eb71d6624bc18191bb0c4e0c1c10e80fd0a521ac404182f880ef0ca403b898306c6150c8418941123e417408780ff0556318c6ec81991ba224bc0ef8251029501de1b6898120c6250408780ff11f2162c2d5891f033601da1b6c33505860dae85a897486cf0b9c14c42ff8cf21dbc86191bb0b2603e431f42f98c76194a17bc5b50c7d089e185810508be14e2077c3e7044d00763018631003a0b9c077844f09fe3c220bfc21f054e405a0abc39b02fe10840ab923a84eb036c1bd4257a34a095c35d425d860e15a431a835884af086c17c424b8d9209d201ec32d007a0dec0208ecb071e127c30f414981c6177206ac14904ba03540ac824b05ee095c3e482ff0fa50bde12e81490b6e172a12bc25704ba115417b836d06e60dc42fe86b50dea0e4a12bc2f70496052445c810104ad0bde125814908c2117c45c424b81aa0564125425784ba115406a836d06e60dbc20482570e0217ec37b88cf05ee0fd206ac25d0292035442d8851084a0db41b983670f72115407083f70dea1bf475b8675027e0b5c85c436784ba052406a885b10a2109417f846f10ce0dac431425d81aa216412e814906e60dbc0ac824b1172222c3d4845f020210ac20487050dc60ff2125d2230b2601fc0a48373049622dc217810108160cfc2c58814849705241b387c90f36116c125889486cf488c2c9845f0bf60dcc1b783710202104438087070d3a1a0422d840084bb052444f88730b6e0d9a100cfab1f5a0dea0a4c0d502920804433825d10b10a0619c80ff0bcd097606a88510f1201bc21883fd0b161b944018661225508060a480d50f12052406a88550bfa21441b9837108c208041fe86dd0d6a114442c420181aa2144218885882930564311820107f6111422c864b0f3e11641b6837306e2024c1e686f30dde19d46c9814904ba1184467425d80fe11fa100c623088a116412e82810402221403f906f1116140c342428186da0dcc1b887a5097a41bc2fe84610a063faa100c45906da0dcc1b88093079a1bb437986ef0dc219d46c98281029208042b884610ad508062308201118e01fc465420186da0dbc26d82008ad715ac46744458f7a1dec03785a1088911fe8378503118a17f4230847f0f951a162fe846108fd0fee03f83fb1182192e3cf87cb04970db41b8824a8c4721b43c9806f0c46111225ec0d50f261dec25e825d0f490fee1fd87cf08b2226a12bc37306de095a31ac6c304dd17762b4826e885f22dc215888481ab10bc06a886d0bba188e218888e8bbb0354436806f088b0db41b78444885f1e4c06ac0d5085e21f43cf85dd117a418c2c58845101e0cd407f806f0bcf02cc7ff80c68bbb0354217879f10fa0db41b7858b00de10d440783b701661b9433080c68b9710a443d45b7886210ac44f451d8c723fbc0a544cd88b21a42222cd611cfe37bc746442f885e111406a88a0888b0354218887c885f10bc19b85fd01aa2284230836d08a20dcc1b886b50dea0fdc36e887d06de111408a83b6885f035446243fd86da0dbc03783b687730e241c3800324850ed6037847483170e1c84e84a30c31035606a833508c20ed40c583fd08a20db41b788730f2e01bc21786c10dc60ee426f87e6885f3bec610882720b2228a1fec36d01aa17f41b8837308c21ad437483cb0a061aec1da818b066a0d6c1828f08876b0dcc1b883fc831722141b687a500de062c03e8d4c831722141b783b503163a321dac7a5110a01bc6f78d61031710c445340d58a3a035446785b706da0dbc0c588c709b60b0c21a83b518f21b920c5d06310960cd407f82ab0b1620541ae86bb1d6e054405987a481ab16dc3a680d50315080621a83b483170db41b9836f06e2062c46588ab09b6114421783b50dbe1bac37b83cb07ea140c2af861e83170cb4300813306da0dbc84183632092417473c83d90c5613342a985cb03ca3e8a06ac74d066a416482e8503010a0db41b88833115611441e586850de50216196854320ba420c24e8601026616ac2bc82010316069c0f2844f07d6003c06a839f029602140f545b78a3a1d344458885065a3c2428183631076420c24e836d06e216dc1e5845110e516de37486f31d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x148c2898d84827b0e0c0568347038a084c1e98f110a4e196433586ab0192045409e4389959e0d0433c866d02b2277c049872317910bee02a8049069205644ef82fb0b162b3a17dc09305b702cc06280b30cb2196c68f866d05b6364a0e6c461066a006c22b830d0982184c1ad85150a121aec7599051078e12cc2a783dc81ab024c1fd40558092015406a81cd0b160e2417d43dd8a661ccc23e4389866e0c34024835b0d7a1d7c1a985230712419c541851121d50bee5dc872115290bb616182b7161906ee24681b78ae61d1423741738c0a3c7206ac055039a162c02481b70376174419a830d01aa05cc1ad84ff08b60f7434882fb05da1af40278afd204a0b2459a41b7866a0714186813302e60d6c35d86c11d6e3acc34b81b717662ee45da804f078e0b0c8568b350a4e02b41a58211079b121451441b7866a0c341ad86bd0ebe419c1e684fe82e717440e2830d06b61aec35e86c11d6e3acc3af869709fe22445d98bb9078e013c85691bb0a4e14b42948b35015a02bc05880fb069603dc1088afd1452061c15b806d037206dc2a281731e7e11fc26544ff861a0d6c35e875f0d763acc22b90670982184c4568bd90a1214541e390c3009e12cc2a785a30e1e11ba0ddc1c5061a13fc22d91f9066a43ec1ad84c117662ed457e86c10a0628a416183230d2e01b426e81bb249d13fe18689d113b6277486d906681ab27444ed874f13c1000606a8000899703542b144bd81aa1a4a23fc0d50c8111f606a870888f30354386446581aa1192237c0d50e15111606a87168887035431e442f81aa18da212c2c305562d0a0e6c1cd00a90e265d98721151d07360e6833507122f541e6c2c3216a2f121c4c335061a0d6c35e875f20ce2ed48098bac839b0734024838917661b6456543898092110c8e28f1706db1af4336917b17590736024836d061a2b2c19f80b30e622f6483181cd0bb50db6186838906da1af43af906715821cc45dc4389a0c60e245608b3506663c5c07f853487130c34172c4570a1e1cd42608527065e18c202ac3cd00aa00da10ecacd16860cec87241f58a1e0f42041d1011e622a9a02ac049084a07d41c4858b07ba07ec172821d21461adc33686750ed242a402a82ff01061c445a043898ba20b942c583dc85cb035418c85fb03f60d0c10e866b0cea19cc75b8eb30ed2068486183c71d9a42a425984f7091a153c2d1874b0d9e05840b182e483eb0124212844303ea0d048a6867909962eca0fac425071207d45da9153175907d602491c503e90f765ec91c517710e2602483dd0712024c5dc43dd8092110c0598f2f2446418c13083dd00fa10ba221cacb238a2b02217cd8d19f601bc7af442593b601244e8850f088610bc21289e08887274402489a10a460014838442fa29a26a41a3850f0426071478887390eba419c18989b100ee27748148996884b3cbc2c5852713521046059840b8a1e1cd42a482db05ae3b02200c0930862110a1fec33b01fe03847c943fb9d5242ba1e6c159006d0e4e26f8d6487132f645688bb908ae143c1b843839dd242b21b9c4f31d2d00de0248b5500de2d545b08b6b08620df473f8389006e3582140c06f05010dc605980c50cb2196c75b86eb202244021b7c06f227e46121b6cf17231e2b4217cc33315a1090688e81f880ef084c03b421da10a45ac54141f597aa454c5e24193855643b20a0c225204903961638192816f03fc5a1408394ba428c548407ba4163cc203bc2cd2119012605b807b0106012403f807712a102de041807b06560124470807f06c602d44a8894113021a2c35e866d22f625d205ac5ab034d01ee041804900f60394470407b930601ec4a8897f016e11f203dc9830092162c03d80b4816f0c6405b407b923e488c1a4906304c22504316807b11f1039603b80e4816f1d7c833896a816b26048a989748137012c05a866d0ebe026a041c049121a020c05b8951066a0c240a08983065a07d422083630a86420c82e8941123e140c0df8655234a022435d837b0d6207cc10f814f021e24bc15582511bb107d6041814113060cb405b895100920d8c05089408283243405b8951066a25fc8b6845312e902de0ac808382b6020c03f804881072384486836d130501264c283430106247c4bf906b0eee1b140248983016e05644a8835b060e24bc82c8c21130102de4c28083123e25fc83587770d8a0d0c47080b723c6254205bc8e1130a020c48f897f20d61dbc33680b705f224ba05bc04913062614041891f12fe14c483587730c8e41bc82c85031302151c26e88f880931e6402481cb12fe2614041891f0a621aac835876f0cda1d7c3ba867f215a02dc05a809b11c21ddc3628f1701cb05644a8409b81aa0c6422d8ed70282419c0658025013501264c28083123e0d0c486804912a2469435d8eb320d625fa024c083123e24340df8985068625fc83585310ede1dcc35586a501f207d40c380e5123e26144bf8531121a17f41a28049125e481c10e8295053e0b2c1c182151ca9066e0ce829e83270c6c112902505fd039607f894081bb0c348048eb10325020e4c2819b01ba03944a8824113060cb4300892f02660dbc4bf82b701050dbe82e9083093a18041a1892f060e0d6c35d8eb7215a02b40998521035611e40f583c506d7113c1cf800f07d50906497895106860c1c1ad86bd0ebe) (q (ReplayFast.packedGroup 6 0x38820a6c1791a82053473340c5818a3762189c3131365156e10981c5063a40ac00c454788ce3e72069c13501a5113e7c0844e8a7708dc6914535873a1082299cf35239914560ca81091f65142610f80df240513fe29d859089af08747864043870e128c02143e7839e18aa176c32b07ce186c1768f08899700ec7ae44019e9a10044bc44bd91b625748e4892889570f9c23744a9826a469a246cc0511be037c496447d8c060714255442f858648da11dc47d047610bc591447d847611f2242c109020e005a23ec2c3056e2b82239c2ab169910be15e8ad8884b08b4239819e880326342b6893284770acc11d43dd844a0a7a0dac1b504cd0f36727915b1b590f2e2f782510bed09260148248877b0e6c2d8842086df399c6ec811d1a810db61f3841e86d717cc2fb849709dd0086249802086ab00cc1bd435181e6005c04e837a85f7027424642f9865204cc0e2834b02e6420c82e82ed8a361632137c2290a5d09065b38b5f209a2b9a10ec00f000603ca0dfc159006d031608a8db0811f045c6ef408ba1e245ea041c5690bc901167678197031d00de0418055008a00dc0248bb301162f54161858b17b20d7435d8eb321860f74161858b17b23bdc056835d0d763acc86185931d6e46ec07c83c70a4e28e476781870d821a5c03681b909c22e62045cb990116276c2008bc48117416458590830abe2f141be843101c60adc137913d0c9d020e02a80450b1600dc02480c5010627441858bb9066e022a041c0830092015401b8045018a06fc19b90fb0f8e023c4ee41bf8b1627845ee910f0cda4382041c04900aa00dc02280c50b16020c5dc8337037d020e82c821d066e43ec4d889c50106276210ec9e1162211648fc40c5818a0cb42a1821d05f62ee210ec0c520ba140c19685430266180419a82ed05860d74360865d0dc6191c10e8241173d0bb619a8bdd17360be4176835d0d82191c2a684df14750bee5da846121460b0c61085c9166a1aec36080ad1d6e3acc34b91bb078e430c07c85270b260f3476742f988c202845a18edb1522132c51d86c10cba422a120cb9b10ee023a110c1951d9d087626d8435230a01bc2ef83c90779031619a9059018a2bf45d6808317090316196854320b20cd40628461210615fc2bc816520ba140c01e821d060e0adc77d8ebd0a721aec36080ad01f23acc323836b0c4a15340d385930442474c7af42218106137c518421d960a496c57940c596222f2c5cf8083860e0adc07183550cd2193a022c03700aa01240228bb315960ccc04190fb13b5020e0418bd5058603145ea82c3065a0d8c5a081f781660ccc07f81f6818b0d743978bd881070ccc82c80851616446c5ec4045806e011404180c4837f416457e89d10d2211545d640c593a20c2c560833301170db41ad4083808a2b04024803700aa0cb423e8363016607c459a4045809200dc02a8045018a06fc19b842f010643ec19589a91e1214c4281808a837f012401b833521f6278401b83350092015404190fb015626a44dc813d816607c2062c04900aa00dc0229059090a031419b808321f60d6c19589a90d823c242989162818b012401b8045018a278436c8ad0818b00dc19a805520b201240229063016a085c0028241182e03144d48a9f148e0d4455340c5890a02cc36a89b1134206fc4dc4083842e0bea022c049006e015402283370106135a045c73d1841020e19b832d0c36157c784850320b2453454f8ac71df61af437586f709f22ada022c055065a00dc0248f090a0601140418ad117ba02cc1b78b9e8107022c1968363021e3c24281861b05860d7435d86bd0d823adc37586470106461421f843707a202241bd87251ebe3762045c335065a0d8c56680b316860874212813d01890116196861b0abe3c242819059010a0be45688b1117960c1c22880b306e2022404a808b06f62a5406d81a709520adc1aa86bb0d7a1b0475b86a30d4e1bac32e910102a244449098243018e10fc02280fb044212f41e544d7a29a202c566808f88c20b0c6108ef70d761b0405880af1d6e3acc32e86472376189c86183fb01f614b4294859508f2110c035808f01910dae3008133210641742bf8579035614840f2836b03d5097615b843301c60972076c0bb01d9132e8d2835d05862a42260c2c30c85123604f8016890b0c2c18389b088fb2ee48a68ac08223169408841d5812a144c0ea446f8a36146400f442f959a2ed436c89dc87f71364286854c87bb2f6480c8b408713113c2ad83ea83e70ab43a941bf837e02cc19982a303e6468217cc33705f10bee0248005048235ea0dac1b52369092e8c1916a8483090404a809313410906541809113a107de0628151027b164c33e8eb70c561a9435d85270481031619a82ab01fe054433e867b1d6e1a9435786bb0495015602a813d16ea0cd40248bb7018a162c5ef81f7152602548d286c10cba177c5ce41f780aa012423080a1168a0d2c0e28a3d00da0afc1ae86bb0d82475434b818717ae06e426f8b9c818b2b3c05980c517be3bdc15f8a3c818b02cc0f88b45066a418c5ed82c306ba1aec75b815101fa03ec5eb8b4520c62f6c161835d0d82191c32e86bb0d460d3445980c50c92135c047808b00da10bc3478fc5206a07da0f8c33503e104f602a8bd700aa2edc02482fb17be0e240ac89df08b2024c09e8a93000a) (ReplayFast.packedGroup 6 0x19ec333815915d20aac07f893115ea3a242188b0684030e4c49885b5040203e47d7841f07222c1c1f18af500de10c457f845106fa0edc36f86f707ea157c2f78ffb1cfd08061008b0708622bd2100c301162e46ec33d866702b22ba44988201025e0afc500439387262c2a100c06d1401015e02b820087270e4c1e4c15915d10e4e1808b17068642e475b86bb21b22802180c15915d20c04196854306c62a8456f893103ef0aac0fb43019262056457483011626418c56f82ab01fe2c54186833507262c2c8138aa10166441a1c9cb0702b22ba41808b1320c62b7c1558b15061a0cd431d83f1222a2a82180c15915d22c5419a82c3216a2c1a140c4ad0ba6153c3938c7c80e30a045ba8b5b16ce2de4180858b1702255c215806f0c6619f432e86e30c8e285426f807101920f242a6430188be184c4ab428196b6056c5bc895700de0c045c0858b155e02cc140854b018d0c064ab866116f24534557830116ce2dc41be84310cad0c065b381c512ae01bc1948089072607a478a807d06010e4e4ab806f16f2151c50a807d21420e4a330cb710862255c5378b67012a0df432b454b964a198483191250e82152c5be4277857a09da1cbc3f1072e175c915467388661642061c4590126030a334c4951fa1195e73f8fef1b01007e3028607003d0446795811120f9195673f909d1d31194e3298a370ace27fa329c5650ad22812326c4db1e6d0906120904d23c22db22e7c3350b9e0d6a325c3372059190604a851303a5095e19b82568c7b14442878a668c770ccc85390e8888b117c26a43f3888a0fca31bceb70c6518d60e281e2813714dc04d4613955e184c5ad462391c61adc4c3461fa35e074229ec2b70a79134e1ed84d28c2701bc24745b1a3c22e022bdc30d2085096e12d810a81070af404141e38652078a15ac45522e909be19a857a826b04d413741578b62055a136c26d01e1078e09981e2803b0074315416f89ba05bc70341c39d6e0d0c85681c30d6106ce5b7837d16b101d61d881b300e905f615a817c8af70d0c19f8ab086bf1d1c1af43dd94ce143c53742a78a1225ca0a1c099043e0a9c0a14189861206221b3c367028109ce7958541038f164c13941c3836a070a09bc137038d0f0e1a5819507b90e560cb83dc870b0c548c89250822f353c2bd83c3072a0e12062c0c5022d18364bb865111c517ee35d90d882cf433c0b345e78592476a062c0c50242046c6cf41179a1a350408b8d068b6f160c023430f861e37c2158c2b1207516664718575a18225da2b7d1030531156e15e823e81370cd478b86bb0d7a3adc0aa809b02a514de19a845b22d914ae1a1859907e110e622287430ae909de06f812d087209da1ccc3990ae913ee0d5871a810710cc04144398872198a244c2d90c99110607f82b304d103be2be80ee87e71d0c2b743df8d7611048714279856e3b9477d41e79f2216da05cc0b90cae119204bc39d09d1000618583370bfa1a0c35e827908c20c2c22c83370d06493c17781e70d76025c0658eb7000205520a1c311028615a48e143c1828640bc24440098842002478440e781ce15a41ef40ed869e41f4317853701d907061e0852b0a0e070427d424788be0ab4082859d206e0b64177422d87ca109c1f9416182c2058c358418985820d5a0b2c32703110066344817680230bac837849d064218041a38213038a1c7c64e852f002205641238165003208b400391e90ab517761ea8fa28b770b542e482d284df07141a5826e8af7353c1e1857a8b5702cc2c3c5270815126e21b858684bf126c12f44c58b5a1314032451f82660ca423e427784ee3f7227ac4f51fb910e621c8ed28a2b14544d780e3139d145606f80e115f50c3e187866a89eb037c15e908e82830b240a0430f8dfe3b8213bc0df211d096608082af0a3d09261558276847b43644f641d180da384a0e3c1c70b9105f6183816f23820b8c11e417181a603ca0b3c61d11cd00661e984f50032065c2374107861e0aec0b786cd03a2022417185ba802f16d41a58133064a0b240b882250b4e16ac28a8f91003e041c0b3825b02fa005c12c81c70491064e19a81928bb719b46f88968883310642f745858a2616122e5c0bf04bd1616184923505c216122e4c34b1ea116ee8f6837a8b6f41740d584a88b570b247ef45a5a19e2a5a292c6c7057614922d1c2c70a71168680186fa8b2303fc15984908b0b433c04c91908ae71c444ea456ba2a625a2009c07d00250c4e18c83128ac7143c2898a62894b0af425245098b0a23a404c8914844f0cec11341f588ae07d2129c3110a1109261298248829310cc0a4428f868a0a3a144c289217514e6109908c82e30d2c0b842a3894647ea0ccc2a303310bbe19a8538848b0bbc122443b856610ea0b4c32d02d114ee4e084631705132e7998b4689530c9c05f861a8887032c00043ef85561a0a1aac531123500c6018835484cf0bec0a29072846f16ec8f541e38c024174008846e836b02c40578442835f12a417d41ad832e06b200cc213038a0c7400c41ad8b860a6a0d4c2fb028a041c39b40198032132c0f141a3835a06a429d81af034633fc1f78d20835f34541f78cfc835306bc0d48deb1b4237a20d6c1ad036a08dc0d28d3b07de340a0dace1d036a369a0d6c1ad1b4506d61f78e1a835b37e41f78df682f3099c0da8d41035a))) (q (ReplayFast.packedGroup 6 0x40407f8bb3166e0d140f38bbd05d641bc24e81890d2a163400882ed0aa6155c0cd84228313062483741e783b2025c5b180f902022ecc07f8b370c12079c5dd81d7859616d42fb841f03ae17cc24b844b23f5079e04b8b630186056435b89d283b3030c07e8bbf012e2d8c0ac89d323760c4433c866d1be22eba07ec09716c605644e992230b2601fc5de81d90186472c33586ad0b8e2cdc799906317662eec22f810101f9076603a81d90b162b0a0ecc09716c6488c1a481ed03b22eec166857120c609845d98b37145618b412c41d98166025c5b192230b263cbc29381d91da22cda0ecc33f1e662ecc85c8101085a187c5154097812e2ecc9258eb70d764364515419188be064a04bcfbd13a604cc03a8baf012e2eec1618191166e07645df8337216a2ef4300832d08c2190c561834b042a030c1128edb03cd085619b84330586038c18391e50ad21dc412e83b508ea1afc2cb806d00d6191486a85e483b306447998b368323025c5dd8baf1f7a274c03a829d177a0cb40c88bbf0a8607620c8c09721462eea04bcbaf03222ef41868fbd13a601d410a8bbf0b521cc40278096842b01d48319027166e07660fb8ac283232ebc7de89d3065a416478480c301c607645428519032202d45df41d9a0b2030c15b80e3066a01d485e86bf0cce193c5c34191a0b2030c7de89d308c20adc19a807503222e1c037922f0779025e0618ac3002e2cda03dc15913a501e619b907a80eb025c03c804900ea1cac4a9407580f20124080845f012e01d44c581592446238c2c9807b1286418c4c380fd885a09da03ac079009201d44c480970686056424088e280f301e44a984b901fa250c07f833b00f2254c03a8989012e116c06f824d1f26164c2309223131506761f480f281fb01e44a980751312025c07e85b5059605642f9824f11c503f603c8953012e01d44c481590c4501e603a8989012e16e44bb407580f2254c19a809700ea1afc77d407580f2056c196809712a6420c2af897701c63c2428183070df214f4379896109f225b2022c34b0089008e21980e30ad20adc19a830708c247943b884910d7a1afc12e84750b2e03f435386450046090c041849300e901e604b807900920bac2af8977085205642ac88e280f312e403f898b08c241bc04b8079130e25dc8e4866b1d6e46ec79880f91286062616585b51f6642cc2fb4079812e25dc15e85d106220bac837849d064208bc13484690b1a422407c807906d9025e04b894304d6262c12d90a3130d025e47d80c304d6262c04b895305fe19b40c485a3121e05643064189812e254c061826b131604244c480e5097104261a2822506361804837837923a2076410a409784d6262c1a1825b130e025c471846312ed025e135898b0686096c4c388fb012e243c2268188812f0424061832505ee0674128814b11f6096c4c3826b1316428c4a18225232601241338699012e1aea084c0c3064a0bdc0ce8251029609ac4c5825b130e464c02490a312860b0c23080f902120bbc0d48309121d067606182f704d6262c12d89872326012485189430686118423680f90339113612d898705ee157c161897708661afc32285e50c9a25820cec55f058625dc21990650b260a6c7ef819d08410bde061832505ee186c4c4444389fe11ba135c0c304d61134471426b84b6261c221894305663ef44a9807f13120c6413589768887114406142f7866a096c221898684b7030c12d844d02b5096e244825b13160d0c23082f7095212e60ac88e2895341644c48f9301c225da17bc0ff0202250c17b8048891303e412d898b237619e43369059131205642cc446d88a2262c8dd8eb70d7612242368986891311444c591bb1d6e1aec610446da0b2463c4c44451a0c60d344c381651312096c4a9833508870b0c85a897684b70564471807f13120c6c2c58921067e110c4a18f33044a0b1c024845f02023e4c06d825a88870564471807f1312110c33c866d0ae9113619289610a3a25dc92d896c8887437c024807f02b215c44c488e3130e0c6407f82b304d225da1fcc3f91a5e34c21fcc44d075e0ea471e43f5861612e2012c50f00490f8e82c80f2847b0f8c82c8a930c663adc35d823c87c70d4c01b918f0c6e1aea1b3c35b0592089435d83670d790e56214839487bf0b0c76143c9a00e12243a843b791a626744cf843100de49820ccc461068616fc0a940a381fe028c1ef8198872b0adc071846c8727148c6c2436b8a1202444eb4313854a087c2b686168603400c307427583ea1ae48f0420d843e037c8f341558a1e0832012c31907c208347bd875d004a3adc0b0815308860552100c5472141074e112834b1f2212a40bbc34b0b860e52067c3430bfa10cc18a845501c2194433586710cde3adc0b086a10cce1aa437c90ad237646348c483f9019e024418a838503a60b8c249802f036a1a242ad81768187030c100815a818724c410089b304ea2c5c03f8b150626162c55080b3140201b40618afe84eb08044d9830116262c1c07082750cd63adc31991bb03422c2c07c8adf0b6a0ef4165836a860308044d9830101c22c1a180c201136609d43378667160e10cc8c68a0084eb0b7457f420187920804589893106022c5c230882b0586190c1ae86c10d7e19743338aff15ea177c0e685d5011209d458a420186022c5c1008adf0342) (q (ReplayFast.packedGroup 6 0x41641a98af9172e0c1c15b8efb0e56038c13c86bb0d7a1afc01b82e31d6e1a7c375866703aa030453f80f902af0ef40d3414f866a43ec015806b01f703ec15b82bf20b227ea07dc3790032118419a835306ba1aec75b8eb3217246ec1e3803701f2149c841905d0af23ebc0ab846f073a086c08f406b82f204f419a82c306ba1b0432383fb0d763acc75b801b029e220c5d58461215a46ec82883c70a52165407d859708f206d41b584f300fa01ac6b2414f827a05e419a90fb00560b0c1ae86bb1d6e1afc33386bd0dd6417428180c101f204f41a982c306ba1b04323905d0a061534841855f093a0cd435d8eb7217200dc35f86450266053c034811d0bc2164c21083d52036399c12882de829f0b0c1ae86bb0d7e199c360865d1d661924064814f01120dec06d81310bb2414413b40c182a6054421f843707a20224060916906f505e62c58169827a1b4c0158335058604ec55c801b06ba2af435d86c1065a417475b864706c6140c85c8549003206fc29381f109fe18ac0568169003a104c0f5413b86a6190c09d845f006d04f609e8ba117120cd400d8ba721f600ac19683631752453455d834b06a604cc013905d210612740bc852114f61404184825703ba173a0bcc34b065a04cc01381c50b76078c2798a2100fa065c0bc413d803204f455d83790b162ea209ec13d0031039e5c48b8b15660cd4185835306b6135422286bd086e118401b86a71d5e2e3453984ff065602ac784861b00322e0c28c80bf01ce2bba140d06300320cc404282810b162af455c801b15650a060d181afa0c6006419881f712ca006c4ad41a3a0c600640fb8074830301fc0ad402b850227240c089cd20c600640d789cb00fe26f482c89ad014600ac4d39027138906063a689bd13860d0c172801903020a044e485930b6a0fc44e24181835e272c83782811392476484e82cb20b203c44e185f700fa060485981a313250b9646d81af13960a044e49059040626b4152833d00da264a170c0f901fe062400c42818ba2271c46d899309e64182126c55f08f508ce1598565079217820d7c609138e06bc1db8511000a148c0928d84835f08cc4e689c711b645344d381af137a0d1c10981c51e221d7401389c1193a47844d6828f00ee006485189c8846706bc4de8f2f0a4e271c46d89c10b1610444d341af805e06bc4e68233066208f67998018846708cc4d381af139a00bc46d813b9e6604ea119c1af139a00bc81389c9080a270a0d7c8db0e621eec0e689c0827707dc00c411ba0c608f453f402f86a600dc19a830d21f100665968019163a24ec09d8a59023626dc0178b3120de0bac24e8b270a4211642d784fd078a14043968aa5015a0d1c699413b80322c740178b3100fe2ccc230811b136e24ec593801104ca2a9208dc01902b22c72017c019163a00bc0ac89b6805f04ec552893b005e092c593402f80322c7409d8aa5005e2cbc599922306fe488c2c9833f023504ee00c8b1d127604ec52c82132266282209dcb2d0e2224ea017d1531651006600c8b31061a00bc59382e51659046e1f88b28805f2cb420c801b164d006600c802f02362cbc49d80b3010a093208dc3531e86046c52c8b2d0656186c2af8f090a060d7436086470a92149c59484330466164c3158018823724ec08d89b7012206bc09d8ada835f02441938f091652140c22a8ead05c20e1208dc3531e860d7435e869f1276046c00cc0191665046e82e850306120cb42a18aa520be0254593402f8b162a9200ccb2708c220dc19b8b2d127606bc52c91a50612144c04a86bb0d7a1b0475e8eb71d661a7c35386eb0cba191c8dd8633218619040ea83cf211603242a680fb09160b8c017811502360a040da9213003106be49d8337165a2c9c87d89b700362cc4196914d154a11340d78b2f20b2069c7848adb0a7e0c1c22541af804e464c6108b2b0d7613a41ea839d035d113649d8353066e2cb459390fb136e0cb4230814b1e12186c281876b0a4e112c1838adb20b2094459784e523662ca2225c461066e0d6c75e86bb015a3adc75991bb218603e47af859321921c74255442f92aa10cc4a7441986620cdc59943cd92d210cc4b743b592ba10cc4b141bb8a9e13dc2cf81ba84af0d4c12b43879d6e120a1bcc46101410dd678082528627194c1898a42831f007c0c7436b89b641b2189c6090ca628d42b68a0285ef0cd485c8eb70bf50a9e0e5836b054d04960e58125120e02444e0429d971214ec5a84277975210cc5cb426b91b2253c8a9895684b31db46e0412584b2241a08fce4f1ba20f3408e8fad1a71046654385731781023e08c808f023e04946cf408f811e36da08cce671b6204646ec4269885e2554155894484cf0e1c251841884c30ca4900425b86d2340a12cc093012a0eda127c145010e03a2126cb27136e1b5449d41e788a6038c18940258632079c0124001888e000211cc335042b448c85c402588c217f401241ef8a1e0dd2067c30d019d07b611c8e6083cf118477941d98be61b5c2fc419b88a607ba067c4e7055101ee07e8bbf00f62cdc0678bbd012e2d8c230815913a60ff45d7407b812e2d8c0678bbd033603f45df80e500f5033e04b8b63033603f45df905905d641bc5dd81590abe140c5d7834308c201d44e9843301c2164459b80cf150a00440848a2a8337025c5b181d901f2) (ReplayFast.packedGroup 6 0x2d6c4a58b510266009c04b800b011202545328329038a052c0098019069603dc5728a0f00fa478415d806d0eba35040ee91d4802701ac0ac8027026606848a780ff0cf219fc01b86ab0ebe1dd429391e121862b942c9824f017a0e740528fc8801705640358b5116b6025c0098019011a06848a780ff028a19e401b86ab1ae2021c37585271ee23c3400581f5077e0bca009c06b12962d4400b81450026283a04bc06b16b603b45a984330aca3a646438e9c802f01ac5ad8133002e015431986790ebe478430e8ae501ee299200bc06b16b604cc00b8b5315ca09d4071856d077e36fc6e08f352409023622b806b0032068433c86eb0ebe0f3c3078b5307da05ea03ccf9f096d01ae03581af0e9a0a0407682c3011a02bc19980790276025c0be408d811a01e41a980b101da1d3425b908320ba0d342af849d0a063d0c1ae86c10d7e191c32285490a4e18ac2c985e1016a085c71d82d10e4a06c40898015237a268c8ae40b58a32073c2168036816302140c040af811a01e406e408d80ea023403c806b174a05a407e4097880a2572046c0970346023204bc079157102360358ba480f3162c0d7806b811a01e439880af00d61fdc0e68a7280d7023403c806b0e42025a03cc079016102be03c80af016301ac5d140af861a02bc04680b1103a2bbc23084d5039902c618681bb231e1aec058802b0266009c0468edb061a0cdc2fe846109aa05840e68ab2816302c400c83ef08b6023435e866d01f502c603580b101da287c035833703362e42058c0af00d6030c191830d066e050488540af80f201ac5d185b900d62e42046c06b00e901e60358075011a0c2c0158133060e0c24300806b08c202ec03c80ed0982006453c80c31db62ae2046c06b066e0d4c05d80ed12c2118403c84d51722006455c83df058610cc231803706b20bbc01586bf01f204cc1968667143e463407181d30185020e7828ece80d70cdc2fe808300d600ac18590fb06b621a40bc86bb0d7a11848a68eb71d66039c3af86270c4a3af40a98ead016a39ec09f852d0a5202c40578b8b011a032c0e190a908fe1544285846480d7020c0ea833721b20afc03686bb0d823adc759869700d611848a683791dee054c86183c71566006405680f90b26149c7678b83030e06e426e80ed0176046c5c585a915dd01ae035808383aa256c0678965017603b44ae82c10d32137435f8645076a020c2f2824d12510756479806b1431074635d82a88377013c00c40dd923201ac5594079a14603b201ac2ab066e0c3425a831f006a462c06e8079037646b20bec96502762af209ec0ed2326015402481d100222e648a68ab681db258c076813d16b103b65d08159005603b45d4896302fa2e9c2308b8904ca2aec0088a7b062a43bc0368a2082fb03b45d48963229a2aec0be81fb03a905f64b18a7b0e220752076c0ed02fa00aa076c15901da2d620becb8912c603b40498b5900fe2e9c8b586710cba3f4c0be41bf81660cfc874815100aa03fc11e417d8b162aea0bcc66d0d7a05e48c78b8a82f302ec2578b8881f70cdc185813901f602d41ad40fba21e2e2c8608b8281cf00ac22a8b82816b1af4336802b221e182473d80c1065603ec5c68543016a039a07dc6bd0cda00ac887835301760a72076c13d12c502ee07d81be801300ac82c820301e200245a98af117060bac03f831108b2157c5cb813f06ea0d0c335801924363adc8ec817d042605e2004c02b001202ec0ad91c90cde1be43358eb708aa41bc175807f0a06157c90680ed02fa2afc110cf6b171905f6076834123760b8455b40ed80fe259c02482e1237502ee82c85d10c122b945778a9d00fe2be4230826502f9002682c85d10c1200245728011018200140be89fb00fa17fa004c02b08aa4724335866f1d6e1be40bc903f01760cac0d391f7002203b42af8b5d06ea483485691bb00322d5405680f90b66065c0048ece83fb2bbc8e48b82837f00ac19b8353036a133415b831f170506d682c85d10c12030c572817d00d62bba0ccd059036a0d0c23081fd00da06fc5aa8ae502020aec77e8198837f01b403e9059042a08840df8af301e20aec12d8d00844342e4080867b0cce466409582bb08522bc210ac159040507f60da83430092252c85c82eb0cf2157c4ae86f702b20ad401541b5857e0d4c0da803683a329dc8c98a7a836b0d0c10a417d92ca24a482c8962805f2e7c0e8817d00562e5c0da8bab03fa00bc5ae41fd82fa07560ac802a836b416457c8395036905f60e88b9f03aa2eac82c8af901be0c445cb84291be21564338866f0abe1a8435482eb207e18645ae8a7f0a0605f451241d5973e0c640808a2512ce01b45cb842901c2461c6f841d192ce07540158b9f175210b40808a2503a2198c3328eb70cda437416b8d93171907560d781b582b22d720d7c967174a01ac5c64179800a03046b7414f91ee23bc1ca88f0824b0aec1578ad8823f253c2ac89268183049484a406b80d6030419a801b023e2eac0d7858b1579047e19a801b229a0de487d8abd003200ac08d811f15ed046e0998017059203dc12b811a823f04cc1bc8019229a2af4013846106a60c1c15b82ef00f246b475e80f90b26149c0568ecf0442288c03e811f00da086c0fe8d4106523ff2060c06b066a43ec015808500d60cd487d802b20ba140c841855f029e)))) (q (q (ReplayFast.packedGroup 6 0x24241618463086642d41db8a8902660cb4300815702a6293c61086bb0d7e3adc75986670c9604bc0988a8301f2036c0a5801508c2428c32190ad21860f1c52d8a45015a164c293834b044a05dc041820b1f2200ec2e5415780de24220a9c3070b11050e11a81431cba101c7324143880607b20a0c911121614ac48a411f819e178a04cc0cb0a99011e02380850132011c0428427027e0cb4193811f11b102661f2842706c60eec49c4047813217447998939009a236482e84b7093a0d3c21780ff09fe011c2a9862908de007410b84171b99011e2c0862b008e0f5c79a409988f6420c30d892711b20cac4828099006e3ccc49c81431299026630d832b120a420c46c847b124e0f0404c894c827f157c2b48565124e11ec4ab413d821a02c45b7413b80f62b4c5f189e304962f82094c32b08de434a090c4570af500261d780088237137c004411787620022089c3ad0011043621a8008820f10ac00440fd8756002207dc3a9001103de1d3800881eb0e9400440ed87460022073c3a1001103761d98008819f138400440cb89b6002204bc509012d030619a8f92817b043423d40b5857e0adc15589f6810b00dc03f805480cb02f40428009041e0bd40329063016a16b426282b901820f647b882a30a663ce408b40c1a0c602d42b885ad059e17ca05ec57102b502ee37885f0816b16b405a83cb0012019425f902720c615c410c84ef093213141ec912f07f102d62d6820f05e20b9c03285a7016a12fc277858304bd02d62db85ee816310c400440af96ee02c45f080af061a0aac07f833b01ea064c35d86bd086e3adc356875f02a2185405a89e30176030c05185c7222a2b4a05dc0bb152e145c03d40bb826602b419d8323130e02cc569827308f902d618f8bcc815f2ddc0588be1061a02ba058cb77016a02ec1938b77016201d205dcb77018602ec5f1858b01462b4a05dc0c306762ddc1c381a0816b0de45f140b18a8607dc56940af809e2f8a037c06f001102960909134812f0a9c545408d87024792043c96f0586253203cc0c3057a0adc5bb4077866a11d2039c073001101ae08b8008805f0df4004402d850a1582015c40f087a103200cc4330465004e35f8ea4801715948a440098012002c0ad40098032004c004800b097900660098009001600ac10a82dd03f9004e004800b0056004c03f801912ce2e5c07082dd171900661a1846120b203b4004800b005600b407087230ce6006400580c10022042450f88f3229a27c2016c009001600ac4ae8b83219e29d40088b91229a2ad2009c00b0056002400990c112ba45ac5c140138012002c0158965172a038416e8b8a801300b403f80090cd63acc75b8013005e2be485691bb078e18cc056852715e60f4c1708694805f00b403f866f0cce19ac759866d20b203b401790c305fe166c00c402f81da002c0158b9704ee259c51280e12319004e016807f001219ac75b801312522be41a08a9c802700b482c80ed20de140c03f866d001600ac0098abf0442259a016c02d005e25743358eb7037e162c55a402f801600ac035802f201e03b2035c02f01da19bc333800b00562e544b280e108664634511402d805e03b4004866d001600ac016806b22a6004c578406b805e03b4004866d00262bda016c00b005600b45d5402f8cd63adc03583ff005d01ae00486710dde19ac75b800b00aa15c4035801903420cec79880ff1756259c57c8151087e02cc55f8077171a2e9428481f480d70b2c2da85f70be6125c03590690cbd01ae2b880090cd63adc57c91bb01f2075a004c66b1d6e0024035807900aa00be86f86330032418c017407980d600243358eb700fe00bc3198199143901ae004866f0d52199c005802b01da01e403582eb0abe021c1298018810f0024337866701da01e4035807f005e0bac2af8343068a17f4005802b06221aa43358eb701be0af4319823f04862e64171816d0ade400450e816f027901e633a876900163bac015406b801600ac5ce842d02021292004c00b005619bc3548009003201ac076817f01da0064005802b04a6157c2b382eb172901ae00480190ae219bc354800b00560c4410682a501be087c333866b0d5a3adc07f833b034209c409481a51449002603c82cb0b6a17dc2f98497068a08bc83485b50bee17cc24b8237001601ac004858e80f308bc799866b00f2002c078821501da021c2358258810f41bc175849d0b1a15548644079845e0854337866704ee259c14b8a248027428c0094017825a10f48bf866480170564005806b16ad004e17f8018801701ac0ac8b510016140c287905d16b5002e03581591296002c0098b5d002e006485180ed036a2d4c07182a51f1e0cf200bc06b02b2252c005801316ba0d0c00b834b00f242b48dd90b9015a03e401b80871f3214fc31a408786964174841849d065a18040998087038a3ff40d681e2810f148410d81da80f30564035894b0cfa197403c80ad1f2901e603581590016004c03c85270cfe1dd433e86470cf21a9c34f8b5d068611843128593010e03b48148a0e810f01ac0ac801316ba180409981b5141e041c0cc8a65014a055a03cc67f0eea01ac0ac8013078e2d7200bc06b16ba4534555401380d601e2005c06b02b2252c5a88b5b00162aac8a680b316ba3e7c2c38630801701ac0ac800b0b162d72005c15900d6) (q (ReplayFast.packedGroup 6 0x840a5813302b2098404e803305aa14942c581c5069605cc6d8809b01423ce40528d4081430d2c14d80c50b8a3d64050409b890a023a019c0210652052c04e8261006606a424285b50a6900ce83183290042052c04481c50696056401b80330136008c03a82f7124e255c4ac91e123aa1d7204dc06d0192196432d865d0ebe1b0486c91d516f62bb42d88b68806700cc045814e8067196475b924b23aa285a010c133038a0d2c19481730042026c0038003013e00fc019804103d2481406f80e901de0fac08280c18bde16cc0604105826617ac24a829f05fa113a077c5b5084217bc26190a081d31a6c143827d0606112492985ef01cb12540c140df80660762066c18504aa17e204dc329026605bc04d80210696181c17e9219043a3d8c066829f08ce019c2da80c1873e01aa04dc15906520714253838f093e3c840f44021838a0ca413181590396026c04f803f006601040f4846b05aa151c292871b1a1e0c4c70f8dfb1cb234fc73484b10041028626382108137056416a834b065204cc0b78f6305fa0a5201ac0cb0069022e03780c8810f02340b38022810b0cac30d8f0908de154c1b6407780ee021473f81171d2d021606e80091d0101de0ab8d60809f01d401183e10ec61914022804f01c225f449f92230566164c08f88f6809f01d40aa8022808b009403a4035857a066a012c02306860092011c035129a056446e802312e601fc4b88319008a117c0248f3300ca24f44b7844112d1011601a894d004625cc03f897102b22374022906300ee24f2022c035129a008c4b9815911ba01fc4b8856b12dd008e011892b008a25bc82c8971009e24f401a894d08c2056446e807787fa25a2022c04512e2013c851893c809f008c4958035129a056407288dc808b008c4958035129a056446e8969214624f417f866d0ca22424008810911e900d61a98023125600d44b89059010e01140454035809e118402288dd0f1e01dc01a893c80ef01dc4b7804f008a2374185833500460d9c495404f92e6013c831896f004624ac1a6816512e201de47a82c10141013e4b9804511ba0c2c49e804f12de0ab484985db0d79013e02288dd00ea008c495878f20b201944b880490a6e117c08289090136089c060891b0542036c8848110808b01144b7804f12e6418c042893c809f008c495804512de41644b8830d009e24f411282c900ee3acc14c83c70696246c298807480ef008c495804512de41640e88970808b008c4958133058601dc4b990a3127a02844b88601008a1aec849830912123b6c06f4045804624ac161807712e602844b88601214624f411291930092118419281331d6e3acc8dd90ad20a20f1c07c80ad0b26149c0778125026e17241e181c902ee011407480bf223205aa092c07712e60b0c06fc91b088e01d2050c335028101de011892b05860c9419a8085127a0d8c0a08970804725a403b80a1024a23744a68569072a012406f802312e5037e04280de824b02844a6807712d20a44116817f12e6012406fcf33127902860ac88dd014225c403f897300ee01d41a182eb0abe037c2e8822f12d20f3434a8455239200441aa905680ef049449e821f032225c403b82eb0abe25a40ac82a522a22372092c19112e225bc03b896900fe25cc0ac88dd024a4724024866b0aee062203bc94d060e01da0c8c191129a16e44b4419182b22374050d1df12d102160508971061a06fc0c88084837f02844b8833106a6098c032896f04d2050685a89688143420c2af82ab01420124032807512de0d7435f8645079a032c2f240a188be0282045c8dd011625a203bc2b712d202c407188f500e601da046c90b122206ec482808d122648e40a0804920261da436282c3200e164c0df8231122906fe799862f12060cbc278408d837624140a08049122202341db890b07ea45ec33686bd095e245479980ff12050236488890b0866242c82e8503121200bc32a402388660b0c04680cb004506ee0ac81bf122624440e181cd037601d403f89152146240c8378503044a0a640e7c739013107361db890b01c2489c48041c3837e244c1db891100fe24548518903058e23ac48080df058e0bac03a84dd01e2422478f8dbc837f242c488815922a60eda0ddc34512060d248518914828324440dd8905121605040ac807f076e002c48941bb922206ec1bb8912837706ec4808911064e06fc4818363217e24520dfc247122106ee18390f5122106b619d8f8a8257020c6b08f2903590496214845501c20f9422e81010c6619e433d86f70cce1c0c1fb812b01ea1022066c0cd053d02d605a81248373105492441b58aba0a3a0d2c1ad034906be6b580091d0d06b60d680fb001239e20d6cd5701ce35320d2cd611cfe03d474641a387b23a6a0cdc10d0333159c2d04015802a299a0c9c2c500e604ba0c3c58b155906065bb8a6d0a262d920becfb50e7610720bdc4710ac62cec2888a5a802b00545434179821a02c44bc40618b6a01820b8c06f025d047e086811e82db020c0b680fb01fa3a5a0b7c1c506963b6c0b8416d9aae3a3c06e8e8c82d30d2c0e2820682c3051406241538162054a092c125140e0a944fc41579aca044c6a64153805e3512041cd611aca03dc6ab403b9aaa357c0738d4a802b242461086bb1d6e0054545924b1506162c7998a4503ee296a00aca81066e) (ReplayFast.packedGroup 6 0x42f2009c02d065618240218353002600dc851897d0a86247427180a30a36146449680bd07cd00b603a8023005a00ae021897a8027004c198807500560264021859d0206184421682c3004617a412482d902c6088c0c681f30d761afc0e086450876178c26c843881330b0c03a8121004500ae081859d06620b0c03a80230c22048402181030b3a10b419882c300ea02641ab86bb0d7e1ab437f86450bd20924015843b0562178c1118ff709b20e6204cc33105b217a4009c6af0025010e03a8023058610cc3a6833501360d743608647005e026412e82e9126a010c73f409b886600f4011808f805e39fa041c6c10a26191c04c400b801623da040c48d0042100423580f11b7501ce019897c80bb03fc02e401985660062035c2fd0711018e304806280d30b1c0da4063845e0902030c343066a256202ec0e12209006600c82d7200d016e86d856080a301b404e4021807605640288f8500423c340184051804200c4897814c804301440ac806100fa0082028c05b00ba01440ac809a80bb023c02dceab029a1a6c0ac80a680b32d7c02689bf064a008c03780b10062358402c91a880af01bc8774009821e0022020c10f00820122029c03b1e5241242fc405180820152025c03700830404004403b80760104025805d001d012e01d816d0083010403e804a808301041dc404b807601da020c03b00fa01dc1338030807700ec03e806f004e00c46068051025500ee03e85ed0bd617440188f4500ea00ec0118063008200fc6b08d291ad6143428785070162057c25d854f07e50106039806880730cb4841905d00720e2c765814a8073420c82e849d026600c43008521082a07ac02b81a48067117c080842d01c211541cb82d7018a02a42eb830e806301f40198077004e00240188ecb008200e408380b1021a04740608d65010630346b58f150bba1d842438d1b1ada17bc20f803f0c320574256854f179a2f440ce8505045e06da01cc0771ac23a5c07e806f1d1a01d43b0803f0a8a068a019c033072203640d240338012037c019811d1aad00ce06f80dd000600241ed84c309e60f6478d8065006201ac058811d00a63fa401c85eb0bda33ec6b480e51a3633dc6b681af0096057424980810966051c2a780b9224200cc850805a817301d44be85290a6202e2072cf291a99037606e80df89e63584039806f00d10376004875b034a130c27980dd006201ac7f485eb0bda107c0a39195033a186c0ac81450592428486980ff02f600fa06ec10709e603042f6806a801301f46ef8d0d001203746ee8de101b3014c01840d38166061a068c8d7009e251a066c2c505662832062c4ed0569030601b82eb00a902ee003815a816f04340b840b5821a064a052c07f014a14540788dad06d236c416282af05762c048318adc814b28bc4fe899523be289a050d13300da0da4169821904360b5403e90a5181e3b6a030c31b059a0d1411285b50bce018405d9068813b024c81882dc813741640784033898613bc1b48497006617cc279406980d2026c13d84ef098602740318618813b09ec2f6814d071a069204dc069004601d447e82010a1e00fa033c5a500f50086078814c803f040405b400f801e3a340108e78801f007c0078e7e80c7125410084ef207e06aa022c045131d00a618e8213038a078401483471dbe14e2022c8e5008a263201fcd67007e002474c403f80c600fc74186391e523a540918db880c700fc6a48f291ac500fe6b380dd1d3100ee6b68e9f00763ca401f405ba1a63ee2028c4c3037100fe083806f001204740248cc3198210546ed403b807e01f402880fb1e5200ea028cd55024600246da80531ced00fe01f807d1abd00fe74580f51e5239f2019c06709e500860898e8e803f03b40738e96801f03dc74040078266071419481590042001c00791a9003e052c17d8033069605cc0cb8229031e0c0c224875501b20a4c65a91cf0a4900ce167810f02c1007e0ac801f05aa001c0078f67006e14940808dd8803f0ca400791a9000e00840ac8033059e0ca40e2813303ba065c790801f0052071419481e900a2127c24e80c08067003c194802102b207140998033016a0d2c0b98197004e0a2c06982fb007e03340f4403f834e48142f94033800e003c7b3832902b200dc01081c502661cfc0a184cf033e0a2c6518ca70806315a007c21d0042016c0318159032a0b3c0624007804205641948007029609847e7800f032a018c1678032801f0bec0d483e902f9001e10e800701e604cc19481590042001c8d482fb013a07fc007809b038a00fc0f480a11e0a14bc224860502fa107c20d9205050603942fa40a1838a07a400782fd084a08ac0ee81970252481485985f481370b5404d828900d5027619481c504d9026e16a81c50606149465a400f838a133c0cf80270515001e01083290266001c00783e901a2026c26784d10845026e0cf802702dd00ce79080c4804301f4019814d0042135c019807d00d745041b7812702e900ce0108159059d00c616f803122ae3432018c123023a367a010c329038a0d2c01081350066069c01e809b00620984136809d042212fc264806a813b069c81f8135040a02747e1839b034902762d9829b0bda134a04dc0330042069c01e905d026a0d2c19481c507c60d440a581df04123c4c0b484bf00d500ce17c80218652))) (q (ReplayFast.packedGroup 6 0x8e0148159004600d429180390056016201cc159006a00e45b38ae701361d7403140398a4600ae01590ea806b0d2c0998033865a420c82e85790afe06ac0f2818f045200e4035402382b200cc01180138072004a011c02314ce2c7c5b38ae7062e18f40f38b5e8047008c00c8a571496068433b91e080670c9482c805900460064534802f8a3a00b200cc001012a187400c8764804700045928a6f012a008a015c51307b900a60ac800720b200a402c850f00e100a60ac8029013e00c4790803b1e720532014c00720b20ca40a580eb00a600c479c803f040201da012c0650027043c025400b8002000c0ac8b650016004c5368181012a162c0008aad004a02cc19f849a802700040018159001600a40558b2301a606b433e865d002500a6000800302b22d940058b7d00de162c55680b3091e102c063845f0a4e196401b91251d6e06b4591402580020dc4556400b800605645b2800302b20094287800b16f90096000800302b22dfc8a68aad004a009c0378031002e3dc479c803f0ec2054c5b740258002000c0ac8a6d012a022c32d86eb03660f3a011c0010342006433e400b82b200f409e808f16dd000e000815b0042008c001807f0022003400589e7229a26aa006c00100522f0a005c00120de140c00880210016003402889f4801b00840708ac880173dac00040038002008c0ad8021004a00348e280031786002c014d14d1589000e0008021004a00348e2858b158a0cfc0599223063a0294516806d014200c407c8151000619e4812828d01ad000e0018f3900be33ea006c0010042275400689e70b163cbc2d589aa801b000401089d5229a26ac1a381c504263ad47888c9d0eba47844da85390b4600a4122800d0a8e46ac8794025804227940108bc10002024c010802517ca162c1a482db15a900960008093004245341c18ad5015a0d1c0e2821307a63c4429386590cd61aac064811505b9008e000815b0042008c0158119238a2a642898024805700844f283b70a220096010835f000a0e4a011c02120de008c1af800509f6266c08d8d82804700040108023004a2a342e68a86804b008403f8a9b08c241bc175849d0cd619b475b8f3106be00142908a6118460f1417f901a8047000401083150122015c0118df11761008e00086710033197404540178266020a009c06f018d002e000802113aa2f0408c81fb178500060058001129e0004005801312aa005c020826a802f0004005801312aa01d406580431fde3ca4824863903163a840d88f4c8027002c000805b129d002e005862102b200640108045002e004c086809900ea002c0108621008a428c4a3802308b246ec30584f50cf2249449a866d0ebe168c0434019802e002c010802300ea00c407c91bb0c1619e433d866d0cce433c0dd8011124602d447640178026008403a88e711ca41bc28181cf0136002a009c0210016188401180750c12009422b8045002600d446a401380ea002c01086210c12011401290a311ae008c22b850f05fe1d7c307856511bd002e005897d0056008c005815911d2116400b89371fba19bc37c8013131e00644c882eb0abe00bc8c440178056002c009898f003226440ac88e900e601240118459002e25f42198033058a23fa019c2eb0afa0b1c2af906f0c0200cc07c863f0b8602fc2378501000a025c60c828e80670384054812d05ae19948c08490802f002c015801913220bac2af8013131e008c4a480cd067603fc0ac88e908b225f421980e1002e124200cc00b005625f40ac80130016263c8a988e88017011c015922300321704024815900fe002c473803312f5002e01580190216011c91185c100920564797807f0c06013c82786690942008c03a850f001613745f480690101002e00588d0809f011c03a80230a1e00ac00c92230b8201242168e98803300ac2c5804700fe056406892230b26013c07f8018809f0acc473897b124a10cc19c805c808f00ac009807f131a0564472802300ea07bc4bc4019a446164c0ac807f01a2013c00c88de8057004c0008959005600044aa8047129d00ae000895712aa00ac46c9153129d00ae01580010046148c03a89570a1e162c10b8e52805700044aa802b006e253c217813f1e660004011895708ae01d4287895504d2032c180402b800204cc4a780230002255c22b80750a1e180c09f8f4706c2183c49389390eba3b6c75b9233122d004e000802112b2418c01540018002004c82c8061125a02344be8337013b3bec35d809b9d6e46ec04cc0f900610236009800120b2018449682b7060e019427580488003000403089788083008c017818b008101860098023031600b2021c023005e01060bc8e7e805b00bc0588e7e8027010c009897a805701940204013805a004c030833700550186000898d00b7008c01780b100a639fa016c02d00870cd4015402d800226348318065128e012408782ab0852040c01d8dd480272644009802b8046006c03a401386a60182000c02300ea00ac02d82c300ea17440118609008625f419b802d00b61824021897d058601d401180130002237a009c05b0c12010c4be8013127e180416180750266111c48e80839db6001a02dc05b002601d42e880230c12010c49f80ab06c60234196858511bd016e03a80230057016c015401386620b0c03a85d10046004c016c08d0106) (q (ReplayFast.packedGroup 5 0x3c2a004c00d0026002200ac32d001a004c00a802f167d0056009800306f200ea003c0030026002c00683530476001c1ae8239004a1b0401b8647002a2b5c5a780a316350056841905d05da422428190e70039002600f8008801b000c19a80150016006c006801306a642940ad8325002e009c35d90d91485009e001833500260d4c75b86a3249600dc04d8be50b7a4494689802715a900560018335001a004c1a9801517820c348a386bb1d6e1a8c9258037214a056c192809b178616f48928d13158a009e29381bd004607e200ac00d0026000c1938363178628b404d85fa801b000c1a980150176000c0058013004e2c0418391470d7a1d7c00a800d01562f048268bb0804f000c19a80150026002c015801b00522c644f28007004e2b52014c00306a6056c00a80ab0026000c003802516362b5c013c2b7004600cc014402580060cd4009800b004a027455140158026000c1a98027002a000c19a91a50d763adc00983532496026c01b8f331785009e00183350026002c015801b00420edc5298a99060e0d6c35d809b06ca2a6a010c00b0006469428980210d7a1b04375865d0c8e0f3c00881170a99005e00183530c02009c1ae86c10cba005c71d908304a20dec0448038804f0cb4013403b805e2f4a013c003057e004c0178a348027014c001803b02660d4c013803d00261054018403d80fa069200bc219002e086a01dc74d0005000605b80008073022c000403581aa0002019c06f000100ae87d8000805319240004025a29a0002011c0b30001008604a80008033024c000401181920002005c0030022002a009c00100de00c401b8eab020e3582008c001007601bc03e8d411ac20afc0588a328017000c00589e300222f8c1a980af08e20d3425b8be1061a0cd41ad86bb1d6e492c79980368023026c35d90d9147d002e7de80038002000c03d80130042002c4f1801917c6004456983410cf219b42e68bcc802300040098003001600844f1807b0032008c175906f093a0c845f18093068e004403380050a4219ac61181c91f224754144803080470004001801300422f8c03d800b13c62f8409d827f03f62a5a00cc001004201fc2c58be115a645ac059833f0cd63adc85c81ad09960152009c15b0017000c03d815916ee004c5bc803d0015004e03d815900322dec04d875d0c3a29ac194807b02b21474005c02d16d9000e001800b002600040ac8023229a000410c913313dd008e0008159003209bc55880b3000201bc06386591d6e02640a840138006002c01481590046004c5b48019a0c60092009c02b004a29c400c8013170100ae0999063069629c400c80331701) (ReplayFast.packedGroup 4 0x60024000810d09e6000c0658e968003000c0028001021a00cc0048003133201f427980cf1ab10006001800700160b0c23b86bf0cce0264000400b8012000c0ac800716da114c219800d0ec6199c37c800b064a030c03c80e30292066408b81308017002c5b6400d8006001c0ac8b6d20260c14005c02f00f5001e0ac80030066043400382c300161d5c098400b800600cc086800705860cd406d800b01863bec35f8667013204ba005c00303620224019800705860d74360865d0021001e5bc818b16da00b403d4005800e000c0868139000a000c00580cb00f600646c0400b80120dca003c04d0012000c003810d006601f4005821309e6356406580cf00f627cc52080230069002e001807d00660434698400780060134019810d20de146c0038f0f1ac1001e0018033021a001c6b08eab0061001e006800b000e003a006c03317e1002e27980098ba2000a003c39b0c02105404240038026000c0068007167207c41bc80231786162c562400780060d4c0ad8003066a0084005801b001a004c0038b4d08e62a640f883791d4a02b40118be50d762b5479585410d5a071c28f400780060cd4010800d00260cb40038a6103e20de40118a9b0a862922003c00700120054841857d0886))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23943 : (runProg 6 (evenMask 217) (s23943,get4 s23943 0) p23943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h64 h72 h76 h79 h80 h84 h103 h104 h106 h112 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u112 (R u104 (R u103 Z2058 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2061 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2064 103) 104) 112)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u103 Z2410 103) 109) 112)
  have u110 := (R u112 (R u104 (R u80 Z2476 80) 104) 112)
  have u108 := (R u112 (R u104 (R u80 Z2479 80) 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23943 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4378,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,(R (R Z5348 u84 84) u120 120),Z1180,Z1180⟩,⟨Z2197,(R Z6002 u108 108),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7536,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4579 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1393,(R (R Z5474 u102 102) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2521 113),Z6412,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R (R Z7758 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4800 u72 72),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1498 93),(R Z5622 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2714 113),(R Z6752 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3718⟩,⟨⟨(R Z931 u84 84),(R Z4891 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨Z2985,(R (R (R Z7021 u64 64) u108 108) u128 128),Z2985,Z2985⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4432 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1261 29),(R (R Z5379 u84 84) u100 100),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6076 u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3211,(R (R Z7587 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4659 u106 106) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1413,(R Z5517 u120 120),Z1413,Z1413⟩,⟨(R u113 Z2555 113),Z6496,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3531,(R (R Z7841 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4822 u72 72) u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1530 93),(R Z5659 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6808,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3774⟩,⟨⟨Z988,Z5096,Z988,Z988⟩,⟨Z1820,(R (R Z5783 u100 100) u120 120),Z1820,Z1820⟩,⟨Z3018,Z7202,Z3018,Z3018⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4497 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1332,(R (R Z5413 u84 84) u120 120),Z1332,Z1332⟩,⟨(R u45 Z2304 45),Z6200,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3327,(R Z7647 u24 24),Z3327,Z3327⟩⟩,⟨⟨Z354,(R Z4715 u120 120),Z354,Z354⟩,⟨Z1431,(R Z5553 u102 102),Z1431,Z1431⟩,⟨(R u113 Z2603 113),Z6562,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3617⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4843 u72 72),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5694 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u103 Z2833 103),(R (R Z6838 u64 64) u128 128),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3832⟩,⟨⟨(R u29 Z1057 29),(R (R Z5148 u100 100) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1879 45),(R Z5814 u102 102),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z3044,(R (R Z7291 u64 64) u128 128),Z3044,Z3044⟩,(R Z4155 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4546,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,Z5451,Z1359,Z1359⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6290 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3399,Z7703,Z3399,Z3399⟩⟩,⟨⟨(R u12 Z472 12),(R Z4762 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1474 29),Z5595,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2648,Z6680,Z2648,Z2648⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4864 u72 72) u100 100) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5719 u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2952,(R (R (R Z6868 u64 64) u108 108) u128 128),Z2952,Z2952⟩,Z3875⟩,⟨⟨Z1142,Z5182,Z1142,Z1142⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5869 u120 120),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z3075 u64 64),(R (R Z7387 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4276 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4394 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1196,(R (R Z5353 u84 84) u100 100),Z1196,Z1196⟩,⟨Z2211,Z6012,Z2211,Z2211⟩,⟨Z3158,(R (R Z7560 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z247,(R Z4586 u100 100),Z247,Z247⟩,⟨Z1400,(R Z5479 u102 102),Z1400,Z1400⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R Z7776 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z558,(R (R Z4804 u72 72) u102 102),Z558,Z558⟩,⟨(R u29 Z1502 29),(R Z5636 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2742,Z6769,Z2742,Z2742⟩,Z3733⟩,⟨⟨Z941,(R (R Z4899 u72 72) u120 120),Z941,Z941⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5758 u100 100) u102 102),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2994,(R Z7056 u24 24),Z2994,Z2994⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1292 93),(R (R Z5384 u84 84) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2246 12),(R (R Z6166 u64 64) u128 128),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3255,(R (R (R Z7617 u64 64) u108 108) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R Z298 u102 102),(R Z4670 u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1418,(R Z5528 u120 120),Z1418,Z1418⟩,⟨Z2575,Z6510,Z2575,Z2575⟩,Z3566⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4828 u72 72) u100 100),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5665 u100 100) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2789,(R (R Z6817 u64 64) u128 128),Z2789,Z2789⟩,Z3799⟩,⟨⟨Z997,Z5109,Z997,Z997⟩,⟨Z1827,(R Z5787 u100 100),Z1827,Z1827⟩,⟨Z3029,(R Z7227 u24 24),Z3029,Z3029⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4506,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,Z5428,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R Z7657 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4726,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1443,(R Z5569 u106 106),Z1443,Z1443⟩,⟨(R u113 Z2613 113),Z6592,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3632⟩,⟨⟨Z714,(R Z4848 u72 72),Z714,Z714⟩,⟨(R u93 Z1583 93),(R Z5703 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6843,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,Z3849⟩,⟨⟨(R u93 Z1083 93),(R Z5154 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R Z5841 u106 106),Z1943,Z1943⟩,⟨Z3048,(R (R Z7331 u64 64) u128 128),Z3048,Z3048⟩,Z4167⟩⟩,⟨⟨⟨Z141,(R (R Z4553 u100 100) u102 102),Z141,Z141⟩,⟨Z1369,(R Z5457 u106 106),Z1369,Z1369⟩,⟨(R u113 Z2507 113),(R Z6354 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3437,Z7720,Z3437,Z3437⟩⟩,⟨⟨Z491,(R Z4767 u72 72),Z491,Z491⟩,⟨(R u93 Z1485 93),(R Z5604 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2652,Z6696,Z2652,Z2652⟩,Z3671⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5724 u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2962,(R (R Z6880 u64 64) u128 128),Z2962,Z2962⟩,Z3879⟩,⟨⟨Z1146,(R (R Z5317 u84 84) u100 100),Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z5962,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3082,Z7491,Z3082,Z3082⟩,(R (R Z4298 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4410,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1200,(R (R Z5369 u84 84) u120 120),Z1200,Z1200⟩,⟨Z2215,Z6034,Z2215,Z2215⟩,⟨(R Z3180 u64 64),(R Z7568 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z261,(R Z4597 u102 102),Z261,Z261⟩,⟨Z1405,Z5496,Z1405,Z1405⟩,⟨(R u49 Z2531 49),(R Z6452 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,(R (R Z7790 u64 64) u128 128),Z3503,Z3503⟩⟩,⟨⟨(R Z562 u76 76),(R Z4810 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),Z5642,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2749,(R Z6794 u24 24),Z2749,Z2749⟩,Z3741⟩,⟨⟨Z960,(R Z4903 u72 72),Z960,Z960⟩,⟨Z1765,(R (R (R Z5770 u100 100) u106 106) u120 120),Z1765,Z1765⟩,⟨(R Z2998 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R Z4014 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4466,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R (R Z5397 u84 84) u106 106),Z1309,Z1309⟩,⟨(R u12 Z2257 12),Z6172,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7633 u24 24),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z305 15),Z4682,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1422,Z5541,Z1422,Z1422⟩,⟨(R u49 Z2579 49),Z6524,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3589⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4834 u72 72) u120 120),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5670 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2796,(R (R Z6822 u24 24) u108 108),Z2796,Z2796⟩,Z3820⟩,⟨⟨Z1004,Z5121,Z1004,Z1004⟩,⟨Z1834,(R (R Z5799 u102 102) u106 106),Z1834,Z1834⟩,⟨Z3033,(R (R Z7247 u64 64) u128 128),Z3033,Z3033⟩,Z4135⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4515 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R Z5439 u120 120),Z1349,Z1349⟩,⟨(R u45 Z2334 45),Z6238,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,(R (R (R Z7677 u24 24) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4752 u72 72) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1462 u76 76),Z5576,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2617 113),(R Z6630 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4853 u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1604 u79 79),(R (R Z5708 u100 100) u102 102),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2908 49),Z6850,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3858⟩,⟨⟨(R Z1117 u24 24),(R Z5159 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1948 u40 40),(R Z5850 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3052,(R (R (R Z7342 u24 24) u64 64) u128 128),Z3052,Z3052⟩,Z4186⟩⟩,⟨⟨⟨Z160,(R (R Z4562 u100 100) u106 106),Z160,Z160⟩,⟨Z1381,Z5463,Z1381,Z1381⟩,⟨(R u113 Z2511 113),Z6378,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R (R Z7731 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4788 u72 72) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z5610 u100 100) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R Z6712 u64 64) u128 128),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩,Z3677⟩,⟨⟨Z895,(R (R Z4874 u72 72) u102 102),Z895,Z895⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2969,(R (R Z6931 u64 64) u128 128),Z2969,Z2969⟩,Z3883⟩,⟨⟨Z1167,(R (R Z5330 u84 84) u100 100),Z1167,Z1167⟩,⟨Z2152,Z5978,Z2152,Z2152⟩,⟨(R Z3100 u128 128),(R Z7506 u24 24),(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z5373 u84 84) u100 100) u102 102),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z267,(R Z4610 u102 102),Z267,Z267⟩,⟨Z1409,Z5506,Z1409,Z1409⟩,⟨(R u113 Z2551 113),(R Z6472 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3517,(R (R (R Z7826 u64 64) u108 108) u128 128),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4816 u72 72) u100 100),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),Z5650,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2769,Z6803,Z2769,Z2769⟩,Z3767⟩,⟨⟨(R Z983 u84 84),(R (R Z5084 u84 84) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5775 u100 100) u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z3005,(R (R Z7136 u64 64) u128 128),Z3005,Z3005⟩,(R Z4025 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4474 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,(R (R Z5404 u84 84) u120 120),Z1323,Z1323⟩,⟨(R u45 Z2298 45),(R Z6188 u24 24),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3320,(R Z7641 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z323 u39 39),Z4691,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1426,(R (R Z5547 u100 100) u120 120),Z1426,Z1426⟩,⟨(R u49 Z2589 49),(R Z6544 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3613⟩,⟨⟨Z671,(R Z4838 u72 72),Z671,Z671⟩,⟨(R u29 Z1564 29),(R Z5677 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u103 Z2829 103),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3826⟩,⟨⟨(R Z1014 u24 24),Z5132,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1841 u40 40),(R Z5806 u102 102),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z3038,Z7278,Z3038,Z3038⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4527 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,(R Z5444 u100 100),Z1355,Z1355⟩,⟨(R u45 Z2338 45),Z6256,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3392,Z7694,Z3392,Z3392⟩⟩,⟨⟨Z455,(R Z4757 u72 72),Z455,Z455⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2639,(R Z6644 u108 108),Z2639,Z2639⟩,Z3649⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R Z4858 u72 72),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5714 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2933 113),(R Z6863 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3866⟩,⟨⟨Z1125,(R Z5172 u106 106),Z1125,Z1125⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5859 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3060,(R (R Z7352 u64 64) u128 128),Z3060,Z3060⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4566 u100 100),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1385,(R (R Z5469 u100 100) u120 120),Z1385,Z1385⟩,⟨(R u113 Z2515 113),(R Z6402 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R (R Z7740 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z512,(R (R Z4793 u72 72) u84 84),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z5616 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2693 49),(R Z6736 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3710⟩,⟨⟨Z908,(R (R Z4886 u72 72) u106 106),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5748 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2973,(R Z6979 u24 24),Z2973,Z2973⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z1172 u24 24),(R Z5341 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z7515 u108 108),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩,(R Z4342 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4379,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,(R Z5349 u84 84),Z1181,Z1181⟩,⟨Z2198,(R Z6004 u108 108),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7538 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4581 u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1394,(R Z5475 u102 102),Z1394,Z1394⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3488,(R (R Z7762 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z522 12),(R Z4801 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),(R Z5623 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2734,Z6753,Z2734,Z2734⟩,Z3719⟩,⟨⟨(R Z932 u84 84),(R Z4892 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1736,Z1736⟩,⟨Z2987,(R (R Z7026 u64 64) u128 128),Z2987,Z2987⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4434 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1267 29),(R (R Z5380 u84 84) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2241 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3233 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4663 u106 106),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1414,Z5518,Z1414,Z1414⟩,⟨(R u113 Z2556 113),Z6500,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,(R (R Z7847 u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u12 Z580 12),(R Z4823 u72 72),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),Z5660,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6811 u108 108),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3793⟩,⟨⟨Z991,Z5099,Z991,Z991⟩,⟨Z1821,(R (R Z5784 u100 100) u120 120),Z1821,Z1821⟩,⟨Z3023,Z7204,Z3023,Z3023⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4498 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1333,(R Z5415 u84 84),Z1333,Z1333⟩,⟨(R u45 Z2306 45),(R Z6206 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R (R (R Z7651 u24 24) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4718 u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u12 Z1432 12),(R (R Z5555 u102 102) u120 120),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u113 Z2604 113),Z6564,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3618⟩,⟨⟨(R Z696 u13 13),(R (R Z4845 u72 72) u120 120),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5695,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2835 u120 120),Z6839,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3842⟩,⟨⟨Z1065,(R (R Z5150 u100 100) u106 106),Z1065,Z1065⟩,⟨(R Z1894 u39 39),(R Z5815 u102 102),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3045,(R (R Z7319 u64 64) u128 128),Z3045,Z3045⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨(R u49 Z2492 49),(R (R Z6291 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3432,(R (R Z7704 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4764 u72 72) u120 120),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1477 29),Z5596,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2649,(R (R Z6686 u64 64) u128 128),Z2649,Z2649⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4865 u72 72) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1640 80),(R (R Z5721 u102 102) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2953,Z6869,Z2953,Z2953⟩,Z3876⟩,⟨⟨Z1143,(R Z5187 u120 120),Z1143,Z1143⟩,⟨Z2083,(R Z5870 u120 120),Z2083,Z2083⟩,⟨(R Z3077 u64 64),(R (R Z7391 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4278 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4397,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1197,(R (R Z5359 u84 84) u120 120),Z1197,Z1197⟩,⟨Z2212,Z6020,Z2212,Z2212⟩,⟨Z3175,(R (R Z7563 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z251,(R Z4587 u100 100),Z251,Z251⟩,⟨Z1401,(R Z5480 u102 102),Z1401,Z1401⟩,⟨(R u49 Z2526 49),Z6440,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R Z7780 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4806 u72 72) u106 106),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),(R Z5639 u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2745,Z6770,Z2745,Z2745⟩,Z3735⟩,⟨⟨Z945,(R (R Z4900 u72 72) u120 120),Z945,Z945⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5759 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2995 u106 106),Z7057,(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R (R Z4010 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4453 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5386 u84 84) u102 102) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2251 12),(R (R Z6168 u64 64) u128 128),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4671 u106 106),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u12 Z1419 12),(R Z5532 u100 100),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2576 49),Z6512,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3570⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4829 u72 72) u102 102),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1535 93),(R Z5666 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2791,(R Z6818 u24 24),Z2791,Z2791⟩,Z3800⟩,⟨⟨Z998,Z5112,Z998,Z998⟩,⟨Z1828,(R Z5788 u100 100),Z1828,Z1828⟩,⟨Z3030,(R Z7235 u24 24),Z3030,Z3030⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4507,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1345,Z5432,Z1345,Z1345⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z7668 u24 24) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z408 1),Z4727,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1446,(R Z5573 u120 120),Z1446,Z1446⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩,⟨⟨(R Z722 u110 110),(R (R Z4849 u72 72) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1590 93),(R Z5704 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6846,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,Z3852⟩,⟨⟨Z1095,(R Z5155 u100 100),Z1095,Z1095⟩,⟨(R Z1945 u40 40),(R Z5842 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3049,(R Z7332 u24 24),Z3049,Z3049⟩,(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4554 u100 100) u102 102),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1370,(R Z5460 u120 120),Z1370,Z1370⟩,⟨(R u113 Z2508 113),(R Z6356 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R (R Z7722 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z502,(R (R Z4784 u72 72) u84 84),Z502,Z502⟩,⟨(R u93 Z1486 93),Z5605,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2675 u100 100) u120 120),(R (R Z6700 u64 64) u128 128),(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4870 u72 72) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5732 u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2964,(R (R Z6882 u64 64) u128 128),Z2964,Z2964⟩,Z3880⟩,⟨⟨Z1147,(R (R Z5323 u84 84) u120 120),Z1147,Z1147⟩,⟨(R Z2133 u106 106),Z5964,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z7494 u108 108),Z3087,Z3087⟩,(R Z4302 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4414,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1229,(R Z5370 u84 84),Z1229,Z1229⟩,⟨Z2229,Z6036,Z2229,Z2229⟩,⟨(R Z3181 u64 64),(R Z7572 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z262,(R Z4598 u102 102),Z262,Z262⟩,⟨Z1406,Z5497,Z1406,Z1406⟩,⟨(R u49 Z2532 49),(R Z6456 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R (R Z7795 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4811 u72 72),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),(R Z5647 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2750,Z6795,Z2750,Z2750⟩,Z3756⟩,⟨⟨Z962,(R (R Z5078 u84 84) u100 100),Z962,Z962⟩,⟨(R Z1786 u39 39),(R (R Z5771 u100 100) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2999,(R Z7095 u24 24),Z2999,Z2999⟩,(R (R Z4015 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,(R (R (R Z5399 u84 84) u106 106) u120 120),Z1315,Z1315⟩,⟨(R u12 Z2258 12),Z6180,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3317,(R (R Z7636 u24 24) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z308 15),Z4685,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u12 Z1423 12),(R (R Z5542 u100 100) u102 102),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u49 Z2586 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4835 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5671 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2810 u39 39),(R Z6823 u24 24),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3821⟩,⟨⟨Z1005,(R Z5123 u120 120),Z1005,Z1005⟩,⟨Z1838,(R (R Z5803 u102 102) u120 120),Z1838,Z1838⟩,⟨Z3034,(R Z7250 u108 108),Z3034,Z3034⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4518 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,Z5440,Z1350,Z1350⟩,⟨(R u45 Z2335 45),Z6244,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3384,(R (R (R Z7681 u24 24) u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z440 65),(R Z4753 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5581 u120 120),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2626,(R Z6632 u108 108),Z2626,Z2626⟩,Z3642⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z4855 u72 72) u120 120),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1606,(R (R Z5710 u100 100) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2921 113),Z6853,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩,⟨⟨(R Z1118 u24 24),(R (R Z5161 u102 102) u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1950 u40 40),(R Z5851 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3054,Z7344,Z3054,Z3054⟩,Z4187⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4563 u100 100) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1382,(R (R Z5464 u100 100) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2512 113),Z6392,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R Z7734 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4789 u72 72) u84 84) u100 100),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),(R Z5611 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2679 u84 84) u100 100) u120 120),Z6714,(R (R (R Z2679 u84 84) u100 100) u120 120),(R (R (R Z2679 u84 84) u100 100) u120 120)⟩,Z3679⟩,⟨⟨Z897,(R (R Z4875 u72 72) u102 102),Z897,Z897⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2970,Z6954,Z2970,Z2970⟩,Z3884⟩,⟨⟨(R Z1169 u24 24),(R (R Z5336 u84 84) u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,Z5980,Z2156,Z2156⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7507 u24 24),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z5375 u84 84) u100 100) u106 106),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6060,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7578,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z270,(R Z4615 u102 102),Z270,Z270⟩,⟨Z1410,Z5507,Z1410,Z1410⟩,⟨(R u113 Z2552 113),(R Z6484 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3519,(R (R (R Z7829 u64 64) u108 108) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4817 u72 72) u102 102),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z5651,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2778,(R (R Z6805 u64 64) u128 128),Z2778,Z2778⟩,Z3769⟩,⟨⟨(R Z984 u84 84),(R Z5085 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1808 103),(R Z5776 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z3006,(R Z7176 u24 24),Z3006,Z3006⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4475 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R Z5405 u84 84),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6190,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3321,(R (R (R Z7642 u24 24) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u103 Z342 103),(R Z4710 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u12 Z1427 12),(R Z5548 u100 100),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u49 Z2590 49),Z6552,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3614⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4839 u72 72) u100 100),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5678 u102 102),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u103 Z2830 103),Z6829,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3827⟩,⟨⟨(R Z1015 u24 24),(R Z5134 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R Z1843 u40 40),(R (R Z5811 u102 102) u120 120),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z3041,Z7280,Z3041,Z3041⟩,(R Z4149 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,(R Z5445 u102 102),Z1356,Z1356⟩,⟨(R u45 Z2339 45),Z6272,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3393,(R (R Z7696 u64 64) u128 128),Z3393,Z3393⟩⟩,⟨⟨Z459,(R (R Z4758 u72 72) u100 100),Z459,Z459⟩,⟨(R u29 Z1470 29),(R Z5588 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2645,(R (R (R Z6650 u64 64) u108 108) u128 128),Z2645,Z2645⟩,Z3651⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R (R Z4859 u72 72) u100 100) u102 102),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5715 u100 100),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2939 113),(R Z6864 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3868⟩,⟨⟨Z1133,(R Z5179 u120 120),Z1133,Z1133⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5860,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z3061,Z7360,Z3061,Z3061⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4567 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1388,(R Z5470 u100 100),Z1388,Z1388⟩,⟨(R u113 Z2516 113),(R Z6404 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,(R Z7748 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R (R Z4795 u72 72) u84 84) u120 120),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1494 93),(R (R Z5618 u102 102) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2705,(R (R Z6747 u64 64) u128 128),Z2705,Z2705⟩,Z3713⟩,⟨⟨Z927,(R (R Z4887 u72 72) u106 106),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5749 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2976,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2976,Z2976⟩,(R Z3979 u72 72)⟩,⟨⟨(R Z1173 u24 24),(R (R Z5342 u84 84) u100 100),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2160,Z5988,Z2160,Z2160⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7519,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1184,(R Z5350 u84 84),Z1184,Z1184⟩,⟨Z2199,Z6006,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7551 u64 64) u108 108) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4583 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1395,(R (R Z5477 u102 102) u120 120),Z1395,Z1395⟩,⟨(R u49 Z2523 49),(R Z6424 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R (R Z7765 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z531 15),(R Z4802 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1500,(R Z5632 u106 106),Z1500,Z1500⟩,⟨Z2736,Z6761,Z2736,Z2736⟩,Z3721⟩,⟨⟨(R Z933 u84 84),(R Z4893 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1737,(R (R Z5755 u100 100) u102 102),Z1737,Z1737⟩,⟨Z2990,(R (R Z7030 u64 64) u128 128),Z2990,Z2990⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4442 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R (R Z5381 u84 84) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2244,(R (R Z6100 u64 64) u128 128),Z2244,Z2244⟩,⟨(R Z3234 u64 64),Z7602,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4666 u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u12 Z1416 12),(R Z5522 u100 100),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2557 113),(R Z6506 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3540⟩,⟨⟨(R u12 Z581 12),(R Z4824 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1532 93),Z5661,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6812,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3794⟩,⟨⟨Z992,Z5101,Z992,Z992⟩,⟨Z1822,(R (R Z5785 u100 100) u120 120),Z1822,Z1822⟩,⟨Z3026,Z7210,Z3026,Z3026⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4499 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1335,(R Z5422 u102 102),Z1335,Z1335⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6212,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3333,(R (R Z7653 u24 24) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4719 u120 120),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u12 Z1433 12),(R Z5556 u102 102),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u113 Z2605 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3619⟩,⟨⟨(R u80 Z708 80),(R Z4846 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1580 93),Z5696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2841,(R Z6841 u108 108),Z2841,Z2841⟩,Z3847⟩,⟨⟨(R u93 Z1070 93),(R Z5151 u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5839 u106 106) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z3046,(R Z7320 u24 24),Z3046,Z3046⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4550,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,(R Z5454 u100 100),Z1362,Z1362⟩,⟨(R u49 Z2505 49),(R (R Z6292 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R Z7716 u108 108),Z3433,Z3433⟩⟩,⟨⟨Z476,(R Z4765 u72 72),Z476,Z476⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5598 u100 100),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2650,(R (R Z6688 u64 64) u128 128),Z2650,Z2650⟩,Z3660⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4866 u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),(R Z5722 u102 102),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2958,(R (R Z6873 u64 64) u128 128),Z2958,Z2958⟩,Z3877⟩,⟨⟨Z1144,Z5190,Z1144,Z1144⟩,⟨(R u45 Z2084 45),Z5872,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3078 u64 64),(R Z7489 u24 24),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4286 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,(R Z5362 u84 84),Z1198,Z1198⟩,⟨Z2213,(R (R Z6026 u64 64) u128 128),Z2213,Z2213⟩,⟨Z3176,(R (R Z7565 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z258,(R (R Z4594 u102 102) u106 106),Z258,Z258⟩,⟨Z1402,(R Z5491 u106 106),Z1402,Z1402⟩,⟨(R u49 Z2527 49),(R (R Z6446 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R (R (R Z7781 u64 64) u108 108) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4807 u72 72),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5640,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2746,(R (R Z6778 u64 64) u128 128),Z2746,Z2746⟩,Z3738⟩,⟨⟨Z954,(R Z4901 u72 72),Z954,Z954⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5760 u100 100) u102 102),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2996 u106 106),(R (R Z7067 u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4012 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4454 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R (R Z5387 u84 84) u102 102),Z1304,Z1304⟩,⟨(R u12 Z2252 12),Z6170,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z3259 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z300,(R Z4677 u120 120),Z300,Z300⟩,⟨Z1420,Z5539,Z1420,Z1420⟩,⟨(R u49 Z2577 49),Z6516,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3572⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4831 u72 72) u106 106),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5668 u100 100) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2792,(R Z6819 u24 24),Z2792,Z2792⟩,Z3801⟩,⟨⟨Z999,(R Z5117 u100 100),Z999,Z999⟩,⟨Z1832,(R (R Z5796 u102 102) u106 106),Z1832,Z1832⟩,⟨Z3031,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3031,Z3031⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4510,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1347,(R Z5433 u100 100),Z1347,Z1347⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3341,(R (R Z7670 u24 24) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z420 1),Z4730,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1452,Z5574,Z1452,Z1452⟩,⟨(R u113 Z2615 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩,⟨⟨(R u15 Z741 15),(R (R Z4850 u72 72) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u93 Z1592 93),Z5705,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,Z3854⟩,⟨⟨Z1101,(R Z5156 u100 100),Z1101,Z1101⟩,⟨(R Z1946 u40 40),(R (R Z5847 u106 106) u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3050,(R (R Z7336 u24 24) u108 108),Z3050,Z3050⟩,Z4182⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4555 u100 100) u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1374,Z5461,Z1374,Z1374⟩,⟨(R u113 Z2509 113),Z6358,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R (R Z7726 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4785 u72 72) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z5607,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2676 u84 84) u120 120),Z6704,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,Z3674⟩,⟨⟨Z883,(R (R (R Z4872 u72 72) u102 102) u120 120),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5734 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2965,(R (R Z6883 u64 64) u128 128),Z2965,Z2965⟩,Z3881⟩,⟨⟨Z1148,(R Z5325 u84 84),Z1148,Z1148⟩,⟨Z2150,Z5968,Z2150,Z2150⟩,⟨Z3093,(R (R Z7500 u64 64) u128 128),Z3093,Z3093⟩,(R Z4306 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5371 u84 84),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2230,Z6052,Z2230,Z2230⟩,⟨(R Z3182 u64 64),(R Z7573 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z263,(R Z4599 u102 102),Z263,Z263⟩,⟨Z1407,Z5498,Z1407,Z1407⟩,⟨(R u113 Z2549 113),(R Z6460 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7818 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z567 12),(R Z4812 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1508 29),(R Z5648 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2751,Z6796,Z2751,Z2751⟩,Z3763⟩,⟨⟨Z979,(R (R Z5079 u84 84) u102 102),Z979,Z979⟩,⟨(R Z1788 u39 39),(R (R Z5772 u100 100) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z3000,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3000,Z3000⟩,(R (R Z4022 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4470,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1321,(R (R Z5400 u84 84) u106 106),Z1321,Z1321⟩,⟨(R u12 Z2262 12),Z6182,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3318,(R Z7637 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z314 15),Z4686,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1424,(R (R Z5544 u100 100) u106 106),Z1424,Z1424⟩,⟨(R u49 Z2587 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3595⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4836 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5674 u102 102),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u103 Z2827 103),(R Z6824 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3823⟩,⟨⟨Z1009,Z5124,Z1009,Z1009⟩,⟨(R Z1839 u40 40),(R Z5804 u102 102),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3035,Z7263,Z3035,Z3035⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4519 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨(R u45 Z2336 45),Z6251,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3385,(R (R (R Z7684 u24 24) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z441 65),(R Z4755 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5584,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2628,(R Z6636 u108 108),Z2628,Z2628⟩,Z3644⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4856 u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5711 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2927 113),Z6854,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3861⟩,⟨⟨(R Z1119 u24 24),(R Z5162 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5857 u120 120),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3055,(R Z7346 u108 108),Z3055,Z3055⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4564 u100 100) u106 106),Z164,Z164⟩,⟨Z1383,(R (R Z5466 u100 100) u106 106),Z1383,Z1383⟩,⟨(R u113 Z2513 113),(R (R Z6398 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,Z7735,Z3458,Z3458⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4790 u72 72) u84 84) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1491 93),(R (R Z5613 u100 100) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R Z2680 u84 84) u100 100) u120 120),(R Z6719 u24 24),(R (R (R Z2680 u84 84) u100 100) u120 120),(R (R (R Z2680 u84 84) u100 100) u120 120)⟩,Z3707⟩,⟨⟨Z906,(R (R Z4883 u72 72) u106 106),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5741,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2971,(R (R Z6958 u64 64) u128 128),Z2971,Z2971⟩,Z3885⟩,⟨⟨(R Z1170 u24 24),(R Z5337 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2157,(R Z5982 u24 24),Z2157,Z2157⟩,⟨(R Z3102 u108 108),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4429 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1254,(R (R Z5376 u84 84) u100 100),Z1254,Z1254⟩,⟨(R (R Z2237 u108 108) u111 111),Z6068,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7581 u108 108),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z281,(R Z4618 u102 102),Z281,Z281⟩,⟨Z1411,(R Z5511 u100 100),Z1411,Z1411⟩,⟨(R u113 Z2553 113),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3524,(R (R (R Z7831 u64 64) u108 108) u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4819 u72 72) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),(R Z5653 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6806 u24 24),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3771⟩,⟨⟨(R Z985 u84 84),(R Z5092 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1809 103),(R Z5777 u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z3009,Z7177,Z3009,Z3009⟩,(R (R Z4034 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4486 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,(R Z5406 u84 84),Z1328,Z1328⟩,⟨(R u45 Z2302 45),Z6192,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3325,(R Z7643 u24 24),Z3325,Z3325⟩⟩,⟨⟨(R u103 Z345 103),(R Z4711 u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u12 Z1429 12),(R Z5549 u100 100),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u49 Z2591 49),Z6556,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3615⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4840 u72 72) u102 102),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5689 u106 106) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2831,(R Z6832 u108 108),Z2831,Z2831⟩,Z3829⟩,⟨⟨Z1042,(R Z5138 u100 100),Z1042,Z1042⟩,⟨(R Z1844 u40 40),(R (R Z5812 u102 102) u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z3042,(R (R Z7282 u64 64) u128 128),Z3042,Z3042⟩,(R Z4151 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4538 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,Z5448,Z1357,Z1357⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3395,(R Z7698 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z465,(R (R Z4759 u72 72) u102 102),Z465,Z465⟩,⟨(R u29 Z1472 29),(R Z5589 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2646,(R (R (R Z6652 u64 64) u108 108) u128 128),Z2646,Z2646⟩,Z3652⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5716 u100 100),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2942,(R Z6866 u108 108),Z2942,Z2942⟩,Z3873⟩,⟨⟨Z1134,Z5180,Z1134,Z1134⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5861,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z3066,(R (R Z7361 u64 64) u128 128),Z3066,Z3066⟩,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R Z4575 u100 100) u120 120),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1389,(R Z5471 u100 100),Z1389,Z1389⟩,⟨(R u113 Z2517 113),Z6406,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3464,(R Z7752 u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4797 u72 72) u84 84),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1495 93),(R Z5619 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2708 113),Z6750,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩,⟨⟨Z929,(R (R Z4888 u72 72) u106 106),Z929,Z929⟩,⟨Z1723,Z5750,Z1723,Z1723⟩,⟨Z2979,(R (R Z6991 u64 64) u128 128),Z2979,Z2979⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z1175,(R (R Z5343 u84 84) u102 102),Z1175,Z1175⟩,⟨Z2162,Z5992,Z2162,Z2162⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4370⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4386 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,(R Z5352 u84 84),Z1195,Z1195⟩,⟨Z2209,Z6008,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7556 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z244,(R Z4584 u100 100),Z244,Z244⟩,⟨Z1396,(R Z5478 u102 102),Z1396,Z1396⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R (R Z7767 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z554,(R (R Z4803 u72 72) u100 100),Z554,Z554⟩,⟨(R u29 Z1501 29),(R (R Z5634 u106 106) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2737,(R (R Z6763 u64 64) u128 128),Z2737,Z2737⟩,Z3724⟩,⟨⟨Z936,(R (R Z4898 u72 72) u120 120),Z936,Z936⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z5757 u100 100) u102 102) u120 120),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2993 u106 106),(R Z7041 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4443 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5383 u84 84) u102 102) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2245,Z6160,Z2245,Z2245⟩,⟨(R Z3235 u64 64),(R (R Z7604 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4667 u106 106),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1417,Z5526,Z1417,Z1417⟩,⟨(R u113 Z2558 113),(R Z6508 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨(R u12 Z585 12),(R Z4827 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1533 93),(R (R Z5663 u100 100) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2787,Z6815,Z2787,Z2787⟩,Z3797⟩,⟨⟨Z993,(R Z5105 u100 100),Z993,Z993⟩,⟨Z1826,(R Z5786 u100 100),Z1826,Z1826⟩,⟨Z3028,Z7216,Z3028,Z3028⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4502,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R Z7655 u24 24),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4723,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1440,(R Z5566 u106 106),Z1440,Z1440⟩,⟨(R u113 Z2612 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3620⟩,⟨⟨(R u80 Z709 80),(R Z4847 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1581 93),(R Z5702 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6842,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3848⟩,⟨⟨(R u93 Z1082 93),(R (R Z5153 u100 100) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5840 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z3047,Z7321,Z3047,Z3047⟩,Z4165⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4551,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1368,(R Z5455 u102 102),Z1368,Z1368⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R (R (R Z7717 u64 64) u108 108) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z478,(R Z4766 u72 72),Z478,Z478⟩,⟨(R u93 Z1484 93),(R Z5599 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2651,Z6692,Z2651,Z2651⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4867 u72 72) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1646 80),(R Z5723 u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2959,(R (R Z6877 u64 64) u128 128),Z2959,Z2959⟩,Z3878⟩,⟨⟨Z1145,Z5191,Z1145,Z1145⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3080,Z7490,Z3080,Z3080⟩,(R (R Z4287 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4407 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,(R (R Z5363 u84 84) u100 100),Z1199,Z1199⟩,⟨Z2214,(R (R Z6028 u64 64) u128 128),Z2214,Z2214⟩,⟨(R Z3179 u64 64),(R Z7567 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z260,(R (R Z4595 u102 102) u106 106),Z260,Z260⟩,⟨Z1404,(R Z5495 u120 120),Z1404,Z1404⟩,⟨(R u49 Z2530 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R (R Z7786 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z4809 u72 72) u120 120),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5641,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2748,Z6793,Z2748,Z2748⟩,Z3739⟩,⟨⟨Z959,(R Z4902 u72 72),Z959,Z959⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5768 u100 100) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2997 u106 106),(R Z7083 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4013 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4462,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z5388 u84 84) u102 102),Z1307,Z1307⟩,⟨Z2256,Z6171,Z2256,Z2256⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7631 u64 64) u128 128),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4678 u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u12 Z1421 12),Z5540,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u49 Z2578 49),Z6520,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3575⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4832 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1553,(R Z5669 u100 100),Z1553,Z1553⟩,⟨Z2794,(R Z6820 u24 24),Z2794,Z2794⟩,Z3818⟩,⟨⟨Z1003,(R Z5118 u102 102),Z1003,Z1003⟩,⟨Z1833,(R (R (R Z5798 u102 102) u106 106) u120 120),Z1833,Z1833⟩,⟨Z3032,Z7239,Z3032,Z3032⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4514 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1348,(R Z5434 u102 102),Z1348,Z1348⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R Z6232 u64 64) u128 128),(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,⟨Z3359,(R (R (R (R Z7672 u24 24) u64 64) u108 108) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u1 Z421 1),Z4731,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5575,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u113 Z2616 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R u15 Z742 15),(R (R Z4852 u72 72) u106 106),(R u15 Z742 15),(R u15 Z742 15)⟩,⟨(R u93 Z1594 93),Z5706,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2895 49),(R Z6849 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3855⟩,⟨⟨Z1114,(R (R Z5158 u102 102) u106 106),Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R (R Z5848 u106 106) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3051,(R Z7341 u24 24),Z3051,Z3051⟩,Z4183⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4556 u100 100) u102 102),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1380,Z5462,Z1380,Z1380⟩,⟨(R u113 Z2510 113),Z6360,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,(R (R Z7729 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4786 u72 72) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1488 93),(R (R Z5608 u100 100) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z6708 u64 64) u128 128),(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,Z3675⟩,⟨⟨Z894,(R (R Z4873 u72 72) u102 102),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2967,(R (R Z6916 u64 64) u128 128),Z2967,Z2967⟩,Z3882⟩,⟨⟨Z1160,(R Z5329 u84 84),Z1160,Z1160⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7501 u24 24),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩,(R Z4310 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4418,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5372 u84 84),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2231,(R Z6055 u24 24),Z2231,Z2231⟩,⟨Z3183,(R Z7576 u24 24),Z3183,Z3183⟩⟩,⟨⟨Z265,(R (R Z4606 u102 102) u120 120),Z265,Z265⟩,⟨Z1408,(R Z5503 u120 120),Z1408,Z1408⟩,⟨(R u113 Z2550 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3512,(R (R (R Z7822 u64 64) u108 108) u128 128),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z568 12),(R Z4815 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1509 29),(R Z5649 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2754,(R Z6799 u108 108),Z2754,Z2754⟩,Z3765⟩,⟨⟨Z980,(R Z5082 u84 84),Z980,Z980⟩,⟨Z1789,(R (R Z5773 u100 100) u106 106),Z1789,Z1789⟩,⟨Z3004,(R (R Z7127 u64 64) u128 128),Z3004,Z3004⟩,(R (R Z4023 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4473 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1322,(R (R Z5401 u84 84) u106 106),Z1322,Z1322⟩,⟨(R u45 Z2297 45),Z6184,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R Z7638 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z317 15),Z4687,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u12 Z1425 12),(R Z5545 u100 100),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3596⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4837 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z5676 u102 102) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2828,(R Z6826 u24 24),Z2828,Z2828⟩,Z3825⟩,⟨⟨(R Z1010 u24 24),(R Z5128 u100 100),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1840 u40 40),(R Z5805 u102 102),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z3037,(R (R (R Z7277 u64 64) u108 108) u128 128),Z3037,Z3037⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4526 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,Z5443,Z1354,Z1354⟩,⟨(R u45 Z2337 45),Z6252,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3390,(R (R (R Z7686 u24 24) u64 64) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z446 65),(R Z4756 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),Z5585,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2633,(R Z6640 u108 108),Z2633,Z2633⟩,Z3647⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4857 u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5713 u100 100) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2928 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3864⟩,⟨⟨(R Z1121 u24 24),(R Z5164 u102 102),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5858 u120 120),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z3056,Z7351,Z3056,Z3056⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4565 u100 100),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1384,(R Z5467 u100 100),Z1384,Z1384⟩,⟨(R u113 Z2514 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,Z7739,Z3460,Z3460⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4792 u72 72) u84 84) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1492 93),(R Z5615 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2682 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩,⟨⟨Z907,(R (R (R Z4885 u72 72) u106 106) u120 120),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5747 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2972,(R Z6972 u24 24),Z2972,Z2972⟩,Z3886⟩,⟨⟨(R Z1171 u24 24),(R Z5340 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2158,(R Z5984 u24 24),Z2158,Z2158⟩,⟨(R (R Z3103 u108 108) u128 128),Z7512,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩,(R Z4329 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4430 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5378 u84 84) u100 100) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6074 u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3209 u110 110),Z7585,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z290,(R Z4651 u106 106),Z290,Z290⟩,⟨Z1412,Z5515,Z1412,Z1412⟩,⟨(R u113 Z2554 113),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R (R (R Z7832 u64 64) u108 108) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z575 12),(R Z4820 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1529 93),(R Z5654 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2782 u120 120),Z6807,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3773⟩,⟨⟨(R Z986 u84 84),(R Z5095 u106 106),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1815 u100 100),(R Z5778 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z3017,(R (R Z7187 u64 64) u128 128),Z3017,Z3017⟩,(R (R Z4035 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4490,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R (R Z5412 u84 84) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2303 45),Z6196,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3326,(R (R Z7645 u24 24) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4714 u120 120),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u12 Z1430 12),(R Z5550 u100 100),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3616⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z4842 u72 72) u106 106),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5690 u106 106),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u103 Z2832 103),Z6836,(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3830⟩,⟨⟨(R u29 Z1044 29),(R Z5139 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5813 u102 102) u120 120),Z1871,Z1871⟩,⟨Z3043,(R (R Z7286 u64 64) u128 128),Z3043,Z3043⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,(R Z5450 u120 120),Z1358,Z1358⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6288,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3397,Z7702,Z3397,Z3397⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4761 u72 72) u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),(R Z5594 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2647,(R (R Z6672 u64 64) u128 128),Z2647,Z2647⟩,Z3653⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4862 u72 72) u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5718 u102 102) u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2946,(R Z6867 u108 108),Z2946,Z2946⟩,Z3874⟩,⟨⟨Z1137,Z5181,Z1137,Z1137⟩,⟨(R u103 Z2015 103),Z5862,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3072,(R (R (R Z7382 u64 64) u108 108) u128 128),Z3072,Z3072⟩,(R (R Z4274 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R Z4576 u100 100) u120 120),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1391,(R Z5472 u100 100),Z1391,Z1391⟩,⟨(R u113 Z2519 113),Z6408,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R (R (R Z7753 u64 64) u108 108) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4798 u72 72) u84 84),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1497 93),(R (R Z5621 u102 102) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2713 113),Z6751,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3716⟩,⟨⟨(R Z930 u84 84),(R (R Z4890 u72 72) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1733,Z5751,Z1733,Z1733⟩,⟨Z2983,(R (R Z7000 u64 64) u128 128),Z2983,Z2983⟩,(R Z3990 u72 72)⟩,⟨⟨Z1179,(R (R Z5345 u84 84) u106 106),Z1179,Z1179⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7530 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,Z4374⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23943 ok23943)
