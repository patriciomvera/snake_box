import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (node (lf 11745419407) (lf 7822284274044454305838) (lf 11745419407) (lf 11745419407)) (lf 62127843418129) (lf 2007157)) (node (node (lf 1187977) (lf 6715398548333900709904) (lf 1187977) (lf 1187977)) (node (lf 135801968418967) (lf 9150666036628746534988) (lf 135801968418967) (lf 135801968418967)) (lf 761931) (lf 136905708339384)) (node (node (lf 14295408787) (lf 112161863598126) (lf 14295408787) (lf 14295408787)) (node (lf 12953575583) (lf 8781325797102559870990) (lf 12953575583) (lf 12953575583)) (lf 1925283) (lf 3211559)) (node (node (lf 10773348923200854310916) (lf 123159664394326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614601) (lf 134151425392676) (lf 114912455614601) (lf 114912455614601)) (lf 16040943819) (lf 3309929))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 16174669969) (lf 7527091336166825705524) (lf 16174669969) (lf 16174669969)) (lf 1080978823225868432) (lf 139104933028053)) (node (node (lf 9887797121270128132100) (lf 7527172381168909221904) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 106115288719541) (lf 76974940848136) (lf 106115288719541) (lf 106115288719541)) (lf 8389369941) (lf 16510730462)) (node (node (lf 12282159251) (lf 131953475846196) (lf 12282159251) (lf 12282159251)) (node (lf 1581245) (lf 101164599672846) (lf 1581245) (lf 1581245)) (lf 15638241445) (lf 3178809)) (node (node (lf 12282290311) (lf 7084333437505344225310) (lf 12282290311) (lf 12282290311)) (node (lf 1053954476615417994) (lf 114361557975096) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 132507057823949) (lf 3449251))) (node (node (node (lf 11074183301) (lf 1080976071694614604) (lf 11074183301) (lf 11074183301)) (node (lf 12282388627) (lf 9298276004821570879540) (lf 12282388627) (lf 12282388627)) (lf 12544308438262509879316) (lf 66528440148023)) (node (node (lf 43433863667727) (lf 9298275985030361579536) (lf 43433863667727) (lf 43433863667727)) (node (lf 499755) (lf 9002947931467330224136) (lf 499755) (lf 499755)) (lf 1843423) (lf 3514795)) (node (node (lf 1515671) (lf 116561118134336) (lf 1515671) (lf 1515671)) (node (lf 125908377247941) (lf 127552879132686) (lf 125908377247941) (lf 125908377247941)) (lf 16577798375) (lf 3342661)) (node (node (lf 1400875) (lf 954849988058923038) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1605700) (lf 114912724033677) (lf 114912724033677)) (lf 62129856700463) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 11208351879) (lf 11208351879)) (node (lf 6936804533563976614036) (lf 9298077853035035983936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12617996332616565440534) (lf 16577650871)) (node (node (lf 14026940559) (lf 98967589650476) (lf 14026940559) (lf 14026940559)) (node (lf 8389107765) (lf 114358605185036) (lf 8389107765) (lf 8389107765)) (lf 827427) (lf 3211543)) (node (node (lf 1302673) (lf 117661435084876) (lf 1302673) (lf 1302673)) (node (lf 1035945575395639430) (lf 7305739397988488773654) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712016103) (lf 3539287)) (node (node (lf 11611234445) (lf 7084360466799689891884) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 129756331606096) (lf 1712209) (lf 1712209)) (lf 132507192074449) (lf 12886237248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033720928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 9150503890549486485550) (lf 96218744414351) (lf 96218744414351)) (lf 62128917192721) (lf 66528305913909)) (node (node (lf 9597722763) (lf 9150368766067990708240) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925142) (lf 1080987063388209230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827037) (lf 1711436585662906428)) (node (node (lf 117110136283269) (lf 123156980039726) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564855) (lf 7305649321597894688782) (lf 1564855) (lf 1564855)) (lf 1876069) (lf 3457325)) (node (node (lf 12148056197) (lf 131956428636256) (lf 12148056197) (lf 12148056197)) (node (lf 128106595131529) (lf 108862791794726) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 2483101701) (lf 900809546275553310) (lf 2483101701) (lf 2483101701)) (node (lf 12953428113) (lf 9150449850652492824628) (lf 12953428113) (lf 12953428113)) (lf 1728595) (lf 136905641074869)) (node (node (lf 112711552835717) (lf 918813494055895056) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515703) (lf 7305649318299359805448) (lf 1515703) (lf 1515703)) (lf 16980386013) (lf 135255903944894)) (node (node (lf 14429708439) (lf 109963377180726) (lf 14429708439) (lf 14429708439)) (node (lf 680003) (lf 9076680867865308987406) (lf 680003) (lf 680003)) (lf 16443547845) (lf 3391803)) (node (node (lf 1368229) (lf 9150368773764572102686) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 1507384) (lf 44535388872717) (lf 44535388872717)) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 1105927) (lf 1080987068958376032) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 9150485880549023481910) (lf 31339638579237) (lf 31339638579237)) (lf 134705007206597) (lf 136905775538359)) (node (node (lf 711647915559436422) (lf 100066161770526) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564861) (lf 1114120) (lf 1564861) (lf 1564861)) (lf 1843297) (lf 3211529)) (node (node (lf 101165137297544) (lf 136352327729216) (lf 101165137297544) (lf 101165137297544)) (node (lf 8412634141899923931268) (lf 101165002326036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911047) (lf 3391821)) (node (node (lf 7181033515) (lf 1116979577060179998) (lf 7181033515) (lf 7181033515)) (node (lf 121509793800333) (lf 9002947965552190685254) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791) (lf 11544059948))) (node (node (node (lf 13356032135) (lf 6420178585559972954128) (lf 13356032135) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 9298122889031309770816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 118211661586583) (lf 66528440393785)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 127552744914956) (lf 12685058221) (lf 12685058221)) (lf 106994141370981130044981282) (lf 3408159)) (node (node (lf 1843345) (lf 138552156323916) (lf 1843345) (lf 1843345)) (node (lf 40136939708425) (lf 7674737329858134196246) (lf 40136939708425) (lf 40136939708425)) (lf 136904835899593) (lf 3318163)) (node (node (lf 15906218125) (lf 963864884029276204) (lf 15906218125) (lf 15906218125)) (node (lf 44535523155985) (lf 130857453863016) (lf 44535523155985) (lf 44535523155985)) (lf 16175177961) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (node (lf 1433773) (lf 1116988373153202222) (lf 1433773) (lf 1433773)) (lf 132506252353741) (lf 112434676557187076642734132)) (node (node (lf 909820592747806859) (lf 7822230214356251344912) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1515577) (lf 1135043453861691470) (lf 1515577) (lf 1515577)) (lf 1827019) (lf 139104664527037)) (node (node (lf 47830836371475) (lf 100067638165556) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581121) (lf 7231871352502177021966) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3408175)) (node (node (lf 8412526040113556504708) (lf 138554572243056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747592) (lf 127554489745446) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 110016824868412175078228012) (lf 3482023))) (node (node (node (lf 2483200005) (lf 1116982328389730334) (lf 2483200005) (lf 2483200005)) (node (lf 1974417) (lf 9150485879449511854132) (lf 1974417) (lf 1974417)) (lf 16309199059) (lf 134705544077493)) (node (node (lf 918828891648401540) (lf 954842291477528592) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515701) (lf 9002839845076273135624) (lf 1515701) (lf 1515701)) (lf 1135030266232471756) (lf 3219847)) (node (node (lf 118208171532435) (lf 117659958689846) (lf 118208171532435) (lf 118208171532435)) (node (lf 1728707) (lf 8560181040999756775438) (lf 1728707) (lf 1728707)) (lf 1892455) (lf 3408193)) (node (node (lf 1908903) (lf 9297969747952281223198) (lf 1908903) (lf 1908903)) (node (lf 100344827939109294114947084) (lf 108864805060676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9298240007368016167116) (lf 3441021))) (node (node (node (lf 4764803079) (lf 98965710602256) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864341) (lf 954863182198456374) (lf 64325255864341) (lf 64325255864341)) (lf 990909030104334484) (lf 136905775440087)) (node (node (lf 1187857) (lf 10603839518) (lf 1187857) (lf 1187857)) (node (lf 1564843) (lf 78074720927756) (lf 1564843) (lf 1564843)) (lf 1585320401457348688) (lf 3375377)) (node (node (lf 1288081172555022350) (lf 116561655005256) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 47834058006599) (lf 1212436) (lf 47834058006599) (lf 47834058006599)) (lf 15503777959) (lf 3457359)) (node (node (lf 11745452171) (lf 9298113863140357341214) (lf 11745452171) (lf 11745452171)) (node (lf 8707800064226900869260) (lf 1622086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946281) (lf 11677491246))) (node (node (node (lf 1188989884648439812) (lf 7822131135164449013776) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 34638441930791) (lf 9150539933640156676168) (lf 34638441930791) (lf 34638441930791)) (lf 135804116066455) (lf 1693419988264484920)) (node (node (lf 12013723795) (lf 123156845821996) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 6051207674188580175886) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 3522847)) (node (node (lf 319523) (lf 16107044942) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 8781541974282720559126) (lf 57729796874309) (lf 57729796874309)) (lf 16712081641) (lf 3473761)) (node (node (lf 61026049777679) (lf 9150395804158429397038) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 135255768875116) (lf 62128917192783) (lf 62128917192783)) (lf 7852679251) (lf 13691805772)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (node (lf 1581231) (lf 9150548926545760272430) (lf 1581231) (lf 1581231)) (lf 132505178546321) (lf 139104664576213)) (node (node (lf 24740152582149) (lf 819734302253563920) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524816023605) (lf 9298239993616737894484) (lf 66524816023605) (lf 66524816023605)) (lf 6510321749) (lf 139104060407996)) (node (node (lf 47832446984199) (lf 12080234548) (lf 47832446984199) (lf 47832446984199)) (node (lf 175926223028284) (lf 91268994875406) (lf 175926223028284) (lf 175926223028284)) (lf 6778560549) (lf 3424565)) (node (node (lf 10847144912192639614982) (lf 774706002561171486) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7181295691) (lf 7674728341350577111096) (lf 7181295691) (lf 7181295691)) (lf 139104127639757) (lf 3342709))) (node (node (node (lf 13221568645) (lf 1008913530592428078) (lf 13221568645) (lf 13221568645)) (node (lf 3691405331) (lf 1135006070466002996) (lf 3691405331) (lf 3691405331)) (lf 8929188018558074372242) (lf 9150688575524852891828)) (node (node (lf 43432789811215) (lf 8855391997673941401616) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711688377) (lf 107761266884616) (lf 16711688377) (lf 16711688377)) (lf 6376054863) (lf 3350935)) (node (node (lf 7896026205551422750854) (lf 138550679928886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926681115943859833552900) (lf 9002947934765865107470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449927719) (lf 3522881)) (node (node (lf 15637717129) (lf 864777995108745246) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 114362363281476) (lf 112713566560397) (lf 112713566560397)) (lf 9298226494919463764140) (lf 3383707))) (node (node (node (lf 9597689991) (lf 112159850332176) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 9298276005921082507318) (lf 134702322573477) (lf 134702322573477)) (lf 1098999269653250196) (lf 16577880247)) (node (node (lf 1225023080250851340) (lf 131951999451166) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 4362575925) (lf 101164465455116) (lf 4362575925) (lf 4362575925)) (lf 15101305041) (lf 3522833)) (node (node (lf 10671546511) (lf 136352864600136) (lf 10671546511) (lf 10671546511)) (node (lf 1035945575462789314) (lf 7305658333195195957270) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 66528037642313) (lf 3424597)) (node (node (lf 1417261) (lf 9298275992726942973982) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 130855843250256) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1657386792527921232) (lf 12215148598))) (node (node (node (lf 13490004103) (lf 6641602564839673528336) (lf 13490004103) (lf 13490004103)) (node (lf 65424633159703) (lf 1080976068271784012) (lf 65424633159703) (lf 65424633159703)) (lf 1108003719927611542) (lf 136905708437736)) (node (node (lf 46732801122323) (lf 98967723868206) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228309039) (lf 7674521152677973508110) (lf 4228309039) (lf 4228309039)) (lf 1892547) (lf 3260709)) (node (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 12101532530700077023300) (lf 135249997512726) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1925227) (lf 3195235)) (node (node (lf 11142328850567594819598) (lf 7896026214343152943150) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 2015350) (lf 62127843418185) (lf 62127843418185)) (lf 16577880275) (lf 14228414548))))) (node (node (node (node (node (lf 286727) (lf 14362001475) (lf 286727) (lf 286727)) (node (lf 16040452263) (lf 7896071250339426730030) (lf 16040452263) (lf 16040452263)) (lf 62128917192777) (lf 68727329415253)) (node (node (lf 13490069641) (lf 7084333429808762830864) (lf 13490069641) (lf 13490069641)) (node (lf 135801968320663) (lf 1080980466318344270) (lf 135801968320663) (lf 135801968320663)) (lf 778315) (lf 136905574121656)) (node (node (lf 12147925125) (lf 11677581358) (lf 12147925125) (lf 12147925125)) (node (lf 1581247) (lf 9076473702282449567758) (lf 1581247) (lf 1581247)) (lf 1990851) (lf 3260711)) (node (node (lf 10773348927598900822020) (lf 131955757547606) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 1343524) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 783715955963707422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1581229) (lf 7822239241346715402292) (lf 1581229) (lf 1581229)) (lf 1080987069898653840) (lf 139104933028021)) (node (node (lf 112709673787531) (lf 900799095546380304) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416639157) (lf 9002650693891923230728) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 16510730430)) (node (node (lf 14429642899) (lf 136351522422836) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 101164599672846) (lf 565315) (lf 565315)) (lf 16443613413) (lf 3211577)) (node (node (lf 15503646887) (lf 7895990176750040891422) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 127555697705016) (lf 1679437) (lf 1679437)) (lf 132507057823917) (lf 3506553))) (node (node (node (lf 13221666949) (lf 123156241842254) (lf 13221666949) (lf 13221666949)) (node (lf 16308953267) (lf 7379562420672666271798) (lf 16308953267) (lf 16308953267)) (lf 134704470319301) (lf 13798705064518622167094)) (node (node (lf 96217938911371) (lf 94568603549726) (lf 96217938911371) (lf 96217938911371)) (node (lf 516147) (lf 114358336749576) (lf 516147) (lf 516147)) (lf 1827031) (lf 3547567)) (node (node (lf 1220745) (lf 117660629778496) (lf 1220745) (lf 1220745)) (node (lf 117111747289221) (lf 129751902421006) (lf 117111747289221) (lf 117111747289221)) (lf 15638257863) (lf 3211591)) (node (node (lf 3154485291) (lf 963857187447881758) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301325) (lf 127556503011396) (lf 121510062301325) (lf 121510062301325)) (lf 16175194347) (lf 10940039198))) (node (node (node (lf 13355835527) (lf 131951059927056) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424759972) (lf 963875879145553984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12618104422856248672278) (lf 9150697582724241866934)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (node (lf 8389107757) (lf 127552744914956) (lf 8389107757) (lf 8389107757)) (lf 942183) (lf 3277079)) (node (node (lf 1581215) (lf 123158993305676) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 101165136543766) (lf 1646665) (lf 1646665)) (lf 136905372803301) (lf 3391835)) (node (node (lf 15906218149) (lf 810742496161595436) (lf 15906218149) (lf 15906218149)) (node (lf 44535523156041) (lf 9003083079038570184784) (lf 44535523156041) (lf 44535523156041)) (lf 16175194345) (lf 12885450816)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 954858784151945262) (lf 131403384971407) (lf 131403384971407)) (lf 123709085556937) (lf 68727329169461)) (node (node (lf 13624254603) (lf 9297942718657935556624) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 1135030259721961550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810643) (lf 1711436585126035516)) (node (node (lf 954862087049461892) (lf 131953073193006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819226783) (lf 90169483231246) (lf 12819226783) (lf 12819226783)) (lf 7315726437) (lf 3506477)) (node (node (lf 15369412773) (lf 136354475212896) (lf 15369412773) (lf 15369412773)) (node (lf 1044949476249747652) (lf 108862791794726) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 4630585349) (lf 1008895937332641822) (lf 4630585349) (lf 4630585349)) (node (lf 16174653585) (lf 9298023803242437673012) (lf 16174653585) (lf 16174653585)) (lf 5839167571) (lf 139104664461525)) (node (node (lf 774698310208405636) (lf 8855355968876922372112) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16711622839) (lf 9002758780282980319240) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 135255903944894)) (node (node (lf 12282159239) (lf 112162400469046) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 107761669537806) (lf 1614019) (lf 1614019)) (lf 16443547813) (lf 3506491)) (node (node (lf 11208532105) (lf 9297942726354516951070) (lf 11208532105) (lf 11208532105)) (node (lf 59928820162573) (lf 9076897063737167347768) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590573) (lf 3375485))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 7822338321638029361206) (lf 64324987412517) (lf 64324987412517)) (lf 121510330671253) (lf 16712130791)) (node (node (lf 783705509597364358) (lf 105563719991326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1548467) (lf 127552476479496) (lf 1548467) (lf 1548467)) (lf 1585320401457348688) (lf 3293449)) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 108861583835156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911015) (lf 3490125)) (node (node (lf 11745468587) (lf 1134993975838097438) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 114362497499206) (lf 130305886822541) (lf 130305886822541)) (lf 16040911023) (lf 11543273516))) (node (node (node (lf 1122313) (lf 6715326490739862650896) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424645268) (lf 9298276011418640646208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 135804116164759) (lf 66528440295481)) (node (node (lf 10109185075051545919507) (lf 11543363628) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 16980091061) (lf 129751768203276) (lf 16980091061) (lf 16980091061)) (lf 1892581) (lf 3440927)) (node (node (lf 1843393) (lf 14227767374) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 108861718052886) (lf 57729796874311) (lf 57729796874311)) (lf 16712016101) (lf 3375457)) (node (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 134155988795496) (lf 53331750412361) (lf 53331750412361)) (lf 16175177937) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (node (lf 12953444525) (lf 1135002771931119662) (lf 12953444525) (lf 12953444525)) (lf 132505178579089) (lf 139104933028083)) (node (node (lf 1155085) (lf 8855247882485865283600) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 9150593983432754987092) (lf 35737953558581) (lf 35737953558581)) (lf 1728715) (lf 139104597410012)) (node (node (lf 47832446984211) (lf 105565196386356) (lf 47832446984211) (lf 47832446984211)) (node (lf 1441187619047702584) (lf 7305658328797149446158) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 3506479)) (node (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (node (lf 1044949476249731208) (lf 134151559610406) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104396091627) (lf 3506545))) (node (node (node (lf 4630683653) (lf 1008900885470511148) (lf 4630683653) (lf 4630683653)) (node (lf 1080969475363537040) (lf 7896125296833490157620) (lf 1080969475363537040) (lf 1080969475363537040)) (lf 14295916691) (lf 9298276040563618513108)) (node (node (lf 1171471) (lf 1080943082922950672) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 101164197019656) (lf 16711622837) (lf 16711622837)) (lf 6510338135) (lf 3285391)) (node (node (lf 100615985488007) (lf 123157516910646) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 8707754993589701623822) (lf 1613893) (lf 1613893)) (lf 7449944167) (lf 3440961)) (node (node (lf 15637733513) (lf 7527091324072197799966) (lf 15637733513) (lf 15637733513)) (node (lf 100344827939109294114897932) (lf 9002902928456405270596) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9298240007368016167084) (lf 3473789))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 1080963973643878454) (lf 64324987297813) (lf 64324987297813)) (lf 1098999269653364884) (lf 136905775440055)) (node (node (lf 9346855575561) (lf 116558836432926) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 9002650696090946486284) (lf 1466539) (lf 1466539)) (lf 193520556818512) (lf 3408145)) (node (node (lf 1288081174635470870) (lf 117661166649416) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98531217821732469624815622) (lf 134150351650836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 3490127)) (node (node (lf 15772016811) (lf 9298122870339612098590) (lf 15772016811) (lf 15772016811)) (node (lf 8707854109071898132620) (lf 130855172161606) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722695761) (lf 12080930868))) (node (node (node (lf 1188989885118226438) (lf 9150296708473952649232) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339772698647) (lf 954875276826361932) (lf 31339772698647) (lf 31339772698647)) (lf 1108007568553951430) (lf 1693419988130267192)) (node (node (lf 14161207443) (lf 131952938975276) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 6789077437138304417806) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3178789)) (node (node (lf 352291) (lf 16643981390) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 9076689879462610255894) (lf 44535120437257) (lf 44535120437257)) (lf 16175145161) (lf 3490145)) (node (node (lf 11142112669538808283150) (lf 7084369475098456277038) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750412305) (lf 1933420) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691) (lf 1335374)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (node (lf 1433745) (lf 8855446057362144362542) (lf 1433745) (lf 1433745)) (lf 132506252353681) (lf 139104664576181)) (node (node (lf 42332338626565) (lf 7822239221555506102288) (lf 42332338626565) (lf 42332338626565)) (node (lf 1405189058262908980) (lf 9298240000213807661152) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 6510321741) (lf 1139544861982818492)) (node (node (lf 10256632915856606773254) (lf 116560312827956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926223028280) (lf 7231952417295469838350) (lf 175926223028280) (lf 175926223028280)) (lf 15906709733) (lf 3359031)) (node (node (lf 12282355879) (lf 9150359766565317345310) (lf 12282355879) (lf 12282355879)) (node (lf 15772262603) (lf 107764488110136) (lf 15772262603) (lf 15772262603)) (lf 139104127639725) (lf 3252619))) (node (node (node (lf 10000375941) (lf 918844286085726280) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 8265096207105371308084) (lf 12282405043) (lf 12282405043)) (lf 1744981) (lf 9298262528114529304756)) (node (node (lf 43433863553039) (lf 9150539902853831098384) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711688377) (lf 108860778528776) (lf 16711688377) (lf 16711688377)) (lf 6376054815) (lf 3416479)) (node (node (lf 1237141) (lf 109964048269376) (lf 1237141) (lf 1237141)) (node (lf 117111747322053) (lf 114358739402766) (lf 117111747322053) (lf 117111747322053)) (lf 7986798631) (lf 3547567)) (node (node (lf 1908921) (lf 7896071241543333707806) (lf 1908921) (lf 1908921)) (node (lf 130305886871693) (lf 127556503011396) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007367613317292) (lf 9663963152))) (node (node (node (lf 10134560903) (lf 9664315408) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 9150485886046581620800) (lf 134702322573461) (lf 134702322573461)) (lf 1761367) (lf 135805995245751)) (node (node (lf 1225023080250851336) (lf 136350046027806) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362575917) (lf 107761535320076) (lf 4362575917) (lf 4362575917)) (lf 123709958095056) (lf 3358995)) (node (node (lf 12819095695) (lf 138551887888456) (lf 12819095695) (lf 12819095695)) (node (lf 963880284776317062) (lf 7674593214670058078230) (lf 963880284776317062) (lf 963880284776317062)) (lf 13282196222757368004680) (lf 3359063)) (node (node (lf 59926403915789) (lf 6715398563727063498796) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364581849158054887438) (lf 134154378182736) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 132507192107241) (lf 12214362166))) (node (node (node (lf 13490004103) (lf 9150359758868735950864) (lf 13490004103) (lf 13490004103)) (node (lf 93696104730989123407855638) (lf 1117004865827618892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108007568553853078) (lf 1121531563521933496)) (node (node (lf 46732801122309) (lf 100067235512366) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228309023) (lf 82472901722126) (lf 4228309023) (lf 4228309023)) (lf 1892515) (lf 3309861)) (node (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 1228822) (lf 114912455614661) (lf 114912455614661)) (lf 16040960235) (lf 3178857)) (node (node (lf 11745452175) (lf 8264961095818015064110) (lf 11745452175) (lf 11745452175)) (lf 44535388905489) (lf 16577880243) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 14362894422) (lf 548871) (lf 548871)) (node (lf 12819226767) (lf 8265042160611307880494) (lf 12819226767) (lf 12819226767)) (lf 53331750363153) (lf 68727597867093)) (node (node (lf 1646729) (lf 783705505234534416) (lf 1646729) (lf 1646729)) (node (lf 7010591510958326464662) (lf 1117009263874179150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 680011) (lf 2072701)) (node (node (lf 14295408773) (lf 116559910174766) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 82472901722126) (lf 12819292335) (lf 12819292335)) (lf 1990819) (lf 3309863)) (node (node (lf 12148121765) (lf 136353804124246) (lf 12148121765) (lf 12148121765)) (node (lf 128107132035269) (lf 107763280150566) (lf 128107132035269) (lf 128107132035269)) (lf 1071986469458493610) (lf 3195245))) (node (node (node (lf 1089541) (lf 810737553727979550) (lf 1089541) (lf 1089541)) (node (lf 1417361) (lf 7379562419573154644020) (lf 1417361) (lf 1417361)) (lf 1080987069898621072) (lf 136905641205973)) (node (node (lf 112711552835723) (lf 8855337954478412857360) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416639157) (lf 78074452492296) (lf 12416639157) (lf 12416639157)) (lf 15101305045) (lf 16510599358)) (node (node (lf 10671546503) (lf 138550545711156) (lf 10671546503) (lf 10671546503)) (node (lf 581699) (lf 7305793436785970806798) (lf 581699) (lf 581699)) (lf 15906676933) (lf 3277113)) (node (node (lf 100617059360903) (lf 8264925058224903012382) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921925) (lf 134152767569976) (lf 44535388921925) (lf 44535388921925)) (lf 139104396091597) (lf 3539321))) (node (node (node (lf 13221798021) (lf 123158389325902) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 864791189248278582) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 117112149942421) (lf 16712130803)) (node (node (lf 96217938911367) (lf 95668115193886) (lf 96217938911367) (lf 96217938911367)) (node (lf 516139) (lf 127552476479496) (lf 516139) (lf 516139)) (lf 14967038111) (lf 3383707)) (node (node (lf 1515669) (lf 123158187999296) (lf 1515669) (lf 1515669)) (node (lf 8412670172896167502018) (lf 130851414065166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638257831) (lf 3293511)) (node (node (lf 3020251147) (lf 1008893184392675358) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 134153572876356) (lf 130306155323533) (lf 130306155323533)) (lf 16175194343) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 136349106503696) (lf 11208417415) (lf 11208417415)) (node (lf 9002857885867424759956) (lf 9150539929242110165056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 103367511432038389123694614) (lf 2039929)) (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (node (lf 12953559221) (lf 129751768203276) (lf 12953559221) (lf 12953559221)) (lf 843843) (lf 3293463)) (node (node (lf 1843359) (lf 131955086458956) (lf 1843359) (lf 1843359)) (node (lf 44535120453701) (lf 7305793441184017317910) (lf 44535120453701) (lf 44535120453701)) (lf 132506789388489) (lf 3490139)) (node (node (lf 12684992653) (lf 9297969755648862617644) (lf 12684992653) (lf 12684992653)) (node (lf 53331750412365) (lf 130855843250256) (lf 53331750412365) (lf 53331750412365)) (lf 16175194321) (lf 13087801408)))) (node (node (node (node (lf 1138821) (lf 15033983072) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 1008901980485697582) (lf 131403384938639) (lf 131403384938639)) (lf 132505178579145) (lf 112434676557187077582258228)) (node (node (lf 11476787339) (lf 7379508356586416799760) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 1117024657037197390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810635) (lf 14020088509751603462204)) (node (node (lf 1237015) (lf 136351119769646) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 9076536752677232869390) (lf 1564847) (lf 1564847)) (lf 7047258181) (lf 3522861)) (node (node (lf 99517413499013) (lf 138553498501216) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 114360350015526) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129722466349) (lf 3408241))) (node (node (node (lf 1409392645) (lf 1008913529518686238) (lf 1409392645) (lf 1409392645)) (node (lf 1581201) (lf 900818886755680308) (lf 1581201) (lf 1581201)) (lf 5704933395) (lf 139104664461493)) (node (node (lf 918813498284261508) (lf 9150503874056812068880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622839) (lf 7305739390291907379208) (lf 16711622839) (lf 16711622839)) (lf 16980353237) (lf 3162371)) (node (node (lf 14429642887) (lf 12214452278) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 7674737325460087685134) (lf 1630403) (lf 1630403)) (lf 15369543845) (lf 3350935)) (node (node (lf 1515687) (lf 7822230222052832739358) (lf 1515687) (lf 1515687)) (node (lf 59928551661581) (lf 134152767569976) (lf 59928551661581) (lf 59928551661581)) (lf 130307497500845) (lf 3391869))) (node (node (node (lf 1543577607) (lf 94567664025616) (lf 1543577607) (lf 1543577607)) (node (lf 31339638464533) (lf 7896125297933001785398) (lf 31339638464533) (lf 31339638464533)) (lf 134704470204565) (lf 16712130775)) (node (node (lf 783713206245908618) (lf 109961766567966) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548459) (lf 129751499767816) (lf 1548459) (lf 1548459)) (lf 1585320401457348688) (lf 3326217)) (node (node (lf 34636696838159) (lf 112163608428616) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670172895966150788) (lf 127553281785876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577781959) (lf 3539277)) (node (node (lf 11611234443) (lf 8855392005370522796062) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 127556637229126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080995317913796782) (lf 13087637548))) (node (node (node (lf 40133315338247) (lf 7084261372214724771856) (lf 40133315338247) (lf 40133315338247)) (node (lf 1499191) (lf 8855355999663247949896) (lf 1499191) (lf 1499191)) (lf 135804653068487) (lf 66528306077753)) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 130851279847436) (lf 16980091053) (lf 16980091053)) (lf 1925349) (lf 3473695)) (node (node (lf 123158188507280) (lf 14362001486) (lf 123158188507280) (lf 123158188507280)) (node (lf 44535120453641) (lf 8560181045397803286550) (lf 44535120453641) (lf 44535120453641)) (lf 15638241481) (lf 3408225)) (node (node (lf 8707709974640019669132) (lf 8855446056262632734764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 135255500439656) (lf 62127843434569) (lf 62127843434569)) (lf 16175145169) (lf 13691543628)))) (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (node (lf 11745468561) (lf 9150539919346505515054) (lf 11745468561) (lf 11745468561)) (lf 132506252353737) (lf 136905641320661)) (node (node (lf 24740152582155) (lf 9150395787665754980368) (lf 24740152582155) (lf 24740152582155)) (node (lf 66524279136309) (lf 9298167936022699835476) (lf 66524279136309) (lf 66524279136309)) (lf 122060556353738) (lf 139104597409980)) (node (node (lf 47830836371463) (lf 109963242962996) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 7674593210272011567118) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 3522863)) (node (node (lf 56628540203047) (lf 6715389548831227346974) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 1359910) (lf 1663051) (lf 1663051)) (lf 132507057873101) (lf 3195253))) (node (node (node (lf 4630814725) (lf 1008913530458210348) (lf 4630814725) (lf 4630814725)) (node (lf 1466419) (lf 954862082686828596) (lf 1466419) (lf 1466419)) (lf 16309215443) (lf 9298276040563618513076)) (node (node (lf 17043571204103) (lf 1116971880478785552) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622837) (lf 107761266884616) (lf 16711622837) (lf 16711622837)) (lf 6510338127) (lf 3293443)) (node (node (lf 118208171532423) (lf 131953610063926) (lf 118208171532423) (lf 118208171532423)) (node (lf 46734412161093) (lf 9076689875064563744782) (lf 46734412161093) (lf 46734412161093)) (lf 7047274567) (lf 3473729)) (node (node (lf 1351817) (lf 9150404802561591132190) (lf 1351817) (lf 1351817)) (node (lf 114912724082885) (lf 114362363281476) (lf 114912724082885) (lf 114912724082885)) (lf 8855504637150434525356) (lf 3506557))) (node (node (node (lf 2617434119) (lf 105562780467216) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593337364) (lf 1116992771199713334) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1098995421161226388) (lf 136905775308983)) (node (node (lf 44531361898505) (lf 117658348077086) (lf 44531361898505) (lf 44531361898505)) (node (lf 104466222563498) (lf 78074720927756) (lf 104466222563498) (lf 104466222563498)) (lf 193520556802128) (lf 3457297)) (node (node (lf 1288081174635470862) (lf 123158724870216) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 127008023060679) (lf 7305649325995941199894) (lf 127008023060679) (lf 127008023060679)) (lf 66528037642343) (lf 3539279)) (node (node (lf 15771984011) (lf 8855446048566051340318) (lf 15771984011) (lf 15771984011)) (node (lf 8707854107422429315212) (lf 127557308317776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657386792662171728) (lf 12080144436))) (node (node (node (lf 1188989885118226436) (lf 9297870661063897497616) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 65424767508519) (lf 963882476215320652) (lf 65424767508519) (lf 65424767508519)) (lf 999917328870719638) (lf 136905775554793)) (node (node (lf 945853788350218387) (lf 136350985551916) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362592303) (lf 7231799294908138962958) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3195173)) (node (node (lf 1351843) (lf 16912449614) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 127553416003606) (lf 57729259970569) (lf 57729259970569)) (lf 16712016073) (lf 3514795)) (node (node (lf 11142328842320922066958) (lf 7379517380278345973806) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434513) (lf 135256305746036) (lf 62127843434513) (lf 62127843434513)) (lf 16443662547) (lf 639043)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (node (lf 1974447) (lf 9298167915131978907694) (lf 1974447) (lf 1974447)) (lf 1080987069898653896) (lf 134706483601589)) (node (node (lf 42334217707533) (lf 7527136352371890192400) (lf 42334217707533) (lf 42334217707533)) (node (lf 1405189058732695606) (lf 9298276029010826690656) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 8389402717) (lf 16577847519)) (node (node (lf 10256777044238822162438) (lf 117659824472116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223011896) (lf 7305739393590442262542) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645) (lf 3424567)) (node (node (lf 11745419399) (lf 9297933719155262193694) (lf 11745419399) (lf 11745419399)) (node (lf 13758980235) (lf 108863999754296) (lf 13758980235) (lf 13758980235)) (lf 130307900154029) (lf 3309943))) (node (node (node (lf 11074117765) (lf 1008916278633300040) (lf 11074117765) (lf 11074117765)) (node (lf 12148170899) (lf 9150593965840568942644) (lf 12148170899) (lf 12148170899)) (lf 64327135043605) (lf 9298276040562678857908)) (node (node (lf 25840603750411) (lf 9298113855443775946768) (lf 25840603750411) (lf 25840603750411)) (node (lf 2039993) (lf 9002902895471056437256) (lf 2039993) (lf 2039993)) (lf 6375989279) (lf 3449251)) (node (node (lf 10134659209) (lf 112163071557696) (lf 10134659209) (lf 10134659209)) (node (lf 125907840344261) (lf 127552879132686) (lf 125907840344261) (lf 125907840344261)) (lf 6912794663) (lf 3195205)) (node (node (lf 1908873) (lf 7896125284738862252062) (lf 1908873) (lf 1908873)) (node (lf 121510062301381) (lf 129755526299716) (lf 121510062301381) (lf 121510062301381)) (lf 1957999) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025301) (lf 918839882334961728) (lf 134702591025301) (lf 134702591025301)) (lf 65426780905495) (lf 16577781975)) (node (node (lf 1225023080250834952) (lf 138549069316126) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8389140541) (lf 108861046964236) (lf 8389140541) (lf 8389140541)) (lf 843877) (lf 3195157)) (node (node (lf 14966579343) (lf 13690847308) (lf 14966579343) (lf 14966579343)) (node (lf 1035937878814244998) (lf 91269531746326) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132506789404873) (lf 3424599)) (node (node (lf 11068532865973856059428) (lf 7895990184446622285868) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929465358) (lf 1704016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192107217) (lf 13087719478))) (node (node (node (lf 1122437) (lf 9297933711458680799248) (lf 1122437) (lf 1122437)) (node (lf 135802102669491) (lf 8855446073854818779212) (lf 135802102669491) (lf 135802102669491)) (lf 778333) (lf 136905708437688)) (node (node (lf 10182981059645083369476) (lf 105564793733166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243487) (lf 8559964868217642598414) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3326245)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 108862657576996) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091) (lf 3211625)) (node (node (lf 16040452267) (lf 9150404811357684154414) (lf 16040452267) (lf 16040452267)) (lf 62128917192781) (lf 16309182643) (lf 14228676692))))) (node (node (node (node (node (lf 548883) (lf 15033172003) (lf 548883) (lf 548883)) (node (lf 16040452239) (lf 7822338317239982850094) (lf 16040452239) (lf 16040452239)) (lf 62127843385361) (lf 68727597867061)) (node (node (lf 2885787659) (lf 7895990169053459496976) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925158) (lf 1080981565829988430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1558297154291384394) (lf 1711436585663037500)) (node (node (lf 14295670933) (lf 117659421818926) (lf 14295670933) (lf 14295670933)) (node (lf 12819292319) (lf 6789140487533087719438) (lf 12819292319) (lf 12819292319)) (lf 8929278100447367282850) (lf 3391789)) (node (node (lf 15369347237) (lf 138552827412566) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 7674737338654227218470) (lf 114912455598217) (lf 114912455598217)) (lf 1941613) (lf 3244397))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 872488965) (lf 872488965)) (node (lf 1974445) (lf 7822284277342989189172) (lf 1974445) (lf 1974445)) (lf 8855446076609772716176) (lf 136905641205941)) (node (node (lf 112709673787525) (lf 9150485859658302554128) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953526455) (lf 9002686722688942260232) (lf 12953526455) (lf 12953526455)) (lf 15101305037) (lf 15973728446)) (node (node (lf 12282224791) (lf 105565330604086) (lf 12282224791) (lf 12282224791)) (node (lf 614467) (lf 107761669537806) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 8855220868584682405918) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 135252279214136) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 1080987066810892384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 9150449851752004452406) (lf 1482805) (lf 1482805)) (lf 134704470319253) (lf 136905775538391)) (node (node (lf 6420178585566483398790) (lf 98966650126366) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1414164371881738282) (lf 134149546344456) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1826975) (lf 3178761)) (node (node (lf 1515657) (lf 131954281152576) (lf 1515657) (lf 1515657)) (node (lf 7822338331541218279556) (lf 135249460641806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577847527) (lf 3457353)) (node (node (lf 3154468875) (lf 1080950779504345118) (lf 3154468875) (lf 3154468875)) (node (lf 130306960629957) (lf 114362497499206) (lf 130306960629957) (lf 130306960629957)) (lf 16175194287) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 138548129792016) (lf 13355901063) (lf 13355901063)) (node (lf 9002839869819446395028) (lf 9298113881832055013440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 135804116164807) (lf 66528440393833)) (node (node (lf 1712273) (lf 109962706092076) (lf 1712273) (lf 1712273)) (node (lf 16980123837) (lf 1146892) (lf 16980123837) (lf 16980123837)) (lf 942147) (lf 3359007)) (node (node (lf 1581201) (lf 136353133035596) (lf 1581201) (lf 1581201)) (node (lf 57729259987013) (lf 107762206408726) (lf 57729259987013) (lf 57729259987013)) (lf 16175145189) (lf 3539291)) (node (node (lf 15906349229) (lf 8265060173910305767468) (lf 15906349229) (lf 15906349229)) (node (lf 62127843434573) (lf 134154378182736) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 13423108168)))) (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 1080959575597367342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 114912724066449) (lf 112434528969722038816768052)) (node (node (lf 13624270987) (lf 810727102998806544) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 1135039055815114830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827027) (lf 139104664527069)) (node (node (lf 30238650327059) (lf 138550143057966) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564831) (lf 90169483231246) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 3359023)) (node (node (lf 125906229502117) (lf 136355548954736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 114360350015526) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 68726792233005) (lf 3457393))) (node (node (node (lf 2483134469) (lf 1080953531370700830) (lf 2483134469) (lf 2483134469)) (node (lf 1974465) (lf 7822320306140008218676) (lf 1974465) (lf 1974465)) (lf 14430150867) (lf 139104664330421)) (node (node (lf 918828891648401546) (lf 9298077826646756917264) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953526453) (lf 7674674271766769500168) (lf 12953526453) (lf 12953526453)) (lf 16980353229) (lf 3195139)) (node (node (lf 14429905047) (lf 116560447045686) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 108861181181966) (lf 1663171) (lf 1663171)) (lf 9003074085041038983332) (lf 3375425)) (node (node (lf 1368201) (lf 9150395795362336374814) (lf 1368201) (lf 1368201)) (node (lf 100344827885064449117683724) (lf 135252279214136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127393965) (lf 3416479))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864357) (lf 9298077847537477845046) (lf 64325255864357) (lf 64325255864357)) (lf 1098999269653364932) (lf 16712130743)) (node (node (lf 783713206245908614) (lf 112160789856286) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1564851) (lf 130851011411976) (lf 1564851) (lf 1564851)) (lf 193520556818524) (lf 3195149)) (node (node (lf 1288063580368977934) (lf 13422411848) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630279) (lf 134150351650836) (lf 1630279) (lf 1630279)) (lf 16577781927) (lf 3359055)) (node (node (lf 15772000427) (lf 9150539910550412492830) (lf 15772000427) (lf 15772000427)) (node (lf 8117504253868195217548) (lf 134153707094086) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974385) (lf 11678277678))) (node (node (node (lf 1188959098322862084) (lf 711647911196475408) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339772796967) (lf 1080973869248528456) (lf 31339772796967) (lf 31339772796967)) (lf 122609976533143) (lf 1693419988264583224)) (node (node (lf 14161191059) (lf 117659287601196) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671898681516) (lf 81373390077966) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1990885) (lf 3490079)) (node (node (lf 303139) (lf 15033172046) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 8707754997987748134934) (lf 57729259986953) (lf 57729259986953)) (lf 136905372803273) (lf 3440993)) (node (node (lf 1433647) (lf 9298167914032467279916) (lf 1433647) (lf 1433647)) (node (lf 44535523123217) (lf 1900648) (lf 44535523123217) (lf 44535523123217)) (lf 1085498367919587536) (lf 13690830915)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (node (lf 16174669997) (lf 8265105211006091182126) (lf 16174669997) (lf 16174669997)) (lf 123709085524113) (lf 136905641320629)) (node (node (lf 42332338626571) (lf 9297969740255699828752) (lf 42332338626571) (lf 42332338626571)) (node (lf 66524816023607) (lf 9150666041026793046100) (lf 66524816023607) (lf 66524816023607)) (lf 1810525) (lf 139104597278908)) (node (node (lf 47832447049751) (lf 112162266251316) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 91268994875406) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564517) (lf 3391797)) (node (node (lf 10847144907794593103878) (lf 7527046288075924013086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302231115) (lf 130853024677926) (lf 5302231115) (lf 5302231115)) (lf 132507057873069) (lf 3277173))) (node (node (node (lf 9463472261) (lf 1135001675037114412) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 1116991671688085556) (lf 3691421747) (lf 3691421747)) (lf 14430134419) (lf 9298276040563618382004)) (node (node (lf 25840603766799) (lf 1134986279256702992) (lf 25840603766799) (lf 25840603766799)) (node (lf 1581241) (lf 9002893888271801679880) (lf 1581241) (lf 1581241)) (lf 6510338079) (lf 3326211)) (node (node (lf 118209782210711) (lf 136351656640566) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681079912863791333380) (lf 114358739402766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274535) (lf 3506497)) (node (node (lf 1908901) (lf 9297978755151535980574) (lf 1908901) (lf 1908901)) (node (lf 130305886871749) (lf 9002947964452679057476) (lf 130305886871749) (lf 130305886871749)) (lf 9298240007368015970476) (lf 3539325))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 1135007169977630774) (lf 99517816152213) (lf 99517816152213)) (lf 9003002017000365523092) (lf 16577880279)) (node (node (lf 44531361882121) (lf 123155906297886) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 7674674273965792755724) (lf 1548349) (lf 1548349)) (lf 15101321425) (lf 3490065)) (node (node (lf 10551960982613777367054) (lf 131954818023496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 118210990497927) (lf 8707601875600417259542) (lf 118210990497927) (lf 118210990497927)) (lf 66528037642341) (lf 3391829)) (node (node (lf 8633859947400709554314) (lf 9150666011339979096094) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 129756331606096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792662138960) (lf 13087703092))) (node (node (node (lf 1122439) (lf 6420241635954756255760) (lf 1122439) (lf 1122439)) (node (lf 65424767508503) (lf 1008918473160114252) (lf 65424767508503) (lf 65424767508503)) (lf 1108007568553951382) (lf 136905775456441)) (node (node (lf 1220629) (lf 138550008840236) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 7305586271203111387150) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3227941)) (node (node (lf 1368227) (lf 117661971955796) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 134150485868566) (lf 57729796874249) (lf 57729796874249)) (lf 9150666052579048063176) (lf 3539297)) (node (node (lf 11142328850567594852366) (lf 819750794927980590) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395977) (lf 1998964) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515) (lf 1597518)))) (node (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (node (lf 16174817455) (lf 7379517383576880857140) (lf 16174817455) (lf 16174817455)) (lf 1008921229187940496) (lf 139104933028069)) (node (node (lf 42334217674757) (lf 864770298527350800) (lf 42334217674757) (lf 42334217674757)) (node (lf 1405189058732695604) (lf 9298276037806919712880) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 6241820749) (lf 16577847487)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 7674674275065304383502) (lf 1581247) (lf 1581247)) (lf 15638241477) (lf 3522871)) (node (node (lf 15503581351) (lf 6715398556030482104350) (lf 15503581351) (lf 15503581351)) (node (lf 15772246155) (lf 114361557975096) (lf 15772246155) (lf 15772246155)) (lf 139104396091621) (lf 3424633))) (node (node (node (lf 13221601413) (lf 1008918477656555596) (lf 13221601413) (lf 13221601413)) (node (lf 16308936883) (lf 9298167918430513791028) (lf 16308936883) (lf 16308936883)) (lf 12544308438262509879364) (lf 2023543)) (node (node (lf 25840603750407) (lf 9150666003643397701648) (lf 25840603750407) (lf 25840603750407)) (node (lf 516157) (lf 114358336749576) (lf 516157) (lf 516157)) (lf 15101321431) (lf 3482023)) (node (node (lf 1237129) (lf 12885540928) (lf 1237129) (lf 1237129)) (node (lf 125908377215173) (lf 1163278) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463) (lf 3293509)) (node (node (lf 1044936279761125512) (lf 9298077834343338311710) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130306155323589) (lf 134153572876356) (lf 130306155323589) (lf 130306155323589)) (lf 62129856929839) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 10134610055) (lf 10134610055)) (node (lf 134702322458773) (lf 7822338327135587500096) (lf 134702322458773) (lf 134702322458773)) (lf 12618104422856248672326) (lf 16577781943)) (node (node (lf 79724190736521) (lf 95669054717996) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094074925) (lf 114358605185036) (lf 4094074925) (lf 4094074925)) (lf 942181) (lf 3277077)) (node (node (lf 999903581552427150) (lf 116561923440716) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8486466154191170060422) (lf 91269531746326) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175145191) (lf 3490135)) (node (node (lf 11068532865973856059404) (lf 8264925065921484406828) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100949364644900102929432590) (lf 127557308317776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16175194349) (lf 12885426211))) (node (node (node (lf 13490004101) (lf 6641611572038928285712) (lf 13490004101) (lf 13490004101)) (node (lf 135802505339063) (lf 9298167931624653324364) (lf 135802505339063) (lf 135802505339063)) (lf 761939) (lf 1121531563521933496)) (node (node (lf 12147925139) (lf 109962840309806) (lf 12147925139) (lf 12147925139)) (node (lf 12953575607) (lf 8707538820807587446798) (lf 12953575607) (lf 12953575607)) (lf 1925315) (lf 3162407)) (node (node (lf 10773348927599370608674) (lf 138552693194836) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107132035271) (lf 114360215797796) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059) (lf 3260777)) (node (node (lf 12819226791) (lf 864786791201767470) (lf 12819226791) (lf 12819226791)) (lf 53331750395921) (lf 1108019665060905138) (lf 14362001443))))))
set_option maxRecDepth 524288 in
private def p23495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10bc0854449840a0134025820115f50816102804f00a22bdc5c544438886112424a4b15899205b2585c4d708492bde1028b5f009203440ac8201019d0d6e00e80c8840b0d6c06b804f040a2e3257ac4ab07a508161ad804f00962c5c068804902b2032400f800d16260814585814106b60cb403581bf0432084457a8af7025e0d84275854d03220a1e11d828695ef0344024815901920074625813908de31c257ac4d902d914c616e831886b70d6c2a8853095df3094391435b86b6035c0258049188e3132298c32d009204bc1b0435b8aa214c4068835b170d14c62a8832d009214c41b0454592ce027447a453181a20d6c0248531025e3132298c1ff00da012c0978211035a04ec577809d11c50d6e1008b1284db1e2439241ff84da035c036804d009e01440258049000600040ff835b15ea2da457b8b6516b208040bb81a709d613d4298854f0a8a06a40d68b7316da2d545b0850f0cd6156c3be86b10dea06040ec81db162a2dba57ac26d009a013c025804915ea2d6c63a8c4c95eb09b457a8b09809e01345ae4af5809a012c0248551189a2dc457a435b81ae01441ad8bc706b62c245924b31865605d40228022964b013c0288b88963b17ac2114b11885e1252584c35b03fe09b403680d100a2012c0248003000205dc58881a709d613d4298854f0a8a2c4c5928b35166206a40d68b09163a143c335855b0efa1ac437a818103b2076c5998b15877e17ac2da4b1186b608045af435b83fe09b406b80d1009e012c0248b85189a0d6c5898b1486b709b462680d116262c441bd832d18de0d6c27584f508de11a46208495076a0e840068348988313641de841e970b31040ff80d7009e2e145c64c7986fa1bf2639c525078e0d325c2c0d1009e012c58b832d04da01240ac80c91896003400e813908de11a45c2837b18de13ac1a483bd0929310606b804b1882311e1008b368dbb1ea436e4c418aa207fc1008b8780960124637837b164d2dc61bd8c6e965b14b402283488e7f1da439f41ff83fe09b4036804d009e01440248b2d18822d640bb81a70a9e152c2a281a9035a2dcc5b88b6d16aa2e1c5b04c4184da07fc596804d009e01246268b5c965b03445968b1316bd30963d486f4970f19ac35c4b5f80a2012c5974b2d80923134068804f00962c5c589c15901992c2e1bf86fd8a8631ba35cc5330a1a000c0008c470ab602743c181810d531ae437e41ff81a2309435481ff02ca31ca354c0d7009e014402586a916162cb41008b8696170124637855117191aa619980d7009e01ac1c981b1171907fe0ff804b009a2c14026804f04022d7a0ffcc2501a231e426c84d703fe087421041ff8666013c028804b00d607fc1c786a903622c4a354c04f00a208045c541ff84da012419681ff02720d8400e80f309ea0e8424a41ff8092013c068826d18f6012c2388b1703fe080c3544aef83522c845778c41161531ee0648c4b003a31c409c4c7981a231ce10e84229897023c0644c258666035c026804f00a2012c0358049184a31cc63a81590252312c5968c77865a0d6a63acaf904022d6a625c1590252312c58a4c7382ca0344639821d084931ce199804d009e01ac0248c7316ba0c2c100815f098a312a639c333009e012c035804902b204a458b8c4b833e06c4629838e984b086419980d700da0344049804b0092312c63284a7184a0f3c1ce80c9166d3096205893b05b63092637c32d06b9312e19980d700da0344049804f009601ac0248c6f18e6312c2058393073a03240d88b1498e708444734c7188d21252637c21918cb03440b64c5d865a3192620c24d18811b9e62e86e698db0f64635c6bf0dd91b1636286e698d312042684af584022bd2633c1a70a96153c3554c658aa20d72631c177034d318626186aa98bf0594465474f8e9e31763dc876a98b70404082802298b313f431a4c578956114262ac54d18a70cb41b04c5198861342627c32d0aa20d82626c1770aa2069a625c4a708160f3a624c5870ba9311e299873c8a231434288479b8f721d3a36fc7890dbd1e1e3cd8786988b17cc319475b89520bac34c47518f721d6a35fc6bf0ea11c1e3d787068d8b1b143b584d09887303c3b6475f8eea1d7a3aec6bd0eb9310600280030002146419b81830e7e1da437d45118a22176261fc2b9187b15d4340473d800a000428683370ab61cf43d4877c9877181c17086888e331c643d087b0987315042bb478f8d7e1e3a61bc17902f60b5261ac39d092930ce17685af0d3530c61798c20985f1afc36a80d8985b1e3418a46d78e6e0364360c6c10dad30ae39887178f5e1c5a614c32f06621252613c42b0881309642b894f180a2332611c2dd12b5301605c84bd18191eb60e582e905a91e3660787308d770b8c2c585d50f161e3436286bb0e9e1eb4345847d180927d617a82f313e9308611b827a983f14a41a54c1d8de6306e3d386fe819b033400a80ce98331cbc18a4739862a1b0e36187388e2b1b0c38a4c1783ee1e2c387c7b90e1d30562178452982706240df4c118baa1a2c3c68c0f8f5e1eb2606c2f70632302e0aa8c098e5e301e3dc86e68ddf1dd43774c0589020f72601c4b5096e2722600c4ff09fa13b42218439001e0d325ffc3f1063b12d4268431b863a0afc18d4bfd896e0bdc0a94bfb8b82175a26ac39b0799134e26a847d09a5) (q (ReplayFast.packedGroup 6 0x17463b4775898e057a37fc39d01210d7e2a4835e88f711ec37f47738d0617cc34047698a4a0d223b3c48f08a515462a8835e80a30dbc028470985c61c223b2c17718cd1d8e1958ca889c30154270475386561e021c1c057070519a6333866886731dfc1d9417f82d6317a0b7c16f02fd060e0b7818286470c8c19c473b852630c21a9c32506a5065e0b881968e3f1cec38f46f18e761bc236cc73b0db11ca63ba87288e971dd43b947498eea1d4a396c7750e951ade39686b68d9b1cb436646b58ed21ad2372c7690dc91d1e3c887468dab1e4436a46db8f5e1b6a356c7af0d591cae3d7874881d71ee4075471b8f721c6a367c7a90d9d00263d38008890f1d9c24347298eca121a36dc763090d0b1e39582c68d5b1ca416340eb8db603aa004c6ad00111ad635a80088d6f1adc0044c418a920d6237fc0570dfd0a36196828c84d70cb4135451382ea3102017c513005d1ece26087b2960312f4580436186560d82639c32b18e5033e19580ce83af05e40eb43a1865e0e820c8c17503210d1e1958346869b0cac1a6435f865a0d7a122c17b048910e6198843886930cac1a4434586560d12644c54d19112c261848b08989b01a46264b2d86562cb2619c4af186532a61e08348994f10bc2394ca5823e008a36ec6dd01f9328e02e8c6e9943017464fc54918dd32762bd85b0993702340654c998986057264bc5470af6141a64ac43f0eda1d5e3d787569927052c0b6444b82ee06fa222c44b088932460b881f1032d323e0338c52833305c40cc474582e214dc3a24c8d8406069a141c5471905069e03281770506069a645c06318a5313e0348c4e83030604366446788da119a644c32d00ce11c41af411d80aa04725acc4ab08a51e163d4878484eb09d45ac80728e4f1ee439382c68ef3150c3bc45b58a3615ec2ed85b4990f13f42e64c8585d609821c1c2730dfd0d76196854307060d7222cc6550515115622a848b08b10d2e195834a96df13b42e644e189c213743a2c273033101ce0b8807288f711ec3a243b987920ee424a47798a3e3212233c467092913a6322850680eb1ea43bc84e880e714ec5b7400180e6000403a4c8586fa15da641c57b0b9932062ed853f0b9931fe0e982d498fb05c429d827903311bfe0b8853d03311b1e0b8827303321bfc3d386c700e53176021814883c307940f082d488f71da4382447988f2123c23d4c1f80d231723c4c42f08ed1e062f985290a0d1c0e1958c1e80a314d4028878100e21b2e3b486ca851b153402e835e85170a2c167828c8a1f05bc28746e382e214dc02a819886b30cb41ac411d82e203a41398199023a1c0c3c486e284d7018c1ae410983120424133c26b0596099a4f2c129098a11da4f0c9e514560b8c4f049e585ba0b6416d89e498f7122463ac3090d4918f6327806c8c6f0bdc25b8b248b7718f427786368b6f16ec27685b68f670b2435347098946027457e858f03be1ecc3c8870898e3181c3048a668e1b1cec38645358a6a156a623c1c303ed31062968190888b111424a46bb87ea1aea5fac08901552e9e2f9863484ff17cc294863484fb09fc13e82d497170c14142478397162f520edc3f50812100453b41818e5a1e0a017c16f005e076c0c04b8b97b619b45cf4b87986e0b542fd8244834f153c0d34b858196073404481ec96f30cac25284a706991e862c48be08e3b1e8438e4b73886217fa3cac7a90f292dc60bc81cd00452dbe13a819896db00642834b6997ea19b45d34b67864a015c1a947978f121e5a5b2c23b05a919a63348ba2917b05dc2a585068f631ec444b860511211ec6303860911791bd637a87a90d911dee60d877a8eb310fc3d887a10eb12d8e28385f909291e7e3d8866f0d7b1af43cf4b6185ba1a1a19bc323066d2d7e0b7818096bb0b843434b5b8bea1252287c24d0a1e00c40c14b5985361bfc3d3872096af18bc34b4b5582522cd6262815e8163131c18786a6815f02bc00680b096670ffc06c4b2595ee133a58ec4ab06760f3a584c4c30cc21a92580c2fd01820552298c2f50a612bfe31586190a0d2bf6171858f0d152bee16e849d09662be62688af786322bc63b987750e6d1dfe18184c10d4a151c17384a90d3215ec22443b389821aca1d7c3af09020eca39ec49909951c9625686210d351ae6251858918211ace18186a68d63118c3ae86ea8d5f12bc34c44498d2e1a642f985230a0d0d860218346853b1b24102c0090d621aba0ffc06703fd080632286a5091e17fa0ffc32d08e215341b0415d861a1aaa067c51f0689000e102804d000601445b5406d86121a8a001c20501ae0344026804f009601ac024832d00062be45ad8c750aa231340d680cf01960d84006801d15f205740ad806c800708145848205009a012c57d820500060124025804d03fe0344065801d001a033c0ae815b0aa20cb41b081ad189a01ac036c06d029107fe1008203160101b63308af680071544102804d0092112462681b1035a000c196836116ea2d8c335866116f1000e22481ad035206c410281ff00da0344026804b0006000435c8afd15e22bcc299850f0ab61df43bf86b10d661bd43928181053a07640ed8311046617ac57f46b98092112406880cf0aa231bc1bd81a9036208140268b75040a01b4026816516ce14cc068873d0d720e8c1d68b1d16ad2bde14484770476) (ReplayFast.packedGroup 6 0x174005803918a60e426f7c39b073a075a6f6c1d1041d37ae4c58d8f12f127ee17a89fa9bd30ac448f4de7981e347c47849fb85e627ea6f2c23f05a90cfe19f86310a5d378e27784eb0cc537860328764938b271450680b91349377e058816c938b02dc05d89c49bbb0734065405980b22e126edc03f06990f161e284229bb30164163405d87260e2c02e8c528507365414180b09baf0cec1e64dd5811a075a6e9c0b9097a05526e8cd9504a602c26e7c547039e17326e6c4c7061e1aaa6e5c5cb0a0d372632c85069b8f02ec1f480da9a3702741f48d1a9b4f163c6d34dc5839e32d26e1c2f31859370625d81549b7f02e46064dbd8b9232d2384c2dd1a3e1c243db82c51b771b0c18c4db9860e0b526dbc0bb03ed36d608b8db38976054a6d8c493079934ae2c48d2a9b5f0cec08384549b5b08ec09382889b570cf42974da986761152329c6490ca6141a6d3c09d03bd36960fb8da38e1e1cba599c2fd1665355e25a8d569b23126422046c7809e1b1a524c309149135662578d5899eb0ba467a4d1185d6364265dc0351975334602b8cd096d31284688468d85c61a325aecc2d16b915465b486670cd62e920f5c52703d503b612d80ec889b14a4226406980d21542289c0450a25325e18186b3192e1a926d0c49b07fa13426cfc7b70d8614c25c5c19b171531d62608c749b3b129c20884da9b370b6c1894d998476049c1528d93058e08340584d978b8e02c2358c6b102a5334e0aa8cd301b53656263830f0d49127e1cb849f090d34063148d009b27049c18382849b23188c34a4d8f85ba337a6c6c40101b1362e326867c8b5f16bc3574d89861a171c3514d87897a1a9435082f10b7a339c0aa44e98c9613a23bac30f098e02c435285c509d10b1e187877483e70bcc0e18313058e09bc0f941eb807a07ac0c843c7876e0f1c24a415b82b60c340664cc9897a31b40a840ed81da3322226c043089936160058c6e9b07188434b4d8180be04e26bfc13f08ed2d7e01a851916bd2db600d8b6c9afb31443454d798bbe35e26bdc661051d35e62a582031905094e2a385cc81fb145c12980fc9aef30745af4d75807602aa6b9c207019935c605d88d09adb0bdc5808c19980e306208ec53d023935162928039070e35b2640c57b1901316630985fe8d9b31642d9404180823512000c6cd000116e627e85b88003009c0004d6f86560cb41c74d6d877e0d22026c04d00dd32fe65f86fa9ad712dc6a64d6985ee0c5a5abc4ad05d62d5a6b3c107056205222d0c5950b42141a6b2c5250a46113a6b1c4c50caa04dc23b471d862e1c7439941358b021252098c131026a008a6a8c40d0b4a12bc217833b1aa2113c26a8afe9a8b097c6a24d618b3e164c2834d5f8c3618b42834d5d89ee13ac31c4d5b87260e342a18c529ab316941ea4d5781720fcc0aa8d558dce134a6a9c4d301b21b6636c87769aa315741aa838a9a9f124c24884769a9b05546a5c6e7099d2f0e1b9837115952ae65dc8ab906ee2f0a6a4c57d0741351e29185b309fa18ea6a2c52b0321350e1868d418c9a130c3524afd8936314457e4d3f8b4a0f3269ec19b051534be2e38d36949319846974a1f949228c414b8a1e94930a641498a489a7718fc3524cef853233ba69cc4c11a6f0c3435341ad835a083a0bec17d03b934d624e8c3a9a6702745754d3185ce1a62697c12f051134b6171895a8e2b07dc38a83dc9a57128c3454d298bf210e2692cd2503ed349e32786a49a4b1bbc3894d238e1e07da346c58f09461a32690c06b037d347e2518afc9a3b171c31e4d1b872e0ec268cc6230d2d345e31f828e834b06945c54d158b46165c2834d1388021752688c2e10c161a2267cc4a905da130418486990d4a1a9c2cd8cf899fb0bb467e4d0f89220f4a686c78d0d11342e292834a8e531ca43da4d09985a1a22683c1a1050934163c6868a9a07124c1e94d01820e114a38cc2e10e321a2267fc71d0dd533f62548ce899f714a41a44cf98a8e112207ac43301e933de36187a482af12f4060815699eb06141314cf38f1e175a678c42f08e933be304866e99db0e5c1ee4ceb88021ae2517c6050c0e28ba674c5a70d31339e63583dc99cb15341ac47198e320952671cc0f18753386217844e99bf1284302868899bb120c1d84cdb8b1e264238ac7150ea933662a68ca28e5b1cb43da4cd78a4618d427e85b099ab019c63b4b33813a02dc0aa8b3319a71b5437643d79972093c1eb4cd18a7a065a631c06118c500060008070999f13043524ccd80c6327a643c4f7190d332e3978318998714b46614cc98bee0912663c52d008a0d32662c58303ad03be07784388003000c0004cc3808a0d2a660c3b5092903f607e81828ec7147c1c287628f03010c3c04763807e1d8a63cc06918f132e61278cb8997f1b2c0374cbd80ce1bf265dc519066d32ce2a18cb29973145c0c14cb7820e099265ac39b0b092bbe11d828887af2bbc14d40fd87ae03f2659c37f04d532c602a8273033132be2448476995b041c60a46df824603d21aec05d06b90f5e36f86f887a30f4424683d698c708342a58c629957184c2834ca9899e1b6c3b64c678476098262fc24316e51136226834c98630c2416a47b989521a4a3d7c54918a51d1602a87448f53129422847a7911e22d414c889e8f2312ac2288493079d1e0622687028eff))) (q (ReplayFast.packedGroup 6 0x17242458d11056a16ac4fd4a178b960572506c64f18f61a5a141c9e700b203446888a0d050605b2506c9e700b2188c17586970912122c68882b50b3e164c4fdc80d101213a4350867b108e14fc28347758c4e062c13347098a8e2dba12dc0b10b861dd2104c3f51ba602e438541098ab219ca02cc0590212096c4c682a504760bac068816d060a049c6c982d504120b1a12dc10904b6279a2dfc4bb1819096e068816d06120a9411d82eb01a2049c6c982d5058e023412d4109856204221e1cc290891042602c8109131a0c341758c65016236542e5820716aa37e4331823f0c3609920c4c18904cd042608480d10b7e08ca032c3c300ca37322dfc10905620ba402c80d1131a26244c589330b5e0a5c4b1840108462e820e4c1c90b7e07da084c109054a2834084823b0e12279c17580d102da0c2409380b105aa0b1c2e18dd493cf01644c6470985d2042411d80d10e11042650681088d0f1cbc6038dd2833b16943574109931624cc4fd805901a20a5c113831b0e5e1c3c0b680b1061e16f42e185c50bbe04241758695186e20346af4109943a27bc54581c31b6d0166158805880bb0bdc6e9405980ba01640848d9911ad042616e819c80bb285c0688685048e01744aa805905ba279c49982f306321cbc3988735180e1d44607878f131225bc203858b1ba62034404868b0d0e17642ea88d708fa11fc25086010ab216f44bc898b1932373407a8109130218fc1018351058e043423249e793ce23c2617c12d06ae11e25fdc48b09260f5207ac107047a03d250bc059141b03442934a05827e0b1c0b649e7842201624efc4891a1d20b60e782d48e230ba40c7862704c50d7e16e8764867f0494652405993be034402c823284af162c0e181dc80b30164068833f047629244f3405998ca277c0688685048e0174263830f01620164059815f16aa04941af842518c6286c5028a17141a101c1a88bca80b30c3c26380d113be02c403285bd13f61a14123805d05ba016450d8a05080e0c6439a86d50f1e036c2eb806b0aa620b202cc30f098e27ec17489df01a21a14123805d016216f403280590a621cbc39a870f0daa1e3c0fb81c1131225544b782d5080e2fec12b80db0aa6348202cc0d10d0a091c02e89df016201642988731181e0b746df8e0280b30c3c26380650b7a27ec1748d9504a6151c276857b0aee1c445aa818500b206fa4efcccb0b7a277c632823b1b26049c0c982c70166242417a81f91b4614c24efc9df185d343631f8d94985f242466582270b7a27ec298872f0e1e07dc0e188f08e231c4433145638c4e158c34149e787920b7418c89090e5e301c4f3433f85d208ec19f470b985e1bb2360c0d90d821c2a665c0d11bbd318e05d896e81eb047c07a4b6d87de0d441ec49eb862630240a949e791ae20ac4c049df92de02ec484484985fa0552422c23d0f59080e0628202905b06140df482b816e0bf46e0470982da0cfe1848d93024e0b5416381cd04b70184065405d9bd2247c02e825b067e05b4384822713f60b7418c8731181e379c4154711847e17cc16a82650382041c0fb8df30e211c262b786830c4e02c42e1880d10121dd2258c6010d110cfe0b6823b1b260c2409382890cbe0b1c03082270cb205dc2638a49105a032c629801d004202340478089067e262c258870912c610342d083d1196a2112258c9df0a621cc46078de71b1e279c4f5840d16390cfe2b985c3117a062c2ef85e5067e0e2c21c833d09621252422c33d1b91210e3198264907302ec6d2482d8ade193c340482b9bd6258c0838daf067612ac2068c570c02124c343858707991d966038cca8d3b0cec1e845278b8e377a12dc21d00b9076e251858f1a3501766f4891f03b6017412d8dde87930bd417b89a484b7211434e82330d3e0ba429381850a8e0b744fd83190e62303c11f8663010a096c1e4826684b7096c0a4812902d91a76422869f046608ec17485279b9e0b521e4c1071bd5017602e8dde8787069c3b28061058d09662758b6e80bb247c6f481db00b90196631876500ca057a02ec82d046615d434186170d021a7c34e864d0a8e0ba461b82dd0c0218a402e8507107230a429884971a190176174857b039e160416a8df1047a096421c81ed092a0f241e1805c83b7076c6ef419d980a25ba03dc19d00f606fa101c0c3004507f62ba868283b7247c6f481db108a07f44218203031615b46d541fd8d3a076c2e485cb0b7a0844186882b0a0614142f98657040e07f40b68df91bfa057c042826718a6047c0c481b707220e3c01183b507820242101c5270a36080a423c23f0bfd21166ca816c908714ac28e8203840602140df482b8b6620aa41ac5691bf520ce1798318905b15a4313868290570b7441584c7105a20242838835108a30a42c583f5092e3042416c8471092141a415cb6d105a141c00f882b108e20cc42180c90172162c5a141db8b7a08442db842305ba38240ed86b917c2382e2c589e69c1329f438489ec9b7f18043148689094225e2416c82d1b7e12f44224e078d1638166dd87b69c0706141334c998c9a32626f8c42300ba37c41a64dbf85ba21146df882c9c0308f40114dff99e61cd26fec4c7024a057a6fdc6270cfd37e6263813b02bd37de255833b1b62113a692cb0105fa34926fac08f01120f3a6f9cc0f1bd5372632f8dc89be3) (q (ReplayFast.packedGroup 6 0x5c005810a8c2318543084ad7861e2b5a5d6c4ad1bf52d0e5a1815e970f12b457f8696952b146c291867a947f0b746064a3b94762a5451f4a3b8c0e28ea2dfc2dd0b7d2d0e07882d495d72eb46c0477584162e1a140c2b30ee903c614080f086b72bac0698b4285070a0c591419385e6064a09cc05f06b604e26fcc00d1bf13296006800b01912eb600e8017018d2d8e6148b62973316ac30f869497170e3c2124ad7986e385a078c0f1153717ec122424185f62b5a090c121048129fe26287889477181451d4a7d85ce360a4f7c2d904a907160e2809503bd27b616c831893170b74345443f88560cd421f497983860b7c35649338ac21a0212bc6e90e2e0952125cc0f1a55077638386ad04960772124c1c305c61c1c356824904ad20e641c8a7f13de163454d483990721624705483994fa27b22d7c2ed0b5d201e17686130d2d1cee6048e228e3b0bb416a41098212084441c41e583360aa46c941099c9a03440b68839021239340f24709811e04620f2c2271b2a02c42de894505da263402c891f05ae03443848989126633ac1498e2312c61cc46078b6912f207940f381190736094a0c9c2930e39046625583d51ca20f4a084ce4d01a204240b64113803e00640634109975a20e41138e4d00b20c3c403880b123e24244a2898905ea2e2c16c83130e5e1cc439a87330e361c5c36a86bd032624cc11b85af12c61004089898b194a02cc6c680db0136025c0018e5912f2182412a80f902120a72089ce4d00b2247c4a28b8b126626244b1840105b20bd418987350daa1cbc38d870f1016201c18780d11a820af40588d951b0626042de863f0c8a25e439d810d0232044c16380b31b1a036c0fb809b012e0a740e08363066a0b5421382451732003c1a34193928a016448f82d912120bd45c583130e661af4397870f1996262c09382a9032618fc72c8cef12f139662568e4e9caf19043374e55811e0e820c9c2c70166064a727c30f186e393c34c4e53803a005c06541939b9a064c1454cc58c9a1e225d6ce4d01a205b441c82271c9a016448f8909128a26344c482dd05ea0c6439787310e1e1c6c6078b691a5625e44b18bad198a24ca5d6c2270e1326344a28059123e02c46ca8ccb0cb2262c154860705321c245d64cc589560be4263830f016236542de863f0e76043416380b303ee070416a8cc5026a094a728c33b08491c2638486349c9f166c1e14e4d844620e254ac609152917de2fb86348327064c2de81f49c9719843c445fd8bfa10dc1224e49857a1a02723c6211865360e2568d829c8b0e5c1f483dc9c87032c0af4e41806e02b271fc299062d20e641c88f0994b0b1c5aa810d1302190439d49c5810a052236bc6d7063520e64e2883901a232940b646cd85261b326acce3909d132964a28059123e38fc49982f3046e0a4c366872f0e363292009c32b065e004c6ac4e39895e38e271fc0b11c7b081c71dc127058d271610c883991e220e406889c502d938e62d4861f0d252ace1848ab2995712bc35786970b3216a465549c5845e271441cc8f102c6016448f8909128a070c17a8b8b107202c26fdc6210d252e2e14c82931716262a6fcc00b0195366e1838dfa938b235c48489c5038637e25c5cccb126520e64b785bd1072366a120c241171538de17a8d9a9c6b081c1194cc5886610c412246cd85e6366a105c20b198907e629186cc83eb07e416281f48d3b103434e4ca59b2a02c431f8207194a09ea38ec71d0e7538ce31286151b9538c628e863a9c5f18943414db58bc602c267fc2fb1b692c7e275863495af045c25d827b19fe054a308c6250a0d183600f80110159137e30884df0c192abe56b8aaf01a62c7a716c2db03b9372e2e48dca9c570b6c0ef4e29966e2b7c0698abe8027008400980aa9c4f0bac31784ad0d35341e25583d50926115a02ccd0700b137b627c85471bda008a683c2191a0d29f62c78a7c9c4b0d541c84e2385e60c4a710c5210a3a099a27ec4fd09ea198a70fc42f0f4b0cec62b45b38a4616ca38fc71f0f49387621784ab0676113a70dc0b907ea1c2c01ec2fb1ba500ee01d803d04cd38661758d18962312ac5884cc5811a331270bc4af0d5e16641e14e1585b60c62693c3091a4d384e130852b04c904ce18381329b7308ec6dc4e11838634926f7cdef05a937ce25785a50d35341e02c8163045e26244848d0711e2070c46b89c51be5062608181888513193c1444e0f89721e6c3a883dd090a118a706c56f0d0538262b8868298c708ec6314dfd89560f326fdc4c5026e057a6fcc9891be725bc692c5c11a490a7614e80709bab375416a4df18b8a1a8a2cac5c30b2937ae2638c289b4b14fc6d24de987d2379e05d80d89bbf190421586b189761ac20d2c12b03490f0e6ca80b1098e151c1e14dd985d218b42d586949b9f10d43238617108d37062618d369b7f08ec142405b80b637626dbc401076136ae31982629b4b15043554da38c0a2fda141c28315b134862ba81be9a0f088c02cc0591289156e1b1855a80b30c4402c41338266341a665c64f1b29329608682c698c704dc1444065898e0c3c0324b6f85ba1a22559c6610d552a2e16083128b2b165465a49fb8c52279e08382668507034c559405980b20a0c4f382eb0c460ad46888697091212bc69b89fb143b16d434149fb8c460bac34b84891a6e) (ReplayFast.packedGroup 6 0x138e2288cfb08a513861ff8a8089bf287c5218a25052a296a23dc47b16cd1376661840b198d11b660e8b5e877b14a473e429f87fa16246be429b8cea2e9a138c2f7096e2be2137c0c11c2109b6171858b1af906c625b849d1bf5065e17584a91a3105c614b8e2281d706cc5ca4009801203860d88b94818f3adc5e840098cca19d4758800906c62f045fb81bd1d6e2b245e8802b19122dec13983d71d75002600480c7172a06cc63c8eb8818f002406381bd1d71031e33a8bf7018e0d8c6448b7b1d6215ac2a08665170605d46618b2d087603ac1288b5106b20cac323846d01c2141a075c27305361c840758c1b09c1031e758836319122dec139856b0cca093c28b80c7069610ec14d80eb8e461c843ca8c1b1d5d03861cd8444818f00941eb400986c60024063800906c615046c240c7810e15ac33a854106960d241de83b5088a3aca043c46d19c900260de86751d621d8c5fb8ac915ce009c0048ebf0e010026564876315ce199433a856b1d6206c4043864f0011021e0138b95009e2fdc1b1834b19862e0c65c83d70df609cc365806f01a2034c04381ef19a22f42043cb7b167e0564063400995921d8c57386650cea15ac758857103622e5457583bd17ee10ec07080f7004e013c0b881b71706093c28b8cb907ae1bcc37c826f04e209cc1368797053e137c30782dd09ce17c418c872f01d60024043872681c310ec013867517ee3ac43328c1516a2094407084dd09c6183c3cc86a91d7903860278cb1032e07bc0138b7b1d8201bc06980e1167d3b0601386c91d7f309475eccb91d7706dc5c14aeb97ee0d8c1a48b2d004a2e0c65c86fb0d960094027806f01a21082070c0e102b22baa75ccac917a20db45ee4eb59d6a2f425a9c24d049e2d4a75bcac906d22f0275acbc106ca2f72759cc1506b13ac633b8ba896cf14f45b34eaf8c1e138c6584ead887a2d42754c42517b93a86249848d089d29b653688a507ee22aa536c40507fe29b25f3c4ab089d2286201840911412e865bf8be7049e2e82741c2e70d292d7616c858b16b939f62528c149c1b0aec7064cb784760a9465b479f8f3e2dba682c2dd0b16341470a4d598baa1e3c3b84c978b4a2eb2231c49910ba3a0c3de87c11cfa3a842ae846310c915765d68d950b323562231cc9708c62154750855d1d520c6c17a82f30532213c4298d9910a1325e23188551d06126442e862110ca18bc428829905b218ac30c8ea10f7a1f042ae831705ea213c6e580b08abb157464b4eab8b4a1a4a754ce831cfa30cc426846310aa15747544ea188c6215442582f70aba3a0c75082ed109a3aa664b8e149d433a0c24b869708c6215442582f70aba126442e8e830c5e1884428886505b20a6418b8c979b021cda231c55d093221743de87c11d0639f423f847d092e12041738a7d1d4221941818d310b5e2d5c34b8ad70b32213442886010c32212c64b84c310b6217c75486a30c7e37244298117052a118a754c7bd0f8216f46e5884f0386030417e87148f470b9c0ce475f861a1a8a231c66f08c61d7c3d14ea785323a1a6bac54306b1157624c885d0f7a1f047418e7d092e0f842ae885b07e20fac43188570b4a0cec2dc83d109aa124c1ce8aff08ae30cc6ba4ea587e2216a2aecea507c2126442e8e7d10b60fc41f5886310ae0cec2ae838a9d4b216c1f0849910ba1ef43e08e831cfa125c1f883eb10c6215c2d28d5106760f4426a8ea50a922bfc6298c331cb93a962d283d1033a0bb472e8c530a8617ba751c59919693a862d4862b0d353a7e16c8e3e99cf03046734e9d8966133a74dc0c11a4907f615e81fc97330bb45cc4121855204820c4c2b1031136f60e98dbc83e71c4c0f94d7d893a35f274ccd9f1a3d0df628f837d06953a5e131878104c13a5617186889d2712744104e919a3e23924fdc2b513f508f607f823c9d1f1ff44108605103139ee294834c933702dc4cd4887910e21a2424c0b71091397600a800b0155376e72e84d087970f2c6ed41d583aa1612737ce6f156a39ec5624e8d892612342294e8b85d61a6a744c2cf0592098a743c4d31d0b2bc418d4e83893a219a740c49d12b539fe1ff8405129939f624d88589cdf39bc5dd8369179939ee1b38aba9cdf0dbc1ba8bb094bf126c24c8a5e940f126c24c8a06847b10dc11e48a79cde229a73cc51f0695299e24e849914cd39de16d88f49ceb126c24c895e9ce70bac6af869a8b7312bc1e644ef89de16e2225c175089539c625b86c502a139be1fb88ac814f029c01146df86120a1211ec23d0dbd39b617b83189cd700e41a44887910233fc4434e69893a126c4b44e67859e2dca063c00d0016031a732c4350cae11da731c49d093225fa55fcbc717aa0dbc55f4e618a4a0d126edc5251bb5397e16d82dd11ed397637381529a9712dc6a581529cb702744674c0b85ee302a618c23b186139660ac814880c304a423a405f80be01846df49bf893a126c4df483785b60b7441b4e51893a126c5304e01986e380416a4e4d89ee13ac3194dab82ea05ec6d54e1785ba38145b74dab8a0a13cc6d54e139b1e0b746164e0b896e0bdc6fdc4d10dce05524cdc2fd1ad526564ca82971335267e179899e933b0bd42988e151339353625b82f71a99210e13285f31c26210a6c0c74b09a521f616d82dd10f913e6259845e8217140c27c8662802f)))) (q (q (ReplayFast.packedGroup 6 0x1ef2306c011003e02ac2d7860c819305a400c801f02ca03243e98ebd18323ae45904c1982d21ef41568ebf05ee0b643ec87f3183200f2687c4a91b3a10442d28d0e9d7f05ac3f04d21810a348275ec7d318ea05ac3f082930fb111660978458998b130c66246df82ee05ec36f4eb98fe602e43e14c0b98160c6a75bc64b0c8a20845d644918b263adc353848909221a6416685849d6f0b241688699091a1612036ca4300d93ace32e8d50995b0f9c67645c78b8e1aaa452c62f1959228e75788a507e2228a757c40508060fac4594ea3822e214a749c3f31d1f0ffc4ae4e73802a002c0564c21822e0a5432082fb1841390e0838e7c9c670bdc3b288489c2312e41f7835107bd381e0e98ea29c07163c6af4e01821a053a6f5cc091601372e28e8c448dcf1b9c18e4dc98db2036a669ccd30d4936062598c289aef197432b85069ac312dc4244d5f85ba381a6acc5bd0035354626186a09a7f301c5804ce7898212a43528cd30d4d1e7e6738b008333181c14c879e809f00a40278d77033117ee2a085fb0a0d01e603f80790045345634b84890d4a30dc2744cf985da201c5cc86990b36141a669c5470d3215ec2244c758c9e31d2655c06318ed31862bd85490a0d18ee5ad84430c7501be025802700dd316e6c18bad05960b2410086a30b8a2082618c2dd1cd930a624c84ce97af10ac2598460978712fc6534bbd9862198a2aec57d01160e82009c0130ab92e1e0098e7296e3004c7004aff80262e1a308c0130c210cfe009833e95e3004c6554ae58026372a536c0131c65080e009820284b7004c12d4a4380263722274c01309d122f60098d148ca7004c3294131802604c2450c01318b520860098d609033004c6a845a180261682409c0131abd20360098cf8900b004c5b847fd802622f23fbc01315fd0ce600983388893004c22445078026141a011c01300451fc663784f507411fae261864d0d411f9601c83468fbb1b0c3ebc2931c451f364bc87308f8f038c057431d87e60c721d5c40915f10ea61818c60814f0b4c16682608147004c05180a6874f0ea41d58adf074e2b6a1d5c3ab075a2ed21d4cbd715ca0ea45de47c188123a1a3cac49d0f291e8620484d28e730b7431b472189821a82281c3090d4d13fe17f84fe85430a8414344ff85422bba278cc511875006e18186a280271f34009801a81cf0bdc70a40c79ab2134a010cbc31571006e00d87a109fe2034063802101ce37ac0b687eb1852103c26187391041039e27f880d0042006c3d083e1018e125c3f287eb0fee12d4268876d181e039c20787d71025039e24b87a107c213fc406802100361c8440c87e50fee12d4268876d181e108c25587fd1b1e2082010c01b0f4213fc073816d084612bc6f5401b8f42031c00d80210fba1fac20787c10fee1c842788deb0f8e032405c8b3e89e313c428184af095618cc7478bf681cf039c3d047dd82ce13fc21187a18f42290a385c70b02a91f5e41087f105ba34aa3cac2dd16491cee14982d90e7633fa155c2ab1a790cb624e832c8497092c398473990261f9440287f105ba12cc14f472394da0ff44504289855a0a22009c79500261c8c6c083110992006c0108d970196281439c8a428f2b3604391831116291c8e009879514850cbe14c86070c7e1e7a196c2dd04e10cae578831682170bd418c4013903236041968805065e1db43bb8c0f0d8634fc009882105ba363c61d8b6f02e21ff43eb86010fba041c65b832b05d21c8c3f840139a7e0cb4402832f0eda12cc6c080130fe2042c3fb83e5072e334c16c86db0fae10ac5ab87fc99a709c40b087c68217360418884c9021605b2009ccd30b5e004a69fc497093a34fc4108cd30b4a004c198c2ed0d310cb67018d8109860cb4198847500c204345fe87c69c0720646c08c070e5e1dac1978e0310090cbe74e84d3092e34fc1f0832f1d25380e58487dd1bb70a5c18d4d6f87ca1342085c1611b2a35bc0948127021536b61878d4099c7338c3b64d81845e1f926b7c01b0042131c1878d971c85115e05d8e4486570cac19884ab08ad34fe24d87f09a330c1c6d64c278c12309a684c2ed0b4e1a52674c2ed19d1334e20984af065d1ce62b78d6e8e330a6430382dd18760b0e38c87b705861ce2658c299063531e63c68d68985b12bc70c428984760c241444c1d8c0a3052120c237052a19041204c1585ba34225c4c2e1185a2da25bec2b31c052dae2f280b096cf02dc17e8cd294b71db46078b688f9b13fc4064721818e1c843f544ff89fe290c2b98a5a865f0cbc1958d3e8e47347c3e644ff8e462bac27f47a1865a0cac3d04aeb89522a0626084da89ff05a427f87c08f4302141c644ff90261c8c26084db094e13fc27885b110421fdc3f883f50f41296e195832d14861c8c1c54a43818e1faa512c4bf08e903960728424943f12a4287c4bf09b5031e06381bd0a1e2fbc1b3832b17811d1610e80ca8a1f0cb4063850f035e2e22287c32d018e143c0a38b9c8a1f0cb450f8b7d018e06f45e6813f02862dac5a58745183a143a50fc1b5018d1e666c087b48f2f130c24a40c786560cb40634723865e0cc43914795865a0cac2b78083071d1c9e25b82fb1bb51c8e26c84d709291c86196832b0aea1be6042838e80c3131403046a9887a0c8a037c0d300dd183e3178cb68be30b8c2c5849d0d15) (q (ReplayFast.packedGroup 6 0x136c0a287668fcf15ac717448789460e5c24340098cfa002434147d9895a1f4e28e851b0d251f2646e8b6911a51d9614c81928bf7130c2fd47458c7a0ab432785c30b8a184433e471b9d6e188462d43c39d9a0f0a36fc4ab1bad1aa617d8dde806700cc35445fb825e392a287c4a50a1d05ee0bd85fa8b8f0c342e342a185fe0a82307c4a519c11576175860e8537147414d43bb87761572366c59d1b8918361c08ca083bb0b7c0ee41f38e6e07ca2f1c54f1bd9140625c8b6c89f70b8c6d344b185da393a0aec4c302ba381c6bb4459898635dc352444b89860cae1738303063f334c35943018532302a13dc3031a81079617a847d09020f7438a8755058236ea0c9c32b099d05de69f876a82eb128c4c5411385b61f22055c293046e27ba00fc4b515f1006605b8e0a80230044111801105da3b3413d401181a2004400f80ab003103261f98de680331f2400c831f061603441808c3705d61f4c22582db016236546cb863f02f638d416381e5021a064c3ec4019863e0c0408980c901a205dc00c8175003e032c258819d0592131c50284588963140427d85cd0161116616384b1028206fa225c3010fc10c7e180827a8227044c180c2e702f30c7c61b411381a2006400f827b061e131c089814102be1d1406480d1183205e422c85e282270324068827b1832131c18781790226112c18084b10bc7108c56f44b18bc61a9a180c45907fe10142b9883a84f70324632417981922022089c143028e01ac0648113183205e406e827b107e1014042883a84f70ffc1fd8085107905e63f687d30daa1cd406487c904f605e4404427b81a205dc0bd816d0fc2364c36687d882f30c0410c87c30f9e12dc599411382f605d464240c99d7e0324068860d043a05940898eb91d8a1f3c05b8ad481931fcc0b280c9098205e417882f7104e1a9c418882f0b7a0fd413d831b0e6a1e3c2eb85530ab220a41548085089509ee17b817b02ea0a4414c827b104a04ec642417982f205ec3e180b91ba6301c397831905820b5c16a880f061a34943e740c9832e032222cc3ff08122102197c0b718150c5624e8d5e850b0ab422c427b82ee05ec1788285104d09a62f581ec84c713046ce4241898234ba0ccc26904820cbc3ec881d03321ef413180090aea1f9a131c2630102112a131c27b0ff20ad425887d283330c54404824101920ad440e832f0fb209a413d87f909420bcc16e817b02ea385c6af83190c021cc41318c0f05d21f2476481991a3e203c25f8d9d0fd90c5640e832f0fb20904134827b0ff2128417982dd06321cdc3a5876484f718fc17982dd02ea27ec06487d310120a4c11b849d062a1cbc38d827b021a193440084b3022e1f0c163816115f21ef475e8409101d09a6120832f0fb220740ba826913f61b7c3008815857a19f23b2c31d0fe51b7e0648809093a1f4c282c29309e70b746e1868889630bcc1498b8884d320743fc824104d2180430587d3056a19f2134c81d0ff2128419787d9103a0b7434487b70d8620ca120c32f0fb2205414b881d05e6090470987f88483090440e8815065e1f6416e817504d2052c762817110121cc424e8c0f1dae30ec30089e70fa509a6134832f0fb2205414b881d05ba13cc28287c3096218d43e98ecb046e31e44048e7d01ee095438b873102e112c63e182690482205419787d9103a05d408382670c021b7c404842f09860a5c40e82f305ba13ec00c84b108fa128c4f587ed021a35ea134c32f0fb2205414b824109f6141433188010c822eba120c81d102a0cbc3ec82dd04d205c43988c0f05621f4c7658ed7048109a60a0826889630a5c40e82f305ba05c476887311cfa303c2584269903a0cbc60a8809093a1d9424e88150fb205ec0ba86df0c0218143fc810704d20ba43e4842f0fb20bcc5ac8e030fd91b7e16e86df1dad305640e84fb09e6006428284bf182a12842518e050ff21fb431a8107085e35ee7608cf0982b0cbc3ec8815052e207417987651af6180460a4d7b9c8630743fc4765865e1f6440a881d05ba1f4c61d86df8f6e1b0c0b8432f903a13cc2828765102a0cbc400812f0dbe1f0c17b8d7b0c6a1f4c14c8ecb18f220246d58c151c0b12843fc81451cf936ae197880102f629226bdc17702f605d41528dbf059236aa63cc49d17570b7414c8c7918751b7e1978d7b10010cbe40e8765102a05dc0bd86df0f86364c0b28127060e0a94404828f0fa6127419746df85521b7a41bcc431d391b7e25d86df10391d9640e8177055a1164400817b1b261f0c25d86df85ba1b7c08682f702a71d940a941998fb20bcc400881d0ff2128441b81991756381476c419989420af415888150fa619040cc4ed9903a1f244c58e951d921804704880e97571f6440087f9103a13ec2798505102a18cc33182970c8218145d54ed7893a2dba6efc1171bbd3b562618cf09af70c1c0bb817b026e35ea755c4af1d55209e17b82f3104d3b4e24e84ce9da31fe4709881c99ef19bc67b831a9d9f127470b4ecd861e30da120c7d90fa6202440082411d8919c618b8cf70ce1375e2068dd69b5709840838daa9d972074303881486030c041738c369d9320742c587c89d8f0a4c18d4ec582ca1f0a761c0b9097a28fa760c7a518dd3af600c801f1b2e032a75cccfd1a1e30663e4809d0fd92c8620584da819305943e181690192) (ReplayFast.packedGroup 6 0x1d8626187608f3b130c21784ad0d261a6431587618592116409a86a68dcb12b43fb86928ca3314c0ff864380c60b1a121c24318b1164e70c8d1105d6188c24584890b3e164c68a84e9059e17fc35085c51041190632886470a0d165625686970d260b2c2d48599104e01b45b9882e89f30b9c34b44e7886a211a248c5c30921057e0948cc482631314098815e815730ac05540a3885e0cec3d2838d020a04041ab802301460e7458e44e5867627aa230c64d1c91105e45084591aa20c342a485cc84070b1c5218063011e080c06542c385ba12741618ed6865717147594329826229fa153c30f0cc2318a003c5c50fd50016002880309860a9c3f18329082e202c00387c5096e31a2194c4171016125c24e832b103d0a9e00387c5000a200c26182a7102234bc3e887f5082e202c194881f000a200c0608a931a9a0f941f584990fde1fa440c87fa865312dc63c42a7800e1f1417b841710161fd46ab83f10f7e2a4c26987d10eee1b0c07382150f95001e3fa82a7082e202c1f98006854f001440184171016134c3b5879b054e0c92193c2dd02e10c961878b54854f02cc3fa8325064e09de25a83d8800f05843df4005800a105c63e880a800b105c40584b306520c9400287bf000e1f8c13b810d08c21d843788bfd054d09de00287bf082e202c194832504ee13e43b086c3054e001c54e87e284ef105c405849d103e12643fd863f0b2a09dc40b8621102909de00387e3000a1efc20b880b093a207c24c87fb0c821f6c2ae87d5053209dc153c1610f8909de20b880b000e1f8c24d849910221fec3f7849d103e31b46b487370e9631942694007800a059c3df4005882e202c24e881f09361fbc2598329064a00143f187a310221024003810d04ee1182003c4171016127440f80050fc6126c3f787a3102210241948325000e13e413bc75d0ede134a003c417101612643fd849d103e29f440b82e7092e18fc32087db00360a9c1458d790d31001620b880b064a0ca4599875109f212cc230810d0b2a20443d087770d862a7424c87fb093a207c2738007000a13943e082770fb615743ea811b05321b943ce86428b2b18fc20b880b093a207c24c87fb09361fbc64b88170c82067475587db05960b24166862b0c321a8c14785950ff92cce20b880b093a207c24c87fb09361fbc397876b0f4220442d28c971c4e205c65887d4953b105c40584990ff6126c3f7849d103e31b42598a9d05ee1f6c2ae87d51c7e205c3108c33166531f62598c6898f30c9c194849d0db61db47694c6d85b20b6c3ea8b630f9520de24e8837187531a61948327195131961f887f4971312b41954a9385fa2e2220bc4171525318617385990891316e1cd85068ccf36942bb4417882e1fa40b286669643397463b46678f8a1fd43338b2098a312fc3c44c378c02390a228c82300460d0c2284b638c5e30ca333c3ef16c5117e333845e98330d6463b84eb00160d2260ac3490c1d2d8e17b8b62982315341354b6381722d8a5efc4ed07412ebe1a28e610a521a4a5c4c0c116c52e1e186883e96db04dc3308a7e882f059420b4a4984760a945244417882e1f1257fc2971c252bc6300868b0b0e37da20bcaf1082e0ce43f1441795e22bac1f0841716da2bfc3df4b6d85ee1fd45b1c325064e12f46368154966738543e54b2182d21efa578c81f15260b740b48af10f7e303457fc0b90fe92bc625e87f495cb129c5904ad58cc211e255cc39d10451d6630284a10eb2363a54ec329064a045c23087610de233fa358c64105f6045c3584a9382d61f8a536c309107d290e2628cf0941b0b945b249a785d6188c506427984f202ec05b89c684f3283c05c89a6809f09e402741e581760bd41f984b503ca2be418e82c11a461daa51ecc6907b928ee101815e915f22bc1f288b68f931f2446349fb817235540a849ef89561884750844f1bfa10c42cc850693d715bc2068392931728ec51e8a930c162a72360c3bf1cc113ee17a8af8863f02740e186c109f50c0e18182e7095e0c7a404c14108f11fb62c48808802300443f6471b80221c6a18fc011063d0cae008832a889700442254459802211623a2c0110e890576008815c80db00440364079802201e245ec01118c122860088d769083004467c483f8022339a051c0110145004e0088012907b00445c3483b80222d8a419c01115fd18460088610867f004419f483180222bc22f1c0110bc520be0088ae49053004453642038022080a12dc01104b5209e0088a4289d300442744825802222f2329c0110ca504c600881309047004445048218022208240cc0111031168600885a090270044409480d802220323a9c0110ea51fde00887f68673004419c444980221122283c0110a0d008e0088022903b015463e40fd8dbe124c3d24031806203f2407c49d096a0fac27847f38c9a3732089c3eb15f10046008822d02251f866f585308f9f162c40e411382261f823e1c3f10b8203040f28e0a822700440b082250436044c3e7880f06321cbc60387f316021f0a40ec3f1093a3042010cab900422f7c1ba8ac2901f0bd417b88229013128c6af4321896e1fe20ccc0b9097a302a0bcc4a5082a136a008c179002206643f04179864205e2400c49d06391fe6204826c8f7b12746288b68802300443de47ed85ce2bc234dc4af0d3503f607480fc8ecf))) (q (q (ReplayFast.packedGroup 6 0x212c42d84b509a21ddc3618ec710a619546cd828513e12976489894b129224fc69a8c431001293624e894a937b10bc261864d198a26f46a84a33893225020f0c4c903c205b2518c0b713fd28be23b89bd88e604b464f41e1946228cc6d681e1064a18e450a41e19b5a16ec51781e10b462dac5ed41e1945e2dac51782171b5a04a45178597064a0c3c4fc8a3b142a18fc2fe848b092626f40f083d2947719844fc4a3387e610144a74a31885e28541924a2f899227d4754463985da122c21a86970c721a6250ac129098a2794608847493eb0fcc757840914dd27c60ac8478930325fc61d897c8f631ec44c049bd9cea27d420284d30eda1dbc3bb8c0f0d7a1b0c4de89f1124a33bc4c949f185ba14c466f8b6913e126f64bf8b6f0a6226f450a49f589be308c4fa83170e62303c4ad8b6f145e29c45b48a3094570ffc3624981930222ea213c4c9084d28a6428860910c9289e16e8866900f201c0528022916722cc1f883e5115522ce45983fd1151288e17b8e9e8e4705043404427884e1c8c5ee4a0b896e37ea29dc0b70172282a027c53b0a32013a4fcc4791b9a333416349cf8b02395236fc6df139d27a60df8cc7071d138620484e093bb284c05c89aa937b30ec16e860502e2288a2d1c5a3145229ac3058a648b4731c45158605144d165e18785970b4611622c2c5c30b0926be1fe8270850b307c1424985891632ba4c0c8c10c162252438c5850a0d16b6438886d10e6363c43a459d8b5a16742834807900e008a498c623186524766e484d28883181422048bf88120fcc1ff8a7884bb19e412e868090070c2c51d472594fe200c3924815826a1b32406c34117cd201e40286fe900716ac2cd86408da304b436846398b5618e23ffc3f307fe29723f7c3f307fe29ea3d9c42f0956340236fc60b0c0a26ba368c12300451a7645683fd117d1a1e11180188627058c00c410f904e362204dc4e90b8a006a00ccb730032026c57584a90bca17ac3d9869881371a744a1885f01362dcc2d7896d11de1d3446a409b930625845b980190982250c42f810f01362e1c69b82eb05da16f458e84010e6a1e3c5ae88ee821f260c00c84c116e6217c4a1810f061a1a9469b85c909d2187c2b5814f857a1a0a087c197123a31d4401810f14ea28cc526829302ca0c4c34389bc821f0594483896d0fa2235204dc10f1286205442f840116e60064254898504660bb440687ff120e235434c8931016e161c14b809a821f2dcc00c84a9096208ca04dcc0b063611f439787350da2301c36a878f012e026c0a7810f16851a760b2801980322602293cb9909d1006600c816c81fb1a7436f80fd1cba2ae200cc5270032250c4038b7310be06747558d971b2a02c416b85f30b7a17142e185071c72378c09382c701661fbc54583190e5e1c3c62389068fdf27740f289e88f970fcc269452796e616bc00cc943100e27e4293885f0f9602bc00c80b10fde17945704a9389d21d7a4fcc21710be2dcc4fc885f16e600644c287ef15263654684863f0c022bc467b4a9389a61ddc361831b052e0c3c549893093f32e6410b825b00331fbc00c4807900e260248ec2d91239201e4c1880716e6217c4a18c6511de301416d8c6b11aa12dc4fc8c0c98d70b6c6348c6b0e6e1d2c3d04c6b930a0c6c0b88af11b3224c2634c0b11b2a38e41d84c658422201e4038982980b23bc1628960803330ac483801911a927ae0018004900f250c42f89eb120d1d3616d8c048e1b2e644208807105e192c3af43b18c8a20ba162c2db0812126c04e858d18ca368424183b10e9a1b0c38682c498cb0b6c3b687770e0e1b0c162c1df058a38520efc09d0b1a077a631c0bb18a7170462344398bf203cc21c4c2b8936258260bc5ab0b36141a5dec5c119591f763bb82d90fb92dce373898696bb16342ea4b4381b6176400187db8ab20012373c6e702d61f6a3fac34308a91f6e373885f02ca250c16e896d180a2352373c7db06221b9a3edc98102da1fd46cb87da96671d2c18e4b1d86362bc648e829913091f6e3fa89430fb60bcc0588e3d12612a7610380b08557049c32782aa8fb7217c3ed82dd093a2be425a896c8feb1fd44c0480385ea200a3fac6e710be2a2c3fa4a93824e0b1c17482a51b72017e02f8ddc95170bd448347f585ba1fd418c49eb8ffa25b2373c6e71286087c4c0821310be058c40f89ea950f34a424a49f9817225b24f5c9830ff223ba4d1cce306391b9e4a181631302217c483849d12da1b9c46a481f896e2352373c6e71ac1205e09382888f97258404e88ee8d8b12dc3628d60853b1f2c1a54005800a0a7235bc0050d6d01d600280748d6b001435a4205800a081240ac2f705ea268a35cc0bb0b821ae2408c5891b6d1ae62c484010d72175416082bf182d1b4e253840b15011b4605b80d90da21b4c603872b19ba2122405c2dd05ea0c4c398858b038607745ae480385e627e23fec5c103c91fee17a876b0eee1c3c3618a8b03ed1fd624e87370e960c744b647cf85c61f3a3f7c3f307fe29d23f4cde5177909164168b431ca609123edc3f30fb50a7e170829e8fc72bc434447db88122a1a3e8c4bd0fa11f56176883e8fa317040608b0118d632b23e5c00f08711f1666f8c43185109b61f8826c83630bf41f880c103611efe3b58ed289ff043427f46518a9a1942194c8a10651) (ReplayFast.packedGroup 6 0x22844234a3185ba25a2032c0650fd527e617588130d2d27c64a383f1127d019600385c300c91b6617a86d88b13162418a459785fa165a36cc58f0629133626686d91391279617a8e1493c323ec76388f8939302746f449bd9d22252a4dcc2eb0c5a1a5244ec89d07ca227a1cfcdcf0c4e141a0eac39f03a926a672f828513c108362618ab30cc208324d0c54308e526062a88bea916b222406088b49267222458088b48053088c014459d8b3a284405c89a8926312d46764047827604fc02386d0914b1a6434a84ad1ab90836106828a910318244e8483d825e2b521aac3550a8211e240cc4c31565203621a83c68cb7196c2834725891612244c28cd908e904c605b8724803b00740078e5302610e2e1c586828bfb0b542fe8a9b08ed20161f9840912e10e2e1c58391007239ea39eccbd08e51c9605c8a1285730ae4499471d96b638c22fec5fd05a91b1e24888a10a0e17146a8459d817602dc4e4428585c2252a032c611050901861cb80c11b0d00a610884c9005205b40948b7b00c22c240328b9505622ea413989268b2f0304505453d898a04a4401417782ee2ffa0f6c4ad1149072e0e58a311371072e05c80bb1341063e2458db0830b216419a885682df041c70f405f85e60bd44404029899205b4014830b00c2072c1748129047a1314401818d0e3a02a46f281ed0b3a19741858b55040e373202ace1710cd00a626480610e3a05b402f8325149201940c2853d0b2e04a4174824703b202c45ca8b7b0b8601544508509031e2e145c1805b159205bc0148cbe8a7b165c09489f9130a353c617840d07a6029406541858992018438e816d14920194192812900be365432b865d0b3a1c94158836305d206140428b8500c62e545bd8ac917522f4429e86c68e4b13244518ea88e3b089c264842300be22cc5ee471991423542318c631101918e6217847300ce1e222e3c42f0b8d017e264816d00be10bc03085c7825227945218d67010a3362142c64d0cf215bc4de42179382272c6c789c883c30bcc17a89f6811f150c23c405f899205b402f808f00c20ba426281e1042e36b40ce8e63063a1db43bb8c0f0d86171c48781e5063616f4559828483c3078404784b500c218e438c872518521ddc361871d06351c964bd87fd12091c761488297054e23ec3fe89348e33263c3fe890c8c73017c04784b507e601844988e6314760c7202fc4c902da023c73a831d14ca089c02f45c78a622dbc486860512090a164c982971271017e3bb86c300be078654e832480bf0184174831b052207846dc830700be366a0f0c2850ffa0782142c98f052e24d2047c4c902da2994047876d181e01844b589731b1e25d414284c5061e1a940588dd90b862282142c97312e21f041488297054e24b20f0c90d052e23ea047c08f093225aa0a8c4af1079023e0478a6500c2134c204896b05d225cc4b88217033a240c4ba82f5026f181470b408f9d1e134a030c06110aa13240b6808f02a2078409b80610b8e219414288670c721ddc3618ec716da214a31cc4b508c62ffc6b7886310322162142c4b508c630ec38c87b501ee1d2c70f82848b8f023c0a884b503c204dc217806108c61c946b1886710a6141476386010e6e38743a582859ade21620a8c06110b504de030885b096a023c532886510ba0a647428c28811f2144030c061026e0a1449f84b507e6232c05c815114ba023c24d85af1279054605c84b50b8e1dac6038151021a33122e3c31d1002126c4a58e4712790a1603081371b5a297425684b0826f018409b893f096a0fcc4a088cb093202e4047c31d141639c43b582fb021a130c3cd808f124d04de6d68061050a24fc25a83f31282252439e876b0ede1e6c35e84c5064a02cc2e38927026e023a2e3c30f0c120a5469d866e850b244c030ca6500c20fcc1ff8973123225746588731181e34d42d7897480c31324030816c84ef20bc0ae408f8cc227c455940618b8e10bc13b808f096a13141928b6d01660a142568495072a01841a785af07b21d5435f86c30ee23b1c18e849b12550a162e38b6d085e09dc04784b50c720c9405980b1050a018231cc7550d7e1b0c3b88ec7100224e22e3ca65098a023c13b85c703c20c9418789811b2e394c6fc8d950c722c245898a9b08ea1c741ab88049303260424c831d0eee1b0c7638a6b0ffa0c6c1488299126e29bc4864a6b9962263a4c0c97b0ffa084448245c79cc60c743b6876f0eee303c35e86c313022da44c982991d3e182433782f50f8218fc48785c7132109de262808f14ca248c535892514e2246c256842f092a0e541928b6d0166244414b831b0e5e01843cd834f04ed29c60478a65124629ac49282ed096a1cf43b5879b064a02cc5388921033a245c05885bd1c8929c63fe87c111f20a4414b891114df04a43308d3c94d712d416e88010f8a1ddc48d86c3085e05c44f286611221023e2628a6512e62464535897514de25ac256842f092a0784030832506ae023c10880ca94df134c3b786bd1a1a33ba535c49d0f3230ea392c2ed02521c9251dc76b0f3628ea532c4c91b5a05b251dc325016604a43268dcd13e311e4142c5bd069e0f7a0f0c1e110aa0784142885707d6216a446c88d07d6223a142c4c919260784142846310a2212c432885b05b20a6425a819305e6214c32ac13714750a160f0846310a2)) (q (ReplayFast.packedGroup 6 0xc4473b87ef0f2a1c6c57c81ed0cb11e5624d89668e9f171c175874f033a1e363ca84990f191e563ca88f30ffa23aa3cac2f505b627945928737096a1d2c3d089708f1b25ec3fe896a8e9f0bac188862f1be608ca38dce770e22042c39b874b063a25ca388c49912f91b66460887b0db222b22e3c6530e22219c16e846306220bd418c87370e96219409b8e9d0032171c42e471185ea1c4432484b30f2a25d43fe822713211c4617a86531cbe0c6439b874b0e2212744008973026e25ac18882f51cbe0c6439b874b0e22127474e85c700311c463e589748ca71c6c38886530cbe214238dc7110ca61c6c32f88f88e371c6c3fe865f12311c6e324865f0e362482388c6530e221d3c42847118e22194c3c6874f11f11e363fe89190e9f0ad4175862301622b5c50e8d108e231c4432988510b26218a388c6530e2223e42c9890a8e23194c388874e8e37332c38d80b11b2a18b448889190b7a18fc73a87fa8e9f0c446d68019124223844f2871b0e6e246c38fc74b1b011c4617582f50622164c6d68e1911e6006456b849705b612cc45f8af88ca71c44329871f0c92214447c840905ea2bec492471f8e22194c38f8879112e21fc2f8878d13c91c7e388865311f20bd43fe8925093a34144f146539016194c38f874f109e0b7432484b3093a209e75284fa8e9f0b7424e8649096610241d584fb0e9d1c7e38f886690430fc445b471f8e3e243a405c5cf062208ca38fc7fd12e91c4638f880b11f1194e17482b5060e08ec68c8711105a194a405c56312151d3e17988fa8e3f1c7c324874f1016089c449480b816216f425982f503ca1e5451c47fb81760fcc18e876b0ff61c3c707827303e91d3e38f864909660bd42b1879513211c7e38f88510e3e158c431471f8e3e1cb605885bd03ca246238fc5631cbe042c39b874b132220044b84563856a158c12d46e5863a1d3c70846a59cbe398c592465f861e2e1232cc4b300310f4632f86590b420f420abc2fd02ad1146610871f1cad0f2625584508493059c4a28249123d0c5e0608c5284930924100898c84930584118822504360b641e483190e620c5c47889090492262218bc31711e2202c484431785b20c5a1e8c3d115ea0d0462d468d85de0b522efc5df016119e60218348862f286c4ea83171511080634685af04620802316c4af0b4a1a4c309819d059238e424884e91be2141a30dc5a50922067437282c90b8a1a8c2a085ee8ba7277c1e887530d4916562488d950162151c372458f8922174c2c744e7885e1e5a165c2eb0276208213bc40f1bed05f62c3817c840308044c4406d84ee16542cc85a90c3220bc0364201840223c213bcdbd0b2a1b9431585cb00d90806413872c82bb38e46c18621175a0b2c16482010b3213a428386a30a7e19e20a8c1510b3216a413b88a10c36139a0a8c4af1d1636f40a8862d0b960572413c21b121209bc4b744f5861a38e427a88310596209c4178e070a0d209e309820089eb13d42e58a9290430c2425782a515de1a64408c5990b52209a346c2310d190c5e6f583168e5b058446b46c789221a3c363845911421864733458f89221b943fb859f0b1e2082394cc0516010cae19588468cdf12443378c7b0cbe26e2346c68d12c51c3623c8985117a1a62377c4bd01822ef207fc0ff0206008a35ac2bd1879149e6888623056a166c293867c8d5b0c3438684891a6e1a942e485268d1f10bc5a1468d8d1a25ba121cd270c9e18f4156848f0912172c2e482430a0e187c54a86928d1b058446b89890fa2086c48445ff8916166c60b868f0a4e17fa18bcd69062e0bd44d2458f904e317a0a9c4bb02a5110621584408a2f10ac3948cde831b0634011423985ba20443968d2a83e70bac41f40bf894a114a05ec8210d31027e3e6858f03860b7417a86e90dde1c1c60786ad03e638ac716868d047202fc05e809f0a2e1ad437d818293f32c0406086ef03e51f3617a8293046e1f3471b45558726150c1c643538aaa15641a946718c9a1c82337c49113f2174e2758c0883bb0b64338866f0ba607724fdc3f313f526e632c8827104226e2604c5c500d929ce1f98a72980b302471b410f85ce34bc244810e935f0b6c4d7454b854636fa087c491021e167c34c41a385da08ec41681a28543094c2e6854b054129961f28a64970b0ba43118d111732166c68a45979a1212446ca80b10a8e204a143c3e50b2d068e11d8309054633d4409865f03460a1a559c1d115650b4e16982cd04c92db61f2890293670bcc17b89b296cb0fc44ae4b43895a35943ce4b1d8b1a346a589ce8517fd2bc614b87c095ab14942948e82957310d462c4ab3860a2d9254ec4b5139529c61f28a7095170ff42694a7b85ba237253cc0e711c11ffe3ff88d094eb0b6c4614a7187fa271a537c74b0e251f3e2e087ce94d7163466d44cd87fe12d42664a6587fa25c2506ca0d1cd11e6620487990be1297625a8a4385c61f12506ca7d1ce924c604e88c2913b213c04e88de8fff12d4498469d8ffe2272270c4e10d3927d62578c609023128c4084931893635ba459c3e51261228e4fa88a28feb22fc459409b89ea026a343c1050fe909b625a826c85ff0bfc506428585b20a12324c0290d0d090e3248242947719d46e540338a2a00ca31dc5290c7507ce16d81f2908f124417589f91026122c34a859f1042) (ReplayFast.packedGroup 6 0x2c044b845278f86068c4ba41b1928e0bfc4a581b1127d13fe1be82ff09fe149c29a4557893225ea29ac9710a6a03044b2849b1a9914d64b88b010182301c6a6872f093227944bd8b6311e5149e17f87c3096e25cc29381ed12d5149e61487770d86292418d8297125913fe4a3837d05fe07b451984f782ee24fa265cb0107e235521bec07506fa235223dc8d111ba12d41f8849d05ba13ea220c8cf0b1223721bec07505fe13dc1a9822511b229241be87370e96134c1fec3f111a10df64f2899506350d4e03a88ca860f29a40d88a6285ff05f447c42a382ce19220bec2a304460a8c0be807502ce09ec17f86e7045e12cc1a942ff860e0bfc199c90f14fa2412183c593121d0bfe0b388c504f60bfc48789a711f50bfe24c890f109e241c61688bf08f50a8e151807505fd040e081814880770ad432684790cfe353c4c283d3079a00ec1be42a382fa0a8c293890e857f0bdc57b42af8c4638645c28d1117321224167859b0bfe13a433d853f0d410a8e0be82a3121e0bac6c14007856a001c6c587eb0b860e7a151c07502fa231448788fd0c460ad46c58307120d094e2b0867e82fb2434199816700ea05f419988c504a60a8c1728649093a3a743b58c0719fe1db4607884f11f632dc3008689057e14d2151c64900520abc24e8e9d0eda1d5c25b82e50d0a2414151855d08820afc11d80f71a96210c27f425380ea05f419988df118a094c46284b7093a213c26782e5093a1dac3b68c07181e3a543008cb711f600f4481425391be12dc171825286a7237c48587f9109d0cce03a817d05ff231424e873911f90b2e18485cd0d4505f603a8333118a243c0be8b570cde0cac48384cb121905f61fe890d16ae241c265822305ca0bfc0e08167109e242c25b8b5706a6133c3b68707055e237c29a82bf03be240416586af02fa319a29acd5712050ff626183030d66059c2de80291216240446f83fd0b1a031a199c33300ea14d4462890f0aae158c50c85df05ee352c08b866f13f9177e1758b57033a281a2b1c66f16ae157626589068aaf280c2ab876b1b022d5c5004557980e33fc33789f28a6b0ccc195890e86a71264482433380ea0ccc462890f09ee23f411289070a6a241c2ae830786a60c1c482453586a61cbc6038cff11f513de03a8b148997241435488fa866701d4462890b0666240c1f884d30eee1b0c47e822506a50cce5248029066627fc50889f715e22212199c3f109a61dac3bb8c070d860ccc01e888301ce21da199c33313e511ee08b872687330b6c24c863686f3242c1f8890286a7039c46f433381ce276a0d1c49d0e7101d603a81a302c623f2151c90d04a71f14482424589ee2c7a03ac075034607de0b18912839f37440e7824483eb224c136888e8393249447087f912410656446840507e628b203ac16100e904ce32887af1b9901d60b1813303460ccc151819500ea041c4a4862916f901d61518075032b1994174825280eb25241518019102e215432f8a670966251c3ef8941127e2014493894b0176170417c84cb0d2a1dac3da87130f261e6c0fa81c903ee17542eb83df1c220654160850b0a6a1a243be860300e90cce113813382c6068c199871f05d604cc42a893f01761d22099c23b054a04ca0d0c1a101950cce0d182a30ac60d4c0838019096621544728949127e177c1f980bb1296134c3a7849d05c6354c3b5876d0ee2024c3cd8751181e1d1c74a868b0c02161c6d78d0712760ccc1bc43538bbe1cb2151c02902c61e3415187a10649015e1f885c1096a30a43b587710e1e1e6c3c78bbd07be031c0fa85d707ba015c2ab855906a60e6423d874305f21e1462985908f4302cc3a4478d9b5a058c19280b3025208f401484c7065637e4396820316221a743a7c8551296239418f893c8e93251c49f88e5124e17041f884b505f2314c34a87128e5b1cb44a545c787e2171a38fc71f12951cb649f88e5129229744a0471f928e24fc3e788e48e370fcc05d83dc8e2b219c426885b0f9e218a150c2a10b060bfa129c30f016236541298547039e1fa2240c1c3096a02ec1f98c470e2a1c4c2408b328d2b1d2c3a48a3c8cd70fcc05d8dc90639196643188670be22132329cc0f0fc5171e2e080c6834705840d1432986860d041944597852e2882280c5cd0a9211ca22fca6516c90f964bd83f112d5007e1f2801e854f2fe45d4866b17dd0a8e15182a6860f1c7c39b41cd839a1bfa0d1c1a3060e23e21bcc3510a020de4242845e860f0c1c0d1884e860f068c3298307121a177c2cb82eb1d0e0a4414b88fb047604ce6dc81270266326c163459788120fcc50743078346194c48683070c9212cc174890f05ba1f14769876d0eee303c3618ed702e218044828cb711f50c1e72f890f093a240c1f984b510022be43e2876d05e6241460788fb1dae08ec1528d930c0206a44f341a38346214439681a3860e171c32981a305ea165c25a885a834721941888029003212cc23184cf0eee1b0c18d8297061e068c429459788c62c9416d884c860f19642e386530b2e1a544028e87052e1c6c18381a28e3724d43fe892c8d2b25cc3fe898e8bbf02c417584910b8a204c2ef86948cb3171c17a865306221d3c32c871b1cea1e341958019016212cc2de8b2503ca0b6c475471b8aba3a4c74384d3052e1dc4496892b11c61b544e4465985ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d40be847f003606c415788ca8c2f05f4267822b8eee1b0c4f288ca8037091c01d801f00ea11fc0be88d30362230c6c0876b0e1e059c425861d11b2185c17c822b1192006c467461d82ce212c3d188cf099a234230bcc6311a111fe123803b02fa11fc30b8499146623b44f2872f180e2c044b54617848e00ec00f847f02fa0bf42598d6b099e03043bb86c30882279449f4441848e00ec0be82fd088235aa23fc167048e00ec00f817d08fe185c73a87a30035185e1238603807605f417e8d6b1336030442d447f8bf211fc24c87110d6224ba2fcc2fd1a96266c75145f185fa35ac6a580c1022e2262201c9931272040c4c3428188060fc44a7403b843600ec26482808b97303c49c85f11269155e15a8dcf0c9a32642e585c9105e0e7c710867e8a7b218c136c26d10b5140667f8b72850308640b6426592f61fe44bf423f9b9e193464c8835105d083e46e822f04e107ee25a88d08353134c26784090aad067e24e88f6831703d417d892e82ef12dc0bb41899aae25d20bdc9311cb6265a081c2fb022e1ac423f8d4a81eb0fcc05c8a0a80b708ec0d28ab301fd00ee0b0803b056a016c07a80c3018a03fc133810303721a0a081c03b056a189c07ac05b056a0c2c163813b04ce0b4c14081a9036e083c1d8867e80b7185c280403b8076016c18581630992281406180f505d601f40fd8b7081eb00ec07a807d0a7903d601d805b018603fc6ca81471b3201f46f180f5188a02460da8266807700ec15882eb0c06040c31382c7027602446e685cb0b92204c1328267047e062a048c2c702760bac6f184fd012205ec0c4819f102505ee092811f06160cfc2f181d10fd1024617584c7061636940bd826480770ac46ca86030206378c31382c7027600ec058882f0c3a17e40c482d316b23a3419f80af012100ee31382c7027604946ca86030206378c622818904ce0cfc10e80b10f5e06dc264803b11463aa201dc38f0722331c1e0803a8c4f030c06280ff1cb1180e11d8127054a06941638e59018603fa081c129020614f611e853c81eb03d419f802300ee359a2ffc49d1325177e20f8bdc8b5b0fcc4b54593893236042158c948b13102441045358a6a23722b1c98719fe24e22aec4b3103d14d613688d08a4f12ac5f38ea1079a10c42d045018c4e11ee41780b087cb0db45e643a98916340a0c5c18b105d0cae43383f312e90ca626483631d5e3aa2151c3e509a509961858c7f10260992150c42f09561e5c1cd8328833f067c60941ed80ce04ca01dc1d10dfd006e2578d310542204400d401f83da007c151807505fe00ec46a898311de09bc4b6416f8b0e171a01dc01f02de059c03a82ff00760caa1a9c57307210cae0b38029074602bc425893115cd08ae1d180af099229c42118ae11262212a0b7c16f03db08bc00f417790ce0cac42e416f803e059c0b782ff045605dc73481ed1ce905de1a988ab02ee22a21a9c8bf0d8908ae00f816f04560bfa195c84d14862192181c86706fa2642115c4c3060600a4195842f0956041c229822b18ae0e6c221432b9cc61c5440286c4845710bc2618631114214041d4416f803e0bfc03a827b02ce08bc46784c3060605bc115427191b21e64425422b8052228c269876d181e085e2e188d882df130c181802902de237410b89c710de1e644cc421791860b8c25a87cf13ae1f144e6401f803e0bfc03a821711aa126c143896c842f007c10b89608077126c1438a2b10b5007e00f827105fe00ec195822b093611ea195c01f05fe085c01d832b06a50d7e6038b0112b90d4e73482fd1ad603044ae4271842e09c40f68e51003e24f417f8287127d09c610b82ff003e297c138401f80ea0bfc01d821706a60d7c19589bf0a4e0b7417a801f11a1149e10b8075119d0d7e19588dc842f0d7c10b803b0a6a149c175819c8a6b0d7c4a144ff818202dc45b435f85fe00ec10b835f0656292411584ff093a25d449c89f911ed13fe72f863688f712dc26787770d8627946a68441818223aa1afc21700760bfc1958315949a09c617e8d6b018224fa10bc03b042e08c400c4217807601d417f800711aa085c21788cb0656041c5ac860104e208ae115864884e309c4183c49d11b909c617a8ecf153a09c210bc32b1196085c11582f50d4a164c17a84b51382272c09b8c02842f00a44ce87310e6e303c3a585ad0f96085a157c2f504e329d459241b18932234a01dc03b130600ec0d882ff00ea09c446a82fd055e250c4c3858912c10abe4a182b5055e30ac4b089af11dd09c601d81b105fe01d413884ff185a0c1a138cc2d13a612744dd85310e6e1d2c5ff89c2807706c403a803b128e0c5446c85631cd209c416e899084e309c4196ca6512c90c5603a82ff036200ec4a388d9185a094c298899084a714d4397403b83620bfc03a855d0076094c3e1856308be0cb44ba42538ac60bd4220403b88f61f0c17a82b504a625d43d9832d1d9e0c541af83e10c02161c5fe810d0075094e6e782eb0c461a6c2d485990c82094c283447b985a11ea2e1c8c30be223722c9c49d093227422aec1b105fe01d4465855d0ac6394427b4563856a188c6c5455d80ea0bfc0d888cb185a1ecc73184f686fb102436241b183620df44c145278346261a1bec2ff06fa06c44a184ff8f8625b20d8c2ff06fa13fc0d88527096e26443df8535980e) (q (ReplayFast.packedGroup 6 0x131c0b084c9024e049408f84fd1bc60814249883b1b4a056419d838f140a030c03c41599b2a131c02b84ab0026049c6f184fd024a047c10284931076153c1878da502c2095400d84c9084a05640a0813b027e178c1a181bf0f2207ac2dc42af97f6315a144c30f0e8a1dd405842778fce096a0e8c4fd1536375208cc4ab08a611542198343100500de2558125023e03c41028c7f05aa124c0e88823067e0d0c22a829b0b6604641e680371715040609d81050202200a12ac5a50b29083644f888f1d8e2262102c4ab092a0e741e441898312081421784c5025211d450a80630196083470e839d011207e408c420d831210bc262812908ea12ac50a806301960cec2068df4831310bc262812908ea0c2c5aa8a1500c6030c0c44205885e131409484750f121534588839b0fee38745f38a15078e2cd4164869a81fb168407e41f79cd212cc4b484f112cd039623184b310a22194278886680ff12ac006800b020a0d0c1e48149092600dc03f80e5079d066e2a68c8a8313208c3d241218106139208dc621010609dc19d840f0aaa16a44f7406b87fe29ca02bc057062a046c035805702c2217403a81e10b5a134a08dc06b00ae0584476885d120a25ac4f287370e961cd436a87fd13920c744bd895f0c5a398a035c057062a058402b806b00360c946a1811b0252246c0c4896b07e63a1a08dc01b08c6224445d88b105322c4c6cb88b880d7015c0b0801b062612cc035885d123625f414c87c11b2e25ea035c05702c221746cb88ed12f61fe4162897f18d2257a02bc06b02c2058c08d81211b5a1cb4342801b1292215447e88e5064a02cc22d8499061e24fc6fc84cd00ae2fd449e89470b4a12447558d5d16d6174a090c06b02c6006c08d891311ca0b7c3ef816110aa0c940598129093224fc1f9831d0eda1dbc38b872b181e1af45b4894b1b2e0abc4a389491aa6247404c8095000604844938661051104863048237052a095433980f90fb5046e0b0806b064a02cc24c811b00ea04846d681e1063a23ac08d807502c201ac19280b3024236b4584819a83c30b643bb86c30636042c14c890c8337126410b831b0e621cdc3a5831d12060784496823712f1048603a801b109a213c17a89e50e5e1c3c62385bd0fe6373440c8a2910ca18fc10b8cf68237058424c806b064a04a408d81211b2e36b44028e8703130a4410682168243006c470891903120b6c25a831d15f21ddc17986c312220c6c148820c8237006c428885b1b2e36b4431886517fe036e14c8e8480d70484035816311c901ae0b180db00ea04840cd849902c2006447e8d810eda1dbc3ab86bd02362524613817d01ee249c093893f0cd601ac15481488237332c49380b105f216f4240893e81b704840cd816102c6239400d81f70932052c00c87df1b021dac3b687710ede1d443958757181e1b543c786bd16d2252c6cb894708120abc4a48609184e164c07c80fb0a2205f44938127058e24fc05980db01b2000c04a809d040a1adc370874102360cdc1a88bd682fb18240be42af9b2e251c634893d163a24fa090c161062200646c087770d86048403a82d91d8e0c6c08588fb0532332c486412182c20c4400c8d810eee1b0c3b68c0f085612641578b691d8e0584188801909660c6c14c86db072a131c1728973126e264c1cb81270242259c14484af150d0b96155892d12720e5c634892a855f058418880191b021ddc361876d085612cc24c84c70036238416d8e1505e61b6c4888395024e0aac48c8923072e1f1448b8925095e0484543828883370584172816110be36043bb86c3055e058442f8d810eee1b0c3b68c0f003621445b48ec710ce214c154819b024e090c1458865145218fc14c8cf6862b058c4a042e582c62152157c84d13ca213a144c2a91a79085e1498299126d083e5b68900834716244c8418990a20fcc48c417d852a395a01dc45f0659007e01f89de8037091c01d8075003605f400f84971c320c1a00fc247034606240be803b003e12cc03a86168347059c123803b003601d40d1818902fa083a0c4c17d048e06220bec21700360ad40be8e631cd2041c3148da900123a020bec2af0882091c01d817d05fa006c00f84b31ad6352c26780c1021a045c3bb82890d86279452242af848e006c0b3803b02fa0bf400f899b1a96043414485f0842f006c10b84971c31085e123803b003e05f400d821708820bf42598d4b099e045c3bb86c313ca269c49342178036068e15a8e19091230b468886230d0616d4359401b855e091c01d80750346006c183801f02fa3a743bb86c313ca232c123803b003e01d40d1801b060e3a743b68c0f045e085a157c2470036062601d80751185006e0c4849d0036068c123803b02fa29340cf89e50e5e301c58089748313091c01d801f0966133c3bb86c302fa0bf46b580c10036068c47589e50629006e12381a3007605f400d8167093a0bf40c484628037059c123803b003e12cc267876d181e05f417e8d6b0182266c172801b034617e465b8601109a3a5445b410391c6040c47a41a396ae006e123803b00ea007c259801b0346234c46d88c3148623720d1c01b1cc60abc123803b02fa006c00f84b3099e1db43bb8c0f0d8611fc4c981a3129111fe23f89e50e5911fe47b88ed1b1e2392157c167048e006c73186028037091c01d801f0966) (ReplayFast.packedGroup 6 0x7424c88cd12ae08640b64185803a03e426481730f4606240c284050bbd061600e87a30992061442c83f7083e2ee20c4c7a315aa0d120b9c0f9065105b61be88fe8227048408941639b021db4607876b180e126407c801300361f2467f8163007601fc433899b1a3a243a0b1cd810ed6301c67f849910a224444cd8d1d05fd0486117801c8227007413d8113024203e40098b73007623746c0876b0eda301c3cd8c0f19fe172c32c895b0c7a16f44ba80b91c21048608980f9024209ec00e415f97362e9421e8b4882532fdc6a38bf28243006c5b984b3023707244284113803a03e421380110c960ae207cc16700390396304842d01f2364205ac3ff013a133c3b886d50eda1c1c2c681df01ba03640e28173016a0012055c5230c69028e304829508a10236304843e810702ac3eb406389661d9202bca3716d22a1201dca5b1b01007600e801316290076009803b003a232a01dc013099205b401d80570026230c467806304420232031c01300c6015e0098b150076015a03fc93916d224ba01dc4b7007602cc17b8155180e1cbc00d89ed14f1015e009807f03f6104c009801b118e230c11088c513ca1cc439b8c0f0e96015c46d8c291a6a234c30d88dc80af230c46289e50e62303c20982db003618b418388dd0f921f8c089403b802613240b6808300ae007601d801d0036244c472893f05be028c49e849b050e088447e40a3927e104c30d894b149a088447e80e5160224ec32986e88107004c465805781460624041803b003a046c24d84b70036048414380571231048624d801b041e237c2688afd0eee243c361858f13c1046e474890113ca0d7c39740a38312020c00988c3119e0236462822b0ffd020e01d801d0036104c30d89a90312046c09480830676048405181631ab60e4c1c685550a4e019c2b28601053618d42fb84310f4a03dc046815f0806085c161415f80360bfc48c87e1124904a608d84130c3612dc00d81d1032a04a40c9849d0bfe243c0af897483270bdc25b84cf03261dac14c8c0712e62c04486412985fe24640948924832b1d140d8819483a323fc4a787e112b506c65ee81b1093a3a041f5897483630bdc25b84cf03261dac1498c07125a2c0447d419585fe24640608b3e8237104c30d801300360654090811a832b004c1838113918a234446682f5096a044a0c4c2210075058e041833b0146313c1c6411b860e231c46e88db0c0e20dc282811a82bf03041804129893a039201dc03b128e00ec472821b025200ec47e826f127d04a601d81628147020c20780a2823f23fc137894e823723542fd88c880c7057c031403b8236006c094811f0936245c0c4803b09a5047e08f812882bf126c46741298036004c0af88c68237007410d807f05ee046c48588f304a6385208dc2f7023e04a416c81890632134c39783f1180e2ff408688eb093a0b6418c87330d7a0fc41f0873106f20a044ba81c312f21f34041833b023608d4496838d12e60c242fd829903ba313c68b412980360bfc265891880c704a4031418985b20afa08fc4b7099e1ddc3618057023d01fe009807f07fa236203fc0130036134c463807f11b1056600988c281cb0bf406083eb1415007600e815902c612dc51984cf0ed6301c11080e482c7004c4654159843600740098a331196251c27b88fc81870bf45ff8a6f062d007611881590026030c00e415f80262364467807f15150566118801300c606c4094c01311b2234403f8bfe823f0bdc00d8e1511c1039647e8b01127d032e68e890481870bdc02b849911da385439b874b05450236184828e80ff004c461876d0eee303c36185c31d8e279418d88c9118a0a6412188da80c7006c463405785b218da00ec01b123623841cc88c68027058c03f830f098e058402b801b00260c9409485fb085e11d400e8df914fe018c1018a9b01961e5c04684ad0d19004e03f80750026058402b801b0626056417780c30fea1a7408f8e5301ca3a4c45788370db2222208fc01302c2030c3fa83e10626056402b801b09922814163814103da09dc08f8db50721030e00981610626056400d82ef00fe01d402b815f0186394c07284b31cd213443b68c0f03ee07844de40e585123652061c1610626057c00981591cd212cc05780570036132450282c7024e05040f684d10eee1b0c13b80e516d6030c5578db50722137a072c01b01c9057e0b0807f0465056603f8013098e058402b84ad02b21fd42488595016236541e186910b3e171441d89cf1d1a04ec16341598466165405885dd17b904962a28864823f39fc0ca88a7106e22ba062cba71cd61152061cbc71c520d44106407f82c2004c2648d97006f108c3fa8bdc8027058c02b816100361324009815f03120c92009c01b00260bbc0b0830f00ae00dc03f80c31b2a03141638e531bf22fd40e88b6b07a1031600d805702c2004c177803700fe365406184ab061e131c2648127023e03c46f084fd1bc607446f782d5140a20ec0eb81411b4a00340c881be8187096c15e87e680ff00dc0b08232806f006c009816100ae132410e8d950ca20bbc18784c7006e0b1c06180c51046046403c827f174e07e40588c571bc6082c157843304fa01fc5fa4079905202c2009c05704aa058411984c700ae004c16380c50186208c08c862b0c3211ea009cd950ca2015c00984ab061e))) (q (ReplayFast.packedGroup 6 0xb8424e82f5164903ee07c80c700d600040148019106e252207cc99300d603e41958ea681f3031c4a540c98c92000201bc5c1019200dc2ea8093072a161c5fd849481eb131c0e740cb93ba02ee05d80b71395031e1118000818701040a440a589fe222a051cd090b4e17cc452866281371934340409985b2388a009cd41059e004c164864d0fd61c344c2861f0d2d02566e085c908b1018e17a806280ff193451787ea80db243c14f890080d70894000405b8eda1ddc60786c31d8e01fa01ec2a500b500de25a871a803b12f43cf401b894a1d9a009c6471571004605281cc8013009c4f54005894204da000c001003a004c00280f9006e00f446184b700d6004447b801b11c2213417083ff09a21db46078c3b0d1223d430082bb1c1a0024473403780260004008801b118612dc01e803711ed00f6000800511d100de470829f11e5004600884ad003a000422588ef01f20074008803d14fa001400080370b1e040a035c49b11d100f6009800111850016000801d0036238400288f7007a23d469a87b50e96059c426880111d500f6000800511ee067c07c884d11d6007415d80010036238417080131186200407a876d05f6303c47180fb0d11001600088eb0002007400887a311e629f400988c30956112c477810300da132c46f4001803a08bc07c80010d0a026c0358011003600144318921131e20dc69a8b730f5617ec6038935007a25c2002c0f900d60004190826c8003000407c8867000a16dc057896914d634ca002c011000203e40d1801b124a026c051806b12ea219c16f899306c600142fd8e1f1c3a24e407b86010129001643380b9103612dc0028b7280030044051801d099212b45c484f9091e34c40b3803707460cec3d28099008200044314037899200da04cc01d0022028c0b384ad1a6213e45c4848f09920e8c19d87a500820264000c80506c62f745c18bc1078a32ec0a18ae70e8200045644099803a01ac23180c2812b0a5411b8257007900164fd8115022224746a98099012a001204dc01d002229f4051806b096e03e406380cb1c1a180431286150e8a09ec04d80fd141a3a4c268876b0eda301c6078e950ac5032e03580c7003a0aec00884b7100a032c24e87f909a225c43b680f5181e0bec74a893501f71804327867c819729f44c88a7d12ea09bc0c440c781f200740088a7d014601ac2318867018e38343008e950f56301c3a2827b0a02214a063c01d002229f407c853d10cd028e00e822f003a01ac0b989570432047a035c1210026236403580130a6901ae00988d9002212b400e82e700261a6446885870b8e0864462401180d60044476406b8146007407c806b0022087c24c884d1336237a051c06b002203e4479801d093221341be821911bd01ae0ac80118196004400e80130036234c05180c700d6398c4be891b12fe268c4b5406b8f4639d403586c512d62414087818a818f004c00888d3014612dc132801b0022028c00e80cb05ce25ec20480fb092e39d427c86991aba161c4fa8d59018d03ee00e80130022234c051837d04322412065c01101f2004c07d885d11a6044c731896b07e6062c36280ca822712dc13240fb802200740098685014603ec3d1821f11a639d44af8a2b066503ee00e827b0026007400880a311a612dc342897b12ee102407d8c070ed6134450684f512d609bc19940fb8d0a358467f8333048624ba051c01101f22172008c0a3002203ec089860b003616ec5fb41138022028c07d801b0b7606c207dc013003603ec17188c7096e1f1449140fb8036249205ac35d08f1028e00e801101f2028c13d8b72814700440b180f90022028c25b8113016a03ec16f8499003a046c181818882371fe43e2898e8227028c008849901f2007405a811304f62dcc01d899b0311044e25b80fb8036046a05ac01101f2006c05a886310ce182c2c58128816b07d444b40a3802203e400981848023004407c80a3016a00743d180af0932266c10f8ae7113a240205ac0a301f2004400e87a30932216442d82870432213a051c0f9002205dc009801d0f4602bc72d8ae6802305b400e84990026004446c899b0432242a008c01b00260074089801102da064c1b1849902de0df40ca8219056e028c4838b0917520a5447d40a3881212dc24c84d10eda1d5c072837d05be0b9c0518c2711f603ec05a8901095e1abc27c859910223574165419582da05bc24c837d003a004410c890c82df05b4204801b002600740c982df05ce086446281c309a61db438381df119e23440b786ae8327248424c88c704320df417f416d81f205b20bbc0f90026212a008c11301f205b4008819302ee12644cd890a832712dc00e849906fa1024268876b180e09ec0bb890719fe30fc32788fa802303e400d816d0026231c46c801d0026004413d855c8023102416f801d0226126400984d10eda1c1c61f8219118a070c0ef88cf0c9600420b6c01d002605b44254177843200720b6c49910c6030e10c884f0186216a089c113002605b40bb89591a5a233425b87c512b505de0bb8113003605b42dd8405032612dc0ca87bd0363264c3048bf6832b006c4928a431245064e009801b11ba236c463880f11a1062610c890e830b09c446e417782da044c07c801302ee212a0b6c0f9003a061442b816d0f4602bc3d1894d013a2b9a0b6c01310ae) (q (ReplayFast.packedGroup 6 0x24ec46680ed05d603044ab8a6d16ae24a44a886a902a2254a060c0c1011903b6046816b127624540b288cd02d2067c511406d80da24ec0b5808c80db055403682f305ee24a432a88cc80db01b447f8155033a02340608957034225646d68151119901b60468155033a1a1461182411a86255c4ac87ed063200144a6873112a2303c036819f119901b60aa808d097e17ec494842f094e09044ab830d092a0e74150860f18ae180407b80ed16c201b42c589150f5a239a0d0c155033a215c3428c23011a0bd429880050e6225446078195119a38cc23e8b6f175618047218914832b0594046415592a602340ce819502a906760b4808c818303040aac165119903064a78263129a090447f8b0101821bb44ad86d50339030617e84bd01820554374872b02d2215c131894d03b6089c473419d82d233f442b89c90201054642b894f097a02e451f895b033a173c603872f16122bac49484211d8e16bc48a810102a209bc47f419f8e5e301c0cec85700ba253a0cac4bb05ba215c60680b9129d00761cb801c83270d241de8346831701ac07d411380e225f4305899280e301c40b5811280e3044c0c5816500e1062e52085a305ba044c0b4805711290566490818b153e182c54b4137957e04dc0ac8aba831b264c304897e8317181c3048a98831312a4000417782ee30520c2c539192105f60b7893c82ef183c0218e7c82e72b342e88ace82df0274080416d807231720b3c90d0fa225ca0b1ce4d18dd05661b58ac4826f0ddc1f2413185ba04c209ac135082d03e60b48161042a03d408180f9045203f400087e1021d04c61258c3080ff01fc094c48b1501049e0b4886282430d6467285490e41047e65982c71912019c64f8dcc8213173c084411185661a02084c1110b6e10745f083ed07f20422080c11f11860594080411f8202047c472812711ea23ac25e8137109a02e451f8c0d11ee0b640904127826204dc4268127025104de0b481008253047c47281010252237c18688eb03e602e451f88f68253047c4728129020104c6470811f11ca04040b48a2302622132094ce33065e0b5c72f8297025104c63978c0700ba23aa094ca6d11c5049e25e88ea8243065c470411f82d6040203cc07900e1016602c80fa82371f8407c4119871200e41a54115885e12a425f879d0d1e12542be8761114220cc3908549194d00060008200822700044c54111800220e2087c001131904260008a768207000446b4101800223c207ec001128903ee000886081f300044b740f580022422072c0011311037e1fd83e9129d022604480df1c81036e32e8a16819312a426d4097812e031e1868cce812f0ec469c408d80022552041c001049101e603c89ad0c0a26c203cc6071101015e17b83190e5e1cc46038c0f00ba015c548407593021804334855117d901c636f89d880db0b64041406b80020422031c4bb0942145a02dc2bd1c1101660008058807b0d8c038403b897638ca01bc89b01722942004c2e9054a2acc01e823b18ce06940c6400181f601ac000807501f900060008227020600dc0358009018e00ec155805b10c625c449a87dd1001016e004803b055601ac0008649018e127412380c905b212cc26384c9053e01b420483ab1afa1344179858700b624ac04b80790d0e0cfc031406d90b6214c3ee8bfe807701ac0008649018e127416c84b30076218c485880509f500ee03580010c92031c01d849d048e002406482d90966132404680db08120eac6be84fb05e6161c03688fb012e193c0938e3b055a068414540db904e213a063c2470012000403580c912ea264443387fd121e0aac49c82930f81023642e808d120900de08180c700d6000432480db0076091c00480c9050a293425984c70992251c4f88855127e250414f8d7d09a224f42c3876d012e303c34486010d0e0cfc16380b3006e23f4031c101023100de25984d10ee21e3c36a876b0f3612ac26380c70b8200dc372806281b7031c1238009000201ac4a580c9861e332c17686ad1b2a191407a40bb909635c446240a590ea02ec4d540a38262029204bc01101121c22046c2f5075500a61cd88a0801301ac00080fd014603e401482550012263c004808d019225cc3fe80968193002443240298002031c004894905b200a400c87951d3a1ddc361810b012d028e00480c71292028c00080f9095e0024674898f0012192443284b305b21c441d582f5012d028e0638009129203f40008009018e00a400c886509661c4407c824705da03244c78d970fde365405884d1014616f43b58e3b12e61e6c05981e511662822064c0c70052006425982d900121c442e784e109f6025e108890c811b0024063894880c70cec49d40098012040c07c84ad09620002004c06b01920234004810301f2025c6cb800105b233a42d7849700c6083a04bc4b3012e36040d4885c812f036c004408d9d4e002607c8009018e2154000840905da251c0ce869c8013032408180f9018e12cc269876b0f36215400082ed001206746cb80b10b7a24f447e8457127d002607c8001020600241768ad68013031c269876d10aa1dbc35e87710daa1d5c5198941128e1f7c49e808d02fa03944938e3b0166363448e80970011040e03580fd818e2c52014c029000103e607c80fb8422000207cc0fb01f2031c03580010052006441b890d0966) (ReplayFast.packedGroup 6 0x16f435382c900c21b5448789c90181018625480bc803b03bc07588fd017212f407781ed08220f8417e801d14c233f40be870a803b03bc0f684c107c2007403085bd0cba1a9c164894b0952043a075c0b903da03bc20883e111fa24f418f80c1844e040204fc0eb0b7a07b4260850301a2104442c822701de034442a884f01a21eec42d810110a62c04394809f052e219c060886481d70f8406881ed082203aa087c491089103be0b581ec81d72164427801d10b5036e0a88bc481a3106c0f640b18a7e09642bb407f888e03ba026c13701be259201bc00100fe00dc28f856d031601340d98c1f01c9013601b81bb00fe159c2b6852116fe147c28e84eb0a122ee45c78ba1006a060c3798c1b009a09640f78cd11796328c101404d9a7202c45f280cd00a62cea01bc1bd0ada147c088851d037615b428f8cbd006e14845e08ac917522fdc5c18b7b005632e437a804c806f147c2b6803701a22e5460f811081a303ac01bc03703762ea2065c0cb0396384c29d88d2806f043c2b3856d01a210940b5851b0a3a1ee428f856b024e35d465e80db0c1e2c2401b827316f500de0ad8b3f029a00dc5bd414d936e368c469403781a200dc0a680b914ae0014522415b936a29645238ec314a9049e2b681bd0a3e04465648bc102222f42087c5670ada0344585815b0d4e081c12c40e583f62ed206ac46719c901fe0b485670ada01fc4b280df024d01fe2b381690a3e15b427581a910c601fc0728ca3156a09ac06a8b2681cb01fc28f856d042a06f455a407f8ada040c09a856b0a36147c1f0856702d206a44318197151a0e8c290851d09d6142403f810f037a2aa203fc135032e03946518359183e32f43078a83037601fc4908609158d01fe03f8e890a962a3c529860515622aac1398aa6821f00d40dd81bd155a043c1278cb912421bec03f873f151e1814191421582362ec20d4c567035205a60f681690ada04dc0c4885a841719e422284eb0416005463741e18b520d040f0862b0fb214ba107c309010500060b48000821f043c5e48ac102222eda106cc4119ca1aaa0c6c18d1249043e0878bb302362ada087c135021d082e27683410741081616d810081f72fbc07d8bdc84072f045ee8135159107b6000818a826707b4321813284032b245e8811f17dd07ee5618111179507e61da84448303060401e41f7882a10640c541f5964e2cbc0848b3c83e72c9c0098111167a1bf4597416195c62b6c0848adc821f2af40818ac081fb12fc588406b82522892004c30500110006000810f045a03f40b0821b00d507ae07c8bd483cb151c3a941e18b5214ac34941dd8a06378a098c8550262219a0ebc95d12e21fb44ba41d192d625cc7098974839b00e41a384a509c506764b9896b183a25d2009c3750025065e1f7801283130fb4009418587c6004a09bc407002504d61b9801282430dc4009411f86de004a08dc36d002504661b5801282230da4009410986ce004a081c365002503ee1bb801281f3156400940f5800e0482071c2bd1a41014e029818481b70dfc08f40a588d610e2051c51f0231026e26180da810707cc0ce407f83123a2a039c77f1aea0082032c51f0cf1012605180a4800f01246a082c91a8619c400384c30c9a019403984db08c214fc64085e10b9a1a642c082bd026d01ce024867109861934245898508e6019c64f85750e4501960248d430ce2130c3268065094a2f0c217825902690126024818a80b30f7c24183da8093020c003c2b50092016413d804901fa01240b080070aae067403940078092067413d8007047e01640b080fd00e7043c035c0f50236040a027c789085e1cf2003c049098619343f58d43000e026c2f08c81083a10946c58a2f0f02038c5fd40078fd6004c024819d0c9a001c340867d01ca01ac29f8781073e3ad407d857b197a03e44c284d502110126261864d039a09742ba807f0c9a073412e80070aea19c46a082f11b5a350c63a827b02d20f840cb8421094e033412c83a30b7a373c1238665056604442b0867d0aa6320428386010c52097c3c085790b020f54049813b08f2050c60f86fd009239740ec80730176013a039c0cd03a201cc493893f1c3621520e8c86304f21c2c25e897080e701cc0e88e17094224120e8ca130412222a039c1cf09fe2c5c0eb8073160e09d4586407396be07443798af31606306c03941d7963609d459441d18a322d7c37986f718361e1c40e859117e1013e5828b0f16322d1c552804f1655073e6ff8530839b350416482cf0c9a0acc08881b704c1072600c8d3116e5048e21786390f12048c10241c58b1a34ca0e1ce11002506c66a48494824f049c07241a982d203920d2c3a913be0f4c23b839b0cb5068e234846f078d06862ce88b510e5008601083930025067e1fc8012833b000402c4189831212a402c4195965a330c1da8b1082f70d440094155901a1682036c39100d9054619a8012826f19f438e868081ef16346894009908a002200fc3450696007c6ce40c1857a15c406040ed89521ee434c8613059a21c2060c6810d06187c24884e8813305ec425408d9cde004a036c13700270234036895b095203b44ac8197122a0654466816b02d224ec42b82f7018231d4540892901ee0a4c04c873b11fe1cbc4a980b7180e380400940f789ea1082076c08d00da256c0b5816502d2)))) (q (q (ReplayFast.packedGroup 6 0x64c0558053000e030403b813f028e03bc02a806b03da058c04840558b76015408985a30102057c4af40818532165a02ac055174a2d3c5bb81b903662e045c9824d04e62882026c00f0286021403e819300022164040804d074e089c0574081828602ac5da808100a602140a8885c80a706f4042807700a60e8c3f28c9f03d9014e04283a30fca003c0298089074d014e04280df07461f9404081b516fe2ed40298c1f03d9014e1d18bd9074e2e3459b80af00a60764236406b80d6150c11681891b0a39e20c4c20306ba01ae0c4818d1c420504035418d832206241168207044a063423c8473028210d431981b704cd0636112823d01960ac44e28085025a06341c64191831208b4007820704960744094806b091a11cc0a08a3b11420b4c2c2418d840e11ac51d8267198e00a45984189827601aa0bac061044e0642090c20704b902560c4819710c5011e432885510ce025442e4029831630d2007c20704ba011c077893d01de011c49f8047001e03bc4a3802901de003c02387d111fa089410885b6808f00a417b8007001e161c02382250242075c05c84bd00ba1ba43768c07181e1afc3978e450b7a05d44c9831b052e206449c412185ee28c418c872f180e374c0eb404780022164007886300520bdc112818c80530594000884b0052003c0b280ef044a232c46c88dd05ba233c3f68ceb05e616f440c88c8805304840c58129000e003c10381a30362079c3bc802908ee12541ce83bb036e011a014c1a30252146c0c58207005212520f3c18b040e0e341db84948363081c09f835d08e9068e0908129010a081c0d14121840e04a4003800f01ae04840aa81a3878e00820aac20719b235fa090c255027e01b206bc20702b6032c4d040bd817a21aa04ac2f70009003e0078085012902ae2178252812b003c09f82070e4a074202acbdb17d604845df400f801e081c02a80950bd201b406b81fb085e0f1c055876881af398468581a302d902562b980948157081c006816d08d206c204ac06d00aa003c103822d03a2087c12d8cc7029204bc030c1bf043a313202ac0210ae6080a007c00f04be15cc0a3814104be035c007820700420554158814704be0af40a080d7001e0514148816501de000402a81e710490156010852500da092c10384ef117a02ac111834d194a025435381d105e2125c02a8061167d01563d8805510a9097e007814704be08b40108207043e398212fc5e9001f081c007825d831607420f3c2071cc9003e003800e831b1fb4433400f844a003a06bc3551c49023e0ad80cb011d003e15885b7042205940a381bb00020084292814519ae088c1a68ca5001e0f2c2d8857f193a16dc0a0829101de161c58481e701ae216443187b110b6213c1f385c117c5035e10385fd05e2018406b85a300f209746af818c84bb11f460540d795a62ce406b8aa284b7010c63941ed83da2ed45d88119177507b60f68bc702122f520f6c10302422f320a6c14d03d9026604c81ec84b31d6c0f642578f7207b2035c06b03d9095651281ec839b07340f642538f5207b207ec0fd03d902fe05f81ec849f2b940f64129825207b200fc01f03d9064e0c981ec8497287c0f6417782ee07b2076c0ed03d903d607a81ec822b04540f640c9819207b204bc09703d9031e06381ec84931f540f642478da607b2121c72103d9090653681ec847f2e1c0f6423b950207b211bcc5103d905e60bc81ec8037006c0f642359a7207b2118c26303d908b628781ec845731d40f642299a1e07b2112caeb03d9088e73e81ec844313740f6421f9b3a07b210dccfd03d908665bc81ec842f0ce40f64215876607b20bfc17f03d9081e25f81ec83f712940f641f3898207b20b2c16503d907be20881ec83b7102c0f641d189b607b20e1c4d903d906a626b81ec833f12a40f6418b894e07b20b8c30d016d05ae275834a824f15c4210404d809a049c42c408d871e02320b4c77b0ab5056e01b8576812b0c3404a403d8d9200f20a6c4371449049e0cf804d10c5043e0b68e7881d72b245e0801317dd0306060883c81a32e8c08c8b9c80e32e745a58bcf179a09443368070818304bc60f86610181032e01b8c3881830aa414540b1816e00dc1868c3901621a8205ec2f315fd02de01b8666813300740b28098813f05bc4ae401d803a024e12081ec80c3032c2ce401d81de03440fb83e1013e007400c84bb00c202e40bd8093016e0e5c1ec87550de22c0447e40b7812603bc0f684111279024e07780d1003a00640fb806102f6027c05c84bb03da130420883e100ba1bb437586bf0eba070c1ec85bd090a0e5c35085030c7e119408b892a80c307b4208895d01de027c068801d003224fc48182f709760f8405b870b044e05ba00ec09f01de07b420883e1000e2c2400e893f12ba240c17b892d12e60a5c030816f19fa07444ba84a3175613cc61b891880c30a5c05b86d6803b07b45848007013e104400e805d180e1cbc030892b1bb6259a030c09f03da007402e8c070e5e1bb435f86e90e561bc405c84bd1612001c0a580d1019a130420883e1072e39141ec85bd069e1a9c16482d100c20b740ed8487020210a423a812d012623ec0b8890c8127017437686d505ee02e425e81f707c21c2c6e3809303e62cb4134406183da130405c83e1072e361c32e865700ba1bb435f84bd1c8a) (q (ReplayFast.packedGroup 6 0x140c2de845712e900860108029003e12ec00781f302f2024c11880ef002e24f447e8941109210ac378849f127d00a600f8021001e07cc0bc81f7012608c400b82dd005200ec16e8901120a10ac0318759074a2f72014c01f004212ec00781f302f2024c118801712ce24344be884908561bc424f89728043003c0f9817901260594469817f11b6363c3db86c30a62231200fc00d01de000400c4017800203bc00b823110b2024c11380af15ce040444e8e9910a9005e00b8866803703bc42a4017801e07dc1124015801e07dc0428352801f00542f6800e802b003400781ef002a1dfc60c80ea802b059400d800d002e003c2f2824303e6140c6f186a705e20b241678001012603340fa81a10bd608bc10081ef0386050c0a38699006e01240da801504c2001414c80c500a9006e00781f30402005c0f7800d00720d242f281dd0485005e0068017057a1a046728200802f051c00781ef0d06005c01c8cfa802f00343bf8056802b089c057816102fa2152007c00d001e005408c8147003e07b41468680802b003400a8d7501f90056007800d00da3394724400f801a003c00a81470282005c6ba802118ee0d646208c19001617bc1148d0b0036359c1224017802a051c07e401581de005400b800d00d231dc1ac8d750efe335400584eb044e06fc0a4834b020e144a00bc231002a007c0368039002e000459687e5069214a411389e7024a1e0c068807d013e1e9a00fc0150a3e17a4089801e802f003c00b81bd0101005e56f8add02362a8200ac00d00e601e40f6400f802a003c00b81ed028608c409481cc802f06f400ac0fd001f00341138001164100361188015001e005c1168015001e2cb401482070d8e179435380431aa2003416782c904fe3b540a08e96808700742178015001e2cb40608207017e019409d814500c211d200bc34509d60d1c0058c6f001e005406787e5040100560078015003a03aa00ac5ed002a00a40078043003a014c37e8cbd00d6005c0dd81488087007401040158156041c0fd842f089e003c1038015009e1b1c14d401580861b1c00a404381563b5409e808c802b02ac083802903f610bc2278245001e081c6518c6f0042005431c81ef174e2f7c2334029801e00a400e857102821a040ff82008053007415e8149001e030402d85710f020234113804100c1003e00782bd01de059400080290086024c06681cb167d010e049800f005207dc116829102ca000402188d3019a07dc125831b0e62303c59f859d1b1e0122021c00f005207dc1168291049601d424b82f703320672014c001000e03bc0fb822d04960594584885d008e00a2007c573001d00a643a886d017a21ca007c01d03ee01b4010800f029204bc0218029008a0182021c1f700da008429680608053081c0fb821903a1003e0fb8129003a07dc0108043027601b41ab8e25001e081c090818b067a00a407f83b9034a05d2090cb09003a07dc010822d198e01840364119823204760c5823a82331f94089c1fb0475042601081db01d503b64998872801b30641038109032600340058c6f0fe213ac1a2844302ed03563e980ec810f021c06a854d19ca0424637800b032503560c583b501a904261058360820714fc28d804d190502060408ade81a303445cf40fd97ba2b2408d8bd081cb03f465540df89d615ac0ad40db8a7e056a05ac4e90485026622186928123067c34c4037806e2e72045c01d0efd020656e811915c501f60cb818510b101e60de805381ca014c55a8103157501c6077801880a7039408d8135176101360f9809702e100de5d18109173500d610386d108d600a2019cb9117d207c459e401d827e050c042801d07460134029803708f201c402b81b90cea3ac45fb8bc10a2a2e0c5a9803503061bec39f803316a101c60478057978202d45e84037810a014c01b860d19b2090a029c08500ee01f409f805319b231bc11b816a80a701dc03e80850102014c00e8207032a3514026818b027e051c0a1816501de000476a80a30e061a4c02b88070422033202bc68304ce26a45fb80790b461ec40ac807100ad0206090801c80eb081c0e8404d8462007201bc00f003a021409f8207031e055423a401d810a01f409f81470286064c00e80370d02336422d81af009901564698a3501722242029c13f010101365e0804d17462dd45a68bcd023a2e42026c10917a100de00e804d010a0004093401d809a021403b807d027e007401b808f0abe179c2f08c6f029a008c0ea8718803b0134000801d00a6086c057809915cd014e04280010842013200ec0530286021403e8193015616ec02a801d0226036c4be401d8286021403e81930156014c2dd804d02ca2fdc03c8071003a0562038c0f917dd01560a180ab0b76051c4b3807519b216ec03880b500a9020621b8155029901565dd8b9b0cda2efa029c04d0286021403e8193015601dc09f814702ca000411e802300a6020412c805501222f040e18bf3075a2b9c04580b517a2119c15340b582122fba048c421044e02bc092821d019a06845684081809a021400084210bd60132029c07d009a050c04280c1028e059407780010102014a044c001084102062f5842080a7064c055805312cd01560dc8267147602d2029c93d04b226cc0298ba9052e0014527405394960a5c5d4404d810a0134125814300fa) (ReplayFast.packedGroup 6 0x1360078acb1682034c57440498d6a0052023c575002900e600081f300c5006600d8019007100d6006800f132201844854019801a006446c806f001e1d340804019808a0004006800f0622001c01a801900de264405c85be808b003446c4039801a263a00dc0ef1292000400d8039000e006201cc1f3006a03240cf845b00d2005400b808f02ba04fc0228110806b07cc2d780c9006a0052010c021045900ce00081388037000400789491196006c49e818b000e08ec115824700320f84493893f097202e40bd80588037003c03c894a801f03bc0008855003600cc0078225002a01ac01ac08b0c961ad200dc01b00022192019c165001a0004431800f10b20c4401c401b82ca00340008863001e21644258033003600340008311001e2164431830d010600e2019c00d03e60004332884b10c6003c42c885101a20b6414c87310e6a303c3c78d2b10ce08941f08033109e0c3469b82490b7a2d740804033800235b442d401b909e1f4442d400f83e6093c007801b0622012401980f500ae010c2b580968067003400d8311001e00cc0248035085e02ac06b814301d500d60068047006a032c06d875f0085012608e81f300020ed4019834103f202f442f8049009a013e00880d4809b0034000801b001e0c44019804f10fa154c01b804d04560af402f8165029202540868152809f07cc0c58225009e0efc1da8098809f013c08a8046809f028c0278035009a010a01ac00d03e600d4046404f801a001c01b8108806700cc00b40478efe06f402b4035841a0c340234033801e006c188803319aa04fc01a80c700870004032403583e6062c052803500020034065856b012e08ca019c01d001a07cc00d8311001e001c019818b0086032c2358035806a01b2021c00d000e090c06d820080670004006806718de026c119400f848e003c008c0c503fe019c64f8242801f003400782470316004411d80070092010c2b58097006614fc6438507073604440f9829d0929010e0f9818b00ae010c0a74049848e014a019c6cd016900460f9800d048e02c406f400f83e600340078033048e02c2007c1f3000200cc1238049009e062c15e8243018e365433e80bf0a7e0334308801107362054221807d086602a40118077001d00ce0248e4903e6006c1238049010216bc0708201183e32ac099820d18820bc4184830d0066301c39780cf063100ce006800110c60304019888681c31dfc06a408183e6048a024c00d0002091c08e83e10092037c2a980cb010208ac00384e9012e217c36685bd0002006c02f82470b5e031408680e102ca0252070c00d0002218c6d98cf30dd901261238ce503fe012206fc24701ab014c10040d18002212c4328a2310a1033e0008a26818b07cc1278016812b0034000886310de21d443485c1012a073a047c2bd1aea3394340403599820232010c00d03b6007400380211daa023c01a401b8002006a024c049002d030600080ec815b07cc000803f077202b2049c19f01a90136049804c817f176c08140bd83f6139a051c1fb03c1022e0cf8840811303bc49e407f8bea01fa040c00d01bd01f60c583d480e71e6c3c58081127e23f403985c100fa252a040c081010f0844080408180ea03da03ec19f0f361e2c20080f702023124198407982fe000411589270d0a001c5b9800d128e12ec67f86ed0d7e24fc200839701721bbc1ee88fd00eb16f411a4073927e1ae447e4071801a2642037c00d12e1016667f81170dda1bac66486bf0eba121402c84650b7a18fc121406b80020034210806980d2025c30f81fc80d300040778065801a08ca031cc4b0929018616e803a80b700040664053827e005a01ac2070316074400b80eb08d23302018c017197a0442017c085002d00b629b827302d21b8a00bc02f002e00b40458056805b00bc1ae8017000200bc00e8071006a0034065867517ee06e40168b7b17823ab4018403597f2014c5e8402d828600ba00bc001005e046401781c3003a06a40a3814316f6005c1da83c10efe00d411081ab08762f445a88ba915ce2e5402080e9005a0e0c5fb870104a21b7201ac02f003a005c3bf83b51a8a070c0e481a9028e050c5bd8035014610ec018804117ed00d65e88bef17062d445d4804102f609345fb868304ce19b451b4031970600c45a8402f805e002e07e8203001603ec564402f96f600d40758ac917de047c5e8805b17f200541da83bf0782307c5f98ae7172a20743808705184a1b2c017806f17062cfc072822080b72b2408f808717a100d601a834f02221d8c5bd800d0002016c038805317f2032c33a8eb10cca2fdc75d8ac915ce009c1eb827301c1016e006808f08f23b5433b810e806b2f4400680f50069002e37e8d75001608b473c405583e61252029c45d16f50126103824e808f000411940458d822ebc12b8043876a01065ad8529092a110c14e40298302156a010c029020a081c01040398262212a01bc0cb01b6090a01ac54302b500ce07c80328053081c0558343004300d4091401f83b60e1c2268148802f00342104015801a0222007c0eb1aea0442006c00f002e15bc0068085002a016c15e82270d0207fc62781490082038a00bc165001e07dc112802111ba008400781f7044a264c00f84bb0042003c0f9817903ee08940498231002e243c4b4897f10921aa437689390d7e))) (q (q (ReplayFast.packedGroup 5 0x85c4ba401b800e02fc0f5401980220056332800782ca001a009c397017a02ba006c1db0019002e2de80c6800f001c008800a801b00340274011818a091c09f800d00220802005c00712ce006c00982f700321fb4003899300160404176823f02cd004e00388da8017006403c801b1c2a163403d87310e6a1cac36a878f075e01ac03480c70bb200ac2868013009614cc0144007800e002c00b8015003e00bc1c9401f801615d400b4015802e08ec00a8569043206ec0b640158476062c08982bd02da39ec341400b800e050409f800b002a15d411d818b02260e2c2388680802b08ec0c58113001600541c586810a9a323a00ac5750015001e00d8019002a076c062813f003e00c40ed8311018a007c15e856b0276070c1f083c1077e0ed400380230cfa150404786cd196a074c0214023876a0efc15e8095044215842b580930102026428380a71969001e2a985bd1bfe0af42b580c5010606dc011867d000e00da011c05501e614fc33a80a5011e1a1c133858301e21bfc011812b012e1a7c16a82d70632042c736899e803f0af406a8c890d01005600a802d004a0e1c1c2837b057a07f435a801f03ca32342c0809513d1009600a802d070e0e1400d8019008e009415e86830d02007c294822b09d200cc60081d5015a01340b980c30ba22d140328aec804b006c0168047002a0af41c3838506f6070c00c86830d02007c2948641025a11ac0ea80390da2009401f804d02e6030c2e8850b00a22f4a023c2bd002a0e1c1c2837b0d061a0400f8047046a069a023c311008e010c0f180e2808f1a0c10880e313d2019c3178512805b005402386f9003600641888047000e0054024805318aa0e040ff819b0a9a313c04d804d16f6070c15e81fd01c61dcc0a4808d030e078c03f850700aa16040b980c30ba2142c0168b96801f01cc00740419d86003a01bc1f3008100360068036813f027c00740c9801a075a05bc00d03e602da063c0f7001d030e1ad800e8183071400740bf826e003a05ec16f001d02ee3a6800e81732d9c007403b8076003a05ac199001d02c6197800e8003000405d40af8472003a02ec05d001d02ae0ef800e815300045b940a3801a105a04ec6bb001d026e0008e72813307cc31d409583e6110a047c1f310750236141800e8117082400740859056003a041c0011ae502060f98b5a8007000c007407d8172003a03dc09d001d01e6200800e80ef07cc353406d800202ba035c0dd001d01a606c800e80cf00342db406581a6003a031c00d12690186006892080bf00344a34059801a242a02bc3f5001d014e000800d04660af404281fd011a31540ff80c300f5) (ReplayFast.packedGroup 4 0x3e006800900ea00640448011001d0036002807d097a003400a4003800a000c00e80bb010d0076001830d001203bc1238089001e16f403b4003802a006c004800505fa015c25e87d104de02e474d808b0006009c0e380a10d9e00f200dc0ef11f900560038009000a01f425e8041181a02d416082d9052e3a6c47c88fb041e243a004c007000a03bc02f80bb02020174603872f14460184174801500c609045248009006a02a200ac007000a03bc02f80bb02020174603872f1446018417484bd052e0c9c0588071047e0162008c2150b7a085c002807d042604040368067013a03044b4400f800a01f425e800f1959003660682110409001600a800700221a1403780ef127e0bdc16e80c91cda0014397896b180e0034010896d010a240c1868247016e006a008c9750022008c00f801c80470bb4080401d800e008c00e896d097624fc48180b1052e0904496402382020bb411f401d927e0404176823f000e0bb40a5805b16120244496801d0b3616ac0f4829701462284404808c802303bc4ba802312da005449f806f05b6039c01d873512061e3c008823500162572011c93f0046001c07387350f1e1b54398870705b607640378225161200643e3892d013e257414b80690156031c0218ad9016607042de830d0359008e1f08224803f)) (q (ReplayFast.packedGroup 2 0x4a003c003008a000446e8a7b000a367c6954001800200160018019119d00060018007008a0014463829906361cd43c7800900b6000459f4009847e08d40058022800b000c00382eb047e090402d800111920a5c1588b228007001c0068009000603e40028057001e006c2e085d70f16301c0ab810d002d) (ReplayFast.packedGroup 0 0x2ca03bc00188cb0006000402288dd000a001c46288d10422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23495 : (runProg 6 (evenMask 217) (s23495,get4 s23495 0) p23495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h76 h78 h80 h84 h103 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have good : Claims4 f s23495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4166 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1180 88),Z5535,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2046,Z2946⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4814,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1402,Z5811,Z1402,Z1402⟩,(R u45 Z2299 45),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u76 Z489 76),(R (R Z5106 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1582 93),Z7064,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2517 113),Z3500⟩,⟨⟨(R Z906 u20 20),(R (R Z5178 u14 14) u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1851,(R (R Z7549 u44 44) u108 108),Z1851,Z1851⟩,(R u113 Z2719 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4184 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1237 88),Z5589,(R u88 Z1237 88),(R u88 Z1237 88)⟩,(R Z2079 u103 103),Z2984⟩,⟨⟨(R Z272 u14 14),Z4859,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1440,(R (R Z6724 u44 44) u108 108),Z1440,Z1440⟩,(R u45 Z2335 45),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z541 76),(R (R Z5123 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R (R Z7121 u44 44) u108 108),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R u113 Z2552 113),Z3581⟩,⟨⟨(R u84 Z970 84),Z5224,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1920 u103 103),(R (R Z7711 u64 64) u128 128),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2772,Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4606,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1292 93),Z5650,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2159 u44 44),Z3009⟩,⟨⟨Z320,Z4901,Z320,Z320⟩,⟨(R u29 Z1470 29),Z6860,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3337⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5141 u14 14) u78 78),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1755,(R (R Z7162 u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2603 113),Z3641⟩,⟨⟨Z1042,(R Z5285 u103 103),Z1042,Z1042⟩,⟨Z1963,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z1963,Z1963⟩,Z2797,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4763 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1354,Z5723,Z1354,Z1354⟩,(R Z2211 u44 44),(R u127 Z3044 127)⟩,⟨⟨(R u80 Z388 80),(R (R Z5089 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1507 29),(R (R Z7015 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2494 49),Z3424⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z5159 u14 14) u78 78),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1817 u103 103),Z7344,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u84 Z2663 84),Z3724⟩,⟨⟨(R u88 Z1124 88),Z5432,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2030,(R (R Z7811 u64 64) u128 128),Z2030,Z2030⟩,Z2872,(R (R Z4146 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4170 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1186,Z5556,Z1186,Z1186⟩,Z2050,Z2962⟩,⟨⟨(R u65 Z221 65),Z4823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1409,(R Z5828 u103 103),Z1409,Z1409⟩,(R u109 Z2313 109),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z505,(R (R Z5110 u14 14) u78 78),Z505,Z505⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7086,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2522,Z3531⟩,⟨⟨(R u84 Z923 84),(R (R Z5183 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1860,(R (R Z7598 u44 44) u108 108),Z1860,Z1860⟩,Z2748,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4214,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1241 88),Z5605,(R u88 Z1241 88),(R u88 Z1241 88)⟩,Z2083,Z2988⟩,⟨⟨Z292,(R Z4868 u103 103),Z292,Z292⟩,⟨(R u84 (R u76 Z1447 76) 84),Z6797,(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,(R u109 Z2358 109),(R (R u127 Z3262 127) u128 128)⟩,⟨⟨(R u76 Z545 76),(R (R Z5128 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7135,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2556 113),Z3591⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5232,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1937,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z1937,Z1937⟩,Z2777,Z3868⟩⟩,⟨⟨⟨Z88,Z4696,Z88,Z88⟩,⟨Z1309,Z5669,Z1309,Z1309⟩,Z2179,Z3029⟩,⟨⟨(R Z348 u103 103),(R (R Z5061 u14 14) u78 78),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2435,Z3352⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5145 u14 14) u78 78),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1761,(R (R Z7241 u44 44) u108 108),Z1761,Z1761⟩,(R u113 Z2613 113),Z3672⟩,⟨⟨(R u29 Z1057 29),(R Z5289 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1968,Z7773,Z1968,Z1968⟩,(R u127 Z2828 127),(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4770,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,Z2230,Z3056⟩,⟨⟨(R u1 Z408 1),(R (R Z5093 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2505 49),Z3462⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5163 u14 14) u78 78),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1822,Z7362,Z1822,Z1822⟩,Z2668,Z3756⟩,⟨⟨(R u88 Z1137 88),(R Z5482 u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2034,(R (R Z7819 u44 44) u108 108),Z2034,Z2034⟩,(R u88 Z2879 88),(R (R Z4151 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4175 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z5563 u103 103),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,Z2070,Z2972⟩,⟨⟨(R Z244 u77 77),Z4831,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1413,(R Z5835 u103 103),Z1413,Z1413⟩,(R u109 Z2319 109),Z3202⟩,⟨⟨Z525,(R (R Z5115 u14 14) u78 78),Z525,Z525⟩,⟨Z1606,Z7097,Z1606,Z1606⟩,(R u49 Z2528 49),Z3538⟩,⟨⟨Z934,(R (R Z5188 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1869 u108 108),(R (R Z7612 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2759,Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4242,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z5614,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,(R u109 Z2115 109),Z2992⟩,⟨⟨(R Z299 u78 78),(R Z4876 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6836,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,(R Z2381 u78 78),Z3320⟩,⟨⟨Z551,(R (R Z5132 u14 14) u78 78),Z551,Z551⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7139,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2575,Z3615⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5245,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1948,(R (R Z7734 u44 44) u108 108),Z1948,Z1948⟩,Z2781,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4755 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1323,(R Z5680 u103 103),Z1323,Z1323⟩,(R Z2184 u108 108),Z3033⟩,⟨⟨Z353,(R (R (R Z5065 u14 14) u78 78) u103 103),Z353,Z353⟩,⟨(R u93 Z1490 93),(R (R Z6894 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2459 u16 16) u64 64),Z3392⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5150 u14 14) u78 78),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1770,(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),Z1770,Z1770⟩,(R u113 Z2617 113),Z3684⟩,⟨⟨(R u93 Z1082 93),Z5296,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1973,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z1973,Z1973⟩,Z2841,(R (R Z4135 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4777,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1365,Z5771,Z1365,Z1365⟩,Z2235,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z5097 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z7054,Z1553,Z1553⟩,(R u113 Z2509 113),Z3467⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z7366,Z1830,Z1830⟩,(R u84 Z2672 84),Z3761⟩,⟨⟨Z1167,Z5518,Z1167,Z1167⟩,⟨Z2038,(R (R Z7825 u44 44) u108 108),Z2038,Z2038⟩,(R u49 Z2901 49),(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4180 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5574,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,Z2075,Z2978⟩,⟨⟨Z259,(R Z4841 u103 103),Z259,Z259⟩,⟨Z1426,Z5848,Z1426,Z1426⟩,(R u45 Z2330 45),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z532,(R (R (R Z5119 u14 14) u78 78) u103 103),Z532,Z532⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z3566⟩,⟨⟨(R Z960 u20 20),(R Z5214 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u45 Z1885 45),Z7689,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2768,Z3849⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4404,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1266 29),(R Z5630 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,Z2133,Z2996⟩,⟨⟨Z309,Z4885,Z309,Z309⟩,⟨(R u84 Z1457 84),(R (R Z6847 u64 64) u128 128),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u45 Z2393 45),Z3328⟩,⟨⟨Z564,(R (R Z5136 u14 14) u78 78),Z564,Z564⟩,⟨Z1737,Z7149,Z1737,Z1737⟩,(R u49 Z2588 49),Z3619⟩,⟨⟨(R u84 Z1031 84),(R Z5260 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1957,(R (R Z7747 u64 64) u128 128),Z1957,Z1957⟩,Z2785,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4759 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1342,Z5705,Z1342,Z1342⟩,(R Z2188 u108 108),(R u127 Z3038 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5069 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R (R Z6991 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u80 Z2476 80),Z3399⟩,⟨⟨(R u80 Z755 80),(R (R Z5154 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1812 u103 103),Z7323,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2645,Z3710⟩,⟨⟨Z1095,Z5310,Z1095,Z1095⟩,⟨Z1999,(R (R Z7799 u44 44) u108 108),Z1999,Z1999⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4800,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1380,(R Z5792 u103 103),Z1380,Z1380⟩,(R Z2239 u108 108),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z469,(R (R Z5102 u14 14) u78 78),Z469,Z469⟩,⟨(R u29 Z1564 29),Z7060,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2513 113),Z3493⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5173 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1839 u44 44),(R (R Z7381 u44 44) u108 108),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2681,Z3767⟩,⟨⟨(R Z1173 u24 24),Z5526,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2042,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z2042,Z2042⟩,(R u113 Z2933 113),(R (R Z4162 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4167 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1181 88),Z5536,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2047,Z2952⟩,⟨⟨(R u76 Z185 76),Z4815,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1406,(R Z5819 u103 103),Z1406,Z1406⟩,(R u45 Z2303 45),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7066,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2518 113),Z3503⟩,⟨⟨(R Z907 u20 20),(R (R Z5179 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1854,(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),Z1854,Z1854⟩,(R u113 Z2720 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5591,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R Z2080 u103 103),Z2985⟩,⟨⟨Z277,(R Z4860 u103 103),Z277,Z277⟩,⟨(R u84 Z1441 84),Z6745,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2337 45),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z542 76),(R (R Z5124 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7127 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z3582⟩,⟨⟨(R u84 Z971 84),Z5229,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1924,(R (R Z7712 u44 44) u108 108),Z1924,Z1924⟩,Z2773,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4630 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1293 93),Z5653,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2170,(R Z3021 u63 63)⟩,⟨⟨Z340,(R (R Z5058 u14 14) u78 78),Z340,Z340⟩,⟨(R u29 Z1473 29),(R (R Z6862 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3339⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5142 u14 14) u78 78),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1756,(R (R Z7166 u64 64) u128 128),Z1756,Z1756⟩,(R u113 Z2604 113),Z3644⟩,⟨⟨(R u29 Z1044 29),(R Z5286 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1965,(R (R Z7758 u64 64) u128 128),Z1965,Z1965⟩,(R u127 Z2815 127),(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4764 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,(R Z5726 u103 103),Z1355,Z1355⟩,(R Z2212 u44 44),Z3049⟩,⟨⟨(R u80 Z394 80),(R (R Z5090 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1509 29),(R (R Z7016 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2496 49),Z3427⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5160 u14 14) u78 78),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1818,(R (R Z7346 u44 44) u108 108),Z1818,Z1818⟩,Z2665,Z3735⟩,⟨⟨(R u88 Z1134 88),(R Z5435 u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2031,Z7812,Z2031,Z2031⟩,(R u88 Z2873 88),(R (R Z4147 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4171 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,(R Z5559 u103 103),Z1190,Z1190⟩,Z2067,Z2965⟩,⟨⟨(R u65 Z227 65),Z4824,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,(R Z5830 u103 103),Z1410,Z1410⟩,(R u109 Z2314 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5111 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1593 93),(R (R Z7088 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2523 49),Z3533⟩,⟨⟨(R u84 Z924 84),(R (R Z5184 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1865 u108 108),(R (R Z7604 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2749,Z3826⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4234,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1243 88),Z5606,(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u45 Z2084 45),Z2989⟩,⟨⟨(R Z294 u78 78),Z4872,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1448 84),Z6815,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u109 Z2360 109),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z546 76),(R (R Z5129 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7136 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2557 113),Z3595⟩,⟨⟨(R u84 Z1018 84),Z5233,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1940,Z7730,Z1940,Z1940⟩,Z2778,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4751 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z5673,Z1316,Z1316⟩,Z2180,(R u127 Z3030 127)⟩,⟨⟨(R Z349 u103 103),(R (R Z5062 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2456 u44 44) u64 64),Z3357⟩,⟨⟨Z724,(R (R Z5146 u14 14) u78 78),Z724,Z724⟩,⟨Z1762,(R (R Z7258 u44 44) u108 108),Z1762,Z1762⟩,(R u113 Z2614 113),Z3677⟩,⟨⟨(R u93 Z1070 93),(R Z5290 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R (R Z7775 u64 64) u128 128),Z1969,Z1969⟩,(R u127 Z2831 127),(R (R Z4131 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4772,Z141,Z141⟩,⟨Z1359,Z5750,Z1359,Z1359⟩,Z2231,Z3061⟩,⟨⟨(R Z429 u13 13),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u93 Z1533 93),(R (R Z7030 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2506 113),Z3463⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z5165 u14 14) u78 78) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1824,(R (R Z7363 u44 44) u108 108),Z1824,Z1824⟩,(R u84 Z2669 84),Z3758⟩,⟨⟨Z1140,Z5489,Z1140,Z1140⟩,⟨Z2035,(R (R Z7820 u44 44) u108 108),Z2035,Z2035⟩,(R u88 Z2882 88),(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4176 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1229 88),(R Z5564 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2072,Z2973⟩,⟨⟨Z247,Z4834,Z247,Z247⟩,⟨Z1414,Z5844,Z1414,Z1414⟩,(R u109 Z2322 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z528,(R (R Z5116 u14 14) u78 78),Z528,Z528⟩,⟨(R (R Z1627 u16 16) u24 24),Z7098,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2529 49),Z3542⟩,⟨⟨Z936,(R (R Z5190 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1870 u108 108),(R (R Z7615 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2762,Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1251 88),Z5619,(R u88 Z1251 88),(R u88 Z1251 88)⟩,(R u109 Z2116 109),Z2993⟩,⟨⟨Z300,(R Z4879 u103 103),Z300,Z300⟩,⟨(R u84 Z1454 84),(R (R Z6838 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u45 Z2383 45),Z3324⟩,⟨⟨Z555,(R (R Z5133 u14 14) u78 78),Z555,Z555⟩,⟨Z1712,Z7140,Z1712,Z1712⟩,(R u49 Z2576 49),Z3616⟩,⟨⟨(R u84 Z1025 84),Z5249,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1950,Z7738,Z1950,Z1950⟩,Z2782,Z3877⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4756 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,(R Z5683 u103 103),Z1327,Z1327⟩,(R Z2185 u108 108),Z3034⟩,⟨⟨Z354,(R (R Z5066 u14 14) u78 78),Z354,Z354⟩,⟨(R u93 Z1493 93),Z6898,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3393⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5151 u14 14) u78 78),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1789,(R (R Z7291 u64 64) u128 128),Z1789,Z1789⟩,Z2628,Z3686⟩,⟨⟨(R u93 Z1083 93),Z5301,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1974,(R (R Z7793 u64 64) u128 128),Z1974,Z1974⟩,Z2852,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4781,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1368,(R Z5789 u103 103),Z1368,Z1368⟩,(R Z2236 u108 108),(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R Z5098 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),Z7057,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113),Z3488⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,Z7368,Z1831,Z1831⟩,(R u84 Z2673 84),Z3762⟩,⟨⟨(R Z1169 u24 24),Z5521,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2039,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2039,Z2039⟩,(R u113 Z2921 113),(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4181 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5577,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,Z2076,Z2979⟩,⟨⟨Z260,Z4842,Z260,Z260⟩,⟨(R (R Z1437 u12 12) u20 20),Z5864,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u45 Z2331 45),(R Z3209 u125 125)⟩,⟨⟨(R Z533 u12 12),(R (R Z5120 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z7118,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z3572⟩,⟨⟨(R u84 Z967 84),Z5219,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1905 109),(R (R Z7690 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2769,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4554,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1281 93),Z5633,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2136,Z2997⟩,⟨⟨Z310,Z4886,Z310,Z310⟩,⟨(R u76 Z1458 76),(R (R Z6849 u44 44) u108 108),(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u45 Z2395 45),Z3331⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5138 u14 14) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1749,(R (R Z7151 u64 64) u128 128),Z1749,Z1749⟩,(R u49 Z2590 49),Z3620⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5262,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1960,(R (R Z7748 u44 44) u108 108),Z1960,Z1960⟩,Z2786,(R (R Z3977 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1343,Z5714,Z1343,Z1343⟩,Z2189,Z3041⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5070 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1502 29),(R (R Z6994 u44 44) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2482 u108 108) u128 128),Z3401⟩,⟨⟨(R u80 Z758 80),(R (R Z5155 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1813 u103 103),Z7324,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2652 u20 20),Z3716⟩,⟨⟨Z1114,Z5419,Z1114,Z1114⟩,⟨Z2000,(R (R Z7800 u44 44) u108 108),Z2000,Z2000⟩,Z2867,(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4810,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1383,(R Z5793 u103 103),Z1383,Z1383⟩,(R Z2240 u108 108),(R Z3100 u128 128)⟩,⟨⟨Z479,(R (R Z5103 u14 14) u78 78),Z479,Z479⟩,⟨(R u29 Z1565 29),(R (R Z7061 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2514 113),Z3495⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5174 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1845,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z1845,Z1845⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u88 Z1177 88),Z5527,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2043,(R u113 Z2934 113),(R (R Z4163 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4168 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1182 88),Z5546,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2048,Z2958⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4818 u103 103),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1407,(R Z5820 u103 103),Z1407,Z1407⟩,(R u45 Z2306 45),Z3158⟩,⟨⟨(R u76 Z500 76),(R (R Z5108 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1590 93),(R (R Z7067 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2519 113),Z3505⟩,⟨⟨(R u84 Z920 84),(R (R Z5180 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1856,(R (R Z7590 u44 44) u108 108),Z1856,Z1856⟩,(R Z2731 u125 125),Z3811⟩⟩,⟨⟨⟨Z35,Z4202,Z35,Z35⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5598,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,(R Z2081 u103 103),Z2986⟩,⟨⟨Z283,Z4864,Z283,Z283⟩,⟨(R u76 Z1442 76),(R (R Z6747 u64 64) u128 128),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u109 Z2356 109),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z543 76),(R (R Z5125 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),Z3585⟩,⟨⟨Z979,Z5230,Z979,Z979⟩,⟨Z1925,(R (R Z7715 u44 44) u108 108),Z1925,Z1925⟩,Z2774,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4632 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,(R Z5655 u103 103),Z1304,Z1304⟩,Z2171,(R u127 Z3026 127)⟩,⟨⟨Z343,(R (R Z5059 u14 14) u78 78),Z343,Z343⟩,⟨(R u29 Z1474 29),(R (R Z6863 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2421 109),Z3341⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5143 u14 14) u78 78),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1759,(R (R Z7169 u64 64) u128 128),Z1759,Z1759⟩,(R u113 Z2605 113),Z3649⟩,⟨⟨(R u29 Z1050 29),(R Z5287 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1966,(R (R Z7767 u64 64) u128 128),Z1966,Z1966⟩,(R u127 Z2818 127),(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4765 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1356,Z5735,Z1356,Z1356⟩,Z2215,Z3052⟩,⟨⟨(R u80 Z397 80),(R (R Z5091 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1527 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2497 49),Z3428⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5161 u14 14) u78 78),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1819,Z7353,Z1819,Z1819⟩,Z2666,Z3739⟩,⟨⟨(R u88 Z1135 88),Z5441,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2032,(R (R Z7814 u64 64) u128 128),Z2032,Z2032⟩,(R u88 Z2876 88),(R (R Z4148 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4172 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,(R Z5561 u103 103),Z1193,Z1193⟩,Z2068,Z2969⟩,⟨⟨(R u65 Z232 65),Z4828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R Z5832 u103 103),Z1411,Z1411⟩,(R u109 Z2315 109),(R Z3183 u61 61)⟩,⟨⟨Z512,(R (R Z5112 u14 14) u78 78),Z512,Z512⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7093,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2525 49),Z3534⟩,⟨⟨Z926,(R (R Z5185 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1866 u108 108),(R (R Z7605 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2750,Z3827⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4236,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z5609 u103 103),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,(R u45 Z2090 45),Z2990⟩,⟨⟨(R Z295 u78 78),Z4873,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u76 Z1449 76),Z6830,(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u109 Z2361 109),Z3317⟩,⟨⟨(R u76 Z547 76),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7137,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2558 113),Z3613⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5240,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1943,(R (R Z7731 u64 64) u128 128),Z1943,Z1943⟩,Z2779,Z3874⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4753 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1321,Z5674,Z1321,Z1321⟩,Z2182,(R u127 Z3031 127)⟩,⟨⟨(R Z350 u103 103),(R (R Z5063 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R (R Z2457 u16 16) u44 44),Z3359⟩,⟨⟨Z741,(R (R Z5148 u14 14) u78 78),Z741,Z741⟩,⟨Z1763,(R (R Z7272 u44 44) u108 108),Z1763,Z1763⟩,(R u113 Z2615 113),Z3679⟩,⟨⟨(R u93 Z1076 93),Z5294,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1971,(R (R Z7776 u44 44) u108 108),Z1971,Z1971⟩,(R Z2836 u103 103),(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨Z148,Z4773,Z148,Z148⟩,⟨Z1360,Z5757,Z1360,Z1360⟩,Z2232,Z3067⟩,⟨⟨(R u65 Z440 65),(R (R Z5095 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),(R (R Z7033 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2507 113),Z3464⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1825,Z7364,Z1825,Z1825⟩,(R u84 Z2670 84),Z3759⟩,⟨⟨Z1146,Z5499,Z1146,Z1146⟩,⟨Z2036,(R (R Z7821 u44 44) u108 108),Z2036,Z2036⟩,(R u88 Z2885 88),(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4178 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1230 88),Z5569,(R u88 Z1230 88),(R u88 Z1230 88)⟩,Z2073,Z2975⟩,⟨⟨Z250,Z4835,Z250,Z250⟩,⟨Z1417,Z5845,Z1417,Z1417⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z530,(R (R Z5117 u14 14) u78 78),Z530,Z530⟩,⟨(R (R Z1628 u24 24) u64 64),Z7099,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3543⟩,⟨⟨Z954,Z5210,Z954,Z954⟩,⟨Z1871,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1871,Z1871⟩,Z2763,Z3843⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1254,(R Z5625 u103 103),Z1254,Z1254⟩,(R u109 Z2121 109),Z2994⟩,⟨⟨Z305,(R Z4880 u103 103),Z305,Z305⟩,⟨(R u76 Z1455 76),(R (R Z6841 u44 44) u108 108),(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u45 Z2384 45),Z3325⟩,⟨⟨Z556,(R (R Z5134 u14 14) u78 78),Z556,Z556⟩,⟨Z1723,Z7143,Z1723,Z1723⟩,(R u49 Z2578 49),Z3617⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5255,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1951,(R (R Z7741 u44 44) u108 108),Z1951,Z1951⟩,Z2783,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4757 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1330,(R Z5684 u103 103),Z1330,Z1330⟩,(R Z2186 u108 108),Z3035⟩,⟨⟨Z360,(R (R Z5067 u14 14) u78 78),Z360,Z360⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z6900 u64 64) u128 128),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3395⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5152 u14 14) u78 78),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1799,Z7311,Z1799,Z1799⟩,Z2633,Z3688⟩,⟨⟨(R u93 Z1088 93),Z5303,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,(R (R Z7797 u44 44) u108 108),Z1975,Z1975⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4139 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4782,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1369,(R Z5790 u103 103),Z1369,Z1369⟩,(R Z2237 u108 108),Z3080⟩,⟨⟨(R Z455 u77 77),(R (R Z5099 u14 14) u78 78),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1555 29),Z7058,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3489⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R (R Z7377 u44 44) u108 108),Z1834,Z1834⟩,(R u84 Z2674 84),Z3763⟩,⟨⟨(R Z1171 u24 24),Z5522,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2040,(R (R Z7830 u44 44) u108 108),Z2040,Z2040⟩,(R u113 Z2927 113),(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5579,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,(R Z2077 u103 103),Z2982⟩,⟨⟨Z263,Z4850,Z263,Z263⟩,⟨(R (R Z1438 u12 12) u20 20),Z5866,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,(R u45 Z2332 45),(R u127 Z3254 127)⟩,⟨⟨(R Z536 u12 12),(R (R Z5121 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7119,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2550 113),Z3575⟩,⟨⟨(R u84 Z968 84),Z5220,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1906 109),(R (R Z7698 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2770,Z3856⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1286 93),Z5644,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2156,Z2998⟩,⟨⟨Z314,Z4887,Z314,Z314⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6853,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,(R u45 Z2397 45),Z3333⟩,⟨⟨(R u76 Z593 76),(R (R Z5139 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1750,(R (R Z7152 u44 44) u108 108),Z1750,Z1750⟩,(R u49 Z2591 49),Z3633⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5279,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1961,(R (R Z7749 u44 44) u108 108),Z1961,Z1961⟩,Z2787,(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4761 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1349,(R Z5717 u103 103),Z1349,Z1349⟩,Z2209,(R u127 Z3042 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z5071 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1504 29),(R (R Z7002 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2490 49),Z3413⟩,⟨⟨(R u80 Z759 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1814 u103 103),(R (R Z7325 u44 44) u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2660,Z3719⟩,⟨⟨(R Z1117 u24 24),Z5425,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2001,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z2001,Z2001⟩,Z2869,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4811,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1390,Z5807,Z1390,Z1390⟩,(R u45 Z2297 45),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z5104 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1567 29),Z7062,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2515 113),Z3496⟩,⟨⟨Z883,(R (R Z5175 u14 14) u78 78),Z883,Z883⟩,⟨Z1847,(R (R Z7532 u44 44) u108 108),Z1847,Z1847⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R u88 Z1178 88),Z5529,(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2044,(R u113 Z2939 113),(R (R Z4164 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4169 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1184 88),Z5552,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2049,Z2959⟩,⟨⟨(R u1 Z200 1),Z4820,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1408,(R Z5824 u103 103),Z1408,Z1408⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z5109 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1591 93),Z7084,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2521 113),Z3528⟩,⟨⟨(R u84 Z922 84),(R (R Z5181 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1857,Z7597,Z1857,Z1857⟩,Z2734,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5601,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,Z2082,Z2987⟩,⟨⟨Z286,Z4865,Z286,Z286⟩,⟨(R u76 Z1445 76),Z6776,(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u109 Z2357 109),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z544 76),(R (R Z5127 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7130 u44 44) u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3589⟩,⟨⟨Z988,Z5231,Z988,Z988⟩,⟨Z1936,(R (R Z7716 u44 44) u108 108),Z1936,Z1936⟩,Z2775,Z3866⟩⟩,⟨⟨⟨Z87,Z4694,Z87,Z87⟩,⟨Z1307,Z5660,Z1307,Z1307⟩,Z2172,Z3028⟩,⟨⟨Z347,(R (R Z5060 u14 14) u78 78),Z347,Z347⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6866 u44 44) u108 108),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u127 (R u109 Z2424 109) 127),Z3351⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5144 u14 14) u78 78),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1760,(R (R Z7172 u64 64) u128 128),Z1760,Z1760⟩,(R u113 Z2612 113),Z3656⟩,⟨⟨(R u29 Z1056 29),(R Z5288 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1967,(R (R Z7769 u44 44) u108 108),Z1967,Z1967⟩,(R u127 Z2822 127),(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4766 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1357,Z5736,Z1357,Z1357⟩,Z2229,Z3054⟩,⟨⟨(R u88 (R u80 Z399 80) 88),(R (R Z5092 u14 14) u78 78),(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u93 Z1530 93),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2502 49),Z3460⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z5162 u14 14) u78 78),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1821,(R (R Z7355 u44 44) u108 108),Z1821,Z1821⟩,(R u84 Z2667 84),Z3741⟩,⟨⟨(R u88 Z1136 88),Z5476,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2033,(R (R Z7816 u64 64) u128 128),Z2033,Z2033⟩,Z2878,(R (R Z4150 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4174 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1200,(R Z5562 u103 103),Z1200,Z1200⟩,Z2069,Z2970⟩,⟨⟨(R u65 Z233 65),(R Z4830 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z5833 u103 103),Z1412,Z1412⟩,(R u109 Z2318 109),Z3201⟩,⟨⟨Z524,(R (R Z5113 u14 14) u78 78),Z524,Z524⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7094 u64 64) u128 128),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2526 49),Z3536⟩,⟨⟨Z927,(R (R Z5187 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1868 u108 108),(R (R Z7611 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2754,Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4238,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5610,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,(R u109 Z2110 109),Z2991⟩,⟨⟨(R Z297 u78 78),Z4874,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u76 Z1451 76),Z6831,(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u109 Z2363 109),Z3319⟩,⟨⟨(R u76 Z548 76),(R (R Z5131 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7138 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2574,Z3614⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5244,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1947,(R (R Z7732 u64 64) u128 128),Z1947,Z1947⟩,Z2780,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4754 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1322,Z5678,Z1322,Z1322⟩,(R Z2183 u108 108),(R u127 Z3032 127)⟩,⟨⟨(R Z351 u103 103),(R (R Z5064 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1489 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3373⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R (R Z5149 u14 14) u78 78) u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1765,(R (R Z7275 u44 44) u108 108),Z1765,Z1765⟩,(R u113 Z2616 113),Z3680⟩,⟨⟨(R u93 Z1077 93),Z5295,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1972,(R (R Z7779 u44 44) u108 108),Z1972,Z1972⟩,Z2840,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4776 u103 103),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1362,(R Z5764 u103 103),Z1362,Z1362⟩,Z2233,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u65 Z441 65),(R (R Z5096 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1552 u78 78),(R (R Z7046 u44 44) u108 108),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2508 113),Z3465⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z7365,Z1828,Z1828⟩,Z2671,Z3760⟩,⟨⟨Z1148,Z5501,Z1148,Z1148⟩,⟨Z2037,(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),Z2037,Z2037⟩,(R Z2887 u128 128),(R (R Z4155 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4179 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1231 88),Z5572,(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2074,Z2976⟩,⟨⟨Z251,Z4836,Z251,Z251⟩,⟨Z1420,Z5847,Z1420,Z1420⟩,Z2329,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z531,(R (R Z5118 u14 14) u78 78),Z531,Z531⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7100 u44 44) u108 108),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2531 49),Z3564⟩,⟨⟨(R Z959 u20 20),Z5213,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1873 45),(R (R Z7629 u64 64) u128 128),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2764,Z3847⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4362,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),(R Z5629 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2122 109),Z2995⟩,⟨⟨Z308,(R Z4881 u103 103),Z308,Z308⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6845,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,(R u45 Z2386 45),Z3327⟩,⟨⟨Z557,(R (R Z5135 u14 14) u78 78),Z557,Z557⟩,⟨Z1735,(R (R Z7145 u44 44) u108 108),Z1735,Z1735⟩,(R u49 Z2579 49),Z3618⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5256,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1956,Z7745,Z1956,Z1956⟩,Z2784,Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4758 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R Z5685 u103 103),Z1341,Z1341⟩,Z2187,(R u127 Z3037 127)⟩,⟨⟨Z366,(R (R Z5068 u14 14) u78 78),Z366,Z366⟩,⟨Z1500,Z6984,Z1500,Z1500⟩,(R u80 Z2470 80),Z3397⟩,⟨⟨(R Z750 u13 13),(R (R Z5153 u14 14) u78 78),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1800,Z7315,Z1800,Z1800⟩,Z2639,Z3708⟩,⟨⟨Z1091,Z5307,Z1091,Z1091⟩,⟨Z1976,(R (R Z7798 u44 44) u108 108),Z1976,Z1976⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4799,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1370,(R Z5791 u103 103),Z1370,Z1370⟩,(R Z2238 u108 108),Z3087⟩,⟨⟨Z459,(R (R Z5100 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1556 29),Z7059,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3491⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5172 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,(R (R Z7380 u44 44) u108 108),Z1837,Z1837⟩,Z2675,Z3764⟩,⟨⟨(R Z1172 u24 24),(R Z5524 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2041,(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),Z2041,Z2041⟩,(R u113 Z2928 113),(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4183 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1236 88),Z5588,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R Z2078 u103 103),Z2983⟩,⟨⟨Z266,(R Z4851 u103 103),Z266,Z266⟩,⟨(R (R Z1439 u12 12) u20 20),Z5869,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u45 Z2334 45),(R u127 Z3255 127)⟩,⟨⟨(R u76 Z539 76),(R (R Z5122 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z7120,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2551 113),Z3579⟩,⟨⟨(R u84 Z969 84),Z5223,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 Z1917 109),(R (R Z7705 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2771,Z3860⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1287 93),Z5645,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2157 u44 44),Z2999⟩,⟨⟨Z317,Z4898,Z317,Z317⟩,⟨(R u29 Z1468 29),(R (R Z6856 u44 44) u108 108),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2409 109),Z3335⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1752,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z1752,Z1752⟩,(R u113 Z2602 113),Z3639⟩,⟨⟨(R u84 Z1039 84),Z5283,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1962,(R (R Z7751 u44 44) u108 108),Z1962,Z1962⟩,Z2791,(R (R Z3979 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4762 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1353,Z5718,Z1353,Z1353⟩,(R Z2210 u44 44),(R u127 Z3043 127)⟩,⟨⟨Z380,(R (R Z5088 u14 14) u78 78),Z380,Z380⟩,⟨(R u29 Z1505 29),(R (R Z7009 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2492 49),Z3417⟩,⟨⟨(R Z776 u77 77),(R (R Z5158 u14 14) u78 78),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1815,(R (R Z7331 u64 64) u128 128),Z1815,Z1815⟩,(R u84 Z2661 84),Z3722⟩,⟨⟨(R Z1119 u24 24),Z5426,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2002,(R (R Z7807 u64 64) u128 128),Z2002,Z2002⟩,(R u88 Z2870 88),(R (R Z4145 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4813,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1393,Z5809,Z1393,Z1393⟩,(R u45 Z2298 45),(R Z3102 u108 108)⟩,⟨⟨(R u76 Z488 76),(R (R Z5105 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1580 93),Z7063,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2516 113),Z3498⟩,⟨⟨(R Z905 u20 20),(R (R Z5176 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1850,(R (R Z7539 u44 44) u108 108),Z1850,Z1850⟩,(R u113 Z2714 113),Z3797⟩,⟨⟨(R u88 Z1179 88),(R Z5534 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,Z2045,(R Z2942 u125 125),(R (R Z4165 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23495 ok23495)
