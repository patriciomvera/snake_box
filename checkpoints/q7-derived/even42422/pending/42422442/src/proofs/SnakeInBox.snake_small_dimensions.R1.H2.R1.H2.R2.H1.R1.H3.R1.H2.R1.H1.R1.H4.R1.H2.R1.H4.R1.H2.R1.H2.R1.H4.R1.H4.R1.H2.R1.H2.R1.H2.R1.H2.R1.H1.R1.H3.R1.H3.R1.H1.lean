import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s39368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544365527102) (lf 57349) (lf 57349)) (node (lf 11745468587) (lf 1966192) (lf 11745468587) (lf 11745468587)) (node (lf 125358017413317) (lf 1130533260654116912) (lf 125358017413317) (lf 125358017413317)) (node (lf 1892581) (lf 8707691961886615994416) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3211553) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781505959783715651726) (lf 131951865233436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663051) (lf 7674476113383164837896) (lf 1663051) (lf 1663051)) (lf 131957033566408)) (node (node (lf 11745222791) (lf 3408215) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 8855337970971087274030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755344) (lf 6789140487533087719438) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129856946257)) (node (node (lf 12282159251) (lf 105562780467216) (lf 12282159251) (lf 12282159251)) (node (lf 2056383) (lf 1130517865209397262) (lf 2056383) (lf 2056383)) (node (lf 6510288983) (lf 7674638258362913259556) (lf 6510288983) (lf 6510288983)) (lf 138554908639412))) (node (node (node (lf 2483101701) (lf 141304224686273) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 109962840309806) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789254) (lf 1130517868833275972) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852564517) (lf 9076861030542101807152) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 109962840309806) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100344827939107644646129676) (lf 7969885227341442498568) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727060930637)) (node (node (lf 26939175837705) (lf 3211625) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104703966975552176150) (lf 8855355999663247949896) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709085556881) (lf 8781623034677966864398) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107185)) (node (node (lf 103364630315148) (lf 109960827043856) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953559221) (lf 1130531059751780372) (lf 12953559221) (lf 12953559221)) (node (lf 761883) (lf 7674728330355460833316) (lf 761883) (lf 761883)) (lf 140204310323383))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 109963377180726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 1130522267685158992) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 8560262135479863541828) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720901) (lf 3359035) (lf 86321394720901) (lf 86321394720901)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 6493992581253686394892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127590605)) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010591510958326464662) (lf 1130500272620437512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852302357) (lf 7969930269934786052116) (lf 7852302357) (lf 7852302357)) (lf 141303419117745)) (node (node (lf 158336117080080) (lf 7379562399781945344016) (lf 158336117080080) (lf 158336117080080)) (node (lf 8523341871) (lf 1130500274499485732) (lf 8523341871) (lf 8523341871)) (node (lf 8389402717) (lf 8560226089090658467876) (lf 8389402717) (lf 8389402717)) (lf 7852466233))) (node (node (node (lf 13355786375) (lf 3244301) (lf 13355786375) (lf 13355786375)) (node (lf 97318524510375) (lf 138551887888456) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 1130537662458789992) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 9076861052532334362712) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3211591) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 7084333445201925619756) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855844003982) (lf 8781442889593360089100) (lf 130855844003982) (lf 130855844003982)) (lf 13503584177088541540398)) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (node (lf 12886417588) (lf 1130504670935449612) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415303) (lf 9076861016248450646038) (lf 135804250415303) (lf 135804250415303)) (lf 2007157)) (node (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 141300197744825) (lf 1130517866820010022) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523620447) (lf 1153049058962374692) (lf 8523620447) (lf 8523620447)) (lf 14020088513050675216444)))) (node (node (node (node (lf 155659) (lf 1153061709118619886) (lf 155659) (lf 155659)) (node (lf 1053937981860438154) (lf 98967589650476) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 125358017388676) (lf 140754334122032) (lf 125358017388676) (lf 125358017388676)) (node (lf 1990887) (lf 1153029268558086192) (lf 1990887) (lf 1990887))) (node (node (lf 109960357789828) (lf 3195173) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416622125) (lf 7527136358968959959068) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925323) (lf 7969732104954111623176) (lf 1925323) (lf 1925323)) (lf 109412288176133265261412394)) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 8855355988668131672116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206733) (lf 7969732108252646506510) (lf 15101206733) (lf 15101206733)) (lf 62129856716849)) (node (node (lf 14429642887) (lf 131951059927056) (lf 14429642887) (lf 14429642887)) (node (lf 1126004373065187498) (lf 1130534357884059662) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 729161) (lf 8781442902787499622436) (lf 729161) (lf 729161)) (lf 7986896951))) (node (node (node (lf 4630618117) (lf 1157564759124345024) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 131953073193006) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 1130534361507938372) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8781587028970692018232) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 3178801) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030849709) (lf 100067638165556) (lf 132503030849709) (lf 132503030849709)) (node (lf 112713566560397) (lf 9002947931467330224136) (lf 112713566560397) (lf 112713566560397)) (lf 110016382146554406048989228)) (node (node (lf 44533509398541) (lf 3359083) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669491) (lf 9371954905720602493000) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353681) (lf 6493992585651732906004) (lf 132506252353681) (lf 132506252353681)) (lf 141303419363537)) (node (node (lf 990895282651824268) (lf 138548129792016) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685058221) (lf 1130538756333289492) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 8781532974780047196196) (lf 680011) (lf 680011)) (lf 1144050111280234678))) (node (node (node (lf 1543577607) (lf 3514795) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060971) (lf 138550679928886) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 1130537660848177232) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 7969930297422576746566) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479126669) (lf 3375425) (lf 112710479126669) (lf 112710479126669)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 14027415751) (lf 7674584201973245181964) (lf 14027415751) (lf 14027415751)) (lf 9298240007368016167084)) (node (node (lf 792713258540826760) (lf 3375481) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9076653869361651826838) (lf 1130517864806744072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711091220) (lf 6125057705276382412822) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 9445818464107209818288)) (node (node (lf 1315079681447600132) (lf 8855337954478412857360) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 17114341567) (lf 1130517866685792292) (lf 17114341567) (lf 17114341567)) (node (lf 761885) (lf 9076734923155465437220) (lf 761885) (lf 761885)) (lf 1693418338057388088))) (node (node (node (lf 11208417415) (lf 3211535) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221927) (lf 138552156323916) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502109321) (lf 1130537662727225452) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274569) (lf 1153056759033544792) (lf 7047274569) (lf 7047274569))) (node (node (lf 1215997189231337482) (lf 3342663) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 134702591025331) (lf 8855247897879028072492) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395977) (lf 9076680866765797359628) (lf 53331750395977) (lf 53331750395977)) (lf 132507192090799)) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499739) (lf 1130522263121756172) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 7305658340891777351716) (lf 118211661586583) (lf 118211661586583)) (lf 8389566565)) (node (node (lf 1324114369164197927) (lf 131951865233436) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 869299194305118384) (lf 1130534359494672422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510288977) (lf 6789194543922755797030) (lf 6510288977) (lf 6510288977)) (lf 141304224719069)))) (node (node (node (node (lf 1204357) (lf 1148555360443678910) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 112161729380396) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468229558448218118) (lf 1130522266074546232) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7315726437) (lf 8707800048277673082928) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3162407) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 100067101294636) (lf 62126769446959) (lf 62126769446959)) (node (lf 59928551710789) (lf 7969786148149640167432) (lf 59928551710789) (lf 59928551710789)) (lf 15772246187)) (node (node (lf 44531361898509) (lf 3440993) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508519) (lf 7896107283534492270646) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 9002749776382260445198) (lf 16174948553) (lf 16174948553)) (lf 62129454063665)) (node (node (lf 237595) (lf 6346382602065745772560) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 1130494775867523092) (lf 4362575901) (lf 4362575901)) (node (lf 123159866687688) (lf 7231952429390097743908) (lf 123159866687688) (lf 123159866687688)) (lf 7986667575))) (node (node (node (lf 9463472261) (lf 1157563658807279808) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 105565196386356) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453641) (lf 1130517868967493702) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 9003074058645175894072) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017446539126980612) (lf 3326257) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 138550545711156) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912724033677) (lf 6051171644292049518604) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639757)) (node (node (lf 5436219409) (lf 3309933) (lf 5436219409) (lf 5436219409)) (node (lf 135802102669479) (lf 9372026971011221946454) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 7969732111551181389844) (lf 16309215443) (lf 16309215443)) (lf 132507057856721)) (node (node (lf 1556630) (lf 7084324422609508073488) (lf 1556630) (lf 1556630)) (node (lf 16980091053) (lf 1130500273559961622) (lf 16980091053) (lf 16980091053)) (node (lf 2056413) (lf 7674737337554715590692) (lf 2056413) (lf 2056413)) (lf 7986913385))) (node (node (node (lf 2617368583) (lf 3211529) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060943) (lf 117660629778496) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1130531064315183192) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 8560262142076933308496) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3522881) (lf 112711552835717) (lf 112711552835717)) (node (lf 1089971177462849682) (lf 139651399532616) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14027382927) (lf 8781388846397831544844) (lf 14027382927) (lf 14027382927)) (lf 9298240007367613317292)) (node (node (lf 936845489248256136) (lf 3506553) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3825655861) (lf 1130534357481406472) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 7305649325995941199894) (lf 65426915254295) (lf 65426915254295)) (lf 7986896947)) (node (node (lf 10773348927599370608644) (lf 8265105194513416765456) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1564847) (lf 1130534359360454692) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 8781623046772594769956) (lf 15101305037) (lf 15101305037)) (lf 1040507))) (node (node (node (lf 1122313) (lf 3457297) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 139652339056726) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035209) (lf 140754334613612) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040712) (lf 1153055660864077932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956871) (lf 3178833) (lf 9731956871) (lf 9731956871)) (node (lf 134702859493557) (lf 7527172396562072010796) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 8560262104693537964044) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735727)) (node (node (lf 98966516703378) (lf 3506559) (lf 98966516703378) (lf 98966516703378)) (node (lf 352283) (lf 1130537656284774412) (lf 352283) (lf 352283)) (node (lf 972895731106496662) (lf 8707610890496253411364) (lf 972895731106496662) (lf 972895731106496662)) (lf 8389566517)) (node (node (lf 100067236438150) (lf 1425454) (lf 100067236438150) (lf 100067236438150)) (node (lf 1153027620231119024) (lf 1130504673351368752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214430691536) (lf 8781623047872106397734) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 9445872513900345000124)))) (node (node (node (node (lf 80273610948740) (lf 141304358904033) (lf 80273610948740) (lf 80273610948740)) (node (lf 90673421238059478307651596) (lf 139649520484396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503794375) (lf 1130537659237564472) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 8707836077074692112432) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3309863) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 131952938975276) (lf 62125695672337) (lf 62125695672337)) (node (lf 59928551661581) (lf 7674728314962298044424) (lf 59928551661581) (lf 59928551661581)) (lf 62129722712141)) (node (node (lf 3288473615) (lf 3195235) (lf 3288473615) (lf 3288473615)) (node (lf 65425170161703) (lf 9298077847537477845046) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948497) (lf 6789194530728616263694) (lf 16174948497) (lf 16174948497)) (lf 13577312604388730732592)) (node (node (lf 4093878285) (lf 94567664025616) (lf 4093878285) (lf 4093878285)) (node (lf 8389107765) (lf 1130512368053829652) (lf 8389107765) (lf 8389107765)) (node (lf 15034163400) (lf 8560118002699601379364) (lf 15034163400) (lf 15034163400)) (lf 69826975031351))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 131953475846196) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933703852101) (lf 1130534361642156102) (lf 48933703852101) (lf 48933703852101)) (node (lf 9003074085041038983332) (lf 7969885260326791331908) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112709673787531) (lf 3424567) (lf 112709673787531) (lf 112709673787531)) (node (lf 1080961229026328720) (lf 112162400469046) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130305886822541) (lf 7674512144379207122956) (lf 130305886822541) (lf 130305886822541)) (lf 132507057823917)) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968418967) (lf 1130484879457419272) (lf 135801968418967) (lf 135801968418967)) (node (lf 5570600981) (lf 8707655917696434176020) (lf 5570600981) (lf 5570600981)) (lf 132507057660081)) (node (node (lf 6509797393) (lf 9297933711458680799248) (lf 6509797393) (lf 6509797393)) (node (lf 4362592303) (lf 1130533258909286422) (lf 4362592303) (lf 4362592303)) (node (lf 137453719142602) (lf 9002902910864219226148) (lf 137453719142602) (lf 137453719142602)) (lf 7986815033))) (node (node (node (lf 4765048839) (lf 3326217) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 139650862661696) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614601) (lf 1130538760896692312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577847527) (lf 9076843033735778336848) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64324987412517) (lf 131955757547606) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040681615) (lf 7231916387398939181068) (lf 16040681615) (lf 16040681615)) (lf 69826438324271)) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 1130484879725854732) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215052822) (lf 8781388851895389683734) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16443662515)) (node (node (lf 125356406571173) (lf 95667980976156) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362575929) (lf 1130500274633703462) (lf 4362575929) (lf 4362575929)) (node (lf 14832738461) (lf 8707908128071660404772) (lf 14832738461) (lf 14832738461)) (lf 2056427))) (node (node (node (lf 1188989884648439812) (lf 3211543) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 1130538762775740532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131957033582820)) (node (node (lf 11745239183) (lf 3375445) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460773) (lf 7527091332868290822190) (lf 134702859460773) (lf 134702859460773)) (node (lf 62128917192721) (lf 6051198666989325418510) (lf 62128917192721) (lf 62128917192721)) (lf 16040911023)) (node (node (lf 1252030384766599174) (lf 94567664025616) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1548459) (lf 1130494775464869902) (lf 1548459) (lf 1548459)) (node (lf 1777753) (lf 1153012775078117412) (lf 1777753) (lf 1777753)) (lf 1135041812513980596)) (node (node (lf 1035927981531652230) (lf 1638472) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953940561512800755716) (lf 1130522265537675312) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140752589619408) (lf 7305739412282139934768) (lf 140752589619408) (lf 140752589619408)) (lf 69826975227967))))) (node (node (node (node (node (lf 90117) (lf 141304358953199) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 2064508) (lf 11611234443) (lf 11611234443)) (node (lf 112163609419908) (lf 1130534360165761072) (lf 112163609419908) (lf 112163609419908)) (node (lf 1925349) (lf 8781478938181588418608) (lf 1925349) (lf 1925349))) (node (node (lf 79174032212100) (lf 3244321) (lf 79174032212100) (lf 79174032212100)) (node (lf 8781505959783715618958) (lf 138548935098396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5167996939) (lf 6789041405042750504968) (lf 5167996939) (lf 5167996939)) (lf 1925227)) (node (node (lf 1171591) (lf 3424599) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759956) (lf 8855355985369596788782) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078722576) (lf 7231862345302922264590) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 62129856946225)) (node (node (lf 14429642899) (lf 109960827043856) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 1130522263255973902) (lf 1466539) (lf 1466539)) (node (lf 5973401673) (lf 7969786163542802956324) (lf 5973401673) (lf 5973401673)) (lf 2023543))) (node (node (node (lf 4630585349) (lf 141304224555201) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 112161863598126) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 1130522266879852612) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1153051258790969392) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957888523) (lf 3506477) (lf 24740957888523) (lf 24740957888523)) (node (lf 11216124835161333678096) (lf 117659421818926) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100344827939109294114897932) (lf 8560181037701221892104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727060930605)) (node (node (lf 44531361882121) (lf 3228009) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 8265105225299742343240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579089) (lf 1153040261392826382) (lf 132505178579089) (lf 132505178579089)) (lf 141303419363561)) (node (node (lf 120956816359564) (lf 112159850332176) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953559213) (lf 1130533258775068692) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 7969876235535350530084) (lf 778323) (lf 778323)) (lf 140204310192311))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 1130531063778312272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 9076770969544670511172) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743109) (lf 3391803) (lf 95117487743109) (lf 95117487743109)) (node (lf 3691405331) (lf 109964048269376) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898132620) (lf 6789140486433576091660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307497500845)) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 1130504670667014152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711205956) (lf 8560262109091584475156) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 9445818464107210014928)) (node (node (lf 158336117374992) (lf 8855301925681393827856) (lf 158336117374992) (lf 158336117374992)) (node (lf 12953575607) (lf 1130504672546062372) (lf 12953575607) (lf 12953575607)) (node (lf 6510321693) (lf 8707800041680603316260) (lf 6510321693) (lf 6510321693)) (lf 7047159865))) (node (node (node (lf 10134610055) (lf 3260685) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 139651399532616) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035269) (lf 1130538761970434152) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 1153051261475323992) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 8855220876281263800364) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855843971214) (lf 1153018271025725452) (lf 130855843971214) (lf 130855843971214)) (lf 13503584176538450182190)) (node (node (lf 945853788350218387) (lf 3506557) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516157) (lf 1130511268005314572) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 6494001601647080685604) (lf 119311441649815) (lf 119311441649815)) (lf 8389566579)) (node (node (lf 30239724199943) (lf 112160655638556) (lf 30239724199943) (lf 30239724199943)) (node (lf 141300197744817) (lf 1130522264866586662) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604055) (lf 9076861023945032040484) (lf 8523604055) (lf 8523604055)) (lf 14020088513050138345532)))) (node (node (node (node (lf 1161938600137375748) (lf 9445881521099734106302) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1417261) (lf 100067101294636) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1130511270958104632) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 7969885249331675054128) (lf 1990891) (lf 1990891))) (node (node (lf 109960827576454) (lf 3227941) (lf 109960827576454) (lf 109960827576454)) (node (lf 26941189365777) (lf 8855337961075482624028) (lf 26941189365777) (lf 26941189365777)) (node (lf 1663115) (lf 7969741112153366380552) (lf 1663115) (lf 1663115)) (lf 16040960235)) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 8560027918612425900046) (lf 16174948557) (lf 16174948557)) (lf 62129722695761)) (node (node (lf 14429905047) (lf 138548129792016) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 1130537656418992142) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 9002803831672416895012) (lf 6510288969) (lf 6510288969)) (lf 8523800663))) (node (node (node (lf 2483200005) (lf 1157564759124213952) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 138550143057966) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 1130537660042870852) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 9076734934150581715000) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3211569) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030849681) (lf 109963242962996) (lf 132503030849681) (lf 132503030849681)) (node (lf 130305886871693) (lf 8560262102494514708488) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091627)) (node (node (lf 3288473609) (lf 3178861) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091751) (lf 9298239987019668127816) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609772716176) (lf 6789140490831622602772) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 141303419363505)) (node (node (lf 12819030159) (lf 139647641436176) (lf 12819030159) (lf 12819030159)) (node (lf 12685058205) (lf 140754333892628) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 9002893903664964468772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1112522164304265398))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745161) (lf 1130538760359821392) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 8560226107782356140102) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552868493) (lf 3408193) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308936883) (lf 117661166649416) (lf 16308936883) (lf 16308936883)) (node (lf 16040730827) (lf 7969732107153134878732) (lf 16040730827) (lf 16040730827)) (lf 8855504637150434525356)) (node (node (lf 936828446616682632) (lf 3408249) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 1130522262853320712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 6493992586751244533782) (lf 1761367) (lf 1761367)) (lf 9445818463007429755056)) (node (node (lf 1315106070263595045) (lf 8265060158517142978576) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 12819292335) (lf 1130522264732368932) (lf 12819292335) (lf 12819292335)) (node (lf 8389369933) (lf 1153035864822644772) (lf 8389369933) (lf 8389369933)) (lf 1693417238545760312))) (node (node (node (lf 13355901063) (lf 3244303) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 139651667968076) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 1108015258624950299) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161893) (lf 9076861061328427384936) (lf 7584161893) (lf 7584161893))) (node (node (lf 1215997189231337478) (lf 3391821) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702322573477) (lf 9297969755648862617644) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843418185) (lf 7969930265536739541004) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735783)) (node (node (lf 99516339626131) (lf 3408255) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 1130531059214909452) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 7674593222366639472676) (lf 135804116164759) (lf 135804116164759)) (lf 1024117)) (node (node (lf 1324114368627269638) (lf 138548935098396) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 9445602264933595545776) (lf 1130537658029604902) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944728738600517712) (lf 7969786164642314584102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224719037)))) (node (node (node (node (lf 1138823) (lf 141304359002353) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 117659287601196) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736550504451858438) (lf 1130531062167699512) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852597349) (lf 9076734929752535203888) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 3211559) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62125695688721) (lf 105564659515436) (lf 62125695688721) (lf 62125695688721)) (node (lf 59928820162629) (lf 1153018270757289992) (lf 59928820162629) (lf 59928820162629)) (lf 9224444023324234301610)) (node (node (lf 1140973577) (lf 3490145) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508503) (lf 8265042165009354391606) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027399313) (lf 9076536752677232869390) (lf 14027399313) (lf 14027399313)) (lf 13577312605488510992432)) (node (node (lf 1286173) (lf 6715317483540607893520) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 1130500273425743892) (lf 8389140541) (lf 8389140541)) (node (lf 15034163414) (lf 7305739405685070168100) (lf 15034163414) (lf 15034163414)) (lf 69826975260759))) (node (node (node (lf 10000343173) (lf 3162371) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 109963242962996) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 1130522267014070342) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 9076861034940148318264) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136398098436) (lf 3424565) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132504104607889) (lf 139650057355316) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306155323533) (lf 6051198665889813790732) (lf 130306155323533) (lf 130306155323533)) (lf 130307900154029)) (node (node (lf 82209907429028706310520840) (lf 3162479) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 135802102669463) (lf 137997836312584) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 8560027921910960783380) (lf 14430134419) (lf 14430134419)) (lf 132507057856689)) (node (node (lf 1556622) (lf 7379472327789397770256) (lf 1556622) (lf 1556622)) (node (lf 16980091037) (lf 1130512368188047382) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 7969885242734605287460) (lf 1728715) (lf 1728715)) (lf 7986913369))) (node (node (node (lf 4764852231) (lf 3227913) (lf 4764852231) (lf 4764852231)) (node (lf 25841409253391) (lf 123158187999296) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 1130533263338471512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 8781623070961850581072) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3547567) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 131955086458956) (lf 1482805) (lf 1482805)) (node (lf 16040730767) (lf 9002749775282748817420) (lf 16040730767) (lf 16040730767)) (lf 1957999)) (node (node (lf 936845489248239752) (lf 3539321) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362543159) (lf 1130537656016338952) (lf 4362543159) (lf 4362543159)) (node (lf 65426780905495) (lf 7674584207470803320854) (lf 65426780905495) (lf 65426780905495)) (lf 111830139851395719213236274)) (node (node (lf 99517413499013) (lf 9298239956233342550032) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 1130537657895387172) (lf 17114325167) (lf 17114325167)) (node (lf 16980386013) (lf 9002983975657512042532) (lf 16980386013) (lf 16980386013)) (lf 2072827))) (node (node (node (lf 1188959098322862084) (lf 3195157) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131403384971407) (lf 131956428636256) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 1130537662861443182) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 1153056760375722092) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731956871) (lf 3211601) (lf 9731956871) (lf 9731956871)) (node (lf 101716973625493) (lf 8855337969871575646252) (lf 101716973625493) (lf 101716973625493)) (node (lf 62127843418129) (lf 9076861010750892507148) (lf 62127843418129) (lf 62127843418129)) (lf 16175194287)) (node (node (lf 98966046916740) (lf 3539327) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558540946620442) (lf 1130538755796418572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1108004270019068054) (lf 8781397866791225835556) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104664576181)) (node (node (lf 126456052433063) (lf 1474612) (lf 126456052433063) (lf 126456052433063)) (node (lf 1153027620096901296) (lf 1130511270421233712) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 123709823844560) (lf 1153040263003439142) (lf 123709823844560) (lf 123709823844560)) (lf 9445872513899808129212)))) (node (node (node (node (lf 1089541) (lf 141304358904001) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 15503909063) (lf 1130538758749208632) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 8781623053369664536624) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 139649520484396) (lf 62126769446929) (lf 62126769446929)) (node (lf 100344237589254090412032012) (lf 7969876220142187741192) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792478797)) (node (node (lf 5435957263) (lf 3309923) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 7969786151448175050766) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107241)) (node (node (lf 85837127663780156267462668) (lf 95667175669776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 1130517865612050452) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 8707691955289546227748) (lf 778333) (lf 778333)) (lf 140204310421719))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 138550545711156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 1130537660177088582) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 8560181070686570725444) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3522871) (lf 95118293049483) (lf 95118293049483)) (node (lf 8855301943827497320592) (lf 117659958689846) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130306960629901) (lf 7969660049559096819724) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091597)) (node (node (lf 97316511015049) (lf 3342703) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015642742935) (lf 1130485978969063432) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852466245) (lf 9076590799171296296980) (lf 7852466245) (lf 7852466245)) (lf 141303419314385)) (node (node (lf 6510092317) (lf 7084333429808762830864) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 1130534358420930582) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 9076689887159191650340) (lf 1810525) (lf 1810525)) (lf 7986683961))) (node (node (node (lf 9597689991) (lf 3522827) (lf 9597689991) (lf 9597689991)) (node (lf 91276186993368266130636814) (lf 112163608428616) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906183) (lf 140754334449752) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 9076861048134287851600) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582794) (lf 3293509) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 139652339056726) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 7674638245168773726220) (lf 16040648847) (lf 16040648847)) (lf 13503584177088541573222)) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 1130493675819008012) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748167) (lf 9002749780780306956310) (lf 119311441748167) (lf 119311441748167)) (lf 16577880275)) (node (node (lf 125355869642884) (lf 98966515908636) (lf 125355869642884) (lf 125355869642884)) (node (lf 4362543153) (lf 1130504672680280102) (lf 4362543153) (lf 4362543153)) (node (lf 16980353181) (lf 8781695104366632828964) (lf 16980353181) (lf 16980353181)) (lf 2072701))) (node (node (node (lf 1188989885118226438) (lf 3277079) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7010555477762724118670) (lf 98966515908636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262138234951729288) (lf 140754334679156) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1080992019110461640)) (node (node (lf 11745222795) (lf 3391829) (lf 11745222795) (lf 11745222795)) (node (lf 134702859460757) (lf 9371765740242601426990) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078755400) (lf 6051207674188580175886) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 9372026984762366017710)) (node (node (lf 1252047976952643590) (lf 95667175669776) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 2056381) (lf 1130504671069667342) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 6789194542823244169252) (lf 6510288983) (lf 6510288983)) (lf 138554908754100)) (node (node (lf 1400875) (lf 1671244) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 1130531061630828592) (lf 125907840344261) (lf 125907840344261)) (node (lf 843877) (lf 7674674293757002055728) (lf 843877) (lf 843877)) (lf 14093884496544902529118))))) (node (node (node (node (node (lf 155653) (lf 141304358953151) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 2080894) (lf 15772000427) (lf 15772000427)) (node (lf 1026932878649892996) (lf 1130537658700693552) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990885) (lf 9076626843361478115376) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 3277089) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 9297933718055750565916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679563) (lf 6493992579054663139336) (lf 1679563) (lf 1679563)) (lf 7449976939)) (node (node (lf 11745222791) (lf 3490135) (lf 11745222791) (lf 11745222791)) (node (lf 9002839869819446395028) (lf 9371909855430677545006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461164236816) (lf 7305649321597894688782) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 62129856913489)) (node (node (lf 118209782145171) (lf 112159850332176) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 1130531059349127182) (lf 2056371) (lf 2056371)) (node (lf 6510288969) (lf 8560081973902582349860) (lf 6510288969) (lf 6510288969)) (lf 8523800691))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 117659421818926) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 1130531062973005892) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7969930289725995352120) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 3359023) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124835161333661712) (lf 131953073193006) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 114912724082829) (lf 7969930263337716285448) (lf 114912724082829) (lf 114912724082829)) (lf 62129722466349)) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 8855401035659521736776) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 9076861011850404134926) (lf 132506252353737) (lf 132506252353737)) (lf 132507192074449)) (node (node (lf 120958896808084) (lf 117657408552976) (lf 120958896808084) (lf 120958896808084)) (node (lf 12953559197) (lf 1130534358286712852) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 8560172045895129923620) (lf 778315) (lf 778315)) (lf 1144050111280365782))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 1130533262801600592) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 9076861041537218084932) (lf 7986864231) (lf 7986864231))) (node (node (lf 112709673787525) (lf 3522875) (lf 112709673787525) (lf 112709673787525)) (node (lf 7717969971) (lf 112163071557696) (lf 7717969971) (lf 7717969971)) (node (lf 8707854107422429315212) (lf 7231862344203410636812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 3359091) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711205908) (lf 9076861015148939018260) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 9445818464107210014896)) (node (node (lf 1297089473536032784) (lf 9298023783451228373008) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 12953575599) (lf 1130511269615927332) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 8781587017975575740452) (lf 761933) (lf 761933)) (lf 1693418338862825528))) (node (node (node (lf 11208351879) (lf 3326221) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155303) (lf 117661435084876) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912455598217) (lf 140754334580840) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 1153052360986968152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1215980696489771014) (lf 3260743) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 101716973740197) (lf 9371729710346070769708) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 7305793435686459179020) (lf 130855441318030) (lf 130855441318030)) (lf 140203907735787)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 499763) (lf 1130512367516958732) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 6789149506826970382372) (lf 135804250415255) (lf 135804250415255)) (lf 958579)) (node (node (lf 56628540203047) (lf 117658213859356) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557171377) (lf 1130531060959739942) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843297) (lf 9076897052742051069988) (lf 1843297) (lf 1843297)) (lf 114852565098911132447113276)))) (node (node (node (node (lf 1106053) (lf 1153061709118619838) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 1468229559387750471) (lf 1130512370469748792) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 133056612319460) (lf 1153030368069730352) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 109960827576452) (lf 3309861) (lf 109960827576452) (lf 109960827576452)) (node (lf 62125695688749) (lf 95669054717996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679437) (lf 6789194527430081380360) (lf 1679437) (lf 1679437)) (lf 15906726059)) (node (node (lf 1140973581) (lf 3375457) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 9298239976024551850036) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432081) (lf 8707601871202370748430) (lf 14027432081) (lf 14027432081)) (lf 62129722695729)) (node (node (lf 118209782145159) (lf 139647641436176) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 140754333843470) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 9076590807967389319204) (lf 123709622509769) (lf 123709622509769)) (lf 8523800631))) (node (node (node (lf 4630683653) (lf 9482770506746634698944) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511117) (lf 139649654702126) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852103) (lf 1130538759554515012) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 9076770962947600744504) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 112162266251316) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510062301381) (lf 8781623031379431981064) (lf 121510062301381) (lf 121510062301381)) (lf 132507057873101)) (node (node (lf 5435957257) (lf 3195245) (lf 5435957257) (lf 5435957257)) (node (lf 135802505339063) (lf 9372081006510169096264) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728595) (lf 7305649324896429572116) (lf 1728595) (lf 1728595)) (lf 132507191877809)) (node (node (lf 12751913102) (lf 6420241635954756255760) (lf 12751913102) (lf 12751913102)) (node (lf 16980091061) (lf 1130493676490096662) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 9076680879959936892964) (lf 1810643) (lf 1810643)) (lf 1144050110474928310))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060967) (lf 109964048269376) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614661) (lf 140754334384208) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 8560262136579375169606) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3440961) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 131954818023496) (lf 12282388627) (lf 12282388627)) (node (lf 14027415695) (lf 8560027917512914272268) (lf 14027415695) (lf 14027415695)) (lf 9298240007368015970476)) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1515577) (lf 1130531058946473992) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 6789140491931134230550) (lf 65426915254343) (lf 65426915254343)) (lf 1990771)) (node (node (lf 1315106069726666756) (lf 8855355968876922372112) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1564855) (lf 1130531060825522212) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 8560262117887677497380) (lf 6241755165) (lf 6241755165)) (lf 2056315))) (node (node (node (lf 13356032135) (lf 3260687) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 131955757547606) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668971721) (lf 1108015258960576620) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258185) (lf 9076870070726705397868) (lf 7047258185) (lf 7047258185))) (node (node (lf 9731956875) (lf 3457357) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447589) (lf 7527091331768779194412) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 9002947933666353479692) (lf 44535388905489) (lf 44535388905489)) (lf 16175194343)) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 1130533258238197772) (lf 516139) (lf 516139)) (node (lf 135804116066455) (lf 7969741127546529169444) (lf 135804116066455) (lf 135804116066455)) (lf 8389566517)) (node (node (lf 1324114369164140550) (lf 139648446742556) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1153027620231151800) (lf 1130538757541249062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345474265) (lf 7674737338654227218470) (lf 141302345474265) (lf 141302345474265)) (lf 9445872513900345131228)))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 131952938975276) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229559387742214) (lf 1130533261190987832) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7047258181) (lf 1153035865627951152) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3227943) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605713) (lf 109962706092076) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388872717) (lf 7674674271766769500168) (lf 44535388872717) (lf 44535388872717)) (lf 1941613)) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 9298059833138968330294) (lf 30239992635415) (lf 30239992635415)) (node (lf 16175079633) (lf 1153011674090078222) (lf 16175079633) (lf 16175079633)) (lf 13577312605488510795824)) (node (node (lf 1946329101) (lf 7379400270195359711248) (lf 1946329101) (lf 1946329101)) (node (lf 4094074925) (lf 1130504671472320532) (lf 4094074925) (lf 4094074925)) (node (lf 14564376776) (lf 7674674287159932289060) (lf 14564376776) (lf 14564376776)) (lf 69826975260727))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 112162266251316) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 1130531063107223622) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 1153056756886061112) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3359031) (lf 86321394720907) (lf 86321394720907)) (node (lf 864788446912544912) (lf 105565330604086) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629957) (lf 6493920523659648335884) (lf 130306960629957) (lf 130306960629957)) (lf 139104396091621)) (node (node (lf 79724190736521) (lf 3211631) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1130480481410842632) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 7305703368091958116372) (lf 16309182611) (lf 16309182611)) (lf 141303419347153)) (node (node (lf 12751913102) (lf 7527046280379342618640) (lf 12751913102) (lf 12751913102)) (node (lf 1564735) (lf 1130522263792844822) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 8560181053094384680996) (lf 2056403) (lf 2056403)) (lf 7986913337))) (node (node (node (lf 2617434119) (lf 3260681) (lf 2617434119) (lf 2617434119)) (node (lf 61026049810471) (lf 131954281152576) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013063) (lf 1130534362850115672) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257863) (lf 9076770976141740277840) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31339638579237) (lf 138552156323916) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040681671) (lf 9076536751577721241612) (lf 16040681671) (lf 16040681671)) (lf 62129856929839)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 4362543157) (lf 1130538755527983112) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 7969732112650693017622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577896691)) (node (node (lf 125906229502117) (lf 1277980) (lf 125906229502117) (lf 125906229502117)) (node (lf 2089151) (lf 1130538757407031332) (lf 2089151) (lf 2089151)) (node (lf 15101304989) (lf 9076770951952484466724) (lf 15101304989) (lf 15101304989)) (lf 2089211))) (node (node (node (lf 9740205138888510980100) (lf 3277077) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015105872015) (lf 138554572243056) (lf 105015105872015) (lf 105015105872015)) (node (lf 8560262142083443769540) (lf 1130538762373087342) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388489)) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025317) (lf 8855355984270085161004) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750363153) (lf 1153051256375050252) (lf 53331750363153) (lf 53331750363153)) (lf 17114718443)) (node (node (lf 98966516703364) (lf 85771570872336) (lf 98966516703364) (lf 98966516703364)) (node (lf 1564861) (lf 140754333827084) (lf 1564861) (lf 1564861)) (node (lf 1108004270018969750) (lf 9002758795676143108132) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 139104664461493)) (node (node (lf 126455515504774) (lf 1490998) (lf 126455515504774) (lf 126455515504774)) (node (lf 1613893) (lf 1130512369932877872) (lf 1613893) (lf 1613893)) (node (lf 140752589652184) (lf 9076861025044543668262) (lf 140752589652184) (lf 140752589652184)) (lf 9335178535360133824700)))) (node (node (node (node (lf 872488965) (lf 141304358772929) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 100067235512366) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430036103) (lf 140754334187576) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 9002983982254581809200) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 11215908654132681342992) (lf 100067235512366) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 100344827885064449117683724) (lf 8560172030501967134728) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68726792478765)) (node (node (lf 44533509398543) (lf 3342691) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855654) (lf 8855355995265201438784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 132505178579145) (lf 7674674275065304383502) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363565)) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 1130522263658627092) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 9076626836764408348708) (lf 761939) (lf 761939)) (lf 140204310421687))) (node (node (node (lf 13221601413) (lf 3293443) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 1130538759688732742) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 7969930296323065118788) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3178809) (lf 112710479093899) (lf 112710479093899)) (node (lf 1080969475564880016) (lf 131953610063926) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8707854109071898132676) (lf 8559955859918876213260) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091565)) (node (node (lf 114908697059465) (lf 3375473) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505322663) (lf 1130493675550572552) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973254165) (lf 7674728321559367811092) (lf 5973254165) (lf 5973254165)) (lf 141303419314353)) (node (node (lf 6510092305) (lf 8855220860888101011472) (lf 6510092305) (lf 6510092305)) (node (lf 4228309039) (lf 140754333909014) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 1153030367264423972) (lf 794717) (lf 794717)) (lf 7852597337))) (node (node (node (lf 10134560903) (lf 3178765) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122169894) (lf 117661166649416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119310502125705) (lf 1130533264412213352) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911015) (lf 9076870055333542608976) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3342661) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 139654083887216) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855844004038) (lf 7969786150348663422988) (lf 130855844004038) (lf 130855844004038)) (lf 110621361578709332567834670)) (node (node (lf 14161191059) (lf 3416479) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 1130494775330652172) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415315) (lf 9076536757075279380502) (lf 135804250415315) (lf 135804250415315)) (lf 16577880243)) (node (node (lf 125356406513796) (lf 100066027552796) (lf 125356406513796) (lf 125356406513796)) (node (lf 11806208975238779568176) (lf 1130511269750145062) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1135030266232406172) (lf 9003056033251550101540) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 14020088513050675347548))) (node (node (node (lf 1188989885118226436) (lf 3490077) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 8781505959783715651750) (lf 100066027552796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443769480) (lf 140754334695542) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108541542600)) (node (node (lf 1171595) (lf 3424597) (lf 1171595) (lf 1171595)) (node (lf 134702322458773) (lf 7379562416274619760686) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 6125057700878335901710) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1974385)) (node (node (lf 10256777044238822162438) (lf 98965710602256) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564851) (lf 1130511268139532302) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 7231916400593078714404) (lf 5973401673) (lf 5973401673)) (lf 134706416615604)) (node (node (lf 3154485291) (lf 1753174) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 1062946276330831899) (lf 112713432342661) (lf 112713432342661)) (node (lf 876645) (lf 7969822198936891752496) (lf 876645) (lf 876645)) (lf 14093884496544902529086))))) (node (node (node (node (node (lf 90119) (lf 141304358887615) (lf 90119) (lf 90119)) (node (lf 15772016811) (lf 95669054717996) (lf 15772016811) (lf 15772016811)) (node (lf 125357748953220) (lf 1130538758212337712) (lf 125357748953220) (lf 125357748953220)) (node (lf 1925351) (lf 7969876242132420296752) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3178789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 9371729701549977747484) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 7674584199774221926408) (lf 15772262603) (lf 15772262603)) (lf 7449960491)) (node (node (lf 1433743) (lf 3359067) (lf 1433743) (lf 1433743)) (node (lf 9002857884217955877012) (lf 9298023803242437673012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432137) (lf 7674584203072756809742) (lf 14027432137) (lf 14027432137)) (lf 62129856913457)) (node (node (lf 12282159239) (lf 117657408552976) (lf 12282159239) (lf 12282159239)) (node (lf 2056363) (lf 1130533258372415502) (lf 2056363) (lf 2056363)) (node (lf 794713) (lf 8707655926492527198244) (lf 794713) (lf 794713)) (lf 7986896983))) (node (node (node (lf 2483134469) (lf 1157564759124345056) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 123156980039726) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933166964805) (lf 1130533261996294212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 8560226100085774745656) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 3457327) (lf 42333143965709) (lf 42333143965709)) (node (lf 106114751783085) (lf 139649654702126) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886871749) (lf 8560226073697495678984) (lf 130305886871749) (lf 130305886871749)) (lf 68726792233005)) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 9371909869724328706120) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 6125057704176870785044) (lf 123709085524113) (lf 123709085524113)) (lf 132507192074417)) (node (node (lf 120958896808076) (lf 131951059927056) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980123837) (lf 1130537656821645332) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 8707745998485074772004) (lf 778267) (lf 778267)) (lf 1144050111280365750))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 48933703852041) (lf 1130534362313244752) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 1153056757691367492) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293082253) (lf 3350935) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 138551351017536) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898083468) (lf 7305649320498383061004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167116)) (node (node (lf 114910844559497) (lf 3252619) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076626847213796245654) (lf 1130512367248523272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544308436063285182484) (lf 1153055654958497812) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 1130512369127571492) (lf 1581247) (lf 1581247)) (node (lf 1024093) (lf 9002947946860493013028) (lf 1024093) (lf 1024093)) (lf 1693418338862694456))) (node (node (node (lf 13355835527) (lf 3162383) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 131955086458956) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668906181) (lf 1130534364192292972) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 1153055659521900632) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973740181) (lf 7527082324569524437036) (lf 101716973740181) (lf 101716973740181)) (node (lf 1712209) (lf 7969876222341210996748) (lf 1712209) (lf 1712209)) (lf 16175194347)) (node (node (lf 3557007381) (lf 3359103) (lf 3557007381) (lf 3557007381)) (node (lf 499755) (lf 1130517865075179532) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 7231871364596804927524) (lf 135804116164807) (lf 135804116164807)) (lf 8389566579)) (node (node (lf 1324087980348203014) (lf 123155772080156) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 141300197695665) (lf 1130533259983028262) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510338129) (lf 1153056755543883812) (lf 6510338129) (lf 6510338129)) (lf 141304224719085)))) (node (node (node (node (lf 1138821) (lf 1153061709118554302) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 109962706092076) (lf 26941055082509) (lf 26941055082509)) (node (lf 1468220762355195910) (lf 1130517868027969592) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1876069) (lf 7969930285327948841008) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3326245) (lf 1138699) (lf 1138699)) (node (lf 35737416622097) (lf 98967589650476) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535388921925) (lf 7674638242969750470664) (lf 44535388921925) (lf 44535388921925)) (lf 16040943787)) (node (node (lf 26939175854093) (lf 3408225) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 7379562420672666271798) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 8781388847497343172622) (lf 15101206729) (lf 15101206729)) (lf 62129722499121)) (node (node (lf 963870385950048390) (lf 85771570872336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 1130493676355878932) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687688) (lf 1153018272636338212) (lf 123159866687688) (lf 123159866687688)) (lf 7986798679))) (node (node (node (lf 4630814725) (lf 1157564758318907584) (lf 4630814725) (lf 4630814725)) (node (lf 130304812916909) (lf 100067638165556) (lf 130304812916909) (lf 130304812916909)) (node (lf 57729796874311) (lf 140754334285892) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1153040264211398712) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000833945388945089052676) (lf 3309873) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323589) (lf 9076861008551869251592) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873069)) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 101717107859607) (lf 9371954913417183887446) (lf 101717107859607) (lf 101717107859607)) (node (lf 712787) (lf 7674584206371291693076) (lf 712787) (lf 712787)) (lf 141303419347177)) (node (node (lf 1228942) (lf 6641602564839673528336) (lf 1228942) (lf 1228942)) (node (lf 12684992669) (lf 1130494776001740822) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 1153029267752779812) (lf 1810635) (lf 1810635)) (lf 9372058511608756486326))) (node (node (node (lf 1543626759) (lf 3178761) (lf 1543626759) (lf 1543626759)) (node (lf 61027123601455) (lf 112163071557696) (lf 61027123601455) (lf 61027123601455)) (node (lf 119310502125765) (lf 1044953869060997208) (lf 119310502125765) (lf 119310502125765)) (node (lf 6912794663) (lf 9076861042636729712710) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3473729) (lf 112710479093893) (lf 112710479093893)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 16040730823) (lf 8707601870102859120652) (lf 16040730823) (lf 16040730823)) (lf 9298226494919463764140)) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737953558581) (lf 1130533257969762312) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 7231862349700968775702) (lf 48934106488855) (lf 48934106488855)) (lf 7986913395)) (node (node (lf 1315106070263537668) (lf 9298077826646756917264) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 17114325175) (lf 1130533259848810532) (lf 17114325175) (lf 17114325175)) (node (lf 8389369885) (lf 8707836070477622345764) (lf 8389369885) (lf 8389369885)) (lf 1024123))) (node (node (node (lf 7305658333200028598407) (lf 3326223) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 138552827412566) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311039013001) (lf 1130538762238869612) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584161865) (lf 9076897092324469669996) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731956875) (lf 3490125) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447573) (lf 8855301941074556616748) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192781) (lf 1153035863212032012) (lf 62128917192781) (lf 62128917192781)) (lf 17114734831)) (node (node (lf 85771907383428) (lf 3473791) (lf 85771907383428) (lf 85771907383428)) (node (lf 417835) (lf 1130534357749841932) (lf 417835) (lf 417835)) (node (lf 1108004270019068102) (lf 8560036937906308562980) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 958517)) (node (node (lf 10847144912193109417990) (lf 1409068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1153027620231151792) (lf 140754334040102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 141302345441489) (lf 7969930279830390702118) (lf 141302345441489) (lf 141302345441489)) (lf 9445872513900345131196)))) (node (node (node (node (lf 1204363) (lf 141304359002305) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 138550008840236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430052551) (lf 1130534360702631992) (lf 14430052551) (lf 14430052551)) (node (lf 7047258149) (lf 8560262124484747264048) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3260711) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 112161729380396) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162573) (lf 7305793433487435923464) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930667)) (node (node (lf 44531361898505) (lf 3162467) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 9371846809433940754486) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101206673) (lf 7969741115451901263886) (lf 15101206673) (lf 15101206673)) (lf 13577312605488242360368)) (node (node (lf 4093878293) (lf 9371648630159615164432) (lf 4093878293) (lf 4093878293)) (node (lf 4094074909) (lf 1130511268542185492) (lf 4094074909) (lf 4094074909)) (node (lf 123159866687688) (lf 7969822192339821985828) (lf 123159866687688) (lf 123159866687688)) (lf 65428660084791))) (node (node (node (lf 13221568645) (lf 3195139) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 117659824472116) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1130533262130511942) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 7674737355146901635140) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3408183) (lf 95117487743115) (lf 95117487743115)) (node (lf 1080969475564880044) (lf 109963377180726) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121509793800333) (lf 7231790286609372577804) (lf 121509793800333) (lf 121509793800333)) (lf 132507057823949)) (node (node (lf 97316511015053) (lf 3244399) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418983) (lf 1130481580922486792) (lf 135801968418983) (lf 135801968418983)) (node (lf 133055269986450) (lf 7969786154746709934100) (lf 133055269986450) (lf 133055269986450)) (lf 141303419347121)) (node (node (lf 4362313745) (lf 8855211853688846254096) (lf 4362313745) (lf 4362313745)) (node (lf 4362592311) (lf 1130531059885998102) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 8781541981979301953572) (lf 2056395) (lf 2056395)) (lf 7986815065))) (node (node (node (lf 4764917767) (lf 3293449) (lf 4764917767) (lf 4764917767)) (node (lf 34637770711055) (lf 138551351017536) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 1130537661385048152) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 1153040265822011472) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 3195205) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 139651667968076) (lf 29140480991253) (lf 29140480991253)) (node (lf 13624729743) (lf 1153011673955860492) (lf 13624729743) (lf 13624729743)) (lf 69826572574767)) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 1405158271937331252) (lf 140754333794312) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103367511432038939215151126) (lf 8560027923010472411158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16443662547)) (node (node (lf 98967590576260) (lf 94568469331996) (lf 98967590576260) (lf 98967590576260)) (node (lf 1581121) (lf 140754334023716) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 1153040262869221412) (lf 16980353229) (lf 16980353229)) (lf 2056435))) (node (node (node (lf 9740205138888510980100) (lf 3162391) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131404458746023) (lf 139654083887216) (lf 131404458746023) (lf 131404458746023)) (node (lf 7969930299079227113608) (lf 140754334629998) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080992019110461640)) (node (node (lf 1187983) (lf 3342673) (lf 1187983) (lf 1187983)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843385361) (lf 1153056753933271052) (lf 62127843385361) (lf 62127843385361)) (lf 17114718439)) (node (node (lf 1237015) (lf 1179664) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1130493675953225742) (lf 1548467) (lf 1548467)) (node (lf 1108003719927611542) (lf 9076545771971115532324) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 138554908754148)) (node (node (lf 126456052375686) (lf 1572928) (lf 126456052375686) (lf 126456052375686)) (node (lf 5167980613) (lf 1130517867491098672) (lf 5167980613) (lf 5167980613)) (node (lf 140752589652176) (lf 7231952435987167510576) (lf 140752589652176) (lf 140752589652176)) (lf 2089087)))) (node (node (node (node (lf 1409359877) (lf 141304224686305) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 105564793733166) (lf 130304007577771) (lf 130304007577771)) (node (lf 15503777927) (lf 1130512371275055172) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1153040263674527792) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820592747806859) (lf 3391789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11216124835161333678124) (lf 105564793733166) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100344827939109294114947084) (lf 7674737322161552801800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 59930564993069)) (node (node (lf 1140957193) (lf 3178857) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 9298077853035035983936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 7969930266636251168782) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107217)) (node (node (lf 121506572181645) (lf 105562780467216) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107741) (lf 1044916485665652756) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 7305793448880598712356) (lf 761931) (lf 761931)) (lf 140204310323415))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 140754334302278) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 8560226106682844512324) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3277113) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080969475564863632) (lf 138550679928886) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8117504253868195217548) (lf 6125057699778824273932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057627309)) (node (node (lf 114910844559503) (lf 3408241) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968320663) (lf 1130494775062216712) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852466197) (lf 7969876226739257507860) (lf 7852466197) (lf 7852466197)) (lf 132506789224625)) (node (node (lf 158333969596432) (lf 9371765723749927010320) (lf 158333969596432) (lf 158333969596432)) (node (lf 8523341879) (lf 1130494776941264932) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 7969930278730879074340) (lf 6510321741) (lf 6510321741)) (lf 7852597305))) (node (node (node (lf 11208302727) (lf 3195149) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 131954818023496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 1130534363923857512) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1153049062452035672) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582788) (lf 3162439) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64325255864341) (lf 139654889193596) (lf 64325255864341) (lf 64325255864341)) (node (lf 114362766901390) (lf 8707655913298387664908) (lf 114362766901390) (lf 114362766901390)) (lf 13503521126143666995246)) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 1130500272888872972) (lf 12886417590) (lf 12886417590)) (node (lf 119311441748119) (lf 1153011674626949142) (lf 119311441748119) (lf 119311441748119)) (lf 9224480056519836713138)) (node (node (lf 1026919682631049348) (lf 105563585773596) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 106115691389105) (lf 1130512369261789222) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338135) (lf 9076843009546522525732) (lf 6510338135) (lf 6510338135)) (lf 14020088513050675347516))) (node (node (node (lf 110510650499207) (lf 3178785) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781442908838841073806) (lf 109961632350236) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8560262142083443753096) (lf 6493884492663606050824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 131957033582792)) (node (node (lf 11745222795) (lf 3359063) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 8855301942174068244526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716465226405969936) (lf 6493992582353198022670) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129856946281)) (node (node (lf 1252047979033059334) (lf 100065222246416) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1564843) (lf 1130512367651176462) (lf 1564843) (lf 1564843)) (node (lf 729175) (lf 7305703376888051138596) (lf 729175) (lf 729175)) (lf 1135041812513980596)) (node (node (lf 7181033515) (lf 1835104) (lf 7181033515) (lf 7181033515)) (node (lf 125907571875973) (lf 1062946277337956400) (lf 125907571875973) (lf 125907571875973)) (node (lf 1594336947366314084) (lf 8560118009296671146032) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 14093884496544902398014))))))
set_option maxRecDepth 524288 in
private def p39368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac66cce8f123d32e64aa88a892cf129c4b38076996f34fc4784cb588222e7e03b8a8391be259e4aa884e91f3259c4b488f8950330143d88c0694fb3124513c7b11895263e224842f168d256e60c82db174d25363b58ba69297016c26f48fd929e23f2452c7cf1d09201e2348757806e101a25ac60d0fae1d6c2dc44a79122237c0f68791082502ce316871d0fce1b1c05984b5094e08e2255c4670ced08d602084068447194433c40b38c5a1c743f386c90eae1f5440380b3045e087c1c481978eb21dda059c62d0e3a1f9c36384ab0eae201c40180b30d9239dc1058695046a07ec1bc8201044612140cb484d87720f72422c7911087257c41cc7c70fbf21144a641d1872632ea0ccc5c10fb9065e2bc848d0ec21b4c25f85bb0ba220c43c0877707ae0fa41ac82d305ee18241a686790b2616642a58423082e137c0708a27032e2a0c5408a7d0fba0ef44ac884d114a097c14980f7131d065e0e887cb1296210c4ad8199032e32ec5014199997a2e7c0cc87df140507460e88cb51a5e20e46944cb5832a332466088398e2228020e8c61703a2072c4438889111a20d441c883f11be22ac46d8cb5032a00ac1fc8ce919b6339265ac617196a32dc09282a50e220fe469e4cb79972350465b4cb5804e00bc65b41d18c2e33640e8802b004e32d266cc887111a20d441f88df11b6336469d8d3519b718fc2064cd9832a00ac66d8d4119b1350e4438d3f92aa237a513c0f712f6289c675c1b913b108d62558757100e1f54316871d0fce1b1c364823519d533c61888ab6846b18b411a83890eb20bac3bc4ceb84760e8c77b883099cf06dc52a4cbb8f9e1f7a627c05d010921860ca898e8977047c096812b19b512ae316871d0fce1b1c25584bb04711f763e787dc90773a64526475781661c7431687e70d8e1f9c38e88270bda3bdc31684ab04731ddc112c7d71e7502ce38e862d0fce1b1c05988270ba23cf2059c8070faa1c7431687e70d921b1c0598231095612ec11282390be616e41c488310eae0fa417487788167201c3ea862d0e3a1f9c36386c91cee082c24687610d2a3d0430487591e8616ec2e888310f020e8c1698389043e088c1f4834d05ee19e47a28ceb016634fc6a18cbb1a621854014883a816702cc3e58c4f19e2252c0ca88431506256c3ee40b3816606546738ccb0c2a00b441dcd411d96072a059c0b319ba1c4454040b3824e009405988611076222c46c8d410392368a6a0c61508760fe2675cd411c1e33ac71e8dbf024a00a40ca81c901663b844454f458b0e27fa7a1c485097d3d063f38f3f8c5a1dda79ec5f3104d3cee3ab85b89e730b6c30b802b039d167e0ac816e81bf0f5440740db81b6003c06f44a3873a1a9c3f1449d893a167c2514f378b7a16142f54f358b961a847424f338faa2074798c3c9101d279e4f381b714a51fce2eb87f29e5f12243ec86f5101e0dfc34941758fa61fc43f987550c5a18320b8c171002205d2796c0350c6a0fce17a81dc87e30fcc1ba83f0811b0234006808a9e5701740454f298082100a793c00b106f20e441b44a58132129406c4f259cfe243278ac56d1e293c8e31484009e4318ac33d4f1f8c2e073278ec32f03ed202e1e7880a9e371cfc22b867e9e3315842104f178cae07d278ac33f1df53c4e31386789cab197c3aa83330f55389e02081729c4b39547128e270f6e38aa72ace551ca21eec72c4e558f861ee472a4f1182b2063a408c7d510213c3e49c88be9e1b010c00c4f0b8812141c2034f098c5e12d42044f07923e24ce4aa89329e0b2e242dc4f039dfa2482780c6370086101277fc90b11b53bf64ab88889df71d543d5488f85a60d6a420c56308aa1082132c841111d0986132826107113be632d866304f93bde2e884850a1212fa77ac4d1099e0a02779c7d503f2197433088109de319840fb4eef8a3617ca776c5d510f93bae08382809dd3182c3bc4ee7820e06ca772c66303f13b8e46c8ee1928e218276fc3a707dd21d649c8874925f251c4974edd8eaa1dda76dc7d30fe53b664ab88d69daf198c0fb4ed5925e251c46c48ff92d223fa44fc95d113d3b4e740890e9da323fc4b48958920b24544824903908a240a767c5d91d9b0e940d34ecb91b6242c4464ec98bae131273bc5d91ced3b1e2ed8ec290171f544054ec591ae255c4904ec38766069a760c76d07321f8275fc68b0d9124f649e87149d7b080413e46818c021e9a33fc67f0c021a0275dc6590f4d25064ad86a3108624fc38c493d92ce25a449e4847908e2502752c39b1d493ae673f89589d670e5c7594eb7819e069a75ac7d307621b143fa4e938f9e3a4a759c7cf0b9e1db43f04e95876e3a52758ce9f07b93abe0b081b09d5b1d543bd4eab8afe14bc2a24ea98a5e155a741ce830e313a9e35182189d4b173c35187e29d470b1c10083a907113a863e783550eda0f743ef8e9f9d02232a74ec5370b713a6e42688ff0aad3a664c181b713c13a5e0d381a3075605ca74ac2c1063d3a4e2e787e09d2318cc2034e8f92aa2242468c97307ba212e42588d0922f20d448b85fe9d1b20044b788a79286229a745c25f127a3a264b488a49d0f056400c4e858e2a1f8c741c93f1d0325744ad4e7f92d2259a73ec3a107d139ee2ff891f12aa245a73cc96712d2232273bc0d310fb0ebc0d34849909221f273ac48909b9) (ReplayFast.packedGroup 6 0xbee3aa8bc902aa055c69787e920b6159c2dc869107120bec3f58778a0b71d542448e9c8fd31fa43bb50558caa116c21085630ac2354c6e48049208a216442b88c7121624ec44c90551ad6193418d81eca0b30c2c76b50558caa116c21085611b9207d433f82470dfa1bcc6e286850c8a1b7a824c7850bfd2a0e6e08db115063704026903900ee215c485889920920c2c8278d6b0cae216446388e920aa354c7eb8dc920b2191c6e28dcb10061c8c33c8605081e152c3d250599b8240e47aa505787b60d5a818c04120614156026903900ee215c485889920920c2c8278d6b208e37243258f54a0a7195c39e8678a09f193c0f65049809a40e403b8859118e23a4824904ea0a3195c78e504f9e9e35aa826cdc52097200c6e550498cae07da823c657067e07da822c0772073006c0118da10c5240c623384069e8b0c3c7a2807a950736c40268dbf2062365481c8d6b0cae07dc1988a82a07340e46d850438e46372a820c24b03d540c602687bb0f8201ec6e58dc91b8e216442b86530eaa231c48588e9113240fc6b59041067e40c46a950418f563d942a58dc50c8e104a81fc64f03da104c185854b0f5540e60269038a07b36c46df804d150737245418fd4a077239c80c81eaa07301ec81bc859206b231c4748f4ea06736c46df90318a9e103a7eac64b0a9a104a7ccc2691e2d37b60848ded08463e640468c869f33044c21b8d0700ce36c26f6cf99008a40c4643806100ba017c02d8db11aa635ac6f68d0702123f546df8469011940c66e180450226341c032806700c635ac6f68db11aa633a44aa891f0ce21bf437f8dc51b9640467f89010a05f0f540d8502d86160d7a7eac54f0826239c4858899124a07ac33882590dfa3f52815c00d1d213f566e290111b953e666e180451b423e6464380230886044c683806500ce018c6b58ded1b62354c7ea9012a053190c03c8dcb10b2215c463890b124e226433886fd0dfe40446e2421d845a08741c450259df6371a7d9c2591b893e666d08109008a2f24030805d00be016c6d88ded1aa635ac68384291f32001401680291a5e332408c8d811f6636548128dc70f6237246e583e706c20d7c17782e706160cb41c4821d056a091c0f78ff19fe2226a813c8c711d14096006801520470bdc0b94fb3861e05e47d981ec9f3336840308db100be35ac02e8d531bda370c0228f98a043055c697501f87ce372a80ec7a90f561964799501b86be0cb40d650199216226280bc15702f5405641a88d49f3310a47cc9013885219c437e86ff1b8a372c80888931136255c463891911ae23a41fc84131fae1a642a58dc90bfe1964401874d0f4940460f68fdf03d60c2c6e482470cb2200c7b2900f8c161bea806c23101b2123425c8da12017008c1fc5009801a004c3088dc30c2a08c46d084b901b1401e0348d6b00d636c4327805d190e10d40318d07008a044c7ab455f8abe16e2802cd3f123d400e0348d6b00d636c432780631a0e000c0008fc2a003007c69781591fb6006c0898d07012a00627ffc22d1ffb067406a4ffb849a07aa7fcc6430bfd3fde3f38ff58d923fce30587769fe3231c47484109fdf1f046e3475788a61d5a7f6c7550c6618327f5c0471a0d3fa602b84290aa63f9e7eb8fd902f93f962cc84170b253f8e31988069fc301240be800500f13f7e18d8fb69fbb1f0c3de8d9505ee371a7edc021003a33220bdc41302f63f667d888e49faf192c2a984129fab24947e9c0791fa3242c42b4fcf80ba02221a4c65f00c210821a3c34706fa0d227e6c031026a3dea7e5c04f02f53f26313867c9f8f013c048800a9f8b063c00880f701093f0e12581eb1f83038c44a8fbf928e21aa7dec56308413eee0f58fb99e7a01e27dbc64300aa07b27dac157061e07b40be8fb3912e3ec649c887a9f5f11cc04643098a2e17ca182c30906ee0c127d6c4170add3b5e0368ed69f5714542fb4fa988c618a433b4fa78b620f3c4064fa58062020c00980d89d2f00ec0eb4781890a137a3bdc7810c0a1dea368c017017a3a5a366c6d10c061b327d1c5d30a4a3e8640f85f69f3f1f3c2e580a909461a9c7cec2191f372584450c94311413e6648f895511be3d3a7cbc63703bd3e560b180189f271a2c37d40d5812a03527c8c7550c661de27c7c37503653e3607e80189f1706040af830706b53e2630086030df53a3612f87d11d193e1e2cf81b09f0b231c4934f83906a247a6f6c6410c8637b27c0c027042a07327bfc7551ec93df60ac81729ef7025406c4f798faa1f4c41547ad8eaa1df23d4c7a90c121eb2757ceaf0b713dde33081f89eeb17442f94f738be63dc62d784dc9edf17442044f6d8baa17ca7b5c973118b0dcc46988c49ed30c7c4b688b9929e22e27b3c7910f16292a7b2c65910061e9a7b1c6330811080e11e82450406035a773c3d11dcd3d863d387a5067e15c27afc3330ae1279e4f381bd0372277a7aec09501ad3d6e10180189eb3200c4174f5788222a0e541807a9eab013465a4f53862207b27a8c04d004232d27a7c64f08213d3602c84129e970b1c1c44f498cba183241fc899107e239c20a4f47863601cc7a2c1ed1e7b3a3c4274f3b82c2157c29b4e858862259a69ec65d00be07d269dc089011a016c0a74d35909e20d641a8ce991be1042444c077111233964ab8850915b251c4564cdb8ce2)) (q (ReplayFast.packedGroup 6 0x438e6c090e18f821eec6e58dc71b92437e39e90dd8c4e4366329867891b71f043dd8dcb1b8e372431387550ca6436433c860d11b61bf439786831216370c498821309321aa286dc7b51b8d436601483f9093241ac6e150d7874a0682840c65321010dde33f908f1b2a36041ed8ab706ee2b0a374c6790c1a081c3748280916322c46d850d58282020a845c8d712ae016484550538f6a3722458c0311b2a22c46b580590c9e414c6a98fcf08e636fc3dd87c11b92372c6e386530c4e19e437e873d0e4636046e283db049a43460f582a3197332e444850539ad6193c02c8d9520920c3c6e4904f0ca6226c46388e90826152c2a78dbf08e6434455b867d079e18143d2437787860d041bb83e8916300c432b81f71162354c19f8dc91f9e11cc3dd8dbe9163195c0fb81f50796091c02b90d108e636fc2a787c11b96371c313867920a636041ed86fd054622c446388e90826191c869d0431b8943460bb89a1026a06b2836c6570c3311ac836456792aa21da17dcdc105f618642b390738caa426c6d0861b20e6370a867c30f03d943362d9856e8d2300f434850cb85d2098c1c450b185ee0d82852c2470dbd18666d8804d0ace17ec30c90a5000a40e48588dbea14b013403c90c710b235ac46388e9214943267ea90191ea5431e02690aaa18b121427050c38d0a1aa2860c7271b8942fe194832d043942de33c867f0c5211da838c54b0f51159e2b3804b008e35ac68390b90c31419601c8e869507423c33f4567a16e36c483485671b922a0c6b5864d217e354c85d8dbf00f2215c485889903d607b41888d9520ca41c46e150bf8c9a0c6c7dc81eca17b213c03c50bb8caa116c7de50b984ce3c5a85bc04d0ace37245418d6b2092354c800804d150642ac6b550af864e0e22824c31b1fae413c80cd01911cd2a0e30c8f1704ce044c68345678ca6159c3128a830c311a4625c84048acf370c3488d6b009642bc6d88f191b7e159c8248d9520ca01e22b3c6531792006c0118fdb1b4218a42288421080a159c85ac4b7095216e2824cf191b7e012c8248078a0ff18a483f50b38ace16e2857c6911ad6012c32790af1b7e40dc03c8005216340046a9854f02f542be3488d6b009642b681c90aba06e01e2854c64f06160ccc8278d531136153c46388e90825429e2a08dc68d23194c5e490a71b623c646df81f503ee426c19b8da10d2214ec0958dc71b02189c3aa8777075a098278cc65308b63c62853cdc30ca601340fa81f706160cfc6a990a700f2001481c8dbf0a9e05f443d893911ca42942098d810c8e04546e282791a0d429e123804d10b2231c474893b214a360408a8d0704f2371434287030c8e1b7a852cf9921473714850c647082118660958d8085f7370430c82fa843f098c10f90878136082280fc30b203d40fe82a8dc2a07b426c6d04967809a3f5230cc619210e259a541c7330cf126561eb835692cf36c402685fb1ead18666e1861b1b42426c2fd8db1009a186432b86531ad6372481e903912cd18660268dc30c36368430c8dc70c1e17ec4ca8dbf00f6216446388e91faa37243aa85fb10b2215c463890b11d22264209903f0a96153c5418d6a932b0134038903908ce12ac8188077080e3c8c6978859007a231c66488e90826152c2c785d1034617dc0ca873d02a6265284fc64b20e942764ab89190bfd426e32a845120d942668478d80a12f000c07350959a5e424e17b877ca12319e4847c73d1b9541d6026854f20ea104a80fd01f06bd423646b8957211723847a75089a06e01d283ac8df11ca255449c884f10f601d4002817c85f7370417d9075210f19548395071a0e219543128678a10b371426d8d06a0e71894839508380963d4e3268f52a1031eec6e4407d8d161b2a03dc07b000201f283fc4510ced41f619881f6a0e31c6c39990711b8941d66e082fb1b62189483a8d6b20f240e481e865320e541ee3978678a0f3193c7aa50779fe61b1a83ac6250cae41ce82a8678a0df1594788506b8eaa417e3f38776a0ab1cbc6e54a838f560cfc6a942fb9b82370c54190551b7e0bec6b5804b20be3654835906590a2255c46b906520de11446d0802307f214ec29e90630932371c6978dc919920bdc18d80391efa354a837c65520de37243d98fc91b8d41c61268d80a0df418c6d0906d8c5219f2835c07720d3006c0118da108a2419e3148406a0cb012c42b890b113207b40f3864d0c9237246e2906108a23684831c53b0a7a1a446e382f71a5d418626d8d0704963604393867ea0bf41546df804b00f6412642b890b1132012c3dd87c11b9637246e387550c4e3394185830f20be15b46a94ce58caa07b43248dc50e46200c33b869f882e1e9217dcdc320aa36fc32a82fb1b2a3c746a981f703ea01241858331048e01ec6e4885110b2215c427855112ae231c48589551232235c49d88af10ee05f400286550f66371c6e586271f92414c33c84511b021bf43918da1054237141fc869f0c8a412436e42fb9b860bec6728ee4a0bf195421087ab08a21d5482ecda120b714ec6e34ce59b8641546df865517921eec3e08dcb1b92371c31387551eca183410384890d251fa626d81508f5b339446b46918a76371c31387ac85f70c2c82a8dbf0caa1eec3e08dcb1b92371c19f8337067a189c3aa8d530c1a012403d884f12aa21dc17d857f02f9) (q (ReplayFast.packedGroup 6 0x5f2037cdc1011601bc1bb80671a0e0184643806b1aa601b46b58655008a0f946df83291b024174848432987ca36fc08a832900f60c6c42b8dc912162264820864920c637146d090431e5d0f9622d83e515063602672c5610f561e94196880e87cb116c32a81150496411442b890b113241040f3864d0c920c2c6e48dc50ac21ea43d586ef0c0a19da1bbc06b00c201b4643804500ce341c6b58d951aa60c3c1948d8106ee19343248dc91b8a1c9c1f28dbf1e5e3684011807910ae242c44c853b1b8e372c313875519c93cbe32a907e87cb195422d85610cee181482587a486ef044c7a24329822a092c03d8f3d03cd01be04580451b8236c41bb806f00ba017c6a98d6b0c9e0ca41f28dbf0a9e104c472893910f6407c0bf43e588e63ebc33f810921810ca602f8d6b00b6341c6c0824b0c9e01746a98119065243ec6df43299b02341c125847306510f7e1e4881b07dd0ca68038a2085df201c6d0406f9b82022c03780631a0e36c41778d6b0c9e321c1bb804506520f7c6c0811307ca237c4aa884f1b7e321c6d88075004636843148dcb07ce1cf41af82231f66409a1f2cdbf1b623f548508dc91b8a194c39390b687bf018c6838045022a400c7dc9040865336c481c903704c7044c03a406f85de354c6d88d6b0c9e0ddc022806f1b7e153c20988e711be242c4aa8899109e098c6c083290212439a194cdb10c9e36fc64390750636423c6e44263990e0416095807a80df0bbc6a98db11ad6193c6438377008a4224084812b1b0201bc6e48fd70636239c485889921c501be64390890256360408f8cc902120bbc0378d531b6235ac3278377008a003400a8bc9020a152c2ae841311ce242c44c90171a5e05bc0b9819f05ce16e4131835f07be08742428f7a84c70c2c85f835903de091c15a41058ca60ddc006801317920f947ff8263065a0ca485f8389020a0ad415c820907ce1ccc3058f2f0f49098e009835d06be1eac17383df0c1608741c4826304110f965e48d2f215a42fc06a8f7b0bb206941f283ab06c14226643903905de36c46b58045211143e63aa87a4a1d7371482587a8a1cf423c6e4831b21c707bc6e5824707ce1cf415e508f8ca6423c85b50ad8ca63bec3d58dc70c0a19f4233909f8a823682819c6290c4e3d668538da085df321c0348d53215a36fc0328d0706ee195c6d880450226153c5e490331eb2000c697909f06ba0d7c0f982e705de0f14123838904e2371487390a0a13f0c2c198909f1b9142b61bb903900ca341c0348d530cae36c4022811320672f2403a8859118e23a47eb90a11b923714198835d06be07cc1d083c504e20e2417382cb1a5e1eac2a58f58a00f0f440d64f59803e444403a43779b623d6402f8d6b0c9e365402e8d53008a401c02f805d08e635ac6ca83771aa5401e6df854f21d53d666ca8db1008a321c7ac8dbf206635ac8568d53200e36fa856c54f21f140ce6d88c871eb236fc0328d071b2a40cc08a90e2a06736c46438f591b7e01a46a9854f008a40cc002817b0c8e42b46e250339b62321c7ac80691aa6011403a8859118e23a481950ad8cae410c85b4f59808a3d6403490ad1ad53d6681c8d95008a354c8818d6b1b2a354c81c8045001a00540328d07022601d442c8853220e231c4a388e911063f5c850816f1b9237140c981bf03820f5c1ed85e51b02372c3938f58a20f195c0228859118e23a47eb8dc9221e119c6d091110a96441a889c5fb0821444642c88c711d2103a887c6571f9243a27f3c55306263f9a886c24701d5442e6c0815107b6267c884c3c70359441e6979105a14e189c3aa877d0eee1eac16383ad05fd440e03c8f3d21e14176314862720b943e632790eba1d643c6187904ea0b7117c04648b19f9243e217dc0330109022e458810905f6321c6e08faf0116020c6df846b0066416c6d0503580b240d482748b185f6321c6e088b108be426c6d08089006600c48784377861e0dda87fc7c11b7d43e66e38d951e32414a87ac0330105432602c90c8a06b40d444d50e99a5e36546e3830505be28ca860c64f21d24302458cdc105f6321c87a847308d636fc6d088b1010600cc82dc53d1a5d22c66e082fb190e36c445890f508d636842398dbf21f243fc8288d6b0c9e440c6c090e91b8a194439386790c4e416a881d0511ad6440c1ae835f0742441417b905aa20b332469781a1032a2752881c059204e09346e2853b1b8e372c880c6270e46088a87fcdc105f6321c6d888b121ea11ac6d0808108e636fc6a980570a9e43fc327841311ca24e443d853b1b8e14f469782f706ba0c2c0be815502e543fe6d88dbf1aa6153c6e08d6b0cae07dc198857513f943e66d888b121ea11cc6df8141026a3604683805321f235ac327824b21f6354c813835f21fb0f1c0d940e38012038a813c64f06160ccc0f78dc91136409c7ea50fb80a6153c209817b11c600244a3886b01c543e632b8f1d03ee0cac0d650f78426370a87ad0ef011200dc0198da121e334bc87890f38a7a36fa878cd2f199206544f081a30baa1662877c031011143b638d8dc2a1d7406420948db8a961652458cd951162183c4fc847308d636fc6d0861b11b6370a874c059028204ec6648d070122096420890e781ce43967df88e291b71eec6e58dc90e5e4362458cd95116227e4239846b1b7e368487188db1991) (ReplayFast.packedGroup 6 0x7b46e09039112225544278645009640c27a2c06f0846370408c86550c8a012c8108d53116236fc2208da11e8a019c683824b03ce224444a889712aa251c49c884f10d621ec8034f4580de108c08c8dc10caa40846a986451f6a21ec49c889703da079c32490611b8922c6322804b0232370478c8f4500ce22c40f3502180d615b4210500780de11046d08645009604647da80671a0e04541258fefa12e01ca7dacdc10232195403784230842152c7d9c17d046a40827a2c895128e21ac322804b1b82046478c80671a0e045480f46459ad604640368dc10caa12ac03784231f92371c0fb83311b921d3c0fa82470cfe19f483986fd0de618946e28dc30c8a1a1436f909d126912ae2558dbf1b2a3ed47f746e3849a4212255cdc102321b8c03084aa9163092c68346e3916235ac643804b02323704803806b00ce354c6838fb30c52368401186e31b9219340898f468dc701bc6e086291b4211046df86251b8618146ca8d53116235ac1878d070096046432a85610f4a1fdc826864904b21a140f68f450dc53ece08c8dc10caa3eca803cd95190e370408c806f1f6a371c3da8dc91e3220fe41f8dbe9f6b046403784231b8219547e448b1823201bc2118dc10caa01b46ca867d0c4e371c87f8dc100de108c08c8655116120fe220903c8957365432a806f08463c642554119823201146d88dc1207e321c02e805f00b6354c6b58d070c9e3ed432886531b8a372412c8553063620fa7dac06f0846370481f8c871f6a19fc6d886191b42109c6df8faf208e360480382b32059411e81f8c871b8201bc6d886191b42109c6df8faf0212108c33e86251b8619fc08c805b1a0e017c6b58045208e434a82ac89520a7251c43580eaa08f092c32790471276231c43780ea9f6b36c408c903f190e017c6b5864f00ba354c0228dc11b2a43c444d88c711d2414c3298fb4a0a704640228db1207e321c02e8d5300be35ac6ca830f200e3604878889b118e24ec02d8d070496193c82950079b62046481f8c8700be35ac327805b1a0e011403784231b8219fc37e87270e6637146e182590d0a401c0f7505380de108c6e0867f0cfa18946e190d3208f1a1438186dea07f04640378db1085636846e084230c520034203492d92ae24b241fc83f03dd0bee24285b8823336c4037842302320bec6df8435084e321c819cda1150700dc04442fb95060bea543c0e710cf25544334a839b8201bc2118a82926f251c49b42fb80de108c6e08d8105f63ebc33f904301121bf469780370062368466490330c76195c32886531ad637146e4824d00b2053c0ca8a8703de224c4ab892d207e4116109861b0932430a543c30b06ba0d7c1d083c701ea0684408878d150d40ce03784231b8240cc33e42fb9b023704643804d20720bec31d86570ca235ac6e2824d03d622444aa884f206304ac03942fb85f6321a194ccb9054104666d88dc11b2a04646df90e11b2a36fc6e0908100de108c6e08dbf084e368431486770dfa0ca46b58d810c9e0164822812519921a446e190d30c9e01641269030a08b36546c083db0dfa434412690d2823336c403784231b822a0c08c504380660222818c68503d6401e36f8f459136231c49d48af8c5240c217dcdc100de10ac6d086291e8904666e082fb0c4e371c08c8d9500de108c813905285f70ca44578c871ad63604327805900de108c17d8d07049607ac44a894710d603ac43fc109021e02140188cc885f70ca44578c87023201bc211887f02b200cc17d88bd81da006243fc329115e321c08c8d6b1b2a360402c806f0846370469790271b920c447a9889112aa21fc45488bd20860424803867707b6182432883571b8a1ed4169824d1b96371c3bc82a30fce1c0c6e15043810a00c466483db032a04940df50378a961052813c5650b29405e40c85f682330ca46b58d951b0201646e08d53061e43c44488955117a046431390171b8d407e12580ea80133f0c0048178a02f0f6c3b7835682330ca46b580591b2a354c878889b118e23a432781191f6b37242a9841482330ca46b580591b2a36046a990f111222554454806f0846370432986771f6a341c12581190dfa0f6c1514fb580de108c6e086530cee0ca46b580591b2a36046a990f11122255445e88a9061e22bc643900705f634bc7da8da11fc6371c16f90569f6b354c6ca8329115e321c03784231b8235ac6c0805921e222444aa88a90ca619dc80382fb1f69401e37e8109026a33241ed82a3054a093410990ed1b893ed66e08653065235ac02c8d951aa6193c6978fb50a964412457cd6b1b2a360402c806f084637042158da10cfe18a437e867d0ca2194c6e28dc9049a3d4c44889551152101c1ed803d05460484664432980de108c6e08657115e36fc194804d00a6321c683900383ea3ee607c808c915f01bc6e08435084e321c8368da0865337040378423150637046ca8329115e37247dc862721b53ee66e086571f6701bc7a2c4230cf923064b488c106e522be8238dc0895737247e490da87cb21ec49c8854865336046e0865700de108c194867d07ca00cc1bb43e580de108c0444377a06634ba194cdc10cae01bc2118c87085640e46d0862909561bf4095807310ae213c4858955115e21dc2039031007a3324194830b03f2091c82a90f705410ca66a98d2f02ae01bc211808b91b6)))) (q (q (ReplayFast.packedGroup 6 0x1a340258049008e35ac6a98d0704ce3ddc840468d894e01bc42b890b11321a34840865f00de4094860830b067e37146b5863d03d91a36253868d1aa53d0632190ce8d1b215c485889910b2231c493806f0f7e1ee46e38dc91b96197c3aa902521820c2c6e28fb70c7a35ac0368421089e368430a86710dfe3d046e144a7990e36c4026806f0c82129c2a5841311be255442788e112ae235c8008d531b62129c2a58ffe843f1a3410f4fff80de1904643804d0826237c4aa884f00f200140bd44a79b6241cc8468d531ffe3724643804d00de19040768d811b960f9c8498d6b094e255442788d52001424e197835ea11b3ffc6e48db10aa627f2842c3e706bd4036850825920753ffe6d8909320e6321c026806f0c8203b46c08bc900f601e4084801b0046007c7ed8da11a5e41842c98dc70c26372c1f385ed0226341c6748fff012a255446a891f201a19c46e187f50dfa1bfc41488031b8941ce643804d210a36548398d6b21a6354c643804d211a4006643804d200201ec03c800d21323f6a86dc6411a69434e643804d00de19047f890f0a0e73654037908100de1904643804d20e6152c20988e5127221ec46f8955109e23844ab88d70aca19846a98fe100f601e4185801b1fb642640fb50739b2a01bc8408d95190e01340768d8120e6231c42c807b00f204240118fdb1b4219840378bc90f7e40946e38dcb067a0cdc3aa86330eee08743d2881710260afa860c06f0f7e371c6e58755217f200c3d250bb821601da800c04d200142de3fb87a89eef01a419f8f76a15b09a48515099821203b46c08c8700de004c804900d1bd9409603787bf2049425e316906aa127321c026908590b2231c839c8e9207301bc803c641082120fe00180768dc741cc03743e5a00e01ba082c049207a0f941bb40ed990e03b441f9039212201bc225907d1ad61b8c08288908dc701bc32181eb20ae1b8a83ec06f1dae0cc4839c7b71b9103fe07f8018a00301ec8008078a0b3153c209503980de03b4803c7c31b2921de2e88421002a121474e40ed907e36fc643806f01da108c2218da1200e40e42a585610ac637246a9909120b234bc00f815700de18fc0958f4700e635ac4278ed712aa0c2c43b817ca0b301bc02084070c66339281ccdbf01da108c2ca500780de20fc6df8d95210a321c03780ed08863684211883f1b2a01bc80384210cbe4202803c06f20563fae3df8dc681db20fc6df8c8700de03b4697801f1fd6365484890070a9615842b18dc91aa6055c03c8857109e242c4aa889910ee3f7c0be90591ad5401e643883f01da34bc7f58d95003e20fc6df8c8713f2424403c903910a221646e48957118e235c4939006a07301e432f90731ad60cc476b4feb9b7e01bc8428dbf2072354c095807b10b2231c49390971b92197c849907d1fd5425e3dc806ea127197c8398d6b21130cfc76b503980de420400f804900f2213c4aa887702ae36fc32f90731ad63b5c185817881db20fc6df8c8701da365484485631aa6012403785611b9218fc4fc87b1089e371c6e58da105ee185481c877b0ce21f9c3868dc2a00f01bc22790071b42123430a900aa0e701bc321885910ae231c4858927113241f4839508981da365441f8c872112424602580491ad6354c847c32f1dad4226643883f1b7e01bc4fc844f1b42008c30a8287207201e4428895711ae0fe424690071b92197c83e8d07022a05444bb50578c864102076c83f1b7e01bc842883f190e0a1c82b806b02b204ac4bb815302a203b401c8018a0af20fc6df8c8700de0a1c6a9804920ae1ee46d08dc92072197c83e8d07022a442a842c56121031ee46e4507d80ce01bc210844f09b636846e290758c2a18f43838670a0e7410468350698f623722831c063036541863aa905d8c66424a82bc06f0f7e1ee46e38dc91b961d54319906b0eee164c6e1881f0e1a2802826c43713f1411e330907c907f36c441f8c86a07f34bc81ec01f00f120fe026806f086e190441f8410a073008c492890b10ae04ac03b500780de113c6d08615084618fc33887b10dfa1c343838dcb1b8e370c6e2862d0d163ed63f386c69f0b21647c286709b8301bc5e487b11b96371c2f686330b7212142004ce58f62371a458cf8510b120fe037843711be04164aa884f020912ae386867086ef055c0be41198a7a3682037cdc100de108c08c86550956321c33e806120860dda255cdc1023201bc2558d5300d642ec41f46459e7a01ca255cdc1023201bc25586450636372441f84ab0616370408c865500de108c2b087ab0c0a19f2255c6450096370408c865500de108c7e4909b0cfe19f46e38da10c1e181431284411b8636fc2558d8111623ed2255c6450956370408c865517921c9c39e8dc519ca19243428dc903da1d3c7a2c89b0bfe231c48e48b182323d140338d0700de370484d8da1088236fc0118645009622c408a8dc90c9a3d1a7a2c06f1b82108c33f8f4521313ed66a98fb380d642ea7a2c06f1b823d143148da1088236fc322804b02323c647da4f458c8a012c6e081190caa01bc2118bc91e8a372432681ed1122255442790071b7e11046d08fb31aa601ac21090690ad201cc08a81211a0e332426b803d0b7240c625b84049f6701bc2208da10c8a012c32681ed112e24e443d84230aa23eca803c64500963d147dacdc90c9a) (q (ReplayFast.packedGroup 6 0x200c81b87a8882b34bc0ab80ed082a042415183d706b60b4c0758d07026a3324012819502d11056076803700de1904042805b1a0e3e0c6e284150dc23ef62a590b69f07200c3d4854b1f953dde07681eb049a37147b28605100d3ab624284c2900b03b402e83330aca02143d485972096201440c8dc50366093407a8a28990f03b41ab8dbf1b8235ac6978db11d5a354c6438dc713f211a484f48fb81da2f24246849911f63322778c659217d321e0768fe31b4200b40378615209237243208ef1190d3ab60768dbf1a5e3b0c6d090a71a5e03b46df8ec31b4200b403786411d5a104c47088e712ae242c48c88d71132249482780ed1d8636844fe85651b921e247bb4ead9b7e152c756830b0f220d7c6e48755203a164a756c06f0c823ab40f6474d849a1c1c66d46999b96370c34c862d0fce1d343bb4f778d32372a778c7eb00dd3b0e01b84691f9d3ab603786411fe13706076805f1b6201bc6e08423085240ca6e0c0ed06ae017c8238dc91a5e01bc6d8864105d2354c0ab855302f50ba603780ed00be411c6e487b11b8e2f2419781f103ee0d741af865d07420ba41e2838904de138a3f5c6411f050d5e1ab87ea99d31f0c6df48bf80de190467443579b2a01bc6d880ed06ae10a46d08fe31fd50d5e6ca806f1b6219041ab8d53117e368430a8dc11ad61ee46e48f830ce23fc40f6830b00de1efc6e387551b9615948128f650c02371437f905f1b85370607683571aa601bc02e8d9511ca420247dc141043a3e92472c33f1de122fe0768fe308d243a21abcd951a5e36c407681571fce37246e08d6b00be0d5c43bcdb10cc207dc0fa830b215a239449c887b02f10d5e69781571b2a03b40378d811b8235ac4fc84691b4223ec6e4866110ee07dc49c830b067a22fc1ed89f706ae0fa41d383a105be3ab46e34deda00a19c26e0c06f0c8203b48248f410f7e372444d8dc7118e3f8c4938da10c2a00b4643d0131b86425c6e548fb86263fa243bc06f0c82239420846d18b6615da336c24701cd19a6198835e8b230cc433081f28b1f121426e44a783ee07d41928260820b176436840ed990e01bc0828423086e112c6d88dbf01da011402580491ad6354c3318fbc81db321c0378105088636842258dbf086e36c42118bc901da010479484070c0a18043198dc7094e158483444a790ee1642076cc8700de04142258dbf086e36c421180ed045f158c2ca40ed990e34bc00f822f00de04142218da1089636fc21b8db101da36046a981570b1e152c2b0855b1b92129c0be887b1272225c42a8fb700e635ac03686631dae07d4192826704d2058c68384e10216122c664803d0031163e643810500de110c6d0844b1b7e10dc6d884230cda19a447d8dc90f62371c319902b0b1e101c21080110c1214dc6e048fb80de197c210806700da341c6b588fb1122255442780731bda042c3178691199123ee0f681eb06160964875422f820a108c643806f0886368421b8db1089636fc1178d9490af257447d422f80de1efc3dc8dc71b9240ac2b0865f084104166438fdb1ad6012c7ed8d6b1eee3b0c42b822f1b7e321c2a5806f0f6e1ef46e48dc71b9615b43aa8d53020a34bc7ee90611b42185401190291b8618b43f387789fb73ddc761822f20fa36fa082c75500de40f408288590616231c7b289271b8a18f429e8da11fb6370c3088fdf8dfe19c27edc63320d53dde76188570a9608bc6df8c8700de36c4320804d0826237c4aa884f0f7a371c81e8d2f00de1edc6e490611b423d66011807890af3b0c1178dbf190e01bc3db87bd1b92371c6e587551eb235ac321804b10ae354c1998efb1eca197c6e28db1201a341c0318f111a5e34d481e485780de1edc6e487bd1b8e3d646b5804b10ae40f403c8d2f004641846d0485780de3d646b5864310b2215c463890b11d222647db830b1df6197c82c8db09eb319841988efa9d8708bc3f5c3e51b7d1a3611285b902c214da253c30b06363b5c6b5422f80de321c117854b094e15846e485631aa61ee46ca80ed1b022f243d88dcb1b8e1a346b58fdf0636224444b89551272213c43d8fe08d1b01b43318ed703ea0c9413082f185e21fac3bd422f894e321c3469091045e3ddc6a9868d190e01bc7ac8dc90f62372c6e3903f02b20bdc2c9817302e21dec2f680391d853d667fb822f894e3ddc6a9806b190e01bc428885910ae08bc4ab88c7121635ac48c88d7124e226432181ed06163c440c78d2f0022007c7ac8dc900de1e243d88dcb1b8e1a646d0844f1d211a66037861507f217fc338848d0d061bf434c8dc31f6b18b47da4f5980d63c44697865f20423bec2278f589eef3fe46e48c870d1a3ddc03787b11b8e01e47ed801f0c12180484a4ff99eee3fde253865f1fb53dde253806f10a2216442b8957118e242c48c8927113208bc6b586431fbe07ac7db8dc90616197c77d87a90f56371c3a686130ce2412c6e286d51ff108be42c88c7124e1a3425380ed1b0201bc5e4806d0cc6108476b81f5089e0cc4192826904c236846e48dc50c2a18fc33886fd0dfe1ec46e18dcb1b8e18b41178ff68d1b01bc6ca908101da3604643868d009601240238d6b1aa6341c1338f768d1b129c32f868d1fb7129c0768d81190e01bc03d80790212008c00f8fdb1b4234bc2278f29084212e48048dec8d1b03b46c08c8700de) (ReplayFast.packedGroup 6 0x1c0c822490b80964102484c0592091241e02c90f089471f3c25148fb8bb23ada3f2c7cf0fc9066e0c8819a91eb0d3c74a47fd8fa21ff23ffc7d10ffd1fee3e887fa91df1f3c75248d38f9e3b023f0c7cf0fc11f8e3e787e290031f44400409391a6024a45dc8d3117523b648a8912918f2454477486f918e21ba432c8c710c921664638858907b242c41e48e79216239a475c94311d921c64a188709167253c459483392ba20ca1b9c95d06e523964ae88ea8ea725a43a9468992d21a222d5c9690b5522d64b488b4910b24e444248c3928e23d2441c9471105217e4ab885e801725540054753928a1d4a344c9290d1117fe48e85fe90b7246c2ff45ab920e16aa419c9090b550dce46183728127216c049400b9066002a41ec83d0015237e3f3862d1fe9235e30586c8917f014c85048a980b2413a44dc43512cd225e30e8f8090ff01647a747f38fa61fca43dc7d51e6121e60348f1c908301ac42048778cae3c823afc7d70ebd20263ea8808901b1f54406480f8faa203a349c7d90d251fc63e987f08fdf1f4c3f747ed8fa61fb23fac7d30fe920de1cf8e928dc701a447246998cbe408219bc06920a1091603290b881bf1f5406f418580da3b92076c5d71d6901be029805919f900262588404800b09146d8800500b235ac0298d0701da002402e833700de020c07780f903e2061400c406f80de1b8c21182451b62190419b854b081a239c4858925000a01646b580ed001201744728dc90f62371c470895711ae2464000803700623684664861507f2126434c4337848a36c400280531a0e03dc1228db1000a01646b580ed001201740418011031e0cbc19b46e3848a36c400280531a0e03b4004869f81ee3caa1f2c13b1e550cde19b8d948693219c46a424580120d24122822f1b7d0d26076845d1b7e0916004806f0f861edc3de8d951b92371c2b68e54801300246ca80ed1aa601bc1f28057069236c211fc23f06f20912348c5af09c10f9600280ed00123654037834987ca0d246df43e580120f9208cc6330ead002608c80ed0d2236fc004805f1aa6015c0278db11a0e198c22e9002823303b43488dbf0012017c6a980050cc63b5c22e81f50616410c044808d0842091c7dc8d2f006204242a58d0702ae33240be809110f60464073469181da002417486e2865b21ec08cc93910d900266a98d6b0d2200246df8055000a01bc32180ed0232108c2298da10c2a0cb46c0874d1b8a196c3db87bd1b92371c6e5875510061a7a196cd531ad61a4441b8d2f00120cb46df48738276020a41bc055000a03b408c84531b420024879411980aa00246df800501da018482180891a5e00dc08c400981da0154002833d1b920c6c22e806f0012341c4028d811f6e226c44b88c7127224ec43d883702fa05540ab8d2f0066408c672483780de03b419e8dc908ba0184321854b0842196c6e28707049a1e2c370480582760232004c0ed00aa001419e8dc906361174030806f0c8620146c0887f1f6e225c49c887b00112016076800508ba0184046904301120504697801b1992055c0bc8fc7106e21e2348c06f1b2a33a46a98d6b1b2a01bc02a800501da0d26840833d88ba15841a4433780de1f0c4398dbe865b01bc3e18fdd1b2a0cf46e543258b5e137a177c62f0d2109c61e58ea28117017c69e865d04e209dc19240059b6203b403780051b7e10cc3e187b70f7a36546e48dc71b960ba43aa8d6b21522012002c08b1b6203b40378bc9000a108c2148da11fc63ca46e385950b3217443d88dc90aba0bea174c05f208d001604582ef01da00cc0378db10c8200146b582e91b2a0cdc6a990491b92372c45f8955123e21dc6c083e706be0c2c19688a90106016c683903911ce242c44c81ef048e096415e872b1b8922a60768891827606b243bc06f0c821d343388dc50dfa4042435c8c711350d8640187a8867b0f9c1b0433781da00cc037805d02b2408c6e387b11b920ccc83742e985de01bc32087bf0f72371c6e48dcb0eaa425c6e182e91aa63d0444d88c711d2249c20986710a961bfc7788dc485d30bbc076806f0c8201740ac856510d63bc44aa8dc5123e3f7a002c0ed011600cc6d8806f00be0ba46a980051b2a411c8218dc908d21ec46d08dc705ee0d740b9830b02aa3fa2002c2e91aa603b402f82ef00de36c432087bf0f72371c6e48dcb1fc619846d0889111c2239c4ab890b11ae249484b8dc30956360443b81f7000a0cf419b88fb07f1224603787b91b921efc6e387551b961904209854b1de2428a174c06f05d23654439c7b91b9219842b2833f204921ae44888df03da104c185854b031d0dde04880e4864b07dc192838886af238c4a3886b01c90bbe076806f0c1e1854177408b80de36c469783571b8235ac04584330f6e1ef46e48dc71b961d54402806f0866190418583331aa6153c1bb8fd9082520160378f651b8a20148428d80900b1904383824d0e9a07ac2fe889b118e23a449d84131f7a1b7220ac195015d022e6e08d6b06ae36c4076806f1b7e321c21184291b423f8c6e3866f0f6237246e5808b1b02023409d83e71d86406a045c06f01da3f8c6e38dcb0f62372401b8d2f100a354c0ab841506163edc44b893910f6022a20ac06f0c823ddc449889b1122225444b8957118e25544a3893910e623a449d88a910d621ec20a824d1b8a))) (q (ReplayFast.packedGroup 6 0x3e7c002886f1a0a06bc2f4842300ba24646588da113a2342c2358d03092a3b024e8c9d11a021edc68990471a2927463e187c10f76342c6888d1321be3452437cf9f08be342c3e187b70f7a34046898d110cbe3bec19981ae811f00147cf8cb308be023c6b4846b1ace108c08d886f028232fc0148fba90df00147cf8cb308e6023c6b685e90236117c6b48cc913a2153c6a4408f80a23e7c659846b08e6108c002886f10fe23844718ed910be3efc6628da30236023c0a08fde998b3e7c211800510de32cc2358ff1028217a4084887f11d221ac47188c31f7e193c0288ec10a06123437e8cc7198a12542498ccf0c4a088c33c8cd10c0e096436581ef055a40b2662c051198a024424b80e71b4e096431282231b51331e66a8f77092a124c6634ff1999206ba4e8c95d13a13f9e313822299ab364408d85e90f821eec2818dab1b5a1bf486e4cc7999e1eec31290d919a921be7cf8cb308d6117c2398423000a367c663886e9acb17942c94d599ab2357266bcd6f1aca35b2669cdb50f86364a666c7c31b26114c6954ccb89263502659ccb3035d330e7f084fe9967330c7cf8423000a017448c8da11996014c7f38cb31ade3fc465f4cb39f3e014c002805d12323684211887f11c2238c76c8fbf199a0d2407280eb000609646a08cd10926333c6df8cb30a82335c0598cd29fcf3f9c6b684691acd3f9e029840b00ba2464211887f11c63efc822846906ee3312665cccb1f1735a422e8d6c999737040288ccb08ba41ac6da4ccb80a237341a48cca9b833e2c22e8dc09f1736cc2298da29987330c0d74d4f8afe2692661cf9f0af23f9c6a783f508ea0184211800519863e2c6b74cc380a224646d083f519923fd43e187b70692330c66a904719ad3f9e002840b0af217a47f34d658f8635926a7cf9f035e05dc83e84531b4a1f0c3db87bd1a9e364283ecdb50f861edc6c98dbb1b7a411e19990849d8321fc65b84fc9a631c9c111408f823634c40068fdf01ca000c0474d319232020c6658033082a34c2047cdd70e7a3b0424990471b9e023c11880e7048e0ae2760c73d07f2186c30f8dcf1ba608c446f4415805a046c04884950829332602e8cc8998f331c48c486f9d8221ba663c05d035d21be663849500a2331c048811110dd413e8278cb0a0e70f9c39582bca0df0f9c15f506b8692331a6afc4b70811333602e891906ee33326adc8c30a0935666ac8d5f2076356a834c62f08113f9e4ae89fe9f17246465f81110bd2359c65f8f8b1fcd4186193818ea0af01547a0486f81ca21bc27e4ff59fea33321a4c09106923a4a664ccc90105219627e80af10ca23da7fac495005202440888ff50a7a217469980af0066064c2cf4cc3821205042f48cc31eee3f9a6e0c4691b3d242602784231afe242449490351b82362418583611b1d41562c089869b8301446dd8dc11b1939566a48d6d0f6e1ef46bb8e551ae93d3e3218f4f1b06368c7c0cf350e223e027a7c64300a21edc3de8d4f0c2a4154338891f1d1e14f479a81ed1a523d3c6a550558e0a1c446c48d8d1b1640ec6c74d4f9a9e36b472a8daaa0a310443828deca09f422c749504b923e412669f887e9a57365c6c8853d1a55411e246849301b208c46e750459b6635b46658051012204441abc35710fd40fe65b84fe9d2700a4749503b8eaa3bc281cc05310fe40de0488356a02313fc338848d202140ce01b8629080940a6321864f1b69409608e8ea6a0471804403502180be022280ec6530cf9406e38780eb0a0221be43788f6a02b1bcc0fa5013874a0692808c60f080940366aa854d1ab935466a480511aa237046a55009861e40d2802c2c902c5400e0188086a0031c8c33b4fff80be021a7fcc65321f10b3632e81f700320b340b14ff78bb2068a7fac86701c93fc60148e930c8240527f5c05f1aa53fa624a8fe780523a4c27e8fe1918623627cfcf9f035d3f7e1bb8cca9fbb18bc7564ec18bd236ca751c03700c23b026e3cdc71d453f6e39e867e9fb300dc8334fcb879a06d27e3cbc70b713f163dc8d009f7b12541fc4fbb80a632fc6b38f8b012203944348fbf1db2238c7dbd11307f13e7e02e8fcf199300446644349869203927c5ccbf092a359a7c1cec51e393e0666c8f1c9eef364424a8cc29ec336d46828d691afe190c7534f4f86163c4252ec58114b93d1e75a887e9e6b014482b4f318c8607aa790c8c30a053c7630a86709dcb196c2104ec1884218042034eb78c821c442088eb5996e140a753c051049641540f54ea58e221c246ed4ea39b3a1edc6cc4e95a03222a2749c4951a813a160298dc09b9740ec43f4dc98c5e10126e3c7bb0f86377a6e2c7110e1e37626e1c2ab0cf5349e05a801899f301bc6948cf91a4e370643f864f049640ea6dfc159199136c62ea81a29b43046c0938cb09b2b1c8c33f4d818d2217ca6b5c4e31aa709a4697c65d03e9341e3dc8d8c99d335fc3888db499cb0f540d94cc9831e0f340d94c878c4a19da5e4c663084125a608d813119fd259e32a842092bb0c942f9495782b23e2a4aac64d1d09253e3308f60928f01247a3417b80ae05ea4a2c0511f85250e0318fc49277012c7dd49398f9e3cd23a6c6430e9912ae30884aa9253191c8064927873a3e7a059c68b016524763ec85b892370e74753491980624352439c05b10e5245602390569227) (q (ReplayFast.packedGroup 6 0x5fc17486e100a600147cf8423011611cc19b82f111c61044207878f201a153c6ea42f180be195c0fa82470236414a045c005023601bc0bf82e90dc2014c02f8f9f0846022c66c86e90cba34f40fb8247065e34341788411081e19043c78dde85e3046c02988e31f7e33546ab8d651d6d022e002811b0dc2014c0378f9f084633640458dcd1b06190420888e31f7e03ac12382511a7a3742045ccd9000a046c037817f05d21b840298f9f084617a46668bcd1bbe0cb43d9808b1bba0bc46f0432d99d236120bfc0050dc201bc02f8f9f0846046c34184730cae11ac0fa81f7048e0c2c67e886d0f061b8c37486d310de05fc6d18d831aaa373c66a84930e1e219c47884fe82ff046c02985e902fe35ec6c88d9b0926406a0bfc0530f8235642a78cd5065a05fa436cf9f084601bc370868308e611ac67e8657000a046c0298ccf10de21b46d18dd51b06373c32584930e1e40fc208486d90de17a44368d9d1af636446cd8fd509261c3c6ad88e290db1f043dd8de51bce189c39186788d07001408d86e100a601bc02f8f9f0d06336449b8d991b0a0f6c6688ddf0cc21b8c0fa81f71aae091c18580eb10da3ec44428179037e05540ab81931a6600cc0b74cd19f3e11a46d2800502361b8402984230c961ed42088ddd1bc2238c4618ccf016637146ec849309fd333e37486e0926f33647cf806f00be1b843418469000a108c6688937199d334602986410822238c7df811b0cc244340fa4ccf9a0e35ea341c0050236108c66786831b8e17a433086e303ea091c6878d991b0a0f6c67c4ccf850e354c6958d971b9a33443dc88bf1baa238c33086e31f7e333a695cdc70cc21b8c0fa82471a1e376c6ab864721f5343e32087c321f6353249bc0530c821c4420888e31a7e24dc48f8f1d0ce236bc6c885fd0c261ee46818dab1b5a40ec6d4468380a60014205842308ea365c6e68d830f721efc32087111baa374c6eb84110cc23fb481d88e30d06374449b8d02999b3adc6664d0d80a636346a58cd521ca3f5a681c2510dbd33f62058cd299f3355c66a81c3110a21b2674cddb1d4a3ad445f4cd98dc2102c0378cd380be35aa668cd831aa63742667c1f51aaa091c66a46e98816138a370c06f1f3e108c0028ccf0dd23704668861519a62f1c37082e91b761ec46dc8dbd19af138c178808a8dc31c446c987b90f7e36ec6dc8dbd0cc21d5481d87a50dc236da669c0050e22185408e828700de017c7cf842308ba198c6698d97211e0ba46aa8ed703ea375419582470f6233546e98dd710ce23c427f848d0926373c059862d0fce0a0410382010d9d334e3dc87bf1baa374c6eb875520761e946e886e18fee18f412886e11e0e19c2374c06f19a6333c4848db50cae017c0fb81f507960a1c66b87c10f7636e46dd86270eaa1ba266bcd93066e06ba669c06f0cce335c66987b705d236ea66bc005199e1c4408e806f1f3e108c2f4850311e2219c02f866303ea091c33387c30f6e335466b908f05d2357266bcdc72112353266ac04f01d533466688db508e636ca668c45d08be3732667c06f00be24246b58d7e999b1f0c3db8d7b05d23632662ce93092a330a484c06f00be198c77381f4811f1f0c6bd406f800a01bc4b4808f19fa00147cf806f198a34244848d05084633fc2398d0b0e2211a4681864f20963c72662c0051f3e108c0478cfd00de33fc4848d05198a33262f48f46998b1c4438787091a1634344378d0e921333fc211845d08be114c6848d0b1a06190c3888f1d1246230c4b48cc6811f023c029800500de3e7c211811b1212358c6628d6f08e635b42f48cc90a0623c469f857f081d3326002870f0e1235c44378d72998b014c21186410e22104447188c30a0617942f485931ad92426002806f0236023c0298f9f084621fc4718fbf121211cc235901f1989331e2f48502998b21fc4718fbf0236360c6be85e91d82124c6c3805301d609644378d8892133e7c211808f000a21fc4718fbf0236014c80f8f9f0846023c002806f0236102c6c28cc51b0611a46be89091aa2017443f88e311863efc4708ed900a603ac12c8d89198e35942814cc78c2a1bf43858d871b1e40d43458cc706163c4467c4cc7805a0fe424685411f6a362a662c06f1b0a3e7c211808f000a21fc47188c30236102c2bc85e908ea3b04281848d0dfa1c2c3828d871b12363c317868b0d8e1f9c65fc7bd1b1532ce30d80910052084c0588ee307f121a6125811d00a20244014849501ce21a476c83f90bf63f0a047c06f1f3e108c002811b011e358c6b48f8b0bd2117422f8d6f0e22140c478886719ae1edc3de8e551aee35d46bc804f207603ac1288d72811f06bc7cf808f08e6117c235805d1b7e367c6d9853d1a59023e0378f9f084600146598dc1011e36d46bf8ce920523c7466c8f34811f11740474cb3835e32cc002806f02363d8402e806f1f3e108c22981770af200147a78dbf1b4a14f46994cb3800a046c7cf8d4f00fe334c0d780050bd2371c2bc8f9f08a636fc6958ccd13fe1f042fc8d8120763772437c6510c4a1c6c33c408f9b063734321902480df023c67e8f9f084600144378d0908e611742348d0b20523414681806f209e246402e8cfb10fe32cc4748d0110d63d02659c87f11d221ac0f68d1519630c2c84249d18f721efc6898d1120763452437c08f19fa) (ReplayFast.packedGroup 6 0x4440848e61041e0734443888b111a219c7708eff10e614f41fc8d45092a167c72d8193027a02b40488d2490e704440848e61004a3884213843910e6393c72d8d25099e39b412880069a5b071c0128e21006227be679823f041e27ba683d049110d33ee8258670822339840888037006634f4722411199aa044267ccdf5211e33e2669c0510496190c86842338466075a4d2c4b11cb5044608889a4998f396c7228629001126966858d608223044467980311a0d2216211805b08a6117c22c8e451cd633ec72d486389a2396a1abc6512001044673081111a4a0d5c02d80a1004a38840438037006a39146f1823f041e21cc20ac12513650d5e0508357082a393c22984591c8a396c2608495134510567308d6106ae102c2a7857513490d5e01281251c410afe32b862b03ee07d40ee827103b509b631b81dc82f70a244bc411181c206ba073cf1b1c9d0096696817b1bea3fac736805f04da34940128e4f00a622fc47088e31db23efc46182bf19e602441ab8e5b0222039c1238f1703ea39ac30087051d2613fc722848d006e101423484151cc10d5e0a383571cc211bc046435782f637d402f814710c639141ab8d3c90cb1cfc33d4863806e119404342bf82f637d402f83571a8a00c40a08087057e11bc23281c4882b046c66342bf804a09b40bd8cd31be900960bd8df500be0d5c6a2802519e600c40a0808708a611740e2ce450a7a3982012c025028e1164046402584da396c0bd8df500be00942f48e6108ba2f242b181ae804b0d5c6a2819504da349472d8111004a0244432848d092a391401b8453080505ee1ab8d4504da34946968d5d1cc205ec08481470282396c67981950bd200940e28e4f1a9e0afc431888503810afe1ab8d4502f60504679802504da34940488195028e396c0848415015e3914246803708050716048805110fe23844718f4710be3efc44186fd015a039c0e2820b048e0f5c15b417b9aba39841ab8d45057e39ac0bd805d1a9135ae11481da82f70afc7358d6102f6416c727417b86ae35146ae8e6102ae34b4327854f02f5335602e8082857f357473082bf19f121866798d450342043443042bf84da34941ab8d451a5a357415f8de319aa398215fc6431cc2014401586171ad63ce478f8e3304160afc48f8e8f03d6091c12c82b91cda35b63958e72857f19c437e8d69057d35ae32188871dfa3a3c49081eb0ce2091c37e87c3057a38cc6b4c3e71ce5357669683571a8a3574234845d08de11cc7228e4f1cb639ac016887f11c23b6477e8d411d26123467981411aca3e926b3c1cf1bc5359610582291e3e378a6aec9f91a5b108c6968e5b1ab7051c0464179861e05e2696c4231a5a39ac6accfdb1ce534b6211842f0876393c722806115050d5e01983571cc234b47278d5780c2355622e80889a5b0d5c730826d1a4a014c6968109028e050472d8cf31aaa355c6fa8feb206e22fc7364d5786ae398469681471cb635541368d25028233cc08490389aab10bc2128e6b1aa322bc7224d2d806635446fa8d2d0119354602f80829a5b0d5c73084731cd609b469280530c82108c20888e910d643d402e8d611e8238cc0298641082223a443581eb1252091c73690731ce50d5e0198d2d1ac20174041826d1a4a00cc6968d611aa2393c029805d0212051c0a08e5b19e617a4216809106ae37d47f58e6d117e238c7df88c301ce140c12387051e2e39aa1abc091085a014c1ab4d5180ba020c08481470282396c67985e90112353e72d842308a6117c7228fe91cd53536030845f010d34b61368d0b82ee06ba439c439084e342c72d426d8276016c696826d1c8a00dc234808684db34b409d8873011a108c22e847308de393c7358e5b0c8209b26a4cd33006e11ac0434d2d9a5a398269ec53d1a8934b66968d450276016c04180371a6714f47224d2f87ce082c15f4d2d8276016c87a4d2b8f8639aa1a3c34d068e0c3c55d4d158bde39ca689c7c31cc134463df8e6e9a1f3914686c4b10805342e2688e4e9a1300bc30b867112423b6477e83f9039a12341058fcc9a0f016c0414d0580b604d4680c031010533ee321826d19f633f609a808299f7139c1fa8cf30982125419687111c4204ec09389a284db00d401980311bc635146798e93065a2374382871104ca39b47398e211e7209b409d90731c65246672d8e451a4a33a448c8e2099f31f0c7194ce98c863e0248cce451cb6246466cccf319af130424a89fa99ab3cb4668c7bd1cdd333e211844f08aa391472d87051e393336211844912ce39aa45bc851109e3bf474781cf039a07ac0f6839505ae07f41de8373116e0c7a5bbc04b2079131e418882707c22042260c4c10b5e131a4e8c64f00b209346e549378d7e1d1a484c641085e10444718d3f1186247c808486d84f21e3e32e81f88dd3056445e46e184f234ba341c18100310cb67c18e9282f3055c0bc408b80ae4162037c08b121234141968cfb00de34242a789fc80df3e7c037808b12122ddc2398d0b0d0634041748d130f62344466b8d148d07022c7cf890909c611cc4e88d0a865b022c4848d0500de017c7cf86e31a260cb468484731a161a0c32e81f7065e3f12341c90909c50cb63718d130a9a27f2178c4ff11e623c476c8d3f1f6d05fe38887051b1103ae16382fe81d319840fa400781d6001c074408b80de))))) (q (q (q (ReplayFast.packedGroup 6 0x213c69f88bf01cd36a6211867e9b4f0094657804b008e37d41228d249b4b05640d84da19bea19240f54d9d804a32bc01088991fa201e403982331b3a393a119c025195e08cc215803d1c8936760128caf09a2044c6924d919cb639b40128caf1b3a37d432b82451a4a045c6d08da51cc201ec4278d3f117e393c0368f171b2239bc29d8e450c5211446d34d919b223c4a6d3cdc3134136960128caf048a349402386571cda368c722802300ee213c69f88bf1c9e116c6ac4da38c52119c33e4da1804a32bc21e84311c8a426c7274d9d9cda0094657804b0c923674692811704b207ac44a88991f7e3f447f74d9f861e2ada6cec137004a32bc09689769b3719542288fc89b330094657801b0042076c6f14d979fa2364e09680769b231cf47394d798c5239126bbc6490096045c6bac2591abb01dc79e81ea9aab3984737845b1f9134ee0128caf02421c2424a84fe9a5b11b433f4d15804a047c6574d0f89a23492663c65508b619f265acfb31cc127be0128caf048a3c5c6928247008e0244085807510d32a1c427485d88460094657867f10ba1cfc72784311cb521760128caf21363c6c722843d1cb5129e22884048657198c0fa421b84360e22176c64704e3013400e8123196908ce0128caf084610c42158cc680ff08a4541404f809e08a40ed8e970c02180c17284a704c2004c0f9820906560e22027c2ed0465009603f804f004a393c03080311aa90096027803100fe0094320864f1cd637d42399020804b013c018807f004a38841388e6b08e63ebc08481350112349402f8ea71be909c6027803100fe0094710827110ba017c02d8df51a4a3cd4747891f05e2396c23788690852343a434c07f004a3884138885d00be37d402d8d251e6a3a3c48f82f11cb611bc44c88e7008a104c2a58d150b2d21760278031011209c403f80251c42108c23784691cb639141788d5d1ade247a178c711085e19c2027ccf300fe0094710804f1cb611bc0468109027a349404882f100c2017c7278df50c9e2512178c04f1cb601fc237808d027a34940848d751ac233cc0128e21208602246a2803513de378a027c02509ce01fc027803708d234ea027c0251c4233cc0948d751ac23914014849505e234b46928091009e2174030805f1c9e37d4212886890bb35d46b08cf3004a388482180891a8a00d40ab8de3041e002c42e80b09a5b009402d8089006a34b46f142f180fe0094710842308ba11cc7278e6b00ae1c441784d7599e601fc0128e211d8639146ba842308de11cc72d8e6b025212547498711198535d6679807f1d863914014805d004a3884821808d1f9e351408480351bc608fc10786231232222c7708d751cb604f46928091032a02b26bac4e7092a130454b4cf9806233e26b9cded082135c61fc8ec50ce135be8248df49abb10ec0128e210e220cb467980311e3a247c69f805f0822014c67e8d249a9f016c67cc135010933462a08e6e9233009c10781cc91e300b416d81ce910b11cc01a8fce90e70154867427180fe18543098e451fc639ba088c63503b901fe6378e6110e6378c01a807f00c223c473581111bea3b5c442866303ea09c467c488591e239ac4398de3006a398466881dc822301fc6a7845908a623c4735811100c2221448c4d4f80fe01844398de319b300d404448f180fe21cc6f1862b08be195433e411180fe21cc6f180350222398421188f11cd618ac32a867b0a32396c21c84071c8923c64398de308460444730843f088a353a03fc8f100fe393c4398de30222398466c8427085a353e7228e5b0a1a3c0266cc8731bc600d403f8cd91a4a016c0444cd99c9e31bc4398de319b237d4327803500fe04440848e61004a388412590fb1f9e358266cc03500be0afa541c62b03b501fe4398de3006a04447308a8300fe396c0a184711cd6336467cc1db19a318d46684cd99c8a21cc6f180351cc233640ee86350a7639ba66cce4510e6378c01283a904820dfc66c8f2d05e639bc2a08d4499b3388471983e907b627da03fce4f15063914088807f084621cc6f18035004a388463784e708ea0afc6fa8e851a4a04d466c4a8388d623c673588731bc639843de8e6f0f863cb47194873822239840128e21038e21cc478813d026a396c679823f004e083c5418e4f085a33e42358e6b0c2e1c4478f86411a933bf4695c9210ce133e6730811111e204f472d8873026a00940e3823f1c4233cc1078a831c9e10b454a4a83806e009422984db20ce388472d8e6d0e1239ac3a3844515e523c64788e5b10e611946858d6100ba2a0a478cd0b1ac234944398e610bd23984478805100a637d4727908f1c6641b469548f1822204246a488f11fb239aa478c111021239840128e21088a1c4475b85031c9e23c47478f3519f135260128e210846114c2358e4f1d6e39aa69ec6290ead27be048820f004e013c0ab8195015a002c42e487393de21cc72d49ef838e04440128e21028627ba439c873022200946968135035d34b62738e45038e3884679823f0982083c24a8a1090e7391408881091cc200947108d2d10e633cc09a81431a4a396c2f48d3d1c660f6c6a488810385352601786231dfa14f40e78d4505a63df269ece451cc2396c21c805d1a7a37d4847833708ea022269ec0251c4233a47428e6b1c9e117c0444873804a3884696802f0c46) (ReplayFast.packedGroup 6 0x946578db31a4a0254033801902b23584024886300ee3f444928dad0272396c3828f1d0ce2391430982bf1cdd36b60128caf007608cc7278db31a4a019c04a801902b235840248d2f10c601dc42988c302ba08cc72780071cd639b463784d11b42396c0cf870509fe12347ae48639b5a218a6d9c03b1a5e36d46d98e209b6b009465780471cda001c735863d0e0e094408a807710a63f44456892505423c74338820b1c8a184c7cb82fd1cdd36ce0128caf008e34bc131804f804a32bc023803b000e39ac736884f1d1e013c6fa8d9984b23cc2697c2331c9e009465780210046378c72286371aaa396c6978dad1b6608a46cc4db39cda001c7358e5b0e0a36be3a389a69abf357c6d04dad804a04b46574d7384420e22697c2331c9e009465780231c8a00846f186371aaa34bc72d4d55889a0022697c0071cd6006c0128caf0042378c0118e45003e351415f8e6f0c2604241198e4f1cda18f438286711246230c27f8503091a3c0422785e91cc10afe31b82fd0812032c0ef42339cda001c735863d004a32bc02682bf021210447aa88e30036008401188c31bc639146aa86371cb61c1411942bf804a32bc0268e6d000e39ac31e82bf003600f401d80391c8a378c6a286151ae60094657804d1fa6001c7358e6d1ce61c1c71086fd0c2a22344788f1f1a5e38ca027c0071cd631bc11481db009e18d46888e32857f39b40128caf009a001c735863d057e10426d5c4611d210afe15f8e5b004a32bc02688e910b201e46aac025195e00840118de31a77391431b84b108110afe0128caf009a39b40038e6b0c7a1c1403f812d0822183c30a88e31c8a230c119c4ff091a102203fc63d20a1001e0128caf00fe38840958006833b188c1fc81cd091a082c7bd417d8c52118c0044007800e01fc7108e6d004a32bc637817d1c9e01340ce8423046610ac6798e451a7621444278efd1d1e09d46fa865700ca0afc6f189190c423f247374d3b804a32bc679801d00e50676736817d1c9e01fc710819d13a237d20cec19d1c8a39b40be8e4f0c8e0094657800718de019415f8f511bc50afe02182be999b01047484009807a00220cece6d02fa393c3238025195e008c7aa417d800e01fc7108e6d004a32bc637806709a2396c384817d000201240258d611bea3ecc730844700f621444298dab1db23bf44618e45033a378c15f803b1a7633ca0cec4d11cb600946578fb31cc2111c0338d911aaa33cc6a2809520c905f603f8e211cda001c2688e5b0e12019c32a8025195e06746a2801f00e6213c4298e8f0ace22b413a8df51b5a108c6668447087a152c7308e451f6618a46b0815702fa0c2c20381f9007a010c1238cf31bc6083c1504dad9cda01fc7108025195e06746a2801f00e6213c74782751bea214c46188511dfa001c2688e5b0e12019c6378dab1c8a34ec6798d551bc600ec15f4d55804a32bc00f86550c46073c29e82e11aa936ae42988c309a2396c22884ff091a3c8a0cec00709a2396c0128caf094e067400d80210046378c722862b1aa3114420344a7804a32bc223843d1aa239820cec07f1c4239b400384d11cb61c240338025195e01dc428884f10a63b6474788ad1186129c67980950072067400c81591ac1129e253803f0082378c6c88e44894f13fc24684951c8a18a4253419d82ee39b403f8e2104ea37d400380670caa06740fa4da189ae16e213ac6491ff5067601c807f1c4239b400384d11cb61c24637824705420a8c10583d71b560f6c719819d04ea36820cec19d00720254033801902b605ac1c4826f06960d6a6d5c0f901a9001e0038d249b4f0094657801b0042007c6f18d45150f18ac434c2f303b9001e0128caf00fe388408a8e6d10d233cc003801b00060084011801f1bc639146a2862b115e3984543884f00f6108c22380091cb52a1e0128caf022a09440238a86848b0b74122400780fe38847368251004a32bc08a80471b3a213c433800690d30094657807f1c4204547368251008e007404888691b3b00940398cae9aeb188c1fc4d598c9200740858d74848b18840e7407f9ab209146f18d9d08460094657807f19e600746d38e6d024601dc4288ed91b2236b47224d918c463ef2122c025195e01fc679885d048a19546c842458c56091472d873f0cf609146cece5b10ba0094657807f19e6115c6c8ce4f023e39b43238025195e01fc679801d1ea909166c88e45048a18ac0128caf00fe33cc2738123092a13044d182b10cf1364642e82450c5601fc6798e6d004a32bc6c88d9d1cb6048c6d58dad88a20bb47274dab8cf60ac44d04d9d8e7e118c33d4d9190ba01fc6798da71cda0094657863b0caa195c7278df5125234941388e5b08c600946578d0f827e047c4d04cd78e7e19fa4f7c6550cf509163158025195e01fc679801d03b600341228df510ba27ba122c62b03b6010c73686491c8a01fc6798da7048a213c74781eb048e09646928d0f19ae396a687c73f027e0ae2122c025195e007403c8073087a10ac0858e5b01cf343c727407f804a32bc073801b004201fc6f140e79b221cfc6d38e6d004a32bc0738df50c9209144278079084608cc727865509a219ec692862b04b2378c6ce81ea848b39b43248d911b4e3a3c69f81eb04b234942688e4f04661042073cd910e7e369c7368025195e09146928da900f2)) (q (ReplayFast.packedGroup 6 0x1c134865d1a4a013c7358f990e4e01b40f98e4f04c6089c4288efd044609c60038727004a32bc30786030c56189c37d8de31cde0f3c01081cd039e0b74406820b1c660f9c15b4263804a32bc211842b1af219ea027c0071a4a0094657804f044e092622484371cb608ce2678e4e844f0094657804704c233cc1138de30042098a113c025195e08a401d81db0c6e3d6472241698892039e2678e5a809f00946578d25008e013a049c60b0c061df2027c025195e213c69f800704d219740fa806d1c9e10dc8034007804a32bc73680071cd6013c679823302d235841138de305f238841f980931bea039c692826104e2213c7198d3f211e218a073c0e7000e39ac7368233044e378c30b863d07e619c43828e5b095a0922073ce6d000e39ac11982271bc60fcc30b863d0ce21c1472d8025195e011c02680e687e708cc0278cf3004a32bc19dc9251fa20f2a17cc6170c7a1c1c6a48918812700946578e6d009608cc0278cf31ab234940038e6b044e378c30b83351cb604fc00e863d0ce21bf4739824910a2213c77e8e8f1e3e073c105809284e3001c73582271bc6185c0b48d610466013c6798e6d004a32bc0238261066a213c72d8d3f117e393c3e1866310823982130c01d008e42ea113c1691ac239b40038e6b18de0fcc42a8f0f04e21bf43838e210a56391443a8df500d20cec01f8d450a8239bc31a82f903b21df411386090eb209840fa42f998de0b4c0e982f505f20bac719826103e20adc185899486771b6c73786350db639bc0038e6b1cda09c43838e2110ea37d40b48d6100d231bc0ee82f905d609840f881db0676086a43ace6d000e39ac13887051cb60fcc119804f19e60094657804b1ab212b469246db800e39ac2958e4502d235842a087bf1a8a38cc2adc15905e605ca295ce6d000e39ac13887051cb6156c730824f8c6e093a138c55b1cc20fcc7e889250466013c6798e6d000e39ac31e8025195e3c74338852b1c8a183c72d804304e21b6c7274863917e393a1f9c233009e33cc0128caf0797047c03d424984660094657804f079633ca0b4c233004a32bc0278cf3003a012403c82491bc6009465780490466013c6798e6d000e39ac31e88511fa23b6449281691cb609c419a8e931c9e183c722804307e638cc3e18e610db7333c20343f38492378c0038e6b10a23b640278cf302d2396c7498e45008600946578e6d0466012419a86131cde183c1f9466d80860fca2adc66d0ab63912336c53d0a76351473785fd807e0bf4088455b800e39ac31b80430f861ef471983f31cdd14ae1198e6d000e39ac31e86711e3a183c722824f88c2093a0b4c84f10ce34fc7478025195e0124119804f19e639b42568d25117e02440858d591c9e37d40b486630cda07d2256c84f1a7e08cc73680071cd618f426884838822393a124c025195e0124119804f19e639b40038e6b0c7a185c19a8e5b0492393c69a8233004a32bc0278cf300920f2e00e8078866b007431e81230e0a0afe7c2807684930094657804f19e6047c0128caf009208cc0278cf3003a01dc427886709a20ddc6924233800e39ac1248d61057e378c30b8232857f00946578423000e39ac2218e4504df18dc127c043080d09260278cf3000e39ac0128caf0892396c21b8e4f0896398468a8e6d1082198c2688df51a4a012c12c80911f823662119c04f19e600946578d15003a01240398025195e001c73584431c8a112c73084371c9e112472d8423009e33cc00e8c6f10a2213c77e8e8f039e05a4119824909920552124c4ad08023ca43198d4505c239ba0b4c0071cd639b4036806702d108ce0128caf000e39ac21b8e4f0892396c2118e6d179213440b4cdf51b3234920aac55b0b71013e0038e6b004a32bc02784230892110c72d8e45007a3432027c025195e08cc72781550092012c6b08df5211e08cc7278025195e05540258df50cc6011c69280491ac201140038e6b009e378c30b8d2f1cda18f46378e3302d238843838ed703ea19c41e5833504de248449283891dfa3f4478f8f3900f6082c6a2810900723ff20b4c025195e05540238d25012a012c6fa80491ac201140038e6b009e378c30b82331c9e39b431e8267030a1a0c268803d0072396c7228d450e0a3c7478188f082ab001c735804f1bc6185c69782331c9e39b431e8025195e01e44288fd11db23bf44928f1f039e19c410586fd0e0e1c147108e5b1ce605148378e3305b609143e18d451cde398401c8dab199e17bc722852b091a0fe2049ce6d000e39ac31e8f3103da091c1a882bb07ce38ca027cd2f004a32bc0498d25008e01e40498d251cda001c735863d109e3f440278933124a388438386710bfa340a049c093007608cc7278067012a00640aa82bf1a8a34bc0128caf18de134426b82491c4208a47bd80d50326176425e8da11f2e05841698d61009201e40b4887510a9092673680071cd6134472d8705004a32bc143812f1b5d024e01d82331c9e019c04a801901c234bc0508e6d000e39ac31e8025195e31bc0848139026e396c710870500f63f444928f1d0ce239143078093009235840b08d5e812739b40038e6b0e0a18f40128caf00f63f4449286710bfa214c461884f126621440aa8c6b1e4e1b7c27f85030db6093c12484830bce1ffc0498972857f00ec69782331c9e39b40038e6b0c7a) (q (ReplayFast.packedGroup 6 0x11c039884f046633cc048829d1bc614e4722800b02ae3584003885d1ab239aa42ec025195e007c32184430d131a243accf551c9d14e631b804303b50a764288efd004a32bc00f800705b63ce40e78e6b0c4619447d48e448467214477e8025195e007c1198de305b63ce40e78e6b0c4605f47224233807634ec0e4c8511dfa07243078cd0839300ec0ed416982d235140128caf01c638cc00f8d25008e082c1d1829d1cb614e471081bf00e6214477e81c90466378a14ec20b02d20f5c6a28025195e013c6fa801f1a4a011c08b807310a622b43ac8e2104960a723accd45004a32bc00f80e31c66082c6928047022e01cc4288efd0392378c0b483a3046708a443041699a8a009465780e31c66013c6fa801f1a4a011c0b485fb0466396c08b807310a2213c77e8e8f208207ac71082470ea60aec10583770392378a3a9cd6d000d0dde0128caf1a8a007c6928047022e01cc427886704520ddc67941c985b60722344c0070cb62104689416982d2396c119c5391c4235142478025195e007c6928689109e3a3c15e824704651a260128caf008e044c6ce4233809e37d40128caf1a4a011c003823303d514e66a28025195e013c6fa801f1a4a011c003811500e6213c74790410467193c119448f800e1cb43928e2110ba39aa0b4cd45004a32bc0278df5003e34940238007022e01cc4278fd11d1e24940b486fd091e38843938e6b0c861124338448f809e37d469280071e6a1d620b4c025195e351400f804f1bea038c7198d25008e045c039884f1d1e001c0b48e6b0ca214e4710824b2082079c327830f1c9e123c6b0453982d239ac0128caf1a8a007c0278df501c638cc6928047022e01cc4278e8f057a091c0f581e7061e358429c864f088e32d4727453981c638cc0278df5004a32bc6a2801f1a4a011c08b8073109e3a3c0b48e6b057a091c0f3830f1ac2001c3288d3f10fe393c247cfb31cc214f483f8e4482d300946578d45003e013c6fa8d25008e045c039884f1d1e21747988e21048e0af2071c025195e35140278df51a4a011c0718e6b0c86217471081691cc2112c5bb884f1fa23a3c492853d1e623914123866d0ce21bf473983e7057a35140718e6b10ba38840278df502d239840128caf08962ddc7e889250c8614f4722866d0ce239cc1f386fd091e013c6fa8025195e34940238d4501c639ac0b48e6108962ddc4278e8f1e62091c4288efd10ba388400f814b1aca0ada247c025195e351400f80e31cd62174710804f1bea05a4730844b16ee21446928047109e3a3c79882470692217c003872d091e0af40a28cf301220654056820b056d123e0718e6b10ba35a47104349837e34920b4c025195e34940898168862b422c1fc41698af2038c735885d1c42013c6fa8643004a32bc1a6801f1a4a011c00386d318da05a403b8851109e3b6477e8e8f1e6207b4129830b10ea393c6638e5b06920c542478e45089e14e4336c60f0c2e184c6f1866d1cdd14e673983e7111e0094657801f039e09bc6f1448f8c2a0fe42a08539091e1f1c4a486890ea6245a1a4cd2501c639ac42e8e21004a32bc00f8047009e37d40b48077109e3a3c1a6864303da21d47278cc71cb6001c18588511dfa31ac6368d6100d6158c0c78ee50022113c72283490c2a33cc45b85411aca378c737863503b5331e267800690bb013c6fa8025195e007c6928047022a191479a4227886210ac72d8e45038b1c947d440e3804a32bc00f8d25008e038c0398079022a217471040e3909e3a3c0278df5004a32bc0718de3003e349402382271c4204548208d0d0c9e39bc72786271b36331c0e24227800e1c9c6d480070e4e213c69f804f1bea089c295c87f1c9d089e1138e6104ef116c33f4227844e18a469940e3800e18ac0718d311c4106fe0128113195d038e692804f1bea092c0128caf022a18ac00f804700e621444278e8f10ce41043278e4f198e39840718025195e007c69280471e4e0244679803b03ba0bd429f8e6e809f00946578d25008e001c0278e21022a14ac6978e6b037e38cc6d38fe71cde09dc6a28d5f1a1b18841708d0c84ef34bc73581bf1c6635e413b8de29af300fc54342779a5e39ac0df8e331b4e14ac0128caf1a4a013c7108115008e09dc4468fd11b5201da13bc0070a5634bc73581bf1c663f9c73786211b4e0734295804f1c42001c500828d13e209dc6978e6b037e38cc19b81ac837f34bc735852b004a32bc692804f1c420454003865d008e36ac6f180211b3a214c4418d7905a60b6c6a281bf02e136ae6978e6b0a56356400341bf83260f6c0df4d79804a32bc0108115008e01cc4288efd048a39bc313884f1a7e073c2fd86231c8a19de33b8483804a32bc02384829abf378c6acc62b0445120e2288423090534d611186271cdd334666888f11bc5334631b863519a23912697c169004a32bc692804f1c4204542958a0112ee27e438885131cb53456012807b195d05a60128caf086e05a47274d0d839e22347e880729a0700f42014ccf9a262656227840690eb007c7aa4169800e00940b48cae90c7185c48c48558c6e010c204452b9a4a013c71080070a561d6673586db8e4639ca295c025195e0454003865d202a0094657804700da393c21b86411ead12b632084370042185c15f43f384120e22131c68f0411089e1118006809f) (ReplayFast.packedGroup 6 0x25c20f3c0c7034d07660208dc88393182c36341c387860d6473e41bf807e075a0bcc62b03b105a62ea81a682af188c48c41458c56044e01a81da8217018c74340e78c9e07aa012c15b05a1001e032886c8007000c00384db000e000c26980251c9d013e2798314804b396c0278de3000e000c0058df50c9e039c0128caf004204b47aa40e78006001c0128caf09b6393c21b8e6b000e19440128227195d013e0018007004a32bc027842309b6393c21b84311cd6396c328862b015b1c9433d404f800e000c02784db1c9d013e0128caf009e351400f80070006002c8638df4809f042c7358007009e00946578003001637d4025803f150e02b40ac8113109e039c03c4113800e000c0058d6e8217044c0858d450bfa0bcc737876f13e5042e0038003001637d40128caf0096042a089c0070006002c6fa8025195e012c71981130bfa3442073c023003a391467980951e19013e001806300ce393c0128caf009e39ac21b80ad000e002c6fa80e7004a32bc21b804b05e6044e6a2810b803e42aa073c0e7004a32bc00180671c9e013c7358437001a077431b863508f239bc3b78aaa81cf001c2698002815f18dc2308008815b001c001800b1bea35848048e32809f18ac00386db0445002e03286e0800702bc0568025195e349402380031c8a008c1a48077109e3a3c0278df501ce41040f68e210616042c7358615001635a41ad400b815e02b40128caf1a4a011c0018e4500460d2403b88511dfa002c16982f31acd042e0278df5004a32bc6928047015a000c7228023069201dc4278e8f01ce07b418580af10a23bf40058d791bc60d7431182d3039d039e05780ad004a32bc692804700063914011834900ee214477e800b009e37d42fd86431cd635e46f181cf05a60d740128caf0006391401180ad1a4a011c1a4807710a23bf40278df50c8639ac31d884f1d1e001c18581e7048e092c710872704e219e2057c1b3035e02b40128caf000639140118349009e37d405790791c9d02be0128caf1c660f34073800b02b202b4692804700063914011834900ee214c441806b031e158c73080af06a6070a073c00b02b202b40128caf1a4a011c0018e4500460d2403b884f1d1e013c6fa88a91482393c0358417031d0396305877c815f009465780031c8a008c0568d25008e0d2403b884f1a7e013c6fa85e91cb6001c267852a815b001c0128caf000639142158e4f087a039a001c00b009e37d40128caf1a4a011c6358c6d015a33cc0578e61115e39ac0018de3004203940df8077084611244d28f2881cb185c0108643008e21444278efd1d1e3c7c0e789151e6207b4160839504a6095c071c8c1113a0862001c04f1bea002c02080af1cc222bc7358643015a33cc0128caf1a4a011c31b8855132a101c2588e4f0846396c43f811711c63d547df800301c902be0568cf3001634940128caf015e39ac0be8e5b022e129c68a80e3015e39aa071c84f1a7e02b4679800b0082013c6fa862902fa396c253887f1aa2393a057c0ad19e6002c02087c30f7a38cc737863320ba102425b84a9044902b60568e6b001601040718e911cde184c0128caf1a4a042c048801d008e001c20384030c6e12346f180af10a2092403b40af804a32bc00e885f1dfa02bc0e7819305a605c2071c04f1bea00946578d25084609844278d3f01c63984227852a81c7013c6fa8025195e02b473586431a4a108c085801d0f8638cc071844d0eb1038e0278df5004a32bc6928047015a39ac3218261109e3a3c4858e2103d6091c7e88925014219b433886fd1ce60f9c0a582bc815b34940128caf02160074005804f1bea011c4578e61015a393c327843501c62e7c24140e3801618a411a40ad801618a40208d508017013c6fa8025195e3494023800718de351400f80e31c66002c084807302ae3584056864f0c86393c735806b1f66398429e8e450c52114477284cf09aa15a42dc8113029a1c9c7974113807a40c2056cd25004a32bc023804f1bea351400f800b021201cc4278e8f208238840568e6b0226391400387270a8234d2089cd45009e37d40128caf003e34940058047021201cc4278e8f208238840568e6b000e1c9c31480070ca2213c69f8676815b013c6fa80e31c6600946578d25008e351400f800b021201cc4278e8f2082388469f88511dfa3ce46f181131c8a010c31b80ad1cb6112443f8ccf1c9d02b60128caf003e011c084807310a2217c0a28cf3032a0244056820b0a71044e0278df5004a32bc0718e331a8a007c69280470016042403981571ac2110c08986891cb5044e0718e33004a32bc6a2801f009e37d469280470016042403988511db2213c7478efd1e72378c8208e211d260ddc0e48cf2801735140128caf009e37d400f8d25008e05a40058e5b022e01cc4278e8f022641040f58e21048e1d4c15c41139a4a00946578047009e37d46a2801f01c638cc0058e5b022e01cc0ab8d610c9e190c7278e6b1f66398422381131a65055e427856702f1044e0898e6b004a32bc6a2801f009e37d469280470016396c08b8073109e34fc43f8e4f08a2260a089c025195e351400f804f1bea038c7198d25008e002c72d811700e6213c69f88511dfa112479c887f1bc6393c31b8043199d002e0128caf1a4a044c6a2848f02d2009465780e31c66013c6fa801f1a4a)))) (q (q (ReplayFast.packedGroup 6 0x1847ef4d75805e35d27c0c6591f01039e02c80e69b4f0e9c6d341e7875e079a4cac04113293f5e02b8fd69d430e4c75050158d0a1b7a0efc63103bd3f663198fd89adb0e9c6b64ddd8bb637727cbc46b20652f260368bc88d83010c7cb46b18fa60ecc3fa86c10d6216e4298860ca023069c73080d884c3178c130440788021764203500f87a2041c0da4fdd9fba12fa7e5cb690b71062e0c58fcaa01b39fc40087fd0b4e0c5c460500385222132800c8211dbd3ff607b81b29d5315ec754466d87761b5c148866c9ff70f544064ff58dde037a25bc3a9096e0c027f8c393094d3fbe242850909853fa62ec81a69fcf142c7564fe187aa06d20efc03b046e077a1b5c62d1d9d0c8e011864100f2213c69f857f1dc50c86191836b06413cc60258f309fbf116479c4fd9808210227eac05d1e21022e045901910e53f4e2b087a89f8b18b483b4fc38fce3f062f788269f7f0b4c3bd4fbd80b201fa7ddced91f053ede28387809f6b185421f874c9d97188c7654dcb80b2372a765c02f1d9524a602c89289f6300bc31181cc9d970fe476581cc91e323c47e9888c9b97193c6e54fab8d8e034436448df8e5e237a478c62311e13e7e4be816712e93e2e317803d1f153e66025874c9f1712e42044f85891a3e0e30a83f89f031a2c401871d0df53dde2268f75895e3c027a3c03b1e8d3dae312907a9ec31f9c7abc3e710513d46283867e9e9f010c7a14c8789a20a12399c7330cae321a7a3c631046e076a30cc6530c3104ee09d84e093df1ccc31289ee9e8708ac6b749478c9a251a432c62b10c93d0621584109e7b1cfc6964f398286400a797c623005e222644481cc9e4f3f841fc4f1b8c2219c22e7c5cf073e1f8a195c06d06553c5e4318f0f91560a82786c24b15190bb621882ec8653093419482749e0f0c3c54e4465805e188c7838156880b18bc01b846508093c1e76583f89e0b1c2427f49c384761b324ddc2db14651916025864504e926c64dd8f0313620a344e14f0385120a444db49bb935a26f414b89ba973f191c7aa489b809a2e7c44d44ad809a12b2774c0590e99053626d814c9dc701342094ecf8d163d22760c62f08c2101625784049d6f013403c4ea78c0e1b3a748c7311a5902c61888aa880e7012403940918122043c05842bf809a1c3430884370c820afa659c49919653a1e4988eff07f122ae77e88aa9ce7094408782a09cdf0934324804b054232e40f54e6d8ac20d12735c24d1e0920d621188349a93352478f46b780b210a43a646ad8d5a1adc3064e619d8e00e46de4e5b8a3a0ff423f4e55837625d2727c183031200622bac5990ae9391635a86ab0c1938fe3b987750c1938ce1e6818b0361388630486010ef937d61e68187035937b624284bd080f18cc66684071bcf033c0d446d18da213926f2c50b2189378e1e383d5105d378671f8ca70856392a6efc15509bd37761d987f08abb15742dc4d138bb6344a6edc8cb07b936f62ed8dbc9bb3065c17f4dd5871e0a246ea4dd78a1a3d0a141c62d1dd21b2213fc28306fe09fa251c5bf0dc2128a6eac1fd0431374e11285369b9b1bc46e64dd18ffe0d2443ac35510e9373e3c585569b9b0f4c4074dc99202371e74084829b8703247634dc18ba620542fb4dbd8766069242dc5d310b536ee06481a2995f20946574d6d8ba635b26dcc5c111a5249e0fe828b124d36de20e87809b6b14242f94db3874e3b6a6d7c06503e136b62e9885c9b571a645e483429b531dac297883d907a257a6d3c3c9102e0fb26cec48b013d366e277866c9adf18c40ed40e58c5a03943654d6d90463b6a6b4c609201d359e2e587e29acb1f443c682c11ed61ffa3adc15d0eb614da6b0c28d0eb1357e42188369ab320742fb4d3b814234ea6a8c49f0b4a17aa6a2c3a51a7705940d04d358dae1ff2699c5bd1a63161c2f54d2f81923b3a692c5870a8934560fe828d0431344e1d98eda9a23172c2514d0d890a12f2679c5190de603e42704cd18afe1dac3e34ccf82ee155e297857f0aad01f6316807c90b7207c7d5483d91fa1512077c48b01dd1ae641e885a8d5f1ae4357860c920b178c4824cc78f1632d61dd87fe995f14542fc4c6f8446155a2fdc66d0e2a16942fd893e92a3171427885870bc21f1c2f588ed12a131b6160835105c531ae36b893896ef178412b43df855e0f7a47cc52f0afe1e2c2a288f90ffd24561d88914950f14847ba40c381862a1a588c6d710012a1e05b801881df03bc04f49a59d621f824a4c2c10ee20b8e1cc82e2922b174c48a41f38cba07ca49ec5150be523961d788e4922b207c39249058f161ffa472c5d503cd22ce4ac88d285c70b8c459895f0fc122de74187dc853b0e8c153829c9107031c76348758ede1f1a436c0c70341219e28b85f890c31e34588485d8a2e17da3acc6d70cd9072630281c88ea713cc49c457d8baa15f2392c6bd1db51b864b186db91da17aa344c2570ed625ac74081988cf7171c469467785ee1dea336c93d100117ee472849e8afb20947d545679f36085a11ac3d1046914ae4b58e8111a5135618384b7870608f2253c5c7091f1dac3f044838ed620da1bbc7c706931f7c4b6431587ee15f4721429d878a0fba138c5d5202509863cc87fe84af0efc3c687fe84a70b04460424982ce066a11ac0f5036508ce07a8280844f195c0f94223920a) (q (ReplayFast.packedGroup 6 0x63c85b816b0341180e1ea81b119ca03f48318ee70dde40dc1d587d5058e1e7419981810712180c10490c10639180e301912d0d051c66275871891a30eec4688904a2c3458468a5189879a3ff28c3c0f719c94616055912680fb377403e8d12a2c3458444e518396223ae46b35181878e3ff28bfc6350ef123c601188f0a2d7121428384bca21b057c1c44ced8766443219cc33306b5057e19c815e991f0ccc1ae4c81897632040928c8e995333b408f8ca885a30f248b5415f82be1d741684249872e172412448b38b5a3eb225ac4b5116545f60d0877102ca0b8a84ac8d104c13a7e1c9834f0cf6231674f884c8e271ff43dc871285ab0f1c0d8420d872a083416e82d511893d167a281e8846308c415d41019cfe1f4484a8100a2d30e4c3f145a7807a3dea25ac3991cfe45a42d3825686e7197c25a42d9913e0dcc16c82169d7f3afc345916ca2f7176447d84851d5e42328bcc3b1071145de319877ca2eb18c4363475f8f2215fc3e34253877a094a167c2cf068514d629a875ea2e7005c00880d6a2d30b048b451718732359a8b7c4d3035945b630086faa2d70e8c1f751698fa21e34080516792d624128b2c6550c19448e2eb86bb090a448a8b1c8131fe9458673f8b109c4303840c542738eaa38843d3426384e6098a8afc3bf0f323da413048c5918a259465d515d9d66456e75c890484db010c13651598c4e1de28abc011002a020a088c03b0221452e01d803905fd445e1d6911707d942de8a590b701b145563c68376a2a7185c0e75151871e08628a7c7910aad4536181803f0601452e009800d01b138d63d48e34a29300c47ff512d8eee44b28a3c4b30d99451630586070f55254e31686c891771f1c45d8952a28718c436451418c0e1b220c3c1870d05412e3eb904aa27f00e401d8304a223444414041f78cba07da89ec5af0916414289dc5d70d763f9a88bd1171bb9098e04d8262a21b176c689910d0d16037a3b1c763122d379e2ec83ab1bcd44e624286ef09c11a063aa86810eed44de29985b8a0b70eac2ec88fb001e416a89ac6030eed44ce181912f0471416e82d8d60a2633ae4863512f85fe18d4181512d875605b4182803b034144ae035818ea25316a42a15119890a142c27086e72231449e1ce82190fcb3e6c3f25025858e4092892c3010c624192806c5d70d761fd235cc3c11d1240320f2c1e503c61ae2080c3bd1cfe22d408088c0a1130f2484451239d5a12f4890c03d01a9447e2498d7484bf0f0436b825e8e3319bc38c4e7d878e39f288ec65f0f4d446e33087a6813b16dc04e848907e5446628584e10dda183435686330979422640d9088a22f0bdc6de5115907223322fdc4f305260f0436b85faa1ff1bd487f51138bb636f417b87f4a2231be40fb827a85d70e0c175823ca21f0ea411f82fd035144367fd80df0cb205d2885c7d32071441e1de8d34a20b0f1c1f651038cba1bea87fc6f71c7d43ee05d809ea1f312442a150f7863a06ba879c41909c51b8e3719036a1e310a464f50ed849a1ff2875c4f3093d418e83181b0a1d30ea40b680cd0341439e0418d0100660682872c9591cfe0982422c845106d438e18e81aca1c316bc27250df882e137286ac777060d434e32987a6a19f11c433f50c787822412860c3a903a605b417f50bfa1460c7285dc05d031d42e645c8320a16f00440c750ad878e0fa23c7c05f0f1d3bae2f18b108da308041e88eea8b233a047f841f38b2207cc0c281f11b5e01a436850a981a6176475650a7a146063a779c3d51de5428e164815905fd42861c18306a13f0e4c3f050998dde204284ac5a70ffd3bae3798eeaa1230df4164908d863a06ca69ac78d1a69040608087fca0c31afc11f42078fea38fc10390608dab105c23b41ff83fe1b5412f508ba1361302844c6ef101d421635d87f2a103105c271507f8fb208141c4500da01a09727c6c05b010d0dbe35181fd042d0c760818f8c82030dbc12a831c81ff040407f4de782da379a83ecd191b5e37a283dc51d126d41e61218737047541de3bb83029dab3b54354507382d605b400c506f8c6a1dda779cef300cb01940d9437987060de4180506d83623abc0c7506b85961d7a832c301060600fc0ed506189121a4a82ec2c9003140ce3d09032a0b705ac00c505384fa414c1405051834a41440d3505980762a0a829c06503ed414601c80d8a09f069c0d280391ef5412e1658388a08f181430087aaa08b0b2c1835041871208143065039875240e210dc3a905ca086a81fc03d081140f600b818ea077017c0f85039847a0b941c4503787aa2042819c79d0c1940c619981b0a05b3a0425350298a0e3ab2812c3cd071135ae01d8d6a9d071a842798e831acf1a846b3501f8a72076c01a847e9fbb1b9c376860c9ac30eac0d244f787823582027c4f7009d1fae21287ea866b112419a432388520c8a045c64f01153ef62178fbc9ec31cdc7b04f1b8c863c6a75bc04b00f1349621a8eb6913710d444d4ce98b7a3492344c5e10d1101fe217807e85e31904178432d88760cb2082c43b19d1003e0078104880f18cc2034b1187822c427a0c4851fb93aa62ef8ea89e070a3c7814e55809a3d02659c1bd1ca901ce00f8072821f043c6594d99809636626c8c0271b21406e0af906094bb162c52e501980a24102130c3bf04c13fbe2e88fee9fbf) (ReplayFast.packedGroup 6 0x3542cc8a5d013a142c39a873b09a2133417e85dd01b6040c0d8906d1e222e745fc8c3316d22d2c6298c51003e464a17ec0fd020643040d842c98592100a04ec0d5040a0d641f0882107420bf408381030362137480d809c85fb019c21086090c0206c480d8f11031e004486a42cb8e5e419c25e426b875a444a102c5e50c0620ac4f383ad1d8e39846de8f7b05ee40320b7c57b14dd03560b78511040a035413582af059611e43a3893720d10b2e13580d5040a14440b785e50cea03f41e381b109ba16dc24282cb0812060c2c9847685d71f7c3e442cb8752040c1e38f5b153d09ae06a83a9040a14440b78f710c06179441586bd0fea1dd4165826b08f10b2e2f2860310560ea435e85111ee21fd43b987751ef21cf433982cb05fa09ac17580951a1a035a175c3a905d6090217ec3a91ee21fd416587730eea358417e823d05d70dfc82042cb87520baa06ac2050a2205bc165847901aa18bc135c58f081103562f286030a2205bc7b8820504d603541658479070620ac1d085390e8e40a41f384090c6642441804383875a41fc3fa90290eea1022135c3ab040a14440b78f71034e163c7bd420582de144430185e504d60ea40e9820508f211f401e804120f20e0c17f859307fe0f9c719835e87ff17943a386950d7a20ac0e18239040f26344bf86891315081613581d307521794301816f040e14447b886670e7a1cbc339823f047a00e401e80d10706081426a847705fe24743b08579069a20ac0e183ff06930d244c6897f13161e346af4349932e0d244c943ff837227b44ee89e30f1a2542135c5e502de1444165847908fa0ff41ff8041008609ac1d0882118fe1b3c3a383e71bb131fe24490df0b2509ae28886030bca20ac13583050fce12ec3a3426b8bca180c41583ad1ef214447b88c7f0e6e0ad43fa826b219531fe2f2860310560eb428887470fce0c1c163835e85971794301816f0a221cbc3398675020e3dc426e8e750c1a0b2c48e882b07420f1c04e491d875a14d671f87f4840f14447b8816d1ac105be103816f0e7a14442f2891d07ce0abc1d083e318fe14d429c90bf036131fe41083a1082e135c28885e51fca40fc23f491d840e279a29acfe508fd12ee08382b4840f0eac0b787370832135c25d88210bb61fd471f82070d26081415a44bb82de1cf428886030bca20ac15780670bca3f9423f82c90976416c7bd44bb875646e2164c3ab02da00f40d04239990212ec093813118fd065e0e9910b040a38fc26a416f9ba6105c20c84d70a22180c2f291ab074220847f2819704721cbc23f862f1e121024164907b03b646a40b7815d1b421f5c356423990420e8403384230e8e19d484d90ad0cce070c3d48587074217941a683e10472123425e84c10b62025406a8a9f041608848c58f8709aa1d84644812b0f9508e67ae85dd04722a0c16491a902de057417b8535123a1832164c2c91d3908e6120838720d9065e8d585e51fca20841d08dd3082e106426b8511032e1cbc899847f1cb618bc02080430bba08e41834197a356070c20b80112256179441083a11ba6135c28887470cea46cc0cb51ab9ba6279a899c01105963a7435685dca0ff1ad435d8408a07f004472d80410086177474e82fe9913326c7658c88832f00440cb908b0bba3a74899803f23553a761c282cb1d39374e2f28fe51ba540e61d5905d20e60c0a6e9d03f075614446e9874708fe3c2431784090972069a6e9d03f0756105c20c84d70a22108c30185e50cce1cbc33a909b0b0e374c8dd90ad0416070c3d483ab00ce0d341f091b70362063c788901b1ac241fc2d8860d207214d4110876123161f2c8dec131025632923e5c9ab133a0d265bb83490f95462e7078e191b06462c70351bb89ae426c8da83ab1ef646e60d0816b063946de1f0809aa36b176425e409b8756019c0d081a705ce16c41c4809b20e5374e1d5882b1ba6176c0b58d60a07f17947f28de702da0eac28891b50e8e11fc81f81a09bb3376418251b582da00441d5841700ce135c28886030bca1cbc6e98821038606840c7819723670f840d84dd3905646c42ed8dd30fe946c64158f790bb616e28a5d14b01b903160628018822718c40894ea78c023a9a53fc9a1037229fa8d7c9a115420a3c5615041875241028d6c0f71bc946ae11c8300a3530c1c11290d4a34f0224018814e8c07461c3014e499c92394421b8ca489ab0ea426a51a5a19a137281fc62f207d0b3e1e7879d059d1ade30a86b6950b0e441c783931509468e0308035010d468601a8f8c903727d41a989f68c07180c40d89e6a33f13d427489a2a31b162c4fc49e78bca32cc4f38980a14318cc3bb4e1d8c7a19c269bce1d1c0e150469b508ba1161d1a549c203047e08f401c90a09337266c5494b1f8b8216fc58f513f87562a7e82e838895272a7c8c68a929be309441258df0832f452c89f81970c5a189c3a3499ba0ee266a8cec2591c35466e30486010eed3fa60648fe8a333383c648843d1c0d465e70b8c91086e382a8cac01d2327048415f51918756182c843904aa31f13c4564518d8516267a8c5c4931d9543560ed90d48b6716cc272512d86061d5481e499b82f6266a83bc28f052a281a81ed12f20ed004e009903c8c071bbc81b8783230e204c301912d037a25fc4c58ff10ed6161c1a98842a25b206c4fb50c18756))) (q (ReplayFast.packedGroup 6 0x26c11c80f70a32138c0a585351b7a02d40d786b780d641ca2d3c603105514d628c91ad1ffa13841be83750916452a26ac3bb07720edc57d4239840e180c11c43838602333417f43498692345c690824d1a350d266f8919d1bd50c161ce87e085cf026c172c51904ff03dc0a84207a302026a101c5b709c1074e163903c838701ac21041978cc6183206bc4852369026e06b85e50c06026c0cb871d0dce1bb439490fd105624747f28324832f065c06b872b03861c7437386ed0e52026c30185e521fa20ac172891d1c7e16b42ed8325040607547ee853520d5065e06b87230e561794301809b03861c7437686e70e5211fc0cb83a9215a20ac48e8e3f0bae0b9a0cbc3a921fa20ac103819681af179413f8599013643f413f809b1bca070c0e9830501ae138c3a0873b0da246341a491af05fb12ec1c140d78136379413f81d3060a070c2f286031056169c06b874105520bf4165918d1ca6394468f8ca51bde38f412c84431541035e4f381c30bca180c41586bd0752026c2ed84d5221e02ec0d7806b01ad169e35e873b0caa13842d7848912390e0e64d86b71955074e04d81d284ff026c0e186030bca144487984e10b5e122487e882b0d7a24720e1c09b0bca070c2d3859904fe070c39b8e7d04fe179404d81c30b4e1c746f287370e5e0e0a13fc09b21fa070c38e85e50c061cd4270848b091216dc271873710560eb43b9827f211e403a3b9c209204a0d7a2d3c71d0e6a13842448de50e5e43cc2d3847f0e3a1cd47f284e28b4f18bc36787e7075a41fc42a8041208a391229ac699035d070e04d81c321fa3b9c15a44d5875a1fd225bc5e119690ffe24584de87c30df41ba830085fb06140c58bc88387070c73e82fd0e76144428581c30bca16641c1c3051dce266c8c683499c2e32447038443134206f456142fd838639f41a486e70dda180c2f2882b05fa176c4f343498386026c27084e30e8e16bc2448e7d0caa180c17ec5e5123a20aa172c6e70dda175c48e41d383660f341af41c3813643f44f3809b0c0617941d581b322260f1c41540d9802e004406c409b8386026c39587290e461c7430182e5104217741d490ad2152136c1f0835921d2074c2f282f71ec61a046b084790b5a16642b78a5d07fe0b2c8de8e4913410b9e42a84b685cb026c0e1871d07521b9c37686030bca081c4f341d3a1d2074c26a816b2119080e1d48a92832f0ea40cb8e3f2019065e1d48855047a080c1bf8041032d081e103882a8593176c3fa42398bca20aa0e1c1c301361cac73e809b0c0613644f385e510560eb47bc8689236236f4730917b02ba06ac87b42078bb614d20e1c10301fa026c13184db0e521c8c30181c307420f841ac81b120963aec10385dd0bb2035a103c5e50bba414486085ad0b6215bc1c4859905ce11e42d381a08387026c38e86030bca20ac1d6911313cd03562db84dc813b112417c409b813603543b9809d0a160abc49b86bf090a03f408183c7036213743e480d1211502763b9809b055e0354301809d0e7613440e1810701fa0f1c0d88daf0b0e17742f2859921d20b2410389a3135626744d08e4f07ee1e343d48e42840f27e48cb812b0705074e1d482e505e635840d085b11ae5035e83981a4813b026c3b982af038620841d480d5020e03f408183c707d236bc2c385e50b32180c04e86950e5e081a04ec5e50b320d3430186fd0e8e199c7918951013a035c0e9803909aa0bf43b091bd069102761058239013a0b2c7298ca51cde37ba4a8c1b121d21f247b887cba0e635823e4ce4f12cd162e2c58ad0897712ec720842b1c991dce2f28603105603f408189e720e636f235bc429194112ee21b84431c710f8e31886ce840b198c356409b840a1d0439b80d507c6026c1d685d7224637b4806409b87c608143a087370136035430185e510560e842ee8de7001e17646f6810320710f8e10283e3104212ea1f1c2050e821cf404d80d50c06179441583a107c61adc7b8904f0bb91ade2f2859903621a6471282cba33e463c4d04205840a142c04d86030596179435b43059e021004794863306090b2e1d688210d12279a102c09b0c061794165820522461ade73e882a840b0b2c04d85e501aa180c102882113cd081641583a104090b2e04d85e501aa180c1d586b71bce12142ec82cb0e8e1aec856882a8d6f0eac10286898bb63b1c04a9010840b20ac1f4837d040a1d1c892862d1fe61b3a102c1f10cfa4194304877683e3189c3158300813b383c70391991922337424a8123138d026e04d83e70975026e06a86030dfa0814410809d0136139c28587350e7613440f885dd92ee07ce0dc89d483e317942cc835903e6152c164918d0bba07c20f9c10703e517761c1812b133226ac4d489a30bc2128a1c1cc8b195a328464d86b7195507c670591971c36324470b8e19009a191c20988e71dce040c49281f11e3637aa04dc09b0706137424280db047225da1c1c09b040a0d6441080d50c06161c2f2859907061d1c34a820787fe46f410343ff9c1e324470b812d089226821c1d09b05fa46f44bb42fda33229fa04dc2050742026c26e84852279026e04e820506b20f8441080d50c06026c20d918d0bca166417e87470d2a0bbc10391bd233227e217ec09500ce0d34333909b1f9241cc69b91bd0f961dac4d4409d840a0d641f088210bca) (q (ReplayFast.packedGroup 6 0x44ce6a38c14a24b302c61287bf185508de3ec87d322861b1c11b848d166a00a47c151238f763142782c48d1e0944762f7911387d23de2887c7110e0a300a885c7d70fa641ba882c7d70faa198419f87aea1e71f5c3ea86610f49156e2ad8be30d822fac7eb87b117d93f5e3eb87d52195156e3ec85b70b621edc5f683730c6a156a7bac6370b621f642db837317da1b045d7c7b117d5156e3de8bea85e318dc1788be108c200247ba8b5d232a2f9a178c6c117d6184c21b804d1ba6010c03f82f1025e2fa448f89250cb234fc7e88bed1fae01dc5d7801f0ab62e4286ac7d70faa4472869cb49088a2d2a865c65f0ac21e927e9cdd30c6e1f642db85b1144e184c61d8c5706e61edc63c4e8598561ef46114dd99876364e3de8c32944f289c22486710e223762513c7d90b6e16c46188c4906e6289a6aac44318412e065fb8f3504ea24b66238c3109b62e02057c043070e0dec057477f8c86012c0f6830b0fae1f545f986c1180a24b43d887bd180e2fe43d38fd30efe2fd2496c9251fa23d62360c7d70fa63a120efc1df1ba6190c0258bf50efe1b04602477f8fa61f5430987b10f7a19c46038bf90dfa19646048c03104e01fc2f78bf68d8318dc3eb87d305ea1dfa0efcdd30096247c69f81df1806196c8038bf483bf1b045fb870503bd1b064928fd1123e01ec360811f16bd1b0631b8d5520922fd20efc9251fa2248449686370096190c3ec85b70b62364c360820b219601dc00e801f16be2e4c0ef8c010c221a1403f86a9213a2fd424683731fb2301c3a78c04a1971b041058dd302462d7c0ef8c010c221a1403f86a917ea123420c8f009b270bcc5c9801f1b2522c633888b114b941c64278d3f20e226aa85fc0631e213a1617a917e928b196c61a483f80963a1461a84cf09a2317c5c2864904ea045444c89451fa220fa742c9d11d0a42fc62f4ec18e060ca2057c0af1d8209027bbc20b1ba618dc0258bfb0cb6317c7bb8b6b046e355462e8c4321831c0c09783289eef374c32d8c5f0416012c5fd838706f60284090824106523ddc3848c42a17f134c5c24fe58e423f92856c7d70faa1e943d3854b06163a52793c4231e4d42a63c58c7ca13f29041a98a4c9d2b3a544d5508b8e762d5a83fc7d90fae459283dc03b045204dc7bd47398e723f9283cc7d90b6e16c46168373183d41a63e187bf18ad416600e801f16b1412e3df8c48a08b1f5c3e98776a08319645a8503f8f72000a81ccdd30c6e1f642db85b106e6196c3dc8c750dfe000a807c01d024601da6f6c7d30faa3f046f64ff389320fe27f2c7d90fa63f92712c65b1ba638927f2c22b22853f0e2678b509f0f108c1374f5988863d62729c7d90fae1f546e9860d0c6a3e1c72987af0ac21f5c3ea85b50f4e15ca7c3c7d70faa318c6128c610f5e15847aec53b18a13d362b087ae9e5310dc2218c1e9e4f09bc66d4f2398a210dc5a54f09985e10ac5ab4e9d86f60e043e987d51d0f0fa44144e7d9cfa2d2c619842b184539f673e8b45086a307a73ec42708822d1a72dc7d70faa434a728ce51184610ec6204d1f982210cc6064c1b9a3e306c729c7bf18f1347e3dc8d1e9ca310fc2228c209c8718dc3ab4e41989638f63dc8c0e9c731ee46054d21983a1ee463e4d1b9a42346a712c4cf1841386e70d842f0876307a70dcc310852308268dcd1b1821386670c84290866308a70ccc33087e307a70bcc630f6a383e8378c609c171f0c6194df18f7230f26f7c5f31ef137b63dc87b71821250e22e8563128537ae601870517ed37663828bf50cb6300a6e9c7d90fae18dc3064d738fb20e1c1c087d51ae62f6c605864320ea3c7460b86fd0e22196c37d8ef5181d35ce3ec85b70fae16c46b983730c1a196c6e987b91859374e83a8dd18f7231d26d5cc6720ea309a6b9c6310c6a359432187bf17d535962558d478f7e31a269bc6410c862f7a692c7b917d934863e187b71835347e3d88c189a371ee462c4d1798a6101462048bf917e2dfc5bc8ee9171122fe69f8e8f1e6a2fa445f8bde99bb2f8c5fc8f351705336e61a8c2508562d3265cc6150c2630aa65ac4930c363c9c28249d380b2326a4e7c0510496326a455c1cd11560a924e6c9cf13a61a9c4e649cf8d4a1a8c4e74cad884a124c30d841100020fe2652c2f31d2d326e3218cda99230e8c15783ee991711bc79c419f8ec227cc0b88771033e1fd4501411185ea0442644c05d208532063848328912b40640488ee1112931fe16d82dd1a8d0a7e02c824d04ea32e414f4afb8192130254fc30b1d1e22a2549c02100ed29fe114853894bb012c03b49c7845241624d5c64f1e99244e24c80291d0e244a4d4ca67142a02ac4f449a394e6161452f499d9f1a13924ccc3a70fdd265e1d3882307dd16ae28785f28923210c84f43698b0e1dac2e587cf0a5e177c699890d121e215c74085430fc21f741b484910b55264e14b83dc92cf1aec40987ec92ab0e9c410908492a30d54468483d8cf61dc441e45598f16156249bc7351f850c8e0268322923b008469248f9828245223f3c3a522091ac62ed86b0833b00bc0ce47c98bc623e23b9c3bf1ac90d1e0bb83468dd3018c374468380c61a0a368c05912a90b9e0358daa84730eec6e84207875641cc82e83068137026c8c4820706be026c11c82b105c908e611c872b05cd14d62b181c28473) (ReplayFast.packedGroup 6 0x39f63df8c1c9c1f39f41f78c6318a21f5c1c087d51c1e18043d2856503613f0639691b89c1f39f41f78c63238a314461289370fb21f5c8e98e0f0cc21832707cc13050a0e041c28be51c1e2d342378fc11b3f2edc1a08d9e9c1f016401190ad0cb2317c4948b85217a3a3c69f8907115226ac5db830b0a9642fa49bc3ef0fae1f4c49b8e0e9cab1d0479349378faa395430a86111972308c6138937185d39561c0906f123e34fc8e6910b185639548e38b529cab190472a51d59a7e1f643eb860d0cc221fc5ee48658b6e16c42da873910c941be8e686410fae1f4c837828523ad471673e83ef050a477436091c518c231e43208cb923aa247c8ebc6710dfa3c9c63d51d5a3d22fac02c86410faa3a3c69f84130a9647543d451c5a3ba39f41f791c518c630b48ef8b55004631f479387410e6a301c8eb8002a3c31bf47938c7ca3bf0e048e351c5a3ba0fbc14291e323d247145f291df23ce2e828efc541184947168f491c517ba47948e291e917ba21a417981bf23be18c48f0874117ce2cfc5ec802323ad47a63eb87d50cc20cc43d351c58d8232e414291c50e821ca48f48ee9215a30a4300854110d22e928f4c28517e615045c991e790d2180485650318a9640c43d451c58d82477c8e251e58a822e428f1d1dd1e4e477c8ee86c11e4e47128e9d1d31849477e142886905e618041ae833123bd478623786790119477e8568beea3bb39f420587d70faa16d46118c590d82315c2a08b9d10d218043d28f5f0f4d476e56787711555476601a82f322ae05ca8ebc12b057d475618588a8a3a715045d051d1870206c28e7c553159521966298d6b10c947368858c569cfb39f4142851113f1472e3ca909ca393154c1898abaa38f3f040d851c38f623c9c8e14cf1868633c28e0cbe50f060e041c28c1306860c4455e51b98fb21f5413491029f8300d42378fce9cfb39f430091c1208a46e47e051c598f630bc2a08baa90d300fc43451c38d82315a822c7b1208a315a8e0c3ef2382314273ec3ef1cfa3f048dc91c19e4e31928dcc6c11bdb1e0c6f68d209f830fbc7938f5198ca1ec463d4f278fa61f547e04e7d87de314423686350f62315a236c7d90fae18321f7c3ef08da18ac79390451cfa308c62b8541173a35e43da8c109cfb3c9c3d98f270c5641143dd8c2b183235e473e4f2787de11b43158285208a46e479387d90fae3d428dcc40b0fae1f542da8c2d0ca6253c845d0ad17b93d46329860c9e4f316429d8c789cfb14f45d34cd7974617f4634486589323f2a1f7c3ef19ae219433f4cd995a22b3436b8aa090cb18ac05682850fb20e1c3eb83810e761834604865704fa271c5f743ef87de18ac0568c290046336402682851a5a300c39c873f10ca319c31d861b1dce104415c88e104523b647f98b6e9a5b04ac4d04cd987023ff24e3c24d15410fbe31583ef237e1cc47a843ef87de18ac20585b708e2051405686792342139233cc38706f646e21f7c62b21160fbc5a9867f0cf211b43298b4b0f662d521f7c62b20890a16211828519b23c9c1f78f011cfa271c69691bb1e1146fe3ec87d30e621b1a696cd2d086210ac6104d2d969210945a249c799b2108c1f78f01050a3c9c73e8b47183e10f461884c5a37630fa1f7c42304de3c9c66c828506f60e0473e91bd098a271c69683ef237717bc8dd4d2d8fa61f5461f873b1051271e79391bd19b20a1473e89c70a3e34b24e3ccd91e4e46f48dd8f08815b19440564703968e30e45fa8c3700961c0c0958328898b46f42db85b10e72271c26251bb8fa61f548dd51bd8b6e16c425f8f47097946ee39d88269e4f46ec66c82851e4d46ee66c8285084609bc794cf29168e10a45a2498f931e2d2421b8c30a373050c0a38240a36f29fc7804cd9870233648dac05b00ba06d28d9c0af0a7146be2db84e4a32b30d46128425188533662118cd8956b0c3c1ed8ab4954711142168c34850b108c1429195154546b61c3837b03ae07743188240a3573f3c82181629f0f09345524e43a0fe390c6124f77a0fe18dc0cb8be51eee14e253fc5b70b623d3c53f84c2850b46ac83f82851f0e3092263c7d3098e31928d5c2850846112c8cfc26f2195131e2f78741098d432e3eb87d5184646648658c2ca3331ee43d88c0b0d8230aa8c9c26f18512a9e3d88c728d531a1437f86a895470a147c38b44883f1ec45a942858fb21f5c8cc860d083e1f5c3ec91990c1a196c2d885b706e6065c8c9843b0886108c1c383810faa467c5a48b3f16aa2d4420d84d1050a2cdc12c8aa30f162a9a8d4cb51167e0e1c1c0827d231e2d028cfc387070a16d401a91a303b63f3c82181630032030c077519d8e0e01441945199a32610ec21f84430846465c8ca8b48a32f18d4318861509a2465c022806b00da018459d8b3f16962d3c5a98b370c86133c5a8868504b207bc7eb8b5483df1d3c18d85ff10d607ba8cbc635232e00d401f8b530a822ce28cbc601084218d40448b4b16a615843d88b54a32741fc8c98b4d084646560308cd8a0ff18ac83f5193887a462c621518f849a2a728c5c4d122ff0e040d94e1798261f5c1c087d3070a39b41a08e171e9b1f5c3ea865f1e9939b676b8e6d179145963948c3ea29701247ac5069a0d230643de8c109be319846068df1186945266058c190a822e5289ec0231995065e3ec87d7032d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d1c5af80291f0612341158735181108de48f8e8f046e319c318819717d23cd42688b88846f248476c8615050a1c1c3cb8acd08aa11645638631045608dc246900a958f314c29e87bd19ad1e5e48f8e8f0f2e2ab61c3838110df3bd41954797870e0dec1c0827d0f2e1cd41208be71fbe09347988b4e8f2f0a145f7824d1e622a8422c8b568d37020c618907f18861a5c0418c3120fe310c3ec85b70b6218d41b986c11c810f8e3ec87d307c51a5e624861f8f621ef46258fd718810fbe76a8b9a864716dc3cb422b8fb21f4c8ba41d58b6e137a0dfc7d90fa618c411586ce81070c8c8de8285010630840ea8b970bfa187c612864119720fbc5b18f47184e1c2c338891f124634fc456869717e604c434d886905e618040df820b0542091c43f900717ba01140fa469b97e60dec1c087d3158e302a029c053200d1a5e04183ef16c63d1c6138323237a08a46a38aac87df020c30f8c2503aa2e5c01f8323184246f420583ef17e63d0c61384970e162b4c617872b01a90fbe050861f010607545cb85fd007e0a1c8d682f3224907561918083237a102c3ec87d303aa309c31886c701aa1c7461741d58646020c61091bd050a1f643eb87d30faa1a5430f8c250c8218443858671123e0fbc5678ac9159a1a9c24b8a9516c608a43a381d523aa3d24616869b17b9075614287d30c6a07548ed8c2a87df020c30f82850646102c23c86970c0218d41f78c2d211630ac612816505d21efc8a443ef8106187c61286110c820a141918c210e1619c448f91bd081616dc3e987d50d360fbc5ee87978016137a34bc61f0106309434b8795a33230b234dcd3f1d1e22a44d587970f32245c56f869b15ad1a5e041861f184a18441918c210fb21f5c30686610cb22f747de8c288ce71ddc615461f864618ac20581e78fb21f5c30681dd8ca20352041c323237a0a143ec87d70fa61f54041802d03ba186c0f3862b0c3e124c5648ad515ae0fe430688d50c761944329867315a61c0434b8c750f0a245a30fc1e70c5621ba0f3c1dd010600b419182850c3e18d43ca81e70a8231220f3cccb1d8a079a3cac54118c1187e0ee861b010600b419191bd050a1f643eb87d30faa187c6568c4309262b5456b83f915a61a5c30688d50e0218ec7478c5f122e3d2432c8be518c61e544544cad8c3e077419191bd10de124c3858ad290df020c19187d70fa621ba30fc1dd0c36020c0168323050a1f5c3e986fd195a190433889210a823b64665861e995b1bf40ee861b010600b419191bd08160a143eb8c4309262b241fc847911b200d449781db0416430c7ee8c5e83bb020c19187d70fa60774622863110df150430fc7771891077604183232216077430f47678fb21f5c3e98f470c622dac30686730d8d187e2a08c6907de21bc63041dda216020c32081dd065a1c443828541180a31cc7f28c6883bb020c885854103b90c0e7a480d483cf19043858f1c83bb31a47a38b70810707742fe8323237a102c14287d303ce3124041861f16ce0c0c23c8e0e860717f462487d3060632b462243038c561f643e983030d8d187e2fe83231892187c8de82851e8e31145568bf70ece18ac6bc8e7b0fb21f5c6268e9d0ce6183273dc7d31c1f1dac567476788161f4c62184790c821c345678ac90ce21d9c34d8e7a955b0c8c8de840b050a1f4c6b582290c5611e45678ac90d4e2a52041c1e703ba0c8c8de808317ee2ab45b38d658452351e0a08fa4955b079c19191bd03ba2ab462285fd18921f4c656c4990ed62b52442c37b0b620bcc8ec81710282069a041c03f050e020c17981bf174e46b2041c323237a17f46248c0f01061f046204083955a17f401f82850702020c62188850361020e6078287188a0dec1c087d30c8235943868923115a020c0848ac787d20f6c5638ac50d4e0a92041c381236a020a5d3c17102e6031c8ab4b9b80523fca556c5fd18921f643e986310d8e21a460783030f7e310a181c72f1899079e0ee8323237a102c3ec87d303ce124c24a83030c562ab4363871b01a92ab631582850fb21f5c5b68d6b1802183432b865117ce25364e88c66926f19443064303892a124c2fe8303126e17f47a38c151a8e317249bcb6116e21efc5b543038bfa0c8c20582850fa621a41798631037e31a45b691db08f24764063817083cf077419191bd08160a142d88ac9060635e41798479037e05c40f391d886070c8c8de87d315aa1dac0ee8323237a1f4c14285fd0fb20c0c6308641126e31a47a386310d8e2dc437e832c926f1854320870b0ce2248448f8ed91a7e32b21f7c40b01a90c0e60c87d90fae0e041c2862b0c1a195c329834317d631e41888ab883bb0c8c8de8b9b060607743e98ad50d822532181c493092a2e8c7a38b5883bb0c8c8de8b9b07de1f5c3e9877706462e6c20582850fb21f5c1bd87d3070a2e9c18191db03ba00d401d860d167211e45ac82ed0ca22e921f7c37b0fa60e143188635225e2e8c5d3849315aa1dc45564323a2160fbc49b85791d0a24dc1f783231c1e14ec29e8b531cfa2e9a707ce0f07dd42f63de90bc87df24dc1f78c252216471629d8c60a17f04f40d94e0f9c1e24dc85ec7c3183139f643482f323b218c433c81be9c1f1ef449bd1c5126e383c73e906f8f7e304273ece0f126e471473e91c50bde0dec1c087d30faa209c7bc874107d1) (ReplayFast.packedGroup 6 0xa1c3698381032e407c5f28ebd049a2c0a056c0830d36044c34a8111033e02b43cb8c34815b18ac83f8b4708e205140568679046e30e20cfc1110d36020c0cf8c1f186a11b46bc86c11732150461d44c58c7619443298c39187a1a143a7891688db020c60684c5186611b432987bb187911b6315846c87971f4c3ea82e78e823d5a0cfc3cb033e044483f8c250d36044c17386c10e3e3f5c263471f98c23d7461242e78046186c83f82850e3e2f941738c511d6e14ec4288c611db218d42fe8b9b0a7a35ac65e42e7a0fe0a141c087d5070a115470b8ad10ac61a6456582e718c61e6455b471fa0fe198c0cb863518c214ec62884551082385a1e5d07f02221a6c1428387070221bc5fd883f17c9067e267869a8223020c088819f183e3894614419f82221a6c1e580830e3e067c5a38c0d23be382a38fc71f033f067c7e1471f8d82020c5a38c3b23be364a1e5c1110d36020c1e58c390e3e020c61c80710cce0a14398847b22ca2b32398cc3922ca3c9c61f471f8046044c04182850fb21f5437e870d187e2fd47e08bdf1a6e1c7c60687b9187a196437d824712751c7e04186c11e4e37621e5c1110d360a141e586c1099e31cc3e987bd18aa115470744598096326a1e5c1110d36116426784550cce0a141c08385182e0f2c4208e6d06822eec55b83131ca51166088869b099e31543e18c168797197c6e841118d36044c30882850d0a1bfc31e81110796116438f8bf31682008c3b28671124a3f448a58bb10e722fe43de853d1d6e1cc460247398faa11542b18ad10d322b2c84e8793180d1c7e34d81110e3e11641e5863d02261bfc30882850fa61ce43b28ed90efe21942bc8455159e2b343a0919f00462e6c7c186a7152a08a45ba4865822618440418285117e19c448f89251d1e3f444328c2b0c6a065c83c908317b92196308828500462e6c7c1899d18ae18d4432499d850a008c7c1848d0a7a3adc7ac80470e622dc483d8b8a8e6318d42fe8730917f302c6088c190a7a17f45ca477f8d36044438f877f0f7e302c29d8c108eff1a6c088871f0f7e395460e47658c7a1bfc30882851a551ce65a187bf22162d4a38fc459079618f408986ff0d0a1844142871f1242247c76c8e8f12661dfc36088bf0e722d145a98b9b0a822cd43b28b38917f429419547398d823b640898611050a1ce46cc8bdd17d62e6c2a08b5d17221d961148ca48e73044c31e86850e72012c0f6830b0226184443b86c121aa31e43b2909c8eff0a145a08aad0efe2f6238fc113050a1c7c5568f1b17b11c7e3608113050a21dc45f87bd0e3e3f5c8f48f1b17c522fe63c8f1b23d22faa43bc6c10cce3d443db874123851c7e62c8e5518f911661e581130106307c5fa8b47004618f437f8611050a3c7449089251db23f445cd8f8316ca123483d8b7f008e3d621e5c083033e2fd40a3823708de30cc1e587c318190f2e0418f2d0f7a30ea11bc0350da616dc4ce419f87020f2a088c69b0222116434d8111050e18f408986ff0c220a141c38381033e2d14338891f1d1e08dc4378bdc846f0934798419f8d36044c14286111226044483a891f1266067c11b8247049a0cac5ae42378c7a044c37f9014833f0a1483a891f12661a6c088863d02261bfc342819f0dbe091c126832b167d067e142869b02261bfc83a80230da604444928fd1046e1c7c08a891f126618f4342819e8e7313445bc4731832e2e420cfc287070e0e0436f84d11dea09340cf471f934e14444d04237850e0e1c1c081090272297403b8281008e067e1958b788223044c36986110d2a020c1428c1f12262d9483a891f124a3f4411b8b470046044438f8109027201dc0238b7e82230dec0888c3b0a822e64179819e8e3f0a1c1bd8381181a0fa41ed812b133d08de0418c1f022618441428237191630cc38f853d0bfa2e6238fcc33183e14ec61d423780b6017c45f4113810608dc60f8113186d0cee3d88c3a82273d1c5b280290e6230d439c8bf5022630e4142907512423b647c1848d04561cd461f411386762d1c089820b1e8e2d940148731186a1ce45fa82850fa61f5438f822b091a3e0c46c8ee101222dfc09e91a10a36209c61f433b9e8e2d940148731186a1ce45fa8631050a1f5c090833b20ea30e438f822b1d9e12345ef8f8310bf1eb452e433b9e8e2d94142833a8e631ce45fa8f4716ca18c414287d90fa646fc398848d2286082c8678b4710be2f7c283887690bf04840258a5d10a2213c42f8e8f012209d45bf84d3187108de14287d90fae41fc11b8c2518ba3d1c318873916d6065c3068bfb00522f9431d865b18be093428e8797969a116601a806108b2022228ec1210096357211bc4cf046e1ce43cb851c958f31a43d88fd700051e5e39c8e5518e1147662987bd221631a21e5c459217e468a11bcac7046e0f2c60087971d8a2b521e5c2850fb21f4c1e58c671e8e450c08983e316de2d4428e8523024226821e5c28520ea24844928ed91fa22b541e581db0c0218d4634853b18a61154420919722962ee21e5c285006a00ec5a783cb16d92b561428d6f07c6006c7c24ac78106309c3188aa7a33241e211bc2850fb216dc2d882370f2e36ac83a8631032e0dcc6b98c750d822a9a3cbc2850fb216dc2d88c03180218f43188f1d06e61bf46038ded18121edc8e14237850a248476c82371802)) (q (ReplayFast.packedGroup 6 0xa405684e7237a0a143ec87d50e1618440878bdd1e36116448f82471d1e044424b8b631ad641ec3008b7d1b3230a437d872b185d0446048907f005201c405684e7237a0a14564847f0af2432a087c2850052020c056870b227a3b644908f1b0926139c8de8ad31e3a18f45f7872b17d1020e048907f005202b414287d90fae043c0418c2718ba008c24a861516da00ec0888c670cb6183431a8c69024e2f9c0df8c010452075c2a087bf17460bcc60a41bf8c8604bc38888b0824f020c3eb87d901220444633865b0c1a18d46348029184e008c83f8c5d015a0a14195806d1aa6002c1238c01170e04bc388804700ee214c45682a30f620f5c001866922650446041809120fe317401480ad09ce0e1c1c086d30e0a04445f3832b024e30043a38281025e03e44d34127810602b4048811117ce0cac36984e707dd044604180ad021e309c24a8b6d012241fc62e86150052008c27391bd050a012c6bb874d170e41ec6004083821e024483f8029015a139c8de82850fae3d1c31881bf04560f8c35781970cb6020c24a8b6b16de2d7c5ae86151f31020e048863120fe020c5538c24821f024405684e7237a0e1c1c0810f184e19e431881bf0da6065c5f9827d02222f72087c10f012241fc01480ad09ce46f414287d70046049c62e8631037e08ac1f186af0ece065c5fd863b0cb62f9462f8179849a1472093c029004601c4048907f015a139c087847f237a0a143ea86151a82235476c8e8f12422b5c093822b0d361bf470e4127812200a40938be70c86012c0f6830b0f1a3d3400141278122065c31a8ac6821f02b427391bd050a2b22048c02900e202b427391bd01060a1460f809108f2043c61b8f4716ca1254564410f8106307c04880ad09ce00a40388479237a0a14077c493159102460148083183e008c05682850c56024461b861b09260fe446c892f021e082c09380ef1871049e38090c2821f020c60f80ad012230dc249802900460a1430d83f911aa3a3c31587d90fae05e430686530cae131461e8bdf1876420c17a8c0c805302b427380290c5641fc0f340ef8fb21f5c49b4091810641fc05684e7237a08ac3978c3e805302b4041828501de307c5a38c35005230dc249870b01222d9474988d91186049c27f41058b6e252a048c091015a139c8de8d64812302b40418c1f186a00a461b8035050a2fd40488b65021e2f7c0828b7f028b016c67e410f815a139c06a80ad09ce0c8a048c70b0c2a244c08781451872002c5bf40298106307c05684e7237a0a147a381bf04560f8c5b28bf50dfa082c01484951d26236476c8ee1124202445bf8145001641d461c41459a6e0cb2077c0ad09ce46f40778145046e2d3c5a28f4704561a6c59a86fd0c7a0cb234dc0ad09ce46f43ec87d71e8e18c4115860d0dfa18ec32d832d16dd19e63ec87d7184e30a431884c78cb6183211bc237015a139c8de87d72216131c3de87b718d231e411583e30cbe1aba263c7d90b6e16c46298c570c621ec41b98c58846f00d41c0845d1f9e06c20a2c0ef015a139c8de87d9070e1f5c1c08c5d184a3d1c31881bf16d6065c3068bfb092a2f9432d8c5f04fa04461268a2281df03bc0a2811103b6317a088c3810222067c6144111815a018401a84e702220cac6ab823708db354c1f7c267040508de08881970c6a08dc639800b22fd08de08880ad0926139c8de82370a76315211bc035050a16dc2d885b50016150429d8b9d17f22e0c0878fcb046e0bcc5d38e96846f2fe41bd838118220fa41ed8ac4822302b4249870b0d2a139c8de82850fb21f5c11b81110cb6183431a83ef17d611b43de8be288db2fac030845d208647921f7c64309261c2c3088ac90ce2117448f89231d1e230c26d8cdd0a7613fc602811d171508de05684930e1600d414281db1aae315411b8c55015a139c8de85b10be617a44e5811b024e2e2483d8b6e846f04240a08b6f005217a465a41db8702067e26d81b2828b03bc3ec87d7169a2d4432d860d0c6a04ee5a981138f621ef45aa8fd7169503be056870101de2d345a2863d02262d0409d832d166904ee05686d309ce46f483d8202822702b40778b4509261c04369869509ce46f414381118e8e2b4a077c0ad0e021b4c34a84e7237a0a1401a80ef02220a1c3a3811309262b4a089c2870c22018438086d3070e0e040898cfd05022df419589cf17b9044e1438695070e0dec1208b63092e084c57a411181de02b436984e7237a0a140888635022604ec22e81451d0904ee2db813b2345051614280ad09ce46f40888635022603bc36986950b621f4c3ea845d028a1d0c0cf90bd07ce17cc415419f98ae15045ce888520dd051605684930e0202b427391bd15a5044e38086d30d2a139c5f98747180a124c590845d0a762fe2088c0ef006a02b438086d30d2a139c8de82850fb21f5c30681db022208a45f9874709261064590411181062a9c01a81db041616c43ec85b706e6184403080ad09261aa44988eff1d26332c5b9802d0f6e41145ac845d208503be01a80ad0e021a1434a8285184a186c249811117f603bc0ed8d6b04160fbc5b540ef8d2a02b43808c25092604445fd8061006a0e1c1c285b50c6a1c7c22e91ab234600640a080ee8223309436980ad09ce46f414282870e8e2c8422e8c51022218d48e24111850a02b427391bd1642) (q (ReplayFast.packedGroup 6 0x2b404880bf015a0244396802908c20a14566887723c102fe00f8a7c815b00a42338f3d236d0246014801f049e310a041c02904da0bd400f8dd30ca6020c0488c431caa3192048c02904da0bd40418f4f1ba619640938e5518ee00a42308f0104da0bd46e9863b0a72082c048802908c20a143e98ace8123123463d8c710c261a1435487631255020e0148dd30cb2194c32f801f0a720a140578bf7186231245f08c43188e184c774407398a61f0c60a401f89ce00a431b801f0eae0354273802910aa29fc31b801f100e1d5c03980831ba614e43ea85b50cb215bc0488c5317f2316435f871115b21e2c56e4091805218dc00f8757100e16d46e986590ade139c42a8a7f00e6020c29c80ad012217f443490bc815b00a431b801f0eae201c2da856f09ce215453f8073010614e43eb87d30a7e1ddc056409197322e4c5d18091175102b661d8c69180a31e4048c6bf0e22153456c4073803e00a431b809108d611a462880731e5a21a4630853f174101ce00f8029012211ac0418c5d1e9e2fec2348c5100e630d42738dd30c6e0a143ec87d7182602b41818be4815b43244e88c630cb2317a039c02907ea390a00fc083005218dc0a280ad10d2075c039801f20fe3ddc7a78c5c803f00a46e9863b050a30dc61a8b991e8e3d3c3288657003e2d945fa8c3902f22f7a039c1d7005218dc056886904da0bd40a2808309ce374c31d853904160a143ec87d7017e30dc61d8b991e8e3d3c309801f16ca0c8c5fa8711037e289c5ef8923124a3d244568fd118720a847398073048e2dfc5d9832f1b5d02fe2738029017e00a431b8197015a3dd40148dd30cb6443c13681d70c6e0c8c2d887d90b6e0dcc05682f5028a020c273863b0a72082c1fa828500960a8c03b8fd1124a3f4c338844f0c26464c1948c0483af00a413680ad05ea05145a38b5320fe044c5a640ad828a00a46e986370fb216dc1c085b1070a075c0568b471686065c1b9865b167e0d0c5aa8311235102b60a280291ba602b432b86631be102b60eb8323028a00a429c820b1ba602b47bb8c3517ea2f7c328804b190230e2056c1d70646051404180291ba618ec14281dd1e8e02b45b28bf5181a2f7c00e851d0f72093461e8659187102b633383230052374c31d8539041618dc14287d90b6e16c41b9865b221e02b411b81df17e2305c0bc8bda83bf349402587b9180e0ca463a41dd805214e41058dd3186e300460a8be70cb640e4025832918cd075e0a28083005218dc3ec85b70b623d3c61b8c1520fe0dcc0ee414583ae05120eed03f18b9051620584e70fb200a43eb86370606020c0148dd3028a07740ef8c0117f63d1c3288b5f05da300a0efc2850052374c0a281dd0646020c31d81df0ca2196462e8f47046e3d520efc08303be0c8c04180291ba60a144e88c6718be3d1c32982f118ea007436841dd8816139c0ee8b4c828b0a140a2824116822cfc4e88b508483199c20580291ba6199404182850faa013412082f3064601dc00e82f11e8e25346004323810604bc0918c011e8e2d7a179c84f153e41c2178cb5f13a22dba120c08303bf2f9c5f48f4705da2d720a2c667010600a46e98659028a077c5f38bd917da3d1c097823711362f8c17887b917b5077e0148dd30cb2102c04182850546090460387b903be2fc2120c04d050a04bc1208a5c8547199c0148637003e08dc7a3800317461ee44348c1484830a1486d4237805218dc00e905910d202b20a2c0291ba619641368b550f722d0c17a841e8107139c0148dd30c7618dc14285b70d2a020c0eb8237028a2d34385861104822d1c26e865d19f62cfa120cb41070e0e040cb865b167e1d1c5a8827d1f0d051601485390d2a0e1c1bd81d70482139c1518029008616dc0a284de854700a429c84532346032c78042378052139c6e9822ba0fe0772114c5b11bdd043e6908c64815b2dac5b987b916c1020e041807109ce00a46e9810f03ae3ddc056847d0121079e02590c083af139c093c0bf005102b632880ac821f0244333808300e2139c0148dd3083211f2041c4e70052020c05fca7f10a9020e0148dd3017e1974048844f0c760a14041870b0c2219c448f8d3f021e04bc5fa887f17b1043e041870b0052043c29c8695070e0dec12089a701962152041c029021e374c05f86590cba0244227846701060a143ea8c3517f62f94631870f15ba2b643cc9034821f00a405f86370fae3f7205fc0290122113c056c4e701a902461378028810700a413780290a7221542db85b10d2a139c26180bf1ba6010c2da844f01aa19647278576805302b42738091021e0cac036846d0122043c0cb860f010641fc01480ad050a049c6128bfb0046124c1fc812f0e1e330a093c091021e065c31a808320fe00a403880ad09ce46f414281270926075c6028ac90f6211fc7eb8c0683af44f446e8859025e01ea093c091021e065c31a907f224a02440878ed706621e52087c083012241fc01480ad050a043c093870b0c22075c5f98bdd139e012c5be874d09b630a20ebc0ad01060a14014809120fe043c093870b227a3b644908f1b17b2156c6b94127984a2fec5f280230c36124c097811190be0fe2087c083012241fc01480ad050a043c6128be50046186c249804b07f2237442c8077012241fc01480ad09ce46f408b8123170a41ec5b5410f8106) (ReplayFast.packedGroup 6 0x2fbc1a0818d00d630fc45488931dfa091463d8ff9021e454c6324241870201920dacc1d003e2f5c045837b070a189c31481f118f63c2416e8aaa828f0e041c2834300d20d12036cc1d0b6a051c0368069187e2ef40da8c7d0aee47220dac7d70faa446a0a3c14718fa06d486a8c3e836b051c63e8bef183a022c5ab87d90b6e1f54205864f036a22640738873048e2ef40318b8d121609646048c770cb21bec39684de836b2fbc327814718fa307400f8bd701162d5c01087d70faa3f4448e8c5b036a31ec12288871d1e039c4398bbd00c615945c687af04b2196463b41b58fa61f54340414797de011460e801f17ae022c5ab802106223d4c4498efd048a31ec0a3806b187e06d481a4147983a007c5eb808b16ae00845f780451ea6224c77e824518f622647e88bbd00f206d40a38c3e836b40ac78441478702019c0da408b983a0e1c1c08385028e3024045805b00be01745c6827b17de2ef41a0824b1e0d022e60e808b0482007c1bd87d3070a071463d83010ed62ac20e2c7d70fa60712120c01f17ae1f5c3e982d305ba456463d41c58c4e1dda045cc1d0116043e00f8bd70fa60b4c16e877b18f5022e632808b021e0cf461f8641003e2f5c30b814718121f4c0e28fe3185e00bc21481cf111a3bf477f892107f219c4255848d0dfa3f1463841c598ca30743df8c7a8117307462d824101162fbc0e28197028e0e1c1c083130c4a03a433f8ef50de61d22189c0ad18b507163eb87d50b6a07144a7856e838b316c8e88c1d220a09020d4c7d90fae10cc2138c65185e195c314860c8117316c60e81a9177a071461f89070116224c77e864c838b0e041c281e1068243545de81e118b630742da8c7d0ae615441a341a998b630740d48699048106a660e81471812316c0d488931dfa07841bd838107d60e1c61f8313038a31dc13e824d0c9a0f6c57e464d803e2f5c2168433084e31346328c2f02fa10145ba889718e10c4e62d8c1d04831eec63e41c58cb242b432c842d0866109c6268c65038a30ba0d4c7d90faa06a461f864f00b2039c80c82751ea6091c5c68c7718fa196437d86fd09a631342168131199106a634c8c7d0c9a090480c8c7709b62e320a3c381236a0c4c0a38c1d003e2f5c1bd85b1070a3ce40438b7500662eac17f81a905b6065453d47338066313a189cc1d06261ccc6328d21189a1f643eb887b17de23e47f586610c1a2dd44348c770c5e18f4382832d185d21ee43d87c318b521ee00f8bd70c2e0cf461f8fbd18ee21de32c90ac8e670c4c60e87d90fae0dec3e983850e662fbc4378c7d0ca6183431381f123b631ea437c381070a1e0c678473391f21ccc4344313989a30742db83810b620e144378877185e10e42128c5b187e3ecc19e89ef177a0d1463e8c71097a0c4c2498ab890ef313443785b70b6200dc7cb887718b610b461f8d4d13de050426148778c52307400f8bd706f60e041c288af1fc63b0c80e82ff18fe2ef41a28c7d06262aa2437cc65085e111461f8c5b067a3482434cc71189a007c5eb83870b6e0dec2d884c316ea090c24b821515e105760ae8eaf06ea0692432c5d51eda157c0d8485f9cc2393a42acfe10ada138a427c3c9102121161078f1690831b3431784be818b1f4c3ea8828817302e406247c98182349a3cbc35513e51e567c591770fe91e4e2c38a528eff1e2c11c47678ed61f223acc29307821d623b2c5e116211d8e1f18b768e9f205c43d4743a0360e2239cc5c10e63234c2c086e08e5f3b646ba44f78d4a13da392c01f17962f1429d8bd28e3f007c002821117ed19961c386648d9710bc2248c968d833ae468846a9878e3242178c76b06a60bc2159c2b3078e400234dc615005e35c233cc0f5222119a640b8ede8ccb007c11e46379e52336a31ace810fb918ae1d283e88c4310dc64c46078d76344a2fec76b108917c6063814e8b9317242adc76f1d5513162ed83b31a264214262454f87621af43f7453f87621c92262c6bd202112ee41086bd1b6512be1d981a8893b17646dd447f9ace1a844b088eb093911b61c989a488cb0e64758867a8803243c2f543e39e4a17aa1efc5d3102a17c21b9c5d11b690cc62ea85f48653174c2f8432387460f7a181c4bb086a112c2208e3a85eb109c2198c9c85e710fc65142f1a2aa095a151c44321e10a16383832884df112430a802307f21eb411b424f8c02181c3654241862209340f4423f80be410a11bc047022e112403b4079809201e2115c04d004222220efc6170ce101e6010807883bb0e7435185c10fc5075e24a846482f31d1c11f8af2828b084c76041278c42083c7878918817f12bc316840081071a2c8b686c6808708440e640298cbe3fb200fc083003e010c62080291ba609b40938c0f05ea31243de87b3017d049e3dd87c3017f312c3298c42815f153c5de40ad983a1f0c63240438052010c31b8f0a81231efc85e8c56810700a41278091003e020c62140918052119c13740838106007c607910b2095020e00f80291ba609b417a80830cc2024453e8029236639546e980830cc231f401491b310ee02460148dd30106195c0484083803e00a46e98539015a02bc041822b1885020e041801f005214e405680af189609b417a87b1189102b6014826d05ea020c0568091017e11842bc8dd307ea049c8cf8664824f00a413682f50106)))) (q (q (ReplayFast.packedGroup 6 0x4a45f38bdd16ba10e44894129849a16245504127803e31546208bcb17c6315c5b4824d0252049a057c387070209f400f837b047a02bc09f8143028a310421e8b4a828b110421c8b4882872a543928211138e2f9a09fc01f070e0dec11e8b5118aa311c0458447152902267eb838507023ecc1a58655003e0e1c1bd909b1fb63dac7e4867d20a608f4307813f01122f445df8bcf17aa2eb45e9824d0c921a1402a81ee811316c42db84bd070a0e041a587d501122f845f68be717ba08442498af70f1a2bb2044c1430112015418d8c4b000631d409882111d8102265dd80891771050e54e8a91049a022a09fc5b10b6e12f41c2838106961f4c5ec8bf71802301c5f98bb1180a124c18d876b163102be00f8c2117ba309c5a28bc5185208440f340ad80da19fc391873b01a9022e00f8bd10422319a044c24d04222a32036c0ad011231940458c3f0faa16d403680af027e316c21a842d16ae31347cb86190cfe162c28f856f0b062cba09fc08918ca022c61f80ad015e18a43ea85b51b46407432b8c7d17de05145de85770aa62b6a057c01f17ae0e1c1bd87d5185e10942138c4d18b63cf47488c09047a31c41088a9a80db02b40448c65011630fc036801f17ae16d4057865323d2396c09f8bef06160ccc454857111263bf480e8da30c4a30bc7848c71084a3ebc44b8c4d02862dd2057c0ad011231940458c3f00da0e042da81a9015e15bc2bb8bef028a30bc78484251f5e42fc626414580b2368c761865116ae31dc2188c4d1e7a3a440be8c0918e22dd409081448353022c61f808918ca02b40e58c7d03d606a462d8381070a19fc3c68abb0696195c6d18c2f1e1210947d78c4d0a52165a0d4cbbd18fa0e041c281a9038907ae056808918ca022c61f806d066e2fbc3c688a911263bf42ca8c5b086a19345ab41cb811231940458c3f0a9604fc63e854d0b2a316a09fc7d70faa194c3d240ad8faa04fc2a580ad17de43cc8548ad0815b022463281cb18ee194409f854b011630fc00f8bd70fb21f5c3e987d5159e2b447e4860d18f6183c3148c2f015a224c454830b0f321ebc63e41cb811231940458c3f0da6072c1208dca83971b4c0f083870702302413e89c6827f0224632808b187e01b4565813f18ee191c0e588e910d602bc5f7805903d609d46048241848e16dc3ea8cd90e7e1372057c5b5015d072e4d5841317de015c19b8bbc827f2b2c0448c65011630fc036801f17ae1f643eb87d30b6a19445678fc90c1a31ec3078629185e02b447089ab17de02be19b91e90aed02b60178efd0ee2073a044c08918b602b40458c3f0112316c219806d0faa47a45f790ad0c0204fc3d4830b066602bc74a413f811630fc0e58c770112316c2198929171a007c5eb86171dd230247de8c4d027e19042da854b0ae226ac795824100422d5a0e5c08b187e022462d87d70faa16d40e58bef129e02240568c5a839702b421988768113022c61f801f17ae185c333806d0fae1f5404491e917de0a0c5ab8313085210bc6178c4d1fc6356c2028c7b181231c43868211067e3aec18588a911263bf43b781ca867f007c5eb8c0918e208441c3837b047a2fbc1c08c7704fa1d141268ae286270a0c5ab806d011247a45f7801f17ae185c0458c3f215a196463b8ee9125230244028b8c850701b404491e917de022c61f8641003e2f5c1c087d5004210dc85686010cb231dc12090311dc5090600f8bd70fb21f4c47088e71dfa249478f81df04161bf437f86c918e102260458c3f0b6a31f40448b57086e09045de8577239d09060458c3f01122d5c21b801f17ae008463e86410c2e199c3e987d504822fbc7a8828306160c4c4548e9518e2224c435878b0f0e3bf42ff8b2d0d3a3c7a141c08b187e10dc00f8bd70042190430b87d5067e0d143c882831dc6350c0e643459d2a1e2c58b42838416199c7a88437003e2f5c01086410c2e1f4c3c887891dc623844738efd213a24940e7869d03be0b4c63886fd05050cfe3e987d5165a1e3458a43138fae1f4c79f4241811630fc03687d5065e10dc0abcad1021f1e3455b408998fa01b41c38381011201740ab810f036b0cbc04686792075055e04585b7100a356c26f410f811630fc5f7805d0c82007c5eb8c09048206d4617810f189a3ce45ba8d0702ad06d633381b48483022c61f8667085206d4617408998fa022c61f8381070a16d45de85770aa602240e2cbef06960c6c55d4089811630fc02f8acb011210a401b8c2e836b3f8c7a8418d9ffa0212045c381011606c20a3c633032d022e045822f18b5043e00f8bd707021c440eb8b751a1206ca045c08b18fa1edc63286550fb21f5c30686270f6631ea056c7b718f9022e34c91d080db01b460e808b1cb631f43da81c518f5022e60e87d30faa31943df8d210d0231ea036c147011630fc5e4806d18ca02b4690856118b501b60a3808b187e065c331806d07020e14313862918f630bc29d8c5b1e3214d41a2408b828e1f643eb808b18ca195c0da860c8117307400f8bd701162d5c01084370c2e06345de807910a23bf408781ce831b051c19f8d20828f0c2c60e801f17ae022c5ab802107021f541c28bef06860d0434c8c3f1152224c44c8efd1fa2091448e8c7b18b6043c2b281cf1ff2185c632406d983a007c5eb808b16ae00841c087d5070a01b418581470482) (q (ReplayFast.packedGroup 6 0x20c61a4113884a4122041c031070201840428135036501ee0448077184a310c016828700da0e043e987d50106109421e8439186a2d34628806100f6041410181290b6e16c43e98ea719f212fa082c71d1d7d01ee1c383811f720a0438e807a8107022403b8c25003e2f34311802f188600b403687d90fae1f4c0418c51020a1b3c2468d7511ba09940e782d30ef24712082c08918a218b48e240838fa61f5404186fd0e12317c7738ebe81070e040d881b30262007c5e681d716d600bc3e987d50226317c0418105091a1cbc47941138e3a3afc11a89c8820b3c14041c7d31d4e3f3429a8b4d173e30d203bc02d050e01b400f87d90fa601dc0028c21005e188c0418c470c7a1c1c082811320ea1a6c490848d1dfa1b3c0e7862d0ede3122089ce1b0fae1f4c30f8f3f18910416383801f000a30840178287070e0dec105823b1e3e222c77e88ad124241d470d8443169200c40308163010a2f84084824d0541020e610801f000a1f643e987d50e3a01ec5a484430106082c3668ebf12a612341238c491aea23547478f310209020e221871d003e001401787d90fa61f547658f1f091a221c04186c71d1e091c3168f31020f3124082c7b1035101ee082801f070e16dc1bd85b10fa6044a03bc02d050e01b400f83870b6e0dec2d887d3020e01dc03d871d020a044e25f89c2820b02bc1c383810b6a00c40828cf903aa09ec5e482e9211e355c2b941058fa61f540be8ebe815f0184082407b887601ec057811280f701ec31e8711003e0cb45ad80af80620e046a781b280f718f421d87110fb21f4c0eb869b03be12344908efd1f62082c367862d00f63424101407b8c2a00bc057407780da00b4083843b0c2a1c44143801f0fb20e1c2db837b0b621f4c03b84bf04761b3c366862d0e3a01ec01181130c7a41d4196892116b602be0578b708227007c5e881d716dd01ee03d8b5080ef01b4016810708761c443ec85b70fae1f54093807700f62d4438e836b22062d4c13c811309bd01ee00f8b3d005e18543ec87d30c7a41d434d8921091a3bf47d881cf04161b3c316876f16a501de036802d020e049c21d8711003e16dc2d885b5004604bc03d81430e3a2f4483a8b9f124a3f1c7e88663032e01dc3168725009214d45d6414388760e047fe89c880f704bc036812708761c4414387d90faa01ec4e48143220609e40a841438b6e050a03dc711025e12b421d871d038a41d403d8924838b16dc1c08c39032e1384316809518e615045d28039030b042c0d8412788761c442db8127167e04bc56689a10e3a050e07b84e0824f10ec30a8711050e007c1c38381159a1c7413e8aa1049a2f445a8802f037d041e388801f178a185c093820f16c6041c5ee8143168a05162248021037d050e5ee801f178a185c0188143139e353c5be414380622f7470d8061010e042409a8b7d19a60f5c062871d0405041e00f8bc5024e083c5b1810702862d12083c01f178a1c441c0812f095a307c5e481b31c66041c0c24127803e2f140938b45089204bc0108f1f111a01ee7e8807a824f0e1c143837b003e049c11d8bc50c2e1c4401881451852058c5ee8fbd183e01840438109026a46745be416380620e142da823f00be3ffc7e78163018505161c3828706f6007c11d80310b6a1c740be81450cba21e411f805f1ffe02dc166417d80621f643e987d50df6020c32d878101963e320a2cbdd003e2f1430b8287070e0e04123827b09b6307c70d89d2824f1c440938b45152a386c09881450e3a2a620a2c061050e0e1c1c081450cc607d4119808c828b30a400f8bc5050e0e1c1c08bdd04fa09348ce89ad108a2df409a8b62824f007c5e2844900422bcc78f871d1dfa30a4490863d03bd00b61438089003e0e1c1bd823d005a2f146138211152a049c3008c250702386c72881298a6a06c2093cc250fae1f4c09481270ce504a600f8bc5184e08441c3828706f608f454a41279c3639447eb87b1185900b62d885b7097a022400f8127005a18e4094814502fa0014624813f0c3e386a0bec1450e1a0a1c00f87d90fae124c21d8b21027e1d1c5e9860d0cb21ec45ea4145803e0e1c143837b047a1f643eb8bcd18860844249870f15e22bd42128747128a1832094c7d90fae04a2016c089024e16c42db84bd003e0e1c143837b047a0514016863f0c8605f40d4849315e208445ea91e9177d06a662591e917c105f621d8e1b1ca23f5c6254145803e0e1c143837b047a02241c08bcd18860844249870f15e22bd42128747033e30d2016c5b10b6e12f400f8387050e0dec11e802d0876386c2218b4900c2051424c90ef16cd0516143871f152d00b6386861b003e04fc00284930059050e02f90ee805b007c3e98d71005a19dc5c7413f8e1a186c01782111a91049e00f87d3188a2f3c62e8711005e188c21d8127027e3c744908efd1f7e073a09fc63f0c86000c8f48be6824f317400f87d90fae18e46348127025318ec3064127803e2f3c311802f1e3a2484057cefd0ede073a044c38101120cdc0d840ad84262d6a044c06d015a3654044808b8e7619fa044c6550112426c33f8f6b1f921cf40458bf917e614ec602408b870e0e0413e86550cfa183c00f837b047a19fc37e85b10b6e426c25e840b015e13840708fcd024e022c496812917c1022e09f8c67011630a42498a96827f) (ReplayFast.packedGroup 6 0xe040da402d803601b4016807b1682021c5fc80b3889627e2043c07b168217bc8268bf50702165c2b181b080f70e040d9813d011900b603683cb003701b400f87d5003601ec01686170c22049c5e08f61179d00b6043806d0036035404480b3005a01ec0a2814d0616007c0a181631242247c4928efd1a7e3f440bc818d02fa2f520c6c01f0faa43543d4854b13562f1c0bec021111e073a0bcc04b003e0f9c5fb8bc1025a2a4a0b1c6430fa61f5433886fd10520f9c6f54143805a05143ea8142829b0c2c00f87d30faa2efc5f08be917b2185c010870502c618f41f381df009a24844918bdf1dfa230c86a8f1f17da082c3c4909d0d0a2f9c39b86cd105a12342f284fa828b021c03d802d00da022400d80d50166007c3e987d5028a300c5e88be907ce190c02581ed1d1e20a448f86fd03bd0516043807b005a006c036801f0fa61f5431e8145009607b40a68e8f1782001448f83e70e0a3c6c4148737179d051603d863d010e00b406a801b00da007c3ec85b70b621f4c5df8be117b2008438281df1242249477e8fd11e3e08dc105817916ba225c0a28be682f303545bc801b17b22f84043802d026e04b44d04163803e2efc010863d0e0a077c6cb8924829b18f40f68e8f123e1f4c3ea81df0dfa1c147ab8bf6810f021c03d802d00da022400d80d501660d3400f87cd16822d2459f8b51167a2ccc1f386430e0a185c0ef8fbd1242247c5a38ed91dfa3a3c499813b166e05340508095026e058c0008055039e3c7c59d839504161a645aa817903d209540be824705761cdc5a7911f0d0600f45a2417d8f9a1f5458b8b0f0ff21b641ee909d11921d444604179872a078c18c82c102f2472c36e41798d0e1a140714163803e2cf432181df123e3a3c65881ec829b007c59e87d90b6e16c43e98b35004e225c78f8b4f0416051639b88410d91021e03680890036035405985b7010e138209dc25900a2326a043c3810d3e06c203dc08900362fec621806d01aa2f9401683e7003e2f341c080c51ef21bf40d985e5100a2d34096804b15263c84429402d80da022400d80d50166007c0168bfb179a310c5f2807b010e02745a68fd7025a00846318947045e2eda03dc3e7188616dc2d887d30faa314421c8447154630945a68061006e17cc03d402d81aa006c044806d005a04ec5fb844517f104ee1f38228805b02cc0168087027604a40a0c141089210ec5a241419aaa2d2209dc98f0276112434b402d97ee00b421d8fd717e6301c0948144810f16dc40284e080f720b40438737028201ea094c7d70fa64282059c12917f62fdc059802d0892111421d8b4117f22fcc7eb8fe3150105163d88c04816704a45fd801f17822f643218bf70fae076c5fa814511523a54747854b123e3bc40ef8c070e161ec460080b31809051609487d70faa0c2c75d8c0702871e34568412987ce1cac0624127803e185c3098bd28243434c224844b1881035606a838103660e040038113865e06c206ac0d50702423c0d841079c364652057c08301a902764c78c43169a10c461a408387de0caa016cbfb17ee10bc5fa401b805a006c041803707020632041c0af003501ee261840280ef16dc2d885b5049639aa00dc287005a0114044806d003e01dc03d8083013a00146e28bcd179e2cf45e3812f009a0afc00d8908813b02744c78a94813b310c62e8b4d186a04bc30e84310455020e14380450fb21f4c31786c90e3a035203dc287008a007c3ec87d300f618bc17786c90dfa1c740418005167a2f1c5ad82ed17a1020e1078b6b16ce2cd45b2812f095901ee143801f010603e4097807b179e317461b8711095901ee07c812f015a00f400f82110e1e2f345e3804d121101de016808900da007c03b807b01f202745e6821118b903e600f8b3d04222d3a04ec28700da0224016807700f6020c3888449025e027413f89c8813b0e040cf874681071c7c622407b88160a1c00f8083013a00145a4802100f63c7a04ec083050e011403b8711013a136c3a38a98813b020c143804500ee027407c8b37050e0e1c1c0827b1e1a2cfa07cc2030fb21f5c7a48633027502763888287089204bc57989b30fd21d1a041c08300ee007c5e68c4318ba2d34387861d025e00840e6888b115a230c15283d71a06123428085e51ef1020e03b8287008a16dc2d884c3015a020c6218c5d169a2dac3878497025e2bd44da814d0e8d020e03b80ad0b6216dc2618287008a007c041809d169e2cd424b8a96813b1c441438449025e0272056c01f01f202b45e740f98422083c5b6409d82f205344d9408388160a1c00f800516922d9c431807b910e3a3c03d8be1032e18cc083407b80962e0203bc287008a007c3ec87d70fa618bc17786c90d9e1bf438e820500ee01ec0028b4916ce311c5f08121049a211203dc287070e0e0413e807b003e2cfc5df8be9013a2d7203dc01f0c8601ec0418b3d17a22d6c224824d003a1472041c617041e051459a407b952a2a34224824d16a101de00f8bcd18862d345b58c5f17ca04bc1078e6e808b007c1c3837b04760bbc332402d8112007c3eb802d00ee2f346218c250c4601ec1058083169a10f40978f2f045601140238049009630d45c28bb717ca136c197866303f2317c35780f90e122722041c387050e0dec00f823b04162f34311802f02c62f940e688870226))) (q (ReplayFast.packedGroup 6 0x304c5fd837b07020e1404e808905ba0b6c6308ba1191233345db8c2500f60fa45f2834115690276030801f06f60e1482182fe81131f5c1c087d5070a0114612807b015a2f946098381070a318c043c343016101ee1c08385155a2f24621843918a2158c7364077803e2f346098bfb06f60e145a6802100f60c0463082dd048a2aac4438e8f010e01146128637087a2ab4621404597f6007c5e68045151e08441078076810f2d3460987d90faa2f940258f5304ea318c62f80af0cb230d404e80e70e52091c37d407b969a304c5fd808700f6310c0978113134202245f280af10de318a044c5b7032e0cac3168cf318ba1c3c566408798262fec1bd8381010e0fa41ed8ac280f70e041c2807b155a02bc1a1407b98263b5c0578be518c60c4403d4087825218da03dcbfb070e0e040f0807b0e52317c13e918e80f7304c793912280ab007c5e6801b182601b43ec83870fae0e043ea838500aa2d34010807b17ca012c0438089015e318c1a183111ea62b044498efd048a318407c860d0cb6317c0898c430e82470436b8c871539044e21e8129184903e63e98abf003e2f34010860f0c6618b40e68c2518ba10f43518c430e822af2057c7d707021f541c280ad8d32197c1a087a6810f01b400d805500f62f946098381070a21bc63180870d32367a043c01b00da015403d8be5003e2f345a6804b004242ac61a407b870206c4609807b0d322f242b1912318c501ee0348c130112021c03d4089986a2d3421a809d1caa3142043c01f06f60e140448087199a0c047134087803e2f34609837b070a0bfc0434089803e2f34609837b21460564043c9bb174101ee5a68c35009a007c5e68381184a18dc4788ba102b201ec5b580390032020e04a81b280f7007c5e6917f00f6343c621407b9b221eb48074055870201541f281b280ab007c5e6801b18260dec1c08385176e01ec169830105fe33340198c252042188c017834117ca01540e788871d1e3d4c4838c6321aa30d203dc01f179a006c609838100f60b6c5d08033010622440424083806600540b9407b803601ec7f58d5b015d01ee5db8c1307020e141a08be5005b0c3c517402b9fd6020a00dc06d0112006c015802d00f62d32016c7d30faa00b41738bfa805b007c5e68021050e00b48f48c63155a30d40438c511e4e17bc37e87351ef204ac62e83d7042218744554087803e2f34010812b113501de5b582ef18b900b65f2801f179a0084095802d0c8a317a016cbe5099e1ca461a8f2718a210d441f402b803601b43e987d5005a021c0158077015a1ca441385171a5902b61438387070209f455080f9158604ac8c089a080ef01c4143801f070e0dec21b8443024a3c9c2f786fd0e521cd47bc823d07ae01dc5ef80ad0e0501de7eb807702262fb203bc643024e134403b4127809604ac8684125886e112c143801f070e0e045e58be31866012c09584cf04fa3154383824d050a2a94108873518a503e6143837b05120a4454a8acd0e6a1992015c02b2316006a06ac5b70b6216d47e5843f16c500ae036801b005603540168087050e051409e84330286139c04481251e4e17bc37e87351ef20f5c0938b3f16a203e414f41278a320232092c287070e0e0413e84331e462f8c092812718a9050e3eb87d50b6a1ca47938c591d763d7c778413d8fae1f542da8c3d027a1ca475d8ef11e4e3d7a09ec0ad17be0a1c1c3838104fa30e4093c24d151900ae036801b005a0a1c06a8145010e34dc00f838707021f54093814300562f1c30b80ad027a1ca439a827d187230dc342824d15ca1e343c28f44827b3c9c3db8c32815b007c5e387d30422083c61b8b650e6a451a015c783005a006c273806d0b6a10cc01580ad024b007c5e58211027900ae219806d003600b40438143050e051469b801f024a2f2c3d8802a824b01b400d802d010e050c1438145003e3c9c2f786fd0e523de409283d7053e2f420a2c37b0cca011439a8f271c3102b679385ef0e6a165c056857700ba3ce209ecd171c310496214843300da006c0168087028634dc33787b100563c9c2f787291ef20f5c14f8c73025230a2015c5b706f616c42da8e1918ae00dc3198ccd080600240d28b9d091a3f2c0158895024a06545c1813d1321050e5ef842902272f740948bae81ab00b40438287003601b400f838706f60e0406a8113029a050c5df81b10366017409e8f39047605145ae414d850e007c1c3837b07022f1c0d881b300ba04f479c823b16ca05161078414828701643c180871a6e00b400d806d003e1f542da81430f1a1e444d58b2711d2239c2b7886b124a3c9c13a86fd0e52077c5e841438faa3a543c58ad082271f5459f8b4715a21e2c3c68e9481ab007c06a8b3f167a2d545a38617215a3ba482040d5803e03540a181130c2e18543088bc5080a2f3a0a1c01f0fae0e045df81b100ba0ccc79c8f6516ba0be45f44113803e16dc2d885b502263f1c8568ee90cb22f42089c7d70702044c0d8805d06663ce47b28b6505f230e2089c381215a3ba432c81b10366017467c8b6f1a0e246206ac01f07022fb45ea8c3d00b2185c0d9874d09a631d2043c02d010e0e0408991e907023b5c06a812b028606cc4d080f51b5d050e21b8f29187a04a419d40d59dae47a45aa80d5024f3ca4094841e81ab1f540ab4087850e0e040d8805f070e) (q (ReplayFast.packedGroup 6 0x41e7698d3281f3189c76e405380a62032077c5090bed03b61d285d502d203540d240e78f3e1e6c30640d585aa01cc87e40d3890a0ecc2ed86c501da034c81484071d9103161e3917a817f134c06f40b1903a0f2440640af830a06ca056c5d3101a014c407409d8eda0d5424840918a4e17e2044c6f70dea183203dc32f207501e621784fb196e401a03bc023087a0442039c0950072042a036c1b306ea069a032c5d3076606940b48e61036606c404a810a80a7196476d868b02e9014634584c6809f0ff406784be808b174429085f6808704e47bd403d807a3e2c20486330fe900862178eb500a5006e3278059009e1fac0ef400980da006c0228009004227e40288e550085014600f85b706f60e043ea838500a2019434c85350ac60d0c300865b09c2250c0a0899505fe04a402a8aa900ee2acc55784490f32312a032c05107020e141a08f4d00ca04a40398c4b087630b2039c073087638f2039c1291c7101960288381070a0d047a68c1a80a30e144c78667020e3f8c3eb83810faa3b0c1a08c1b20461e9a010c0210036002400f837b07021f4c1c280510602466c03281f91c661652028c01b008a00843e9877b0702418c0748c1a808701b400485ef00360dec1c09112804301b400d8045001200841bd8381008601444fc911d131d017e8ad8ff080a308d40464043804209a413391ae805b3b0c01b8f94805714bc2e3883c8043198c1c283810a6a39b2004c04500361f6400480211a3641a40148050804300840048045003601b400f802d1796308c02881970086214447989211a361a645da8079169600ac5fc907518aa133c26d8c4117061c4408e84ff20d2124c3168c528087007c5e5802f0c2e1f4c76c8efd1aea3ec40e7809d0c5a314c1088ccb0d4a1a9c5fc8043188100b60048045003600b4028c7d70faa16d44a78d1a80871d04595402d808a006c00f802d0f862f0a016c0090042011400d806d005a065c3e1860f181600bc02180510e6e1d043958c15181e305c249863d1ae1014601780430c1e1f4c59591b9182e18f43de8f1d1ae23064490862d1dfa30543538fb080871bf48dc8c170dfe1ef460a862d183100b60048021008a006c03687d90faa00b46058bf10086017c02886fd0e0e440c60b405197e2302c039807b182e014417c8b6080f72fc4605801f070e16dc1bd85b10e521c746078c15047a12f4108849315e1014660b80510c7a1cd409f8c1480e71f643ea91031602305c128863d05f22dec6848b6080bf2fc41c3837b070216c43e987d51dea303c38881d716c2014437980b080a3305c101863d1a11010e5f885b716862ab41958c0f0e2204bc5668cf3134100b63e180448043006c022800900421d8483440218042304468f8c19087e065c3198c0a80431f0c010402b9ab600aa010c02d0042007c5e58c570c2e01447288e191846198c0cb84cf005e18b462a8c530c7a1bfc342805f126a3bf444b804301aa23e45fc405f80be1b7c12381f480a31f643eb86330c1a198468d402d889610dc2218c571866051c611402196962d4c219843f168e051c5a24009808a006c00f838706f60e140568051024200b4039802101122cf45a58b53087e2d143198ccd017e002417f8b39169e2cd4121807a8113007c1c385b706f616c41c285b50896110c5e58c57184618cc66680bf00120bfc5ce8c5304863f2c03dc2db042a2a3a039cc1108962d0a016cb3f08962f8a010c01f070a0dec3b083010702008459e8b4b05ba10cc03b8b470d320d040168b3a8043007c1c2837b0ec20c042258437179630cc010809d048a022444386991d1e415c5da405180a2011400d801f015a1f543e9806d06f60e041c28d1b20d201ec0398e8680f7333417f8f9080e71bf400f807b0f862d2c5fc8bcb17c6308c30b80210c8604fc0df80730e6a310203dcd1b003e30445e18bf116862f6c605861708b2190c0258fb5027e091c60b8f8100e50146022801b003e02b403680af00f61bf439b87410e5601cc308809118222f0c5a18bdb181e305c85e805100963c6c19a8ccd16f624845b08c0b1db23bf409b80390339024603985b70b6202443e18ccd1882308c25e80ee80f701b43e987d5104e011400d801f015a2b3405787d3159e1f641bd85b1070a17cc2848ac90d4201cc36381d90c5a0c04048807a815f006c00f80ae80a3190c0ef891f1a7e3a3c30b8051027607b460b8311061e014c63a8bbb0d3230e2057c37b070a0bfc55580af00a902c61f485f3105902b600d801f06f61f4c1c280ad23a2322417f877a815f1f4c3bd40ad803641a4022409d98220b7462b4089870a0e041a18c1117c602c462c4087810e022457386a115d1022635386a31611021e5858aeb0d4a2c3203bcb5516860e041c28087167d0116022806d1fb601da03dc7d31832476c6088c0b08822d0a03bc06d003601141c0837b07d216dc8e88077237603147d9872309b901de1c0837b07d216c43e987d510523de439d85f280ab007c02a8bc317a60b7c5c7405592b60b741708b94808b006c036805500ee007c5e68c1307020114612807b013a2aac16d80891741027603b801f06f60e041c282ff011332240d84045803e304c1bd838501120e0c0224089803e2f3416e82db18c233345d0407b80f630d41bd838107ea109c083911d18a101ee03b801f179a) (ReplayFast.packedGroup 6 0x1e0c45d831e847b177400c85bd078e06c40c190fd1c660fa41e3831d019a435c0b2823d13e60e643b687e112be23f46368a470b0e33a42d184f9048108e600c83c7036205dc2ee84031c6617943fb82af069a0b8c11c8a2b149228ec1e082c10b150b8e1f490fc855f0f1c3f3862b055e209a11cc3c71c6608e411ec2af06ba18aa11cce77047228d451c8541143508e62f083c70362060c87e8e771c6608e450e8a23077e19ec2788959048239fc2bc85850ffe288418e87831f5a03342d68ecc84730f042f083c70362060c87e8e770bca19ec4ac8e7f0eca1ffc533878309e20c7412080cd0af2268c4598ecc803308f42ee8e771c6626044c2897f0b7e006411c898d05c60fa44be42e387aa40bc0bb834b131625ec74f867b052225644c488b509590066719897f075e06cc0d7837f0306062425f80191cc20334874898b034225f43b8816505820d3c17142398bc238cc4bf83e912fa1e342c382388a6b1dbc41c423d8bba39dc0de8a4f09e238cc51f823d19ca168452c423d9cee293c7198a3f0b6a29641ea834b0b0e0fa452b85e514620b2429a823c8b6b13c42d0c5e116ee16764b888ed1a650b9e28882e68b2f0f2c87490f7063a06247278f5b097d0fa61e583e88b171e347b48b768a571b5c148852b20050fce7928764801b0054006817282b7005c0ad83f28ae73694846402fa242343200dc02f0c46006a2b7c3d100c9159e24282252231130e35d82370c0e0ecc2eb850b1fce121468682250c663f743ca84c30b1d086605486a5043115862c385931c3d1566598878d1635154e41286a88aa342e44b6454d8c0a235a2a4ceb9220d126e1fb849a898f0eec26345479f36246a2a0c4f10d42073229ac78307c914ae1b3827887f70fec68643418baa0d0228ec0e11a150c1e4308b2685a31a8487541eb87460b441f683331df6406c6478f1103d60c1a280c81d01dd13fe36b83638d4213cc14989390e2a0d9c1b18e8a899f0eac01c42039c4e3bda0e8ce810f9e45a40e885a10405131e1dc8b0489871d5c04d44bf891643ea25dc8ed1a6109c613885d50faa3ccc0588d5909961d6c2dc4083867e3e8c2ca40398baa05a40d28039079a020c15144af9b7a01cc76344ad91ea1e0c84c44ab879219a224cc5db0975116625384379d722dda056c3b1015903161e387d3018a0a140d943cf879e1e8c1f2442981ee079a213c3cf0f3a20420a6c6e50299107e2838485027616e402785330639105620e8413817a033c00c41db87aa076a173c7ff10021e0c36982e6833f067c3ff4409809e042e07e810a880f0ebc43643eb81e206bc1f5806c880b02846a24403a1fa0f1c7638dbd00e606c21f7c5db01ee06bc0368e6107d702d472741e38bb6078a1f4d0e906390f9640688110dde20c20a1c14310610f6e15885f087a7344414488c4879714cc0c1816b20090dbe0d780f181e222f21b6c0f11be900f61d985db007a06340208fd9081218bc11b436b80c23b921a5d02f1d8e36f40398ce4868f174c41185f4868b00cc05743439c9e06ba1a0c3af1dda02ec0d280cd02490cfe2e9881f0be90cee40a8dac817f02fc67242598baa096205fc815017e370219ac58d047e17e418dc5d310510c662c6841712b90c4e2ea83af1dda01cc0d2430f851e2132185c83322cd0be62ea85f685eb174c41185f685df149411f42e7882e433486f42e18ba23bba16fd0df10063eb216ec6a10b9d0b661d08f4a859b151c2ce854885930d4c1a88a30857f174c3fa42a5806e11ac83342a3830e06c2150c38f13250a7e2e0852b16ed06a62ea81a8821712142ec831d02ba0e041bd81b1021606920aec15d0b7103161d280c4850b0ecc344405387920e9c2eb8052850714243c0428180223f3a13ec5090b1d09ee0db89d884f30f0474642758c063fd2136c5d30a523e82134c3ab1fd1099e0fe825e84cb03242ec825981ee01b212ac0a11f3909461ce8d110d4e159a126c6a3114909062e086e10cf508fe2c685f2847b17043b6884311a508de1d982c88467189c31287ec80230044006818e845f09b4260422b8a462bea114c5e30ab1013e2ec804e84371784663421582ce1722109c43505e9084621d82a283d30a340f441d9856207620a6c8130299083e0198cd482870f4c0a1420d86f61992105c01f17a9081600f8bc084070e5416c41f9842a08320fad06320d907be3e886b883db004c85b41eb803e086a0f4c39d06dd079e242850d09c1078e1d383c900a7205c029874e83bf204c84241db83621ba467240ad902a02b20ecc0cb20c1075e3e9917883ab158c271417986a605e469a41cf8d2a20bc68941018f1a04020e6c5e10eb1072e2c685aa838b0ac40a741bf81ee145c6c041b590323fd20d4c529202d067e3c18fac833b175c4b341978bc220020cac7d103fa1b5c35c418d8bb612ba0c2c43b1ae103be2e880ee82fb25844b288a1109645441b683dc82f339e4426417582ee457a0b1c82f1db5055e1dc8ea0829b1aac407837506fe3b6c2d78692828f40cc40541458f3e20220a1c6f110210506031806b064904fe4e689b5136e1a844dc413d85ea325a09dc4171f6d04e61e3906305aa43f43e983a71ada208c4cb83ed043e1d0a095c50d1d5904a607b81ae824f0f4407a81ac824b0f440574121871a2542089c289109904462e283f70941))))) (q (q (q (ReplayFast.packedGroup 6 0x13164f581b913150fae4bf83eb12f110de2f083e30ff50ffe00c83f3a30200fa1e9c4ef09e226f2168ca151a2229d2073c6a10d4a285a040c4ef09e2262201fc03f01ce020427382d1037a06ec4c28a691446278c8c480f7013e04a45218a350306062474f87c9050e053a168c08101ce06f40dd898507de278a10cc299043107262e582d081cf123407341038392042408140519ad20142133c28d04cd03168c080c485b30f0c16c43cf88a63a8a080c3bd020107e63e781f882fb0e3c0be41858c2a0612191c0e104f10bc61dc83b715f1039e04081bb007e13c427480e713c2260c719809f230e0fbc5208a3314c60a7c53040e7864600fc27384e909e213bc04081bb01ce17a42f38e3307fe0f4c1e789eb13da0bc44ee4323807e139c27484f109de02040dd80e722c638cc19183f3003216844bd43f39c6603dc1f786030a8227644ee853f07e6275a191c98d07de27b2073ca5f13d20f3c4c44085902605341d685ff1c7e16b43f786b51c8a039c8354081807e0204042832287d710dc68843cf81ee04a42a0806d030603041f543239c66139c5278a570b92296409f8a3f16ee03dc094896b0306062474081c51a22283209fca4f09e22602042c081007e17941e7918707fe006415d808506461b3409f89b11c450ffe2f283cf0b4602147fa4081949e38cc2f8803f09ce13a427880810032279c4e08085098a0a1420b83fe810303dc0948ffd06ea293420b85412102180c26f8edb09161c840404603825203dc20b908109be1cac245808182a2020472745ff875a38fc3f845f1807e172652784ef14a916de35091688b6b16bc86f45a387aa03dc377851910aa42622d0c97f07e625e22c5c289142916164eb83f313b9144636985108aef276451582dd145115d61d687750fdd144635285108a271a9433643f386a62ddc0e6ce7909c900fe0e681bd1c6615d401f8a2312f628742df8ffd02520fbc04f8375030606245158a1b0f920d3c160917c807f15d471981cd037a00fc1e989850b7e38cc4bf834b0976263201fce33230e03dc7fe812907de027c1ba837f030606243e48d9d0342393c01f80330292052c14385130a3215dc2f083f30726161433691830d2a1a8c1218a108b0b28e474f8a4687e717845308a7507e63cda2bbca4b14f23a7c51e4575839a06ec4f3918713da278c2df8e3309762772272c38f02250f4e00c897b12fe25e44c2898b06a60dbe1c983d2868700cc0a541c58186071204fc3cb013e030405a80f10685027e1e5816d06de393c078809e839b38cc27281cd230e29620b6c3ab02da0682288c28d0e2913960e684e50b8616fc58f83ef1511139625d8a3e839b07344c044c98bc21d8a0e6c085039a293c51f8ff50b7e296425dc5e116ee0b2e25d897084e71e3451f41cd803206f45068a4f143e295435281cd14b233944f381bd050a283411bca4f143e249c52b41c983922bfc14c8ae083930a4c1458aee831b0d4c50e409f83660dfc04f806c82070a6c781829515c5021604280190bca072407e810304e6180c04d882b1f9a279c839818c810b0d6c16480850bca15dc00c81c901c209cc165823710550b2e28884170dde40dc73a80e70c1e19d44cd907d1bfe37e46fd8fbd1c0509ce0e485e5003220c411bc28513cd072604284170bca00642c5851109c60c9426f86ef0916161441540858b46179426482370c06026c41581af020602144f38031039108de27284c90b4617942bb902f10560b2c26887350aea09cc11b89e689cb06bc264c5a30bca132407e84e50c06168441544e5899206ac07e857705920d6c2d080190bca20ac2da83e4899306242d185e50992180c04d882b010a1ccc018818d13cd13262d185e50aee00642db882b0be21ca426484e521c21722264c5e50ad213248d889e68be315dc165c01905951726245858593ce0ecc82842cb859616122dbc35b0592006437783d5102216d62b2899b231a37f22d1c5e51bc606c42f288310b1603f42d0c85f13cd162e672882e8b0b0b241ad899b1bf501467c480508aef006415a45718d16194438d86fa8a8b1f542dc41159a3a37ec08a8c948a83105c19245338362060c18e44dd8fae0b8c10643579f120d5a25fc585144112be2db90df0011051637b8144895b13e40e6449f9c6625fa20fc4850a161372202c5d9083d024e049823687d30a3c14d8a2885930f441648355145d0f461648a3e86a31dbc3b58b06864713e42788b1c85c71b0c359860c855f378410886211c6d08e605d823885530c742998da10ae108f6713803308f508e60668e4e813f16bc04f41c9806606320cccda10aed05ce1d785ad0a6621f40d280cd02e503fe6ee82370d7a20ba07dc3d1036606c40c180fe804b161c27785bf0ed61a840cc895f12c2258c47e88eb11da17ac2d285a3093e34ec67440199c6617741d78e7700320f4410081b3036203ec2578e4f019a43a40d0887d007e16c411d824307120aa40e480248033177400c8239080608f473b85bd130a262c4c68323131213bc35085870ed61f744af896112c623f447588ed1a6616942d1849f080a151211ec7f7080638cc2f282af05c60d7211cc5dd1cee006420190fd047208f453c8a690b0e13c41f48e330806292451583bd078e06c40c1817721fa1dec51d831d06a21dbc16080cd21ae00cc65484d3109e) (ReplayFast.packedGroup 6 0x13541be83750d220c940a082a11ad2158c1a682c91e2240f2001c00314ce295450a8a750fa6174c0188989036e0a544f4856f00ca0ecc1428ec705760f3482881af03da02642af803d1eda16ac29f8a5e806329541f78235067629dc51485d3142a145c8c48ffd025203dc18480dd148e0dd42bc82bf06a61e343b0911509c9000e001803b149e284453489850bce0e3c0db89e30ade01941a58a23076a0f3453582670062290a01dc003017e295c50b80e7131613cc0db80a913d600ec53c824f00873b9c515403b8baa000c672904f0756000c52b85e719ca40bc51d8ee714ae285c1c786cd057628ac5fe8bff19be38441dc81fd01c601cc0218d3900760b5c6c340bf839a28344c086a5015202fc52c8ee7143e093e279859a839b3b9c2f385d30fa60aec0e68979036e275c03283b3050a3b1c0d783cd20a207b404c855f007a3db42d5853f141d073615d81cd0bce174c3e9824f04f601941d982851d8e06bc1e6905103da02642af803d1eda16ac29f8a20849f1a9415d85e70646036c198856d19be1b5c1278f9319c10c8e35285d30fa601941d982851d8e06bc1e69051014207b404c8dd50b72157c44f85691eda24fc2d984e70a2107362f3881519da036c1988ce2800708d40018a4f142229a4511838f052e0cec1dc81fd14d61b5c0098a4303de00c646483530541004e11a8a231c660f3453281b30bc60c8a001c03114ae28343528235067629642e98517231204a407b83ef061203741398013204e000a018c2350062285c5159189230e292453c910706a60732018c2350ba6145c8c4812901ee0fbc00983090fa616542af848b0061004e11f801300630adc01840dd849e3e4c27084e30916158c0e1845d002203740a543ef8252462428b823507de36f47ea82b704fd14fe1fb85891c1217bc703430b8b8a0c2a240c579047e29443c589050a5e0c2c4b68481120614fc26f45338a66162c52a453385220a3450642b9857214ca27fc0a1094107160c181c4821b172c35084ff021a17ea312ca1d0f322892311c9dd0f322792310ca490f3229ba30fc78b1425186e3c589e48c33277c2ea83af034a08fc0b2876713f9185e1d58d6102d61f240d3430b8fa214bc18545918b22232a063c09f018d183e1118556872f0e5c3b94607899a157a2f8c78d19ed166e3ac859b0bf5099e7448e7f03fa1b5c0f7890504ce290c7108a648bcf0a5c14d89788b930d4c01c89f48b43462451f45278a4e0cd22bac50f066915ce287858d0da915b652c855d93da06dc4c6454f89d613cc4c1413d85fa0c0c09e418d831a287a13dca1f04f625ea265c4cb143e0fa44bd44cb85220a4c4c04331866202a405389d6866325d4055897884e320740588f330faa175413883311ab2132c2ae44f7875625f211bcee7046d0de624c826106f1126611a8a2486f308d450e41499ff605243d5420989ee08220a3c813029a17fc300814686bb1e748198e450ae90ace3ea83ad204a205c3a783591ff61a3c3d090331c7e15d43188378828f1bac0a340938fa6220c04940979042126404b414981be1b946e68ffb07aa1f543aa875d0a9e0e2410490870ad903c607b851902521a4427180130d6e358204bc3b30bb61f4c1e382b30fce445c14290511d8e0d748848097215d031e1d780c7056212fc0b681a102d603c40a44103820626c22b6c0131fc114fe205855489ef098c27b453387aa418c8178ce50faa0e9c3a78da704c61d0a27bd145206d12fe06383af21d221f40d0836d0b6205ac7ad902481ff1d8407f415b9cc215cc6de41278fa6024e7638e61012602d40c38126829306bc7ea814881273b1c05a8dbd0766176c1e6836d0f921f2c0ad86ab01250fce4bc81bd141908f61c7838d135d00fe773803e833f13bc2514031829e054401880dc807f00fc0cf83c9097e0fcc00c82b9036243f40c18a23130a29a42de8a11037207f4145839d13c6422453384f90d461dac45288b7224e1b4c29986670cde0284408816d14b6435c2b2856d047912fe0cf803f07e612fc1d281e3211213dc5158025145113de01f819f07e612fc84481e3074a00642d18025140512fe00c82b90a8200641ff84bf09890ae61e481b121fa1f541d3881709561d3c40682630f3e0e240af8085057112fe2df839d0d4e1f8c493896112ea22840558d15211216821f5c1fd051a449a173c4ef09ee228c68a419f85ce067c53542e7833e00fc1f980191c6626145218a110372278c2018a69073a11620cfc3eb145a0fac173803f0bc20fcc00c83d31c6643f450e897b140e0efc0dc89d9074a100c8278a2b0b5a344425189590af212fc73f819e87d70b9c01f83eb080643f407085c914f2460400c853e8b93100c8c080190b461d944b788a704ce25e427f8a168b4729d44c48927142913de2df88ed118e35421f5c03f09ee0b9c2f083f300320ffc1f585a193d206e44c444f793da06e48c0898c87d713bc27b42e7807e0fac173840313b206e4159897a85cf0fac1f98019145628b44bd8a071a2217842788959094639fc7198579097e28741df82e68a8333ac4bd44e993b606e44be43eb807e0fac20182b30bb912ee4f681b913190ffe4bc81b913ad0fae01f83ff1c6646041f58a1909d229e21f5c5bf07d629244c584f109750fae2df83eb09e2249c25d8a0a8a7f2864274c9271319)) (q (ReplayFast.packedGroup 6 0xee400989d71432282c241876b06a61e344ac8d5f1cfe15e43fe86d3037d004e0fe82890d4e0dbc688801304a20d344b081c711420bfc6ea859f01420d0a054c0f714f2285c52481fd05120d4c468884d14de23240f786d303aa06fa036c52905f217547fe812901ee46241ba806d034a030405a81591c9e44ac85d84e30e5609fa031c78d148900f62e5848e806b43946884031859a150c0b285a909fe36c2009c79706dd000e4ff80030026299c5278031130a06dc4f18a4f130a0a6c2ea8eed0682288c1d780391486069405d80cd015e0f5453582f101d100c6533823514460ee41489187231229ac0748a42802727fc0018031006a295401e8a59130213cc7738a1f09961b5c0868a570762004c4fe8e33147e441c4b788470e2e19bc2ba8a4c8027174c52c83c114aa1b5c279878b120a178c4b5896d12de1d6442b89030fbe229c42386950e2e0afc3378761149a143c2d585790b8a155c29785550f8e004c804837104b900f652a898109e6339481783d501c205dc18980ad13be295c05386a1073e11fc16e83f512b2258447f887111d6211c77381c9143e132c2d283630e3204cc369883b00e240dc2b987830aae27f201ac03113fe000c47289df230e295452c85cd032208d450f8ffd025203dc28b9189070205dc51f8273220e25ac74082dd14ae174c6d68309006a149c6ef85630aca293424484e309d619bc37d86511cb100d62bc8a5514b2287c51f910712da240c13983c114a21ea42f182290902102c0548a4c806327fc0018031006a00f44c48a77036e27a42ea83411dda0ebc0d28a2907d2033401c8a4706a6018c536859714720e34160884d02022322031c35311a20d941c6915f00c628e204cc55d068228b201ecee7099600f44fe8e3309aa0264516827b143a06342ea8eed0b2e1e3411c80cd143606bc0d8838d07020f7415488cd0af21f7c43a40999dce38cc26a80990dae02fc07180e986a6441c4b9884b12de229c4b688b90f1a400c1b3836504be147418f40bf9c661754776859704720334164835b035e06c487b838102ba0aa426684d90b1a153c71440999c66157452585d51dda165c1a98239019a05cc51e81af03620e341c090030552066446685790f0614d201ecee7099600f4516827b0baa3bb41d780cd0072069450e818d11a20d941c6915f1436018e0bb816b21ed00f677384cb077200f448285e312e6212c0318099017e0d4c071c97f036e277205fc3b9120a25cc42585e311a214ac1b2839101c227740ba81ae81330ebc2e483b9120a25cc425896d1206178c3c5852b01c2333c0d740638dae0f340d981b101c20c4c295827907b20d540fd918301321f4c1d8902512fa06dc4ed403d8a963b9c265898d0aba13cc77683af00721ea452583530f2202fc1c98a7900c6143c01e8595062a298a05fca4b0f220d4c2a587a9131a13cc1dc84cb2006232c7408d6714f2018c28780e90b060502031ce131c5608c4135835a806b2804018800313fe04a407b8517006a20a442e85f90d220c942bc865b0ac6018c0e1403593fe174c1848579000636b48c4851701ee04a401888e5046a018c05f88db01c60e4401a8a2d143a1264510878d0ac61594054c4eb0cde02a427140359ffa0e041bf8375231203dc0948291109a23244678e7f108e055c0c481830abe030c245814b1c9e00d412186950e3227e20abca71220e2912071c9e50aca038a0a0c0e90cde23441ee8a4b119a1e4417540e994c6427c46840e393b227844ee89ed09d619bc3c686d71cba02a61ab8e5880c704a40bb8ffd076a462428b88e5046a0cd40318a71093227945228291072205e2031c52f00c602a451683790c4a03762f1860e81530e4414880a9017f0d4c4fa40a991a22812031c9d913ba27b4883878d0bc631ba018c9ff00063394817831307aa3ff40188989036e27a2018cce5205e0c4c1ea80ad1ffa02642e583931dce018c26586a11ace257c4b0896511fa211c42587191076143c01889fd12ee06dc3a989d90da60ee4801876b206e3a841a683531d5603a44ed89dd02ca0b3c1d481d2813327ac0db898a806308fc2c685ad0b5e0b7c2fc40138af2296419a8a510a5e43e4185400393fe000c009803114ce1f6c2d18ee7145100c600187db00622834032c237130100ee7738a1e8063000c3ed86cd0bce00c450889850d4606dc4f1803b1dce0aec4148e228077175450886a30bce339482783ab146a055c7738a228063000c01d8031143225e40868ee7140d00c63ed86cd006100ee00183930d42179c3ed86cd19ca40bc0188979036e1d4c4eb86d30baa413c81b83ab14120ce43b683550ef638c2018c0311dce27c2018c3931ace258445086a10bce091c1dc892706de37540f482bb01420cc45fe816903f213da009c9ff00061f6c11a801314ce295450a8a290d4e0b444b088a11baa028412c89a8802727fc11a80030026293c5068a1f073a14cc8c38a59230631ac2f184e709d6294452680f70631004e4ff82350212000c1c980311422288c14b86a303fa461c53586d70026290c0f7889d119225646ea81e909ca23bc65d80270382091477e8880806327fc0018393046a1a846b3895912c2259473f88471096461c0188a19140e0eec36b85330e262132018c3931ace259442582350fb620a428b91891ffa04a407b885d0bf2) (q (ReplayFast.packedGroup 6 0x43c817412b8a4603240a741138fca085a088c3cd0545043e131910c821b1c8439b80de81cb329c7248433193d029606586c501c9021640980a5075a037c04286eb029104061af8e2c81db44dc05c40e989823fb440640e79b7a39847be812881c7148c1e6836d035a038c0a740e58bae04aa06ec5d701b9038e0c080b881bb02c406dc0f70a1a4314028878081630eb40b140ad890a44dc28681e70f02014420e80ac8113175c3e984850a1a43143c09137083a02e47a080890a62151203ac42300e902b605c8eac8027176c1b68617002502ae3c58377218d029e09b8ce4810b204c0a28084814b053440981471f4e1e841ae409987260d3c0e88dda81070e6c8b0403187764252009cd1301ca3772001c9ff000600c400980ed05aa38cc053855301b602644c289e314862844052808314d6209465785650be1026607680a70aa6036c0098e3305aa026419888250a2a32bc2c68565015633bc67b84ed021d02ae2f8897e81072094058851501050266076908910b6026453c40a793f6004c07690fd1c6602ac77382d5016a02b45018a01021a27642bb8a1d014e25644b083bf0f1a39fc47587ff0b4a0722056c98912ea25fc4c5897b0d4217341cf85490fc502ae87e80e105aa03b477380ad13da29dc4c68a2d016a29e41cf829306c63a0c369866f14c6143c05540b58fa6174c17a8607068d02b679980b1103a134c041c5650bf1004e009808314ca0b542a9813902ee2844534839d211202d453540838026020c2be80ad13fa154c05482d5018705dc05ac5e30f16155c76884a6815b15f404cc55321123b9c4c68a19145a1a9c14580988107020c009c139002629a44fe80ad01da03044f140ad802604e453489fd14d60f24058881d04e21e0c4f1839f094e15fc3b5895f1abe23f41a6821507da0e8451a4013827227f407680b5015a26244f48a7505aa05dc0098a77017f178c3c58dc90aad004e53a89e90afe029c79980b10cb20f1c83182d51dce07ac00940ad827203b405a89fd015a0b540bb80bf053a1b3406d833101ce33d2056c13901da02d405685bb0b6227f41e390fd05aa3b9c83180dd140a3ccc05886d30f061a843b580c281bb262c53c8a2b13d613cc0538f330526134c70a8cef01b645cc116821d031e0c9c1f640c38fba257c47e87df1d5633441a683f107da0a1c1c583a10ea63e7a05ac9fd016a207453b89e914ea03062f1852f0afe1dac3c5883705aa25640bb8e9a816b02d416a8ee702ee02fe2f1878b017e172c35085570ed618d448040bf8f16178c515855704462c4205ac81d140902b62fb85f50a1e1652055c4171ee208fa054c39f073a275a04cc5cb143228b44f6876b03fa4612043c78b00c501b61cc839f13b500c68c08002802702c43c1881d07921dac009876b0d9a357c241834d12c60fb442483a104921dec0438e70802727642e589e913ae039c1f5400393fe000c0098a4f006226040da8a59013201b47198a3f122a295c13980a913be029c1df85cb090625644b08e7f11d6095c3fe85a50da602ac52684ed093502ae28a85b505dd02a67198a3f0b960d0450f859714620f4425a4099836a2964036891514ae27f452785cb0a2a3b9c50f83c1218e25ac74080990906277a04cc1931eda18642ca406d941a216c03240318026293c00189ff0062277c036885b14ae02640568a0c81331a9c05585290b9a1dac688895f12c223f44758099149a163430185f881330fdc2c49129022101b600989ff000600c44ef885b14ae08d450f8a51036a29641e0839f120a40b44b540318a52293c47281a9141a296442d8a57073a1a9c0188a51046a287c1e0806c8063172c2ea823f0be629342bc876b094e0fdc4af896111fa23ac018406d91ca283401ec39d120a25ac740803c8027000c4ff8013013226140db89e3036a29ac0368a6907260eec02f8a651c66290c1a98591061e0f7414a8a230682284204cc08301321dac7f8895912be39fc3ef81b50aba0eec02f89fd1c66038c1a9878d0f8e1ff42bc85890da6145449e85b51d31026604181b50132145402f89fd0baa172c7b6823f0af200240548eed047206bc7198597059205cc0cc87830ed61242054c05f13fa38cc1dd8ee70b960e4c3b58ff112ca212c054907708da06341a98927141502a64bc897f12f60d4c08940998b962634054876b13fa38cc52583b706a611b414a828f01322862054c5d50b9626343b58ff112be23f475581651b6206946b080a1075e28f450c83550d4e0a540be408390b6280a036c7d30ba6207c48a8e611d8e020c19f85f7050a12942af81ae80bf0eec02f4013800627fc009826d14d23fc44ac88b51cfe1dac2e3823514460ee40da8129231229ac0bb8a4306a61e3423690ed0641004e4ff8003002601b405480ad856214a409480f704fe01740e240a9815204a40bb89fd0f16178c05640a991ca02a2056cff11da2155a054c1b5231229c452589ed0afe0d4c2fe406d846a245451583b90562245429481b5025203dc8c4827f14f205dc02e814f1492030c3c6818314de03744824013800627fc136806d150a08d400989d9140e28ac2e680ab0d4e173c4ac896112c639fc4758849033606d451683bb120a12647198a1d031a1e3412b876b0b4a357c29e84a0802701b40da852904da2a14094918901523ff41ba837d01ee) (ReplayFast.packedGroup 6 0x1da43e24085805a017c15c802503e501f61d087d5058e0d6416c8683229a098c84384272269009667280fd07aa418c1d087d501aa45ec83980dd06b2009202fc02d0bca017c00c89e719ca03f41ea9063205e0ea43ea834b21d241cc1f29091063a44fc34181a1208e44b41108edd12ad017e13a82bb0206017c4f385e5069620c42b0405f93ce09d41ea87d50bca00fc1e58de7090a176487185b90ad604ec1f240358f2226fa016c013005a00d48c089df04d2293c04f8a5114b202c4506807d00be0212063ca0d078229542998100816309a42de8a4f0bca027c3c98a51018e12fc52a8a3f0dae13bc3cc843680fb34444ac91891cfe026a01ac02d002601f405883c7006a056c4f64035816201f42f0840312ea03a401f89e313ca16fc27890c7006a0f8a074c5e112aa27a43b284f90b3902c603e85e513be260452c85db01d2130c52a80b10d2a12b2074c5e1130200fc52789fd0b7e13c42c080df87c6431a03ec07d13be260452b8a590b8217841e080df13fa1604863897111da1d9c2f5816509e235842ec8a4e81bf260400c8a0d0516051206ec3c70c560e8487e81b120c603f483990d720f603ac85340b78d4612b203ec3a1016e01f401f8019010e275c4f5839d08b238cc4ee407d878e01f44fe40b7874227b44c68a790b0e02dc4fe80d5810e00fa05bc5c1016e29ac2788368816f1dac73b85d91432358418281651b51021e2ec901301aa069a016c041002600b402fc0930bc20eb48c080f700be058c01f80f114a1017e2f083ad0bca2954417876512e223b469984ef010e293a016c0410026017c016409b84c228fa016c0930782178401f85c30bca46044158a57149e294407b803d073e460c482878b0b02283452a896b12e20ac428c8e8111da0b940a787e30bd63ff48c48129217602dc249837d0f5201747ea81611c8e00b4734405f8082004c04983c10bc2460452b850d00be1b4c4008dc712d5024e8c08a5880fb177c0d88177218e25b44818dce8083064c2ee40138082004c50d405f81ee4312020c05f230e0104009805f0376026c01f8a35146e28f451c85bf0b021e2c03e4041824e024a019c0c9093a076c019804102a6043411540a79026029a049c01300be0f5c0dd809b007e28d451e89db146e03748638a3b12e6024c441884b0592139450440a781be3fec32c85d707aa148c0a6819d0d7603a43aa80a70efa08cc3a541338a4603dc89c4127a30e017a080c5e10dae1a946cd40dd8bc20e4c8c18a3901ee462428c8a2f07b609843608a08813709944ed401380be004c06e803f144a026c8c38a2c8137177c3c5809b0435037613481bb13b1036e2bd8a248027004c02f40358b022792009d187002500961ea9063205e004482e8ce507564644099903c8027009401a80db007e161c009888302f216f40dd861b13d2278c03ec6d709de10da009c5e5004a0f5c01a882f01b600fc2c9858702ea06ec0b6801300fa1ea47328e690dae1e2c2ac40db804a00d406e408781b61fca01ac025010e220c01a803f037627944f685df01e3431c3c5809b92da240c6678128810f00941eb85e5006a00fc0dd808713da29c409385810f52292c2c983530f220402043c035037600fc0128129231216142ed80f11b7a1b9c3768fd5013617fa01ac025075a05aa012c151006a0ea40bd81bb010e29ac4f68a79004a29da043c035037600fc1eb85e5105617840428393028212fc3d485870b26021c734417b82a200d473b817a806b0f5c2f2882b01a600fc36681bb23121ea42c985871cc639a401a8a6b14321a9c53c4035807e187c01a808482a30544063817b837627520a8c3d70bca20ac1dc80d3007e06ec0bd85930b0e03dc28c918901e205f40a88d230ac21e3c1258df282fb462407887a906be1c9c7348e2f0f72397a0bdc9e313d627b44eb803d13c905e60dd89ec82eb06ec06e803f14d628644f68a7714e20e3c3528ec7014215ec17340dd87ae179406e416d8bc2278c4eb89e909de144a0b5c5d7201a03dc2b341638bae159c806414193d2460c4f14035828200fc8c4812902ee058c36986d701e229b45338035148d058e01f81fd05120e3c1dc819712d625b44b789731d02240c453884b1a2209744268a4302da29920a0c03f0376278c68889591cfe12dc8c4862281a706ec13289d4810b27ac04f8a6f231204a4524862102ee058a02fc1bd12f605040de805f077232cc042816b0032034c4fe89850bbe0204699890d1cfe24141a5898c82d702141eb85e50576040c09d815b1bc6158209dc10305761f4c2f283cb007e10142c38de7090a166418e813b031620bc779834921fe1bdc3584085810a130c01f89fd131a177c10d896d120636f4730816b21ee05dc6e741738bca164c2c38e56829313e42788a6680bf32cc0de8149003239dc4fe898b130a0da402f808104ea26320a4c3d707e6262c0a38149028a26244fe827500be26320a2c03f1bce0f2c2f2813b0b4e20c209dc03f0bca0c7409d85990b0e387c15d850b1bca1c840a2416d86223aa20b1c26104463aa20abc6e10b6d05261d581dd0d4625644b08e7f11421d946ea898d014240bc672816d0342056418e4147851e05ea0a2c5d9090a0c747f3841509bd05060de897c826f148c06586bf045e0762099c7d5203608241c4410f8faa0f5406f8ffb19ca)))) (q (q (ReplayFast.packedGroup 6 0x19402985c1073201b473b803f13fa0f5481781770eda1f844ac88ff07ca1e0c754406d807a461c4f34065a30e014c2e0803d0bca0fcc03281bd1b720d544b2884b09ca25ec06e87830b0e0272032c03d07e6279c0298065090a36e44af88fd0bb21db41ea90630faa16e40ae852d0826068c0b28ce880a700f452b81bd19ca03dc4c5403d9dce004c01e881707920e9c169874f00a63fec00686591b4e12ac8178ce5021e0ccc0af80191df6075c10f8998807b4604009803d211200644fe85df0bba39dc04081410b0e05242f5890f1d0201b48b88a0280db177c3988a74807b4224009803d01aa029c4fe85bd0b0e177c03683990eda1f844b188ed0bd6017c040406d81aa029c4fe85df0b0e004c53a8a171456262c1ca81fd09f204046998165121e404c44f85d90432052201ec03d13b206e406d403da302004c07180a501d601b404b83ff051a00f419880ed037213e44f180e9010a1214369866f13c2141c86f89fd0bbe05ca076c1dd12b207f43e789750322094c4bf8e33027627f2052c0eb00da1f3c8448a1513d207f40c881b9131200cc5368e33148e029475940e3a302131206dd18112f50356697800c814b094c4ac409f8bbe178453840999c6627f2044c5d70fa644ec242802501d900ce0068265002203ac0199181146100ce00880eb0376276a008d18705a64604008854b02cd00c63958428802300448c0800d00260aac07a812b01d6053a016c265001900468c0800d002200cc01682d30a961794415877b0b0e164c3b78e6680230044099800c802300b40ab82d30a9600342f2882b026e05b400880fd01ea0aac0718162802300440dd8a5907824572016c00d1b8600b411a80fc805b00346e180a502da00b42ef81fd002206440dd8a59072e1682008c9df020e27b2006d1811dce461c0098011029a0514143803f006200340448a65231205d2044c089071a00fc04f80990bd2036c0b78c6b0af629b204cc03f0112027c094918902ee026406a812702a2177c0cf409f944a28a4515857b0bbe027a006c13d007e00346de4031827a00fc203800d801a03dc6df81288023461c0a282ab0026053415582b1050e00fc07389f113f627f4075803f02523ff48c4801106ea00c406a8f7d072a07f468886a704aa0682073c0eb01cd00c650c8a0d0062282a0baca6b149e00c4521415793d606ec52b4145a3023b9c0a691870289052639c8a68828b004c09e803f02ae0524094918902ee00440a28f7d080d05260098157027a146407b918907b602642ef814881ab035453c4149807e17942c3859310561dec733876d06a229e40a48a6e82af04f407341458d9a1794416803f02ae054409381dd0d4625647118e7f052e0512093ca6d14aa29dc0938a4682e71cc44f540898112287a0b6ca0d0376275a0b5ca51037627920b3c5e5231220bc0b1c35b05923d9c71a4145813605120abca4914f2295c0938a6e82a328645098a0d024e282a0a7c9db037628c207ec9d90376287a06aca171492295c1c780fc813300fc5128a51142629bc06a84c7148a07f43538289013105364ea81bb13ed03c63cc80f0829315fc3bf409f8b96027a0a2c03f14a1050e2e389488103020400140d5807e2992053c3a501a900b601680a681e7145c13f402581e600920a0c5bd000504f61698012820316f42ef8101080104ee0b3802a824f0b041a7915e821b44c46dc410785120482018c38d0061040e27887308203215c2ad40fd851200c61a78030805715ec01540f18aa20982075c2d301c103a61ce824c81c33b9c00940dd82863fea031c06314e1036e2bd8a70818f0bf409e830304260bca062c4311c9902c60f890648137026c52c4081810205244c240ada0e60682051c5df09f20f8c775409f89de055a04bc5c10b8627aa044ca4f018e2962043c6ad1fcd02164a081dc807b07f4146854703b900b61d681de804f1f4c2eb8089015900962868db68027004c01280272302287a013c025143600f40428025004e021c01f8a23144a25ec51685bf07a616042648a1d06b203746754027878e25ec51484f9010e00fc5118a2501b616fc2ef85eb121a243c47f8e81012e009c2bb82b30e9e205c0b98a1d005a45ba04bca070a82128c0f18a2a810b02148c0803c810b009401e8a1b010a00fc511897b144a13c4675807d06d228aa043c05f0a8102161d080870a8100f60128013143d00ce2918032804b00f48c08025002628c201ec025002600f404284e912fa00644fe8a311cee078c8448a3502920da451d4085804a13a4012897d0026009401e8a3114120e9406a81e3211227f451d8a390bbe077427c8106807b009401e84e9003227f451e897d0bbe39dc2c090c7146a16f44b884f10db500f601284e9007a009400980c5146100f6012803d09d101f64aa8096807b00940098a31074a03544fe8a3d141228ec1e0803d146a017e1d28086805b05dc8a74025805a461c016805f004a25dc2ee802799ca03f41ea9063205e006413a83a10faa45ec874907313fa16f42c380dd029244fc0c390d70bbe0d342f582211222081c3ef87610ebe27d2012c02d04ea017c15c8ce5205e038407e802500fa02144c4898b12ea25e44bf828d03ba1f3c054819103fa0ef44ac895f12c23a2446087df114207fc12d82c505860c340f4891b062e009c05181e50cd6) (q (ReplayFast.packedGroup 6 0x34fc000800b0145031e0bf8078816b18f426d8d88814f3414660400182fe0002051cd6300b20362046c08d010a361464280a3000a033c6be8003096233040098521023e25da046c08d01b61662046c0851b0a001406380b51afa35fc7f1833d1b161ec46c64085810a3214239867f01ca02146428473011a35fc00280a7054a35f2042c013010a001406dc5ef1b1d032e06c88e910b202de096807481273b6406d4085811a35fc05b84671afa04b401180b7009a01d40018853091a230c042408d88b6023464280e701960012046c45b0cfe03a4102806108b6023404985ed1b1d0236074806108b614548d3808c8197032c84d8d7c81d3116c2cc40e784ee039639d8d8e80c73d9c031409f8a4a163404f40e38656089c81d804e81c319647f640df9186010206ec4230ce1021621180848103108c040407d884601f206dc42307f10366211841081af108c20640d58846103a020c4230081034e22089f8819f110c4fc40cd887e27e2065c43d13f1031e21d89f8818b111c4fc40c3886a27e205dc43313f102de21889f8816b10bc4fc40ad885a27e2055c42b13f1029e21289f8814711244fc409d888a27e2000c42f000101a61c78068802f3a940534015802a005a00dc42f0035026e21d8cc4811711c40454099887227e204bc2b701320af2013c06514a9006601380188127195401684208123004c41180908003010403c88f300023eea008c011130d01ee29c838280db11f404d89f880d30a54468404f88f2025c4fc4035818e27e2019c0090a123db42ea804f090a00cc01a404f890a14244328034807f21e401f86630cc219748d24017802e0eac82d80d9015900fe8478337065e07840bb834d015601ec23e8069007e01a4027832f00da43f40038f7280db1bf4049404f809e01a6197806903ee1b8a027c33700f611f4055832f03c205dc1a680a3013a00fe027806d01e200fa04ec5f900f60cdc23e80ab069a3db48498347104a2c94545809d165501ee19790bb00f608d48ab40ab866e0cbc21182810135028e183878b0f222c5a04fc81f065102763b5857f1abd026e04d809f013a028c65040a782fe3612052c5d105f5028e04f842f1955027e04d809d088a10b4651409d8892111c062409b81ca392422584351c95025e04b82af04221b2a04cc099013a026c001409d802603dc09480990ac60a0c001409b81ee14340658781218a052c030845d1dc902668c380130612174c43382b1055a20a204bc2af012e10f42128ca2812f32742188e3a80e716bc2f9402b875605a40158ce500e640ba049c5f9063617ca044c48d00050146242850905060144270402f8a1217440178fee810f18048a0405f80be000a006c009226d000e006800280f3003403c4021801a0082042c00d09f90206006850480fb0034281406d801a2c4a027c00d1645010e0068a728083003427d403f801a2ca201ec13905aa02d487e403b8b1a0b8201acf6d0b2a12142ea804f021606bc7c78fb700d636fc0d2403382ba377c1ba88fb063900b626b8154805717546b04027822a04740978c828033346408d8dfa802700344ff40118f1600d2006c0110026034c0064013802206f41eb89e7002627f401f8e3301d625fc4be834f003225ec07d80cf1cc23fdc4c581650285006600881bd07ae279c00989fd007e03ac4be8e3312fe0d3c00c823d07e600f44c6814703fa1394464819503de2624369802680273b9c00881bd12f60f5c01983f303fa051c016898b0b82004c1c6803d131a0eec4f3852f0af619ec3b8802b00da11944af84e705b623f412881130a86261434a83f501ad00ce00883d713ce0ebc0de802d1316004c01e898d0cf600ac4ac81651cfe068413080cd017604444bf402d802206f44bd80130a9600f44c683d713ce179482a812106aa051c07f80aa8023004411a803a8023004c01d804100664604008802d032605ac719829f147d00ce019803a808300ec01e809280773b9c01681b912f6064c009803d09760044086829f093e27f2008c02d008208d4008802d23020102008c02d008200340dc8010805b00ec0168ee7002600f44f689d9053e043404c89dc805b3b9c016803b00be004c02183c7007e27f41cc80c30361010e06a8013007a00fc04f89fd0b8226340818a6a805b00b450f8085008604fc73b84e7010217844c083f30262046c27a81fd04f22934369848508123792021ca1f010200ec0098399008639dc03e4085802602042f0803b0b0e090203ec03b13020fcc05b8a548087178401d8a4f143e460c52a403b810a021c01d81f300fa295c021805f014e27f42f08a69028213c40b780de80fb01f4261803f149e27f42f0803d0b7e13c40ad83cd0596026a01dc0870212021401d84c514ae29d402180a700be27f40a0816f014500ee043808500763b9c4f484f90bc227642ce87648077100c0438109010a279c01d8a55007a17940e784ac810f021c044918112e902264ef8087810e022406a898a8113021c01689c4810f100c0738980810b00f404289ec804f142c2c7841d083e142c2ec8485095e44dc20d85b9082614c404340118026260452b801101ee29440448026810b00f404083c702b629e2040ca59007b00f4070406d8bbe1ce2029c0cf021500f68c38053007a279a029c34b00a501962f38989052a2852029c03d0bca) (ReplayFast.packedGroup 6 0x5a405e812513360ad40578021003e129428d851f096612c400d85ef003a06bc035800a803b000c2ec8e77001e007c01188fb02d202f40d280af004200a482d84a50a36147c25984b1003617bc02f812513360ad4033800a803700740d78067003500762fa81ab1c9e1a3400e40298006176401181a511f63df408581ae8047000c7c780530045009e6fd8de91bee3234096807680470dd40d883ab00063fdc0ac8202801f005c29080c91fd212740a98375001e0d12010c5d507020dec05781a4803f007c02e820f1a0236c200fc1af0362016c1ba90e680230044702401da1fa33947c782bf1051006e33f8034802f000c009804523023b9c01880968017382470680ab1925001e009800301de209416a80131dce001c00185d10a12356450280ef05ea17cc02f8177001627f48c085e321fa00bc34a854d020a021c3d2827d0386006c2278ef70142005c4f58a17010628aa00bc5e30152005c05f89d8802f458436b861f18e9001e4fe80030a120bd400b85d11ab217cc0038595003714242e885f3004202940b0801d0639001e8c080030a120bd400b83a30ba2356450280ef0be6017c0bb87d70fb200240108027000e0f9c00d82e307f6183200dc01f070a466c180817100aa27ca003c00301de002400f8387074617442848d59041a137411d841901a2025425c827d0d060d84003857100c62fb46258c3d0416318c00d8c2c802f000c1e28201054e008c00b84dc8047000c24285d100460f1c0fa40238046000a013c975017e262a011c3c30a120bd42e885f3030242340528595003b17441fe85371dee45ac302860b1f55002e001804300162814280800b140a00744f48ce7230e262200eca550016010c502802b14720d541a58a75000639dc7738a29077214cc232400b803a262402180030046295467389e91cee002c0138a6d007600ca013c0031cee2854021812100d228e41a984cf148d008e0218027148e38cc01140278086017c01e8a7521fa27a400185d1077e1e34013803b0012120c4ac8e7f0ffa1b4c28485f3005a09f2013c043004700f453a802314d900768c08043000601143fb88290fa63b9c07b801d035d008e02f80c113d1008628485d10f0201442278d0c803b142486280a506e635a479d40199bae3d044038152802f1be477c827c8017009c032898105322832002c35f10360062000c0011b0600dc642800b0166031406180d31b0a00146bf8d7d0caa03947d4400b801600dc6428001008e0124025804d19fe352c6b18d7f002e35ec268803e802f00dc642804b1ac601346bf86630092352c0008d830f821eec6c58f151b19002e00980171afe000c0058d8508a2115c32a85d10002363c7b580730979005e0008d83002e36343d98d8b1b1e002c6c2840b0006440413e40179b1e005c6bf8003091a002c6c28023003a18a423190d9000a1bf406a80df11c500766bf8037190a00046be84770e76008200bc00b1b0a00046c184511afa00740058d8508ae000486e801301f20f7c04f8ff8801700046c187b71b1a002c32f87bd1b161d5401b8c85040a000c00b8d7d089a18cc01483fd0026121c3bb8f6f21660f7c3d2400b8002199c01b800b00d900de037804108d636140008d83011e00dc6a5806f0082114c6bf846b1b0a01c400280011b0600fc0018d63091a016406387bd1b1e362c3db8d8d06663dfa01bc06f0082114c6bf846b1b0a00dc03880050002360c02b87bd1b1e362c3db8d8d212e3d8c6c3848d0e1601e2020c0011b0601bc020845f1b0a1ef46c587c31af635f429e8d2905ee018485890f501221dea020cd7d0002360c00e8d7f000201bc038847500fe008c00280751b12035c47188c31afa189c02086fd0e023c4c6c78d870c12417a020c071000a01bc020807d092a029c4b44075800235f46c1801d00e20004037807508e901fe0008d830c96191c3278d8d1b12358c1748d7b0f82362c03ad1011b1d01c6037800b8016004a037c0011b0601bc6bf80ad000a02ec03a406f80de001403880759b0a022c6c740718002360c0668d7d023232fa037c0011b06026404e8d7d1a7a3612011c0010afe360a010c001081601c41fa847b1b06437400ec53b1b150006046800108de321422a8d7f009a11846be80851b0a005e01186151eb2000c428848d0125002e28d800280030004642808d010a3614002800b0e16361c00b804f1f16330400e8d7f009a19040654017800a000464280851b0a002c00b808d089e136c6be8cff011209ba005c001190a023400280851b0a002c67f8117008e00846bf844f1afa008c03e88f710b201d2005c001190a023400280851b0a002c6bf844f016a35f40118003091a0612005c081198201bc6b18001190a00140428d85081601340278f8b1b0e184403f800a810301bc6b18001190a001404680851b0a048c04d8d7d089e35fc176800b80163622037c001190a001404680851b0a190c025806f1982048c00e832d00ea35f44298fd1089e230c4928d7f0102037417684970c261b446c48d871b16363434580e080df0004642804b010a3614321808d000a01bc6bf844f1afa185401180dd124a3f4405b406f80020214642804b1b0a190c046840b009e3e2c6c3861101ba20d448f4001810a3614046845d1afe1904009858d00de11a46be80051a0a330424a8e9311aa))) (q (ReplayFast.packedGroup 3 0x117400985d11bae04d414140058026000c29085d1002e002c006800500310036001800d0016004c29085d1002e0f3c14181350031003600980030a4217440068dd7090a04d4270836b0f01003600180130ba200146eb400b80262a1c00140058ba2121401281cb001a02e2000c0130006003c73b85d9091a017c00f802311f605a401c81a5017a02bc010812506fa00a482d8015001617cc17c835f000201ec85a84a90a72163429b822507c100064cd82b506fa038c00281af00ce013c54180b11036000446f8e010c3a009a002c3d50356393c40d87a9000a0042005c0031cee003c014905b00be176401181a511f6) (q (ReplayFast.packedGroup 1 0xb540078009001a12142af800a800b00144bb400193ee00040db89d4801f00ec009400d8ba2004a005c37300250016009801701e60014001800b08d2) (ReplayFast.packedGroup 0 0x400380090005000600080048013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39368 : (runProg 6 (evenMask 217) (s39368,get4 s39368 0) p39368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h60 h64 h76 h79 h80 h84 h103 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u42 := (R (R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84) u106 106)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3235 u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1070 93),(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6476,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2506 113),Z7638,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3470,Z180,Z180⟩,⟨Z1198,(R (R Z5084 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨(R u79 Z343 79),Z3718,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,Z5547,Z1355,Z1355⟩,⟨(R Z2054 u39 39),Z7084,(R Z2054 u39 39),(R Z2054 u39 39)⟩,Z2843⟩,⟨⟨(R u79 Z550 79),(R (R Z4740 u12 12) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1492 93),Z6140,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2248 60),Z7504,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z4969 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z1815 u97 97),Z6540,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2531 49),Z7680,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨(R Z1224 u20 20),(R (R Z5330 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1949,Z6849,Z1949,Z1949⟩,Z2748⟩,⟨⟨Z365,Z3794,Z365,Z365⟩,⟨Z1384,Z5757,Z1384,Z1384⟩,⟨Z2071,Z7154,Z2071,Z2071⟩,Z2870⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4789 u20 20) u84 84),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),Z6212,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2301 45),Z7523,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3043⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1145,(R (R Z4992 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1833,Z6604,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7748,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z284,Z3589,Z284,Z284⟩,⟨(R u29 Z1255 29),(R (R Z5362 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,Z6947,Z1973,Z1973⟩,Z2777⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨Z1407,Z5984,Z1407,Z1407⟩,⟨(R u42 Z2156 42),Z7265,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z2886⟩,⟨⟨(R u16 (R (R Z799 u12 12) u15 15) 16),Z4849,(R u16 (R (R Z799 u12 12) u15 15) 16),(R u16 (R (R Z799 u12 12) u15 15) 16)⟩,⟨(R u29 Z1568 29),Z6356,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2332 45),Z7540,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3375,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1175,(R (R Z5019 u12 12) u76 76),Z1175,Z1175⟩,⟨Z1855,Z6664,Z1855,Z1855⟩,⟨(R u113 Z2616 113),Z7825,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3644,Z300,Z300⟩,⟨Z1327,Z5420,Z1327,Z1327⟩,⟨(R (R u103 Z2027 103) u111 111),Z6978,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R Z2812 u39 39)⟩,⟨⟨(R u65 Z447 65),Z3877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6060,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2223,Z7390,Z2223,Z2223⟩,Z2946⟩,⟨⟨Z936,(R (R Z4911 u12 12) u76 76),Z936,Z936⟩,⟨Z1639,Z6420,Z1639,Z1639⟩,⟨(R u45 Z2385 45),(R Z7556 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3258 u111 111),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1091 u81 81),(R (R Z4953 u12 12) u76 76),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6492 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2512 113),(R Z7651 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3489,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1203,Z5139,Z1203,Z1203⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6799,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2705⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨Z1359,Z5621,Z1359,Z1359⟩,⟨(R u103 Z2058 103),Z7088,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2850⟩,⟨⟨(R u79 Z556 79),(R (R Z4747 u12 12) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6156,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7508,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3312 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R (R Z4975 u12 12) u76 76),Z1133,Z1133⟩,⟨Z1821,Z6556,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z7708,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,Z3545,Z263,Z263⟩,⟨Z1231,(R (R Z5340 u20 20) u84 84),Z1231,Z1231⟩,⟨Z1957,Z6860,Z1957,Z1957⟩,Z2757⟩,⟨⟨Z369,Z3801,Z369,Z369⟩,⟨Z1390,Z5782,Z1390,Z1390⟩,⟨Z2076,Z7203,Z2076,Z2076⟩,Z2874⟩,⟨⟨(R Z722 u77 77),(R (R Z4797 u20 20) u84 84),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1531 93),Z6228,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),Z7527,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1152,(R (R Z5000 u12 12) u76 76),Z1152,Z1152⟩,⟨Z1837,Z6620,Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7769,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z288,Z3614,Z288,Z288⟩,⟨(R u93 Z1286 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2004 103),Z6951,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2782⟩,⟨⟨(R Z400 u80 80),Z3858,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1411,Z6000,Z1411,Z1411⟩,⟨(R u42 Z2162 42),Z7307,(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z2890⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z4864,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1583 93),Z6372,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7544,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,(R (R Z5027 u12 12) u76 76),Z1181,Z1181⟩,⟨Z1859,Z6680,Z1859,Z1859⟩,⟨(R u60 Z2636 60),(R Z7832 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3651,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1337,Z5439,Z1337,Z1337⟩,⟨Z2041,Z6999,Z2041,Z2041⟩,Z2817⟩,⟨⟨(R Z480 u12 12),Z3881,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1471 29),Z6076,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,Z7492,Z2230,Z2230⟩,(R u60 Z2957 60)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z4917 u12 12) u76 76),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6436,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2453 16),Z7567,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z4957 u12 12) u76 76),Z1108,Z1108⟩,⟨(R (R Z1788 u33 33) u39 39),Z6508,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2523 49),Z7662,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R (R Z5315 u20 20) u84 84),Z1210,Z1210⟩,⟨Z1930,Z6822,Z1930,Z1930⟩,(R u113 Z2726 113)⟩,⟨⟨Z357,Z3760,Z357,Z357⟩,⟨Z1369,Z5666,Z1369,Z1369⟩,⟨(R u103 Z2062 103),Z7092,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2859⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4753,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z6184,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z7512,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3316 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R Z4980 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1825,Z6572,Z1825,Z1825⟩,⟨(R u113 Z2555 113),Z7724,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z270,Z3551,Z270,Z270⟩,⟨Z1243,(R (R Z5350 u20 20) u84 84),Z1243,Z1243⟩,⟨Z1963,Z6887,Z1963,Z1963⟩,Z2768⟩,⟨⟨(R u16 Z373 16),Z3816,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1395,Z5859,Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z7208,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2878⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4802,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1535 93),Z6248,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2316 109),Z7531,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z5006 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1847,Z6632,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z7797,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3619,Z292,Z292⟩,⟨(R Z1304 u81 81),(R (R Z5381 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u103 Z2010 103),Z6955,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2786⟩,⟨⟨(R Z404 u80 80),Z3863,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u60 Z1417 60),Z6016,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2199,Z7311,Z2199,Z2199⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z908 u17 17),Z4889,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6388,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2357 109),Z7548,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨Z141,Z3395,Z141,Z141⟩,⟨Z1187,(R (R Z5046 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1863,(R Z6688 u64 64),Z1863,Z1863⟩,⟨(R Z2651 u20 20),(R Z7847 u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),Z3689,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1346,Z5464,Z1346,Z1346⟩,⟨Z2045,Z7016,Z2045,Z2045⟩,Z2822⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3885,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1480 29),Z6092,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2237 u111 111),Z7496,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u42 Z2965 42)⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R Z1657 u80 80),Z6452,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2482 u111 111),Z7614,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3207⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3298,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1119,(R (R Z4965 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u103 Z1797 103),Z6524,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),Z7668,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1217,(R (R Z5323 u20 20) u84 84),Z1217,Z1217⟩,⟨Z1943,Z6840,Z1943,Z1943⟩,Z2737⟩,⟨⟨(R u16 Z361 16),Z3767,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1378,Z5678,Z1378,Z1378⟩,⟨(R u103 Z2066 103),Z7107,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u16 Z685 16),(R (R Z4784 u20 20) u84 84),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u29 Z1507 29),Z6200,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z7516,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,(R (R Z4987 u12 12) u76 76),Z1141,Z1141⟩,⟨Z1829,Z6588,Z1829,Z1829⟩,⟨Z2574,Z7734,Z2574,Z2574⟩⟩,⟨⟨Z277,Z3575,Z277,Z277⟩,⟨(R Z1250 u84 84),(R (R Z5354 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1969,Z6909,Z1969,Z1969⟩,Z2773⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨Z1402,Z5964,Z1402,Z1402⟩,⟨(R u42 Z2145 42),Z7233,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z2882⟩,⟨⟨(R u16 Z792 16),Z4811,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1555 29),Z6276,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7536,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5011 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1851,Z6648,Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z7806,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3635,Z296,Z296⟩,⟨Z1316,(R (R Z5404 u20 20) u84 84),Z1316,Z1316⟩,⟨(R u103 Z2019 103),Z6972,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2802⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1440,Z6036,Z1440,Z1440⟩,⟨Z2214,Z7316,Z2214,Z2214⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R Z4907 u12 12) u76 76),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u16 Z1618 16),Z6404,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2364 109),Z7552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3424,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,(R (R Z5056 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1867,Z6704,Z1867,Z1867⟩,(R (R Z2676 u84 84) u124 124)⟩,⟨⟨(R u103 Z336 103),Z3707,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1351,Z5523,Z1351,Z1351⟩,⟨Z2050,Z7039,Z2050,Z2050⟩,(R u103 Z2832 103)⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4736 u12 12) u76 76),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1486 93),Z6120,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2242,(R Z7500 u64 64),Z2242,Z2242⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z988 u81 81),(R (R (R (R Z4942 u12 12) u20 20) u76 76) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1735 u33 33),Z6468,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7634,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3242,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6480,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2507 113),Z7639,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3471,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1199,(R (R Z5086 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u45 Z1880 45),Z6737,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2681⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3719,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1356,Z5555,Z1356,Z1356⟩,⟨(R Z2055 u39 39),Z7085,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2844⟩,⟨⟨(R u79 Z551 79),(R (R Z4741 u12 12) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),Z6144,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2250 60),Z7505,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3306,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z4970 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1818,Z6544,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R Z7681 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z255,Z3533,Z255,Z255⟩,⟨(R Z1226 u20 20),(R (R Z5334 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1950,Z6850,Z1950,Z1950⟩,Z2749⟩,⟨⟨Z366,Z3795,Z366,Z366⟩,⟨Z1385,Z5774,Z1385,Z1385⟩,⟨Z2072,(R Z7157 u64 64),Z2072,Z2072⟩,Z2871⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4790 u20 20) u84 84),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),Z6216,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),Z7524,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z4993 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1834,Z6608,Z1834,Z1834⟩,⟨(R u49 Z2579 49),Z7752,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z285,Z3591,Z285,Z285⟩,⟨(R u29 Z1266 29),(R (R Z5363 u20 20) u84 84),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1974,Z6948,Z1974,Z1974⟩,Z2779⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨(R u42 Z2157 42),Z7272,(R u42 Z2157 42),(R u42 Z2157 42)⟩,Z2887⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4855,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u93 Z1580 93),Z6360,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2333 45),Z7541,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3376,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,(R (R Z5020 u12 12) u76 76),Z1177,Z1177⟩,⟨Z1856,Z6668,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z7826 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3645,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1330,Z5427,Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z6981 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R Z2813 u39 39)⟩,⟨⟨(R Z455 u77 77),Z3878,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1468 29),Z6064,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z7489,Z2224,Z2224⟩,(R u60 Z2947 60)⟩,⟨⟨Z953,(R (R Z4912 u12 12) u76 76),Z953,Z953⟩,⟨Z1641,Z6424,Z1641,Z1641⟩,⟨(R u45 Z2394 45),Z7559,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3259,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1095,(R (R Z4954 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1765,Z6496,Z1765,Z1765⟩,⟨(R u113 Z2515 113),Z7653,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3491,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1204,Z5153,Z1204,Z1204⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6811,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1360,Z5623,Z1360,Z1360⟩,⟨(R u103 Z2059 103),Z7089,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2852⟩,⟨⟨(R u79 Z557 79),(R (R Z4749 u12 12) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z6160,Z1500,Z1500⟩,⟨(R u60 Z2259 60),Z7509,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3005 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3313 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,(R (R Z4977 u12 12) u76 76),Z1134,Z1134⟩,⟨Z1822,Z6560,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z7710,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3546,Z267,Z267⟩,⟨Z1237,(R (R Z5342 u20 20) u84 84),Z1237,Z1237⟩,⟨Z1960,Z6863,Z1960,Z1960⟩,Z2762⟩,⟨⟨(R u16 Z370 16),Z3810,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1391,Z5784,Z1391,Z1391⟩,⟨Z2082,Z7204,Z2082,Z2082⟩,Z2875⟩,⟨⟨(R u79 Z767 79),(R (R Z4798 u20 20) u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1532 93),(R Z6232 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z7528,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R (R Z5001 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1838,Z6624,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z7770,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z289,Z3615,Z289,Z289⟩,⟨(R u93 Z1287 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2006 103),Z6952,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2783⟩,⟨⟨(R Z401 u80 80),Z3859,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1412,Z6004,Z1412,Z1412⟩,⟨Z2189,Z7308,Z2189,Z2189⟩,Z2892⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z4871,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u93 Z1590 93),Z6376,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2337 45),(R Z7545 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3385,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R (R Z5028 u12 12) u76 76),Z1182,Z1182⟩,⟨Z1860,Z6681,Z1860,Z1860⟩,⟨(R u60 Z2639 60),Z7835,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3672,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1342,Z5441,Z1342,Z1342⟩,⟨Z2042,Z7009,Z2042,Z2042⟩,Z2818⟩,⟨⟨Z491,Z3882,Z491,Z491⟩,⟨(R u29 Z1473 29),Z6080,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,Z7493,Z2231,Z2231⟩,(R u60 (R u42 Z2958 42) 60)⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z4919 u12 12) u76 76),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1654,Z6440,Z1654,Z1654⟩,⟨(R Z2456 u64 64),Z7571,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R (R Z4960 u12 12) u76 76),Z1111,Z1111⟩,⟨(R Z1789 u33 33),Z6512,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2524 49),Z7665,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3500,Z218,Z218⟩,⟨Z1211,(R (R Z5316 u20 20) u84 84),Z1211,Z1211⟩,⟨Z1936,(R Z6828 u64 64),Z1936,Z1936⟩,Z2731⟩,⟨⟨(R u16 Z358 16),Z3762,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1370,Z5667,Z1370,Z1370⟩,⟨(R u103 Z2063 103),Z7093,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z2862 u64 64)⟩,⟨⟨Z671,Z4756,Z671,Z671⟩,⟨(R u29 Z1504 29),Z6188,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z7513,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R (R Z4981 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1826,Z6576,Z1826,Z1826⟩,⟨(R u113 Z2556 113),Z7725,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z273,Z3566,Z273,Z273⟩,⟨Z1247,(R (R Z5351 u20 20) u84 84),Z1247,Z1247⟩,⟨Z1966,Z6903,Z1966,Z1966⟩,Z2770⟩,⟨⟨Z376,Z3818,Z376,Z376⟩,⟨Z1396,Z5874,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z7209,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2879⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4803,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1536 93),Z6260,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z7532,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3353,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1160,(R (R Z5007 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1848,Z6636,Z1848,Z1848⟩,⟨(R u113 Z2603 113),Z7799,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3620,Z293,Z293⟩,⟨Z1307,(R (R Z5386 u20 20) u84 84),Z1307,Z1307⟩,⟨(R u103 Z2013 103),Z6956,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2787⟩,⟨⟨(R Z405 u80 80),Z3864,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u60 Z1420 60),Z6020,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2209,Z7312,Z2209,Z2209⟩,Z2916⟩,⟨⟨Z926,Z4899,Z926,Z926⟩,⟨(R u93 Z1594 93),Z6392,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2358 109),Z7549,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3413,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1190,(R (R Z5047 u12 12) u76 76),Z1190,Z1190⟩,⟨Z1864,Z6692,Z1864,Z1864⟩,⟨Z2660,(R Z7848 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z333 103),Z3690,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1347,Z5469,Z1347,Z1347⟩,⟨Z2046,Z7029,Z2046,Z2046⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3886,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1483 29),Z6096,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2238 u111 111),Z7497,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z2979⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1658 u80 80),Z6456,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7617 u64 64),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3208⟩⟩⟩,⟨⟨⟨⟨Z35,Z3299,Z35,Z35⟩,⟨Z1122,(R (R Z4966 u12 12) u76 76),Z1122,Z1122⟩,⟨(R u103 Z1808 103),Z6528,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z7669,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1221,(R (R Z5326 u20 20) u84 84),Z1221,Z1221⟩,⟨Z1946,Z6841,Z1946,Z1946⟩,Z2742⟩,⟨⟨(R u16 Z362 16),Z3773,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1380,Z5694,Z1380,Z1380⟩,⟨Z2067,Z7111,Z2067,Z2067⟩,Z2867⟩,⟨⟨Z696,(R (R Z4785 u20 20) u84 84),Z696,Z696⟩,⟨(R u29 Z1508 29),Z6204,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2297 45),Z7517,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3322,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,(R (R Z4989 u12 12) u76 76),Z1142,Z1142⟩,⟨Z1830,Z6592,Z1830,Z1830⟩,⟨Z2575,Z7735,Z2575,Z2575⟩⟩,⟨⟨Z281,Z3579,Z281,Z281⟩,⟨Z1251,(R (R Z5357 u20 20) u84 84),Z1251,Z1251⟩,⟨Z1970,Z6910,Z1970,Z1970⟩,Z2774⟩,⟨⟨Z385,Z3825,Z385,Z385⟩,⟨Z1403,Z5968,Z1403,Z1403⟩,⟨(R u42 Z2150 42),Z7236,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z2883⟩,⟨⟨(R u16 Z793 16),Z4815,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),Z6280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z7537,Z2329,Z2329⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3370,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1169,(R (R Z5012 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1852,(R Z6652 u64 64),Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z7810,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z297,Z3639,Z297,Z297⟩,⟨Z1321,(R (R Z5407 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z6974,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2808 u39 39)⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6048,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2217,Z7317,Z2217,Z2217⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R Z4908 u12 12) u76 76),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u16 Z1623 16),Z6408,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2365 109),Z7553,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3158⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3427,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1195,(R (R Z5075 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1868,(R Z6708 u64 64),Z1868,Z1868⟩,(R Z2677 u84 84)⟩,⟨⟨(R u79 Z340 79),Z3708,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1352,Z5531,Z1352,Z1352⟩,⟨(R Z2051 u39 39),Z7054,(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z2835⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4737 u12 12) u76 76),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1488 93),Z6128,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 Z2243 42),Z7501,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R Z2995 u106 106) u124 124)⟩,⟨⟨Z1042,(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),Z1042,Z1042⟩,⟨Z1750,Z6472,Z1750,Z1750⟩,⟨(R u49 Z2490 49),Z7635,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3244,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1761 u97 97),Z6484,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2508 113),Z7641,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3472,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1200,Z5100,Z1200,Z1200⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6794,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u103 Z345 103),Z3722,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1357,Z5576,Z1357,Z1357⟩,⟨Z2056,Z7086,Z2056,Z2056⟩,Z2846⟩,⟨⟨Z554,(R (R Z4742 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1495 93),Z6148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u42 Z2253 42),Z7506,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u60 Z3000 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,(R (R Z4973 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1819,Z6548,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z7705,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,Z3536,Z261,Z261⟩,⟨(R Z1227 u20 20),(R (R Z5336 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1954,Z6856,Z1954,Z1954⟩,Z2750⟩,⟨⟨(R u16 Z367 16),Z3799,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,Z5775,Z1388,Z1388⟩,⟨Z2073,Z7165,Z2073,Z2073⟩,Z2872⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4793 u20 20) u84 84),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1529 93),Z6220,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z7525,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨Z1147,(R (R Z4996 u12 12) u76 76),Z1147,Z1147⟩,⟨Z1835,Z6612,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z7761,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z286,Z3596,Z286,Z286⟩,⟨(R u29 Z1267 29),(R (R Z5364 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1975,Z6949,Z1975,Z1975⟩,Z2780⟩,⟨⟨Z395,Z3833,Z395,Z395⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u42 Z2159 42),Z7285,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z2888⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4857,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u93 Z1581 93),Z6364,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z7542,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1179,(R (R Z5023 u12 12) u76 76),Z1179,Z1179⟩,⟨Z1857,(R Z6672 u64 64),Z1857,Z1857⟩,⟨Z2626,(R Z7829 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3647,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1335,Z5430,Z1335,Z1335⟩,⟨(R (R u103 Z2029 103) u111 111),Z6992,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2815⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u29 Z1469 29),Z6068,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z7490,Z2225,Z2225⟩,(R u60 (R u42 Z2949 42) 60)⟩,⟨⟨Z954,(R (R Z4915 u12 12) u76 76),Z954,Z954⟩,⟨Z1643,Z6428,Z1643,Z1643⟩,⟨Z2435,Z7564,Z2435,Z2435⟩,Z3183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3260 u111 111),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z4955 u12 12) u76 76),Z1101,Z1101⟩,⟨(R (R Z1786 u33 33) u39 39),Z6500,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7659 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3495,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1205,(R (R Z5313 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1924,Z6818,Z1924,Z1924⟩,(R u113 Z2714 113)⟩,⟨⟨(R u16 Z355 16),Z3758,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1362,Z5648,Z1362,Z1362⟩,⟨(R u103 Z2060 103),Z7090,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2853⟩,⟨⟨Z558,(R (R Z4750 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1501 29),(R Z6168 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z7510,Z2273,Z2273⟩,(R u60 Z3006 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1135,(R (R Z4978 u12 12) u76 76),Z1135,Z1135⟩,⟨Z1823,Z6564,Z1823,Z1823⟩,⟨(R u113 Z2553 113),Z7716,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z3547,Z268,Z268⟩,⟨Z1241,(R (R Z5343 u20 20) u84 84),Z1241,Z1241⟩,⟨Z1961,Z6865,Z1961,Z1961⟩,Z2763⟩,⟨⟨(R u16 Z371 16),Z3811,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1393,Z5788,Z1393,Z1393⟩,⟨Z2083,Z7206,Z2083,Z2083⟩,Z2876⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4799,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1533 93),Z6240,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z7529,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3341,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1155,(R (R Z5002 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1845,(R Z6628 u64 64),Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z7776,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3616,Z290,Z290⟩,⟨(R u93 Z1292 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2007 103),Z6953,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2784⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨Z2197,Z7309,Z2197,Z2197⟩,Z2893⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z4872,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6380,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2338 45),Z7546,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3386,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R (R Z5043 u12 12) u76 76),Z1184,Z1184⟩,⟨Z1861,Z6683,Z1861,Z1861⟩,⟨(R u60 Z2642 60),Z7844,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u79 Z328 79),Z3675,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,Z5445,Z1344,Z1344⟩,⟨Z2043,Z7013,Z2043,Z2043⟩,(R u103 Z2819 103)⟩,⟨⟨Z502,Z3883,Z502,Z502⟩,⟨(R u29 Z1474 29),Z6084,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2235,Z7494,Z2235,Z2235⟩,(R u60 Z2959 60)⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z4920 u12 12) u76 76),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z6444,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2473,Z7597,Z2473,Z2473⟩,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z4962 u12 12) u76 76),Z1114,Z1114⟩,⟨(R (R Z1791 u33 33) u39 39),Z6516,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2525 49),(R Z7666 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3501,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1215,(R (R Z5317 u20 20) u84 84),Z1215,Z1215⟩,⟨Z1937,Z6831,Z1937,Z1937⟩,Z2734⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨Z1374,Z5670,Z1374,Z1374⟩,⟨(R u103 Z2064 103),(R Z7094 u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u16 Z682 16),Z4758,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1505 29),Z6192,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7514,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3012⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R (R Z4982 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1827,Z6580,Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R Z7732 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z3572,Z275,Z275⟩,⟨(R Z1248 u84 84),(R (R Z5352 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1967,Z6905,Z1967,Z1967⟩,Z2771⟩,⟨⟨Z380,Z3820,Z380,Z380⟩,⟨Z1400,Z5956,Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z7229,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2880⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4804,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨(R u109 Z2323 109),Z7533,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3355,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1161,(R (R Z5008 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1849,Z6640,Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z7801,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,Z3632,Z294,Z294⟩,⟨Z1309,(R (R Z5388 u20 20) u84 84),Z1309,Z1309⟩,⟨(R u103 Z2015 103),Z6957,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2791⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨(R u60 Z1426 60),Z6024,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2210,Z7313,Z2210,Z2210⟩,(R u113 Z2921 113)⟩,⟨⟨Z927,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),Z927,Z927⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6396,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u109 Z2359 109),Z7550,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3417,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1191,(R (R Z5052 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1865,Z6696,Z1865,Z1865⟩,Z2666⟩,⟨⟨(R u79 Z334 79),Z3691,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1348,Z5477,Z1348,Z1348⟩,⟨Z2048,(R Z7030 u64 64),Z2048,Z2048⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4733 u12 12) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1484 93),(R Z6100 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2240 u111 111),Z7498,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z2990⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u111 111),Z7625,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3300,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1124,(R (R Z4967 u12 12) u76 76),Z1124,Z1124⟩,⟨(R u103 Z1809 103),(R Z6532 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z7670,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3527,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1222 u20 20),(R (R Z5328 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1947,Z6842,Z1947,Z1947⟩,Z2743⟩,⟨⟨Z363,Z3774,Z363,Z363⟩,⟨Z1382,Z5721,Z1382,Z1382⟩,⟨Z2068,Z7120,Z2068,Z2068⟩,Z2868⟩,⟨⟨Z714,(R (R Z4787 u20 20) u84 84),Z714,Z714⟩,⟨(R u29 Z1509 29),Z6208,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z7520,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3038⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1143,(R (R Z4990 u12 12) u76 76),Z1143,Z1143⟩,⟨Z1831,Z6596,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7741,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3581,Z282,Z282⟩,⟨(R Z1252 u84 84),(R (R Z5359 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1971,Z6911,Z1971,Z1971⟩,Z2775⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1404,Z5976,Z1404,Z1404⟩,⟨(R u42 Z2151 42),Z7249,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2884⟩,⟨⟨(R u16 Z797 16),Z4822,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1564 29),(R Z6292 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R Z7538 u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3372,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1170,(R (R Z5015 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1853,Z6656,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7813,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z298,Z3641,Z298,Z298⟩,⟨Z1322,(R (R Z5414 u20 20) u84 84),Z1322,Z1322⟩,⟨(R (R u103 Z2024 103) u111 111),Z6975,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2809⟩,⟨⟨(R u65 Z441 65),Z3875,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6052,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2218,Z7318,Z2218,Z2218⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R Z4909 u12 12) u76 76),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1628 u64 64),Z6412,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2381 u106 106),Z7554,(R Z2381 u106 106),(R Z2381 u106 106)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3456,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1196,(R (R Z5076 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1869,(R Z6712 u64 64),Z1869,Z1869⟩,(R (R Z2678 u84 84) u124 124)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3710,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1353,Z5532,Z1353,Z1353⟩,⟨(R Z2052 u39 39),Z7082,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2840⟩,⟨⟨(R Z536 u12 12),(R (R Z4738 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1489 93),Z6132,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 Z2244 42),Z7502,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z6473,Z1751,Z1751⟩,⟨(R u49 Z2491 49),Z7636,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3246,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6488,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2511 113),Z7645,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3488,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1201,Z5114,Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z6798,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2694 49)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3733,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1358,Z5606,Z1358,Z1358⟩,⟨(R u103 Z2057 103),Z7087,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2847⟩,⟨⟨(R u79 Z555 79),(R (R Z4745 u12 12) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),Z6152,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7507,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3311 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1132,(R (R Z4974 u12 12) u76 76),Z1132,Z1132⟩,⟨Z1820,Z6552,Z1820,Z1820⟩,⟨(R u113 Z2550 113),Z7706,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z262,Z3540,Z262,Z262⟩,⟨Z1229,(R (R Z5339 u20 20) u84 84),Z1229,Z1229⟩,⟨Z1956,Z6857,Z1956,Z1956⟩,Z2754⟩,⟨⟨(R u16 Z368 16),Z3800,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1389,Z5778,Z1389,Z1389⟩,⟨Z2074,Z7202,Z2074,Z2074⟩,Z2873⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4795 u20 20) u84 84),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1530 93),Z6224,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),Z7526,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4998 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1836,Z6616,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R Z7768 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z287,Z3613,Z287,Z287⟩,⟨(R u93 Z1281 93),(R (R Z5371 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1976,Z6950,Z1976,Z1976⟩,Z2781⟩,⟨⟨Z398,Z3854,Z398,Z398⟩,⟨Z1410,Z5996,Z1410,Z1410⟩,⟨(R u42 Z2160 42),(R Z7291 u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,Z2889⟩,⟨⟨Z883,Z4859,Z883,Z883⟩,⟨(R u93 (R u79 Z1582 79) 93),Z6368,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z7543,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R Z5025 u12 12) u76 76),Z1180,Z1180⟩,⟨Z1858,Z6676,Z1858,Z1858⟩,⟨Z2628,(R Z7831 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3649,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1336,Z5434,Z1336,Z1336⟩,⟨Z2030,Z6994,Z2030,Z2030⟩,(R u103 Z2816 103)⟩,⟨⟨(R u42 Z478 42),Z3880,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1470 29),Z6072,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,Z7491,Z2229,Z2229⟩,(R u42 Z2952 42)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z4916 u12 12) u76 76),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1650,Z6432,Z1650,Z1650⟩,⟨(R u16 Z2444 16),(R Z7566 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3261 u111 111),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z4956 u12 12) u76 76),Z1107,Z1107⟩,⟨(R (R Z1787 u33 33) u39 39),Z6504,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2522,Z7660,Z2522,Z2522⟩⟩,⟨⟨Z194,Z3496,Z194,Z194⟩,⟨Z1209,(R (R Z5314 u20 20) u84 84),Z1209,Z1209⟩,⟨Z1925,Z6821,Z1925,Z1925⟩,(R u113 Z2720 113)⟩,⟨⟨Z356,Z3759,Z356,Z356⟩,⟨Z1368,Z5653,Z1368,Z1368⟩,⟨(R u103 Z2061 103),Z7091,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2856⟩,⟨⟨(R Z562 u76 76),(R (R Z4752 u20 20) u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z6180,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7511 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3315 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1136,(R (R Z4979 u12 12) u76 76),Z1136,Z1136⟩,⟨Z1824,(R Z6568 u64 64),Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z7717 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z269,Z3550,Z269,Z269⟩,⟨Z1242,(R (R Z5346 u20 20) u84 84),Z1242,Z1242⟩,⟨Z1962,Z6876,Z1962,Z1962⟩,Z2764⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨Z1394,Z5856,Z1394,Z1394⟩,⟨(R u45 (R u42 Z2084 42) 45),Z7207,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z2877⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4800,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1534 93),Z6244,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),(R Z7530 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3351,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1157,(R (R Z5003 u12 12) u76 76),Z1157,Z1157⟩,⟨Z1846,Z6631,Z1846,Z1846⟩,⟨(R u49 Z2591 49),Z7789,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3617,Z291,Z291⟩,⟨(R u93 Z1293 93),(R (R Z5380 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2009 103),Z6954,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2785⟩,⟨⟨(R Z403 u80 80),Z3861,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1414,Z6012,Z1414,Z1414⟩,⟨Z2198,Z7310,Z2198,Z2198⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z4874,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),Z6384,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2339 45),Z7547,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨Z139,Z3390,Z139,Z139⟩,⟨Z1186,(R (R Z5045 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1862,Z6684,Z1862,Z1862⟩,⟨(R u60 Z2645 60),Z7846,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z330 103),Z3677,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1345,Z5460,Z1345,Z1345⟩,⟨Z2044,(R Z7015 u64 64),Z2044,Z2044⟩,(R u103 Z2821 103)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3884,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1477 29),Z6088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2236 u111 111),Z7495,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u60 (R u42 Z2962 42) 60)⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1656 u80 80),(R Z6448 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2478,Z7605,Z2478,Z2478⟩,Z3206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3294,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1117,(R (R Z4964 u12 12) u76 76),Z1117,Z1117⟩,⟨(R u103 Z1796 103),Z6520,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2526 49),Z7667,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,(R (R Z5318 u20 20) u84 84),Z1216,Z1216⟩,⟨Z1940,Z6839,Z1940,Z1940⟩,Z2736⟩,⟨⟨Z360,Z3765,Z360,Z360⟩,⟨Z1375,Z5671,Z1375,Z1375⟩,⟨(R u103 Z2065 103),Z7100,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u16 Z683 16),Z4767,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1506 29),Z6196,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7515,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R (R Z4985 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1828,Z6584,Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z7733,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3574,Z276,Z276⟩,⟨(R Z1249 u84 84),(R (R Z5353 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1968,Z6907,Z1968,Z1968⟩,Z2772⟩,⟨⟨Z382,Z3821,Z382,Z382⟩,⟨Z1401,Z5960,Z1401,Z1401⟩,⟨(R (R Z2133 u97 97) u106 106),Z7231,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2881⟩,⟨⟨(R u16 Z791 16),Z4809,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1554 29),Z6272,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z7535,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1165,(R (R Z5010 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1850,Z6644,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7802 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z3633,Z295,Z295⟩,⟨Z1315,(R (R Z5389 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u103 Z2016 103),(R Z6958 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2796⟩,⟨⟨(R u1 Z408 1),Z3868,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z6028 u64 64),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2212,Z7314,Z2212,Z2212⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z4906 u12 12) u76 76),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1606,(R Z6400 u64 64),Z1606,Z1606⟩,⟨(R u109 Z2363 109),(R Z7551 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3422,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1192,(R (R Z5053 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1866,(R Z6700 u64 64),Z1866,Z1866⟩,(R Z2675 u124 124)⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3696,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1349,Z5480,Z1349,Z1349⟩,⟨Z2049,(R Z7036 u64 64),Z2049,Z2049⟩,(R u103 Z2830 103)⟩,⟨⟨Z512,(R (R (R (R Z4735 u12 12) u20 20) u76 76) u84 84),Z512,Z512⟩,⟨(R u93 Z1485 93),Z6116,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2241 u111 111),Z7499,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z2993 u106 106) u124 124)⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u42 Z1723 42),Z6464,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7633,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,(R (R Z4968 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u103 Z1810 103),Z6536,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2530 49),(R Z7672 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3528,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1223 u20 20),(R (R Z5329 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1948,Z6848,Z1948,Z1948⟩,Z2744⟩,⟨⟨(R u16 Z364 16),Z3793,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,Z5723,Z1383,Z1383⟩,⟨Z2070,Z7145,Z2070,Z2070⟩,Z2869⟩,⟨⟨Z715,(R (R Z4788 u20 20) u84 84),Z715,Z715⟩,⟨(R u29 Z1510 29),Z6211,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),Z7522,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3326,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1144,(R (R Z4991 u12 12) u76 76),Z1144,Z1144⟩,⟨Z1832,(R Z6600 u64 64),Z1832,Z1832⟩,⟨(R u49 Z2577 49),Z7742,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3585,Z283,Z283⟩,⟨(R Z1253 u84 84),(R (R Z5361 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1972,Z6946,Z1972,Z1972⟩,Z2776⟩,⟨⟨Z389,Z3827,Z389,Z389⟩,⟨Z1406,Z5980,Z1406,Z1406⟩,⟨(R u42 Z2152 42),Z7250,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z2885⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4848,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u29 Z1566 29),Z6352,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z7539,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3373,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1172,(R (R Z5017 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1854,Z6660,Z1854,Z1854⟩,⟨(R u113 Z2615 113),(R Z7822 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z299,Z3642,Z299,Z299⟩,⟨Z1323,(R (R Z5417 u20 20) u84 84),Z1323,Z1323⟩,⟨(R (R u103 Z2025 103) u111 111),Z6977,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6056,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2219,(R Z7319 u64 64),Z2219,Z2219⟩,Z2942⟩,⟨⟨(R Z934 u81 81),(R (R Z4910 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1637,Z6416,Z1637,Z1637⟩,⟨(R u45 Z2383 45),Z7555,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨Z174,Z3469,Z174,Z174⟩,⟨Z1197,(R (R Z5078 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1870,Z6719,Z1870,Z1870⟩,(R (R Z2679 u84 84) u124 124)⟩,⟨⟨(R u103 Z342 103),Z3716,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1354,Z5538,Z1354,Z1354⟩,⟨(R Z2053 u39 39),Z7083,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2841⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R (R Z4739 u12 12) u76 76),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 Z1490 93),Z6136,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7503,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u29 Z1057 29),(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1754,Z6475,Z1754,Z1754⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7637,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3234 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39368 ok39368)
