import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s25613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 954848888546885648) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 9298059833138968330294) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 8560181045397803286550) (lf 16175145189) (lf 16175145189))) (node (node (lf 1188989884648439812) (lf 1335363) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64324987412517) (lf 117658348077086) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (lf 1144045712696983726)) (node (node (lf 10134659219) (lf 89620667170844) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 1117015867454554312) (lf 1130511269750145062) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528440393817)) (node (node (lf 10551816850382935736334) (lf 10939383872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 9372062969021915398174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 7305793433487435923464) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 963865983540641808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 1080973869248479296) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1062939679932645412) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 116559171977232) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915996881045) (lf 136350985551916) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406036) (lf 1130533258238197772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986913395)) (node (node (lf 117108525670533) (lf 1134996726899245086) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 16107044942) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 1130512371275055172) (lf 2056395) (lf 2056395)) (lf 2056315)) (node (node (lf 352291) (lf 1080976071694614604) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 1008900880974069804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 8781713103371979554824) (lf 7047258181) (lf 7047258181)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 34637770711055) (lf 918844280247222288) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510207053) (lf 9372062992111659581512) (lf 6510207053) (lf 6510207053)) (node (lf 139104396091565) (lf 7969885260326791331908) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 12080930868) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633258007) (lf 12080119860) (lf 65424633258007) (lf 65424633258007)) (node (lf 122610110881943) (lf 1130504671472320532) (lf 122610110881943) (lf 122610110881943)) (lf 136905641320661)) (node (node (lf 10256777044238822162438) (lf 1144008874291871788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1098997064119549979) (lf 15101304989) (lf 15101304989)) (lf 69826975227967)) (node (node (lf 125906229502117) (lf 1080987066810892384) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 900815588220796974) (lf 5973286983) (lf 5973286983)) (node (lf 16443547813) (lf 8559955861018387841038) (lf 16443547813) (lf 16443547813)) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 1433773) (lf 109961632350236) (lf 1433773) (lf 1433773)) (node (lf 7583899665) (lf 1144050653250650190) (lf 7583899665) (lf 7583899665)) (node (lf 69826438324303) (lf 1062958371630317638) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 783713206178758790) (lf 14362001443) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023605) (lf 138550679928886) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769417) (lf 1130533258909286422) (lf 66526963769417) (lf 66526963769417)) (lf 9150688575524852891828)) (node (node (lf 253979) (lf 1080962877555081268) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 1144000075715428380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 6789032397843495747592) (lf 8523603999) (lf 8523603999)) (lf 16712081633)) (node (node (lf 8486322024707295297670) (lf 12214255632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125765) (lf 7896107282434980642868) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1062927585304739854) (lf 16040911047) (lf 16040911047)) (lf 3277113)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 810734797835190288) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 1008906378532208694) (lf 15772246155) (lf 15772246155)) (node (lf 136905372803273) (lf 8707908120375079010326) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490004101) (lf 89620666875920) (lf 13490004101) (lf 13490004101)) (node (lf 33538661720085) (lf 138549069316126) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 1044920334828765192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7584211049)) (node (node (lf 14161207443) (lf 1080949679992627228) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 139651399532616) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 1130533259983028262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440164409)) (node (node (lf 12819095703) (lf 131948912074816) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 819749695416352812) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 9002893888271801679880) (lf 1876131) (lf 1876131)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 98960341893136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464516) (lf 918844280381472840) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478765) (lf 8560262118987189125158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 136350381572112) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 11677466670) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130484879860072462) (lf 1761367) (lf 1761367)) (lf 16443662515)) (node (node (lf 954848892909928580) (lf 783720904101576748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107757) (lf 117661971955796) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 1130534361507938372) (lf 6510321749) (lf 6510321749)) (lf 2089211)) (node (node (lf 1400995) (lf 123158389325902) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 8265096202707324796972) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 8559955859918876213260) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 1080976068271767568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948873) (lf 1117004865827618892) (lf 7583948873) (lf 7583948873)) (node (lf 130307497500845) (lf 8707836088069808390212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828892453707908) (lf 524323) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1130531059751780372) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 134706483601589)) (node (node (lf 118209782145171) (lf 954858789453594670) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 139654083887216) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 1130534363923857512) (lf 16980353229) (lf 16980353229)) (lf 17114718431)) (node (node (lf 30239724199943) (lf 1144037461594194016) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964745) (lf 1116988373153202222) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 6789140487533087719438) (lf 7449944167) (lf 7449944167)) (lf 3375405))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 16107552940) (lf 123155772080156) (lf 16107552940) (lf 16107552940)) (node (lf 1728595) (lf 9372081019704308629600) (lf 1728595) (lf 1728595)) (node (lf 110621361578709332567834670) (lf 1044953868725452888) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 95668115988614) (lf 15033983072) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711622839) (lf 639040) (lf 16711622839) (lf 16711622839)) (node (lf 12691900403601495457864) (lf 1130494776941264932) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 66528440377399)) (node (node (lf 1269899) (lf 100066497396790) (lf 1269899) (lf 1269899)) (node (lf 175926223011896) (lf 9150593952646429409308) (lf 175926223011896) (lf 175926223011896)) (node (lf 17114587351) (lf 8707502788712033533960) (lf 17114587351) (lf 17114587351)) (lf 139654621692128)) (node (node (lf 1515687) (lf 638992) (lf 1515687) (lf 1515687)) (node (lf 119310502125705) (lf 9298059832039456702516) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 9002983966861419020308) (lf 1908841) (lf 1908841)) (lf 3522875)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 1134993975837704208) (lf 15772016811) (lf 15772016811)) (node (lf 5167996941) (lf 1144014369366589494) (lf 5167996941) (lf 5167996941)) (node (lf 9150666052579048063176) (lf 6789149506826970382372) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 95668450738192) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 11543248940) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307415701) (lf 1130537656016338952) (lf 119311307415701) (lf 119311307415701)) (lf 16175194349)) (node (node (lf 46731190509587) (lf 819744752982736926) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056371) (lf 123158993305676) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 1130511270958104632) (lf 2056413) (lf 2056413)) (lf 66527500640313)) (node (node (lf 15100797085) (lf 109956397858883) (lf 15100797085) (lf 15100797085)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 9002902895471056437256) (lf 1990891) (lf 1990891)) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 12684992653) (lf 1116991671687872528) (lf 12684992653) (lf 12684992653)) (node (lf 8707854107422429315212) (lf 1080973869248528456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 7969885253729721565240) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000834017453136196747268) (lf 10469531676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130504671069667342) (lf 65426915254295) (lf 65426915254295)) (lf 68727329415253)) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 139652204838996) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1130533262130511942) (lf 6241820749) (lf 6241820749)) (lf 14020088513050675347516)) (node (node (lf 10773348923200854310916) (lf 139648916504654) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 9371954890327439704108) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 6789140486433576091660) (lf 15906709733) (lf 15906709733)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 1117009263874179088) (lf 11745419407) (lf 11745419407)) (node (lf 7583948817) (lf 9371954907919625748556) (lf 7583948817) (lf 7583948817)) (node (lf 9298226494919463764140) (lf 1044942873609175108) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863553039) (lf 13423370312) (lf 43433863553039) (lf 43433863553039)) (node (lf 855785096552530070) (lf 12214337590) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 999917328870719638) (lf 137998642364436) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641074869)) (node (node (lf 118209782145159) (lf 1135002774548742190) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 8264916049926136627228) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 1130537662727225452) (lf 6510338127) (lf 6510338127)) (lf 17114833137)) (node (node (lf 10847144912192639614982) (lf 1135039058432458864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4899512329) (lf 9150593962542034059310) (lf 4899512329) (lf 4899512329)) (node (lf 7986864231) (lf 9002839848374808018958) (lf 7986864231) (lf 7986864231)) (lf 3408175))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 14295916691) (lf 138005084799003) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 1062977063327989864) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140973577) (lf 16644333688) (lf 1140973577) (lf 1140973577)) (node (lf 499755) (lf 16107044928) (lf 499755) (lf 499755)) (node (lf 123709622509769) (lf 1130512369127571492) (lf 123709622509769) (lf 123709622509769)) (lf 69826975260759)) (node (node (lf 10478164998020038606868) (lf 1008906383028650038) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 9150368773764572102686) (lf 680003) (lf 680003)) (node (lf 1585320401457348696) (lf 8559964864919107715080) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3219847)) (node (node (lf 1515685) (lf 16107044880) (lf 1515685) (lf 1515685)) (node (lf 128106595131529) (lf 900819985864589366) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040712) (lf 7305649325995941199894) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1135001672419213328) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315496973) (lf 9372026953419035902006) (lf 7315496973) (lf 7315496973)) (node (lf 16040960235) (lf 8560262117887677497380) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 109962102112272) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 116559775957036) (lf 134702322573461) (lf 134702322573461)) (node (lf 134705007206549) (lf 1130494775330652172) (lf 134705007206549) (lf 134705007206549)) (lf 1974511)) (node (node (lf 99516339626131) (lf 954852741804097566) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575925) (lf 139651667968076) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 1130533261190987832) (lf 2056415) (lf 2056415)) (lf 16712114361)) (node (node (lf 1835164) (lf 1135017065582231619) (lf 1835164) (lf 1835164)) (node (lf 1630279) (lf 9298059827641410191404) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 9002983960264349253640) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 1135007169977434128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989263) (lf 9298122893429356281928) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639757) (lf 8707908139066776682552) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95118293049477) (lf 11543273516) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424767508519) (lf 136351119769646) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 137998239711246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528305913909)) (node (node (lf 47832446984199) (lf 1008900885470511148) (lf 47832446984199) (lf 47832446984199)) (node (lf 1135011022027194524) (lf 138552827412566) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6241755165) (lf 1044953871208480856) (lf 6241755165) (lf 6241755165)) (lf 16980549869)) (node (node (lf 12148056197) (lf 1144030864524427348) (lf 12148056197) (lf 12148056197)) (node (lf 4899528773) (lf 8264961095818015064110) (lf 4899528773) (lf 4899528773)) (node (lf 16443613413) (lf 8560262104693537964044) (lf 16443613413) (lf 16443613413)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3277175) (lf 4764803079) (lf 4764803079)) (node (lf 96218744414351) (lf 1144050653250650128) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510190609) (lf 1117015860944044110) (lf 6510190609) (lf 6510190609)) (node (lf 62129856929839) (lf 8781623065464292442182) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81605370651179753903570950) (lf 639043) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1130511268676403222) (lf 53332287348809) (lf 53332287348809)) (lf 134705544077493)) (node (node (lf 963870385950048390) (lf 918833290969448500) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325167) (lf 819740899323330588) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 138004547944556) (lf 8523604055) (lf 8523604055)) (lf 17114734817)) (node (node (lf 15503646887) (lf 10603446288) (lf 15503646887) (lf 15503646887)) (node (lf 7047159881) (lf 9150404814656219037748) (lf 7047159881) (lf 7047159881)) (node (lf 7986798631) (lf 891790799464349710) (lf 7986798631) (lf 7986798631)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 1130485978969063432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9372026984762366017710)) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (node (lf 417835) (lf 112163608428616) (lf 417835) (lf 417835)) (node (lf 136904298930389) (lf 1130534359360454692) (lf 136904298930389) (lf 136904298930389)) (lf 65427854778423)) (node (node (lf 12684861589) (lf 1116992774085738550) (lf 12684861589) (lf 12684861589)) (node (lf 1728707) (lf 900806792127774750) (lf 1728707) (lf 1728707)) (node (lf 843877) (lf 8707601867903835865096) (lf 843877) (lf 843877)) (lf 3449251)) (node (node (lf 1515657) (lf 819740897712504848) (lf 1515657) (lf 1515657)) (node (lf 1044945627757707400) (lf 7822320307239519846454) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 7305739397988488773654) (lf 132506789404873) (lf 132506789404873)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 3154485291) (lf 1116978477548142608) (lf 3154485291) (lf 3154485291)) (node (lf 7181295691) (lf 9371846809433940754486) (lf 7181295691) (lf 7181295691)) (node (lf 136904835899593) (lf 9002902903167637831702) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1188989885118226438) (lf 1335312) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 31339638464533) (lf 123155906297886) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 1130512367248523272) (lf 64327403610133) (lf 64327403610133)) (lf 1974385)) (node (node (lf 12013707411) (lf 89620667285532) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 131954818023496) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130512369261789222) (lf 778333) (lf 778333)) (lf 66528440393785)) (node (node (lf 10551960982613777399830) (lf 116559171977280) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 783720898397323308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 7969876220142187741192) (lf 1892581) (lf 1892581)) (lf 3211529))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059428) (lf 1116988373152940048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 1144024264971190336) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224444023324234301610) (lf 7969822193439333613606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 24740957921293) (lf 117658683621392) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859460757) (lf 138550008840236) (lf 134702859460757) (lf 134702859460757)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986896947)) (node (node (lf 117110136348821) (lf 1134993975838007326) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 16643981390) (lf 4094074909) (lf 4094074909)) (node (lf 1663131) (lf 1130522266879852612) (lf 1663131) (lf 1663131)) (lf 1024123)) (node (node (lf 417827) (lf 1117004868713644108) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 1080958476085739564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 9003074032256896827400) (lf 7047258149) (lf 7047258149)) (lf 3473693))) (node (node (node (lf 13221568645) (lf 3244397) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 109956397858832) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583948877) (lf 9372081006510169096264) (lf 7583948877) (lf 7583948877)) (node (lf 132507057627309) (lf 8560181070686570725444) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918820095354028164) (lf 12080144436) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65425170161703) (lf 109963242962996) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441649815) (lf 1130511268542185492) (lf 119311441649815) (lf 119311441649815)) (lf 136905641320629)) (node (node (lf 10256777044239291965446) (lf 95668450885678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130537661385048152) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902529086)) (node (node (lf 125906229436549) (lf 1080987068958376032) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047028807) (lf 7896107279136445759534) (lf 7047028807) (lf 7047028807)) (node (lf 15369543845) (lf 7305586271203111387150) (lf 15369543845) (lf 15369543845)) (lf 3260711))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 16174669997) (lf 112160655638556) (lf 16174669997) (lf 16174669997)) (node (lf 7584096273) (lf 1144052852273938510) (lf 7584096273) (lf 7584096273)) (node (lf 69826438324271) (lf 1098987168649347142) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86871016292486) (lf 14362632278) (lf 86871016292486) (lf 86871016292486)) (node (lf 1405189058262908980) (lf 139650191573046) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 103972048137830297584173128) (lf 1130534358420930582) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 9298262528114529304756)) (node (node (lf 1286299) (lf 1080962874132160564) (lf 1286299) (lf 1286299)) (node (lf 1441187619047702584) (lf 8265096193911231774748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321431) (lf 7969624018563054534664) (lf 15101321431) (lf 15101321431)) (lf 139654890193136)) (node (node (lf 1368229) (lf 524304) (lf 1368229) (lf 1368229)) (node (lf 128106595147973) (lf 8265042163909842763828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8560036929110215540756) (lf 16040911015) (lf 16040911015)) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 819741997224149008) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 1080963973643878454) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16712081641) (lf 1044917584841736214) (lf 16712081641) (lf 16712081641))) (node (node (lf 109960357789828) (lf 85766403489808) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 1130531058946473992) (lf 134704470319301) (lf 134704470319301)) (lf 7584194665)) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 13690847308) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130534359494672422) (lf 1827037) (lf 1827037)) (lf 66528306077785)) (node (node (lf 12819095695) (lf 136350381572160) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 7969885227341442498568) (lf 1925351) (lf 1925351)) (lf 3195149))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125925) (lf 98961281417232) (lf 130303739125925) (lf 130303739125925)) (node (lf 990904631520952460) (lf 8855355999663247949896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727060930661) (lf 8707908129171172032550) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 80999653353768227677749252) (lf 138549404860432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9002857885867424759956) (lf 109962840309806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 1130485979371716622) (lf 48934106587207) (lf 48934106587207)) (lf 16309182643)) (node (node (lf 954862087519248530) (lf 810742501865848876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8389107741) (lf 123159530176596) (lf 8389107741) (lf 8389107741)) (node (lf 6510321741) (lf 138001863589956) (lf 6510321741) (lf 6510321741)) (lf 2056435)) (node (node (lf 1466531) (lf 131952334995534) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 8855446056262632734764) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 7305586270103599759372) (lf 7852564549) (lf 7852564549)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943849737030778894) (lf 131948912164880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302198289) (lf 8265096220299510841420) (lf 5302198289) (lf 5302198289)) (node (lf 139104127393965) (lf 9002983993249698086980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 1335360) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 131953475846196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917878962176150) (lf 1130533258775068692) (lf 999917878962176150) (lf 999917878962176150)) (lf 139104933028021)) (node (node (lf 100615985488007) (lf 1008901984982138926) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 138555109113976) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 1130537662458789992) (lf 14832738461) (lf 14832738461)) (lf 17114718399)) (node (node (lf 10846928735012479320070) (lf 1144037463741677664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259986953) (lf 1135002771931119662) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 7231952417295469838350) (lf 7986815079) (lf 7986815079)) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 137997836312584) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 1062968267234967640) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 783713206178758790) (lf 16107044899) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622837) (lf 14227767360) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509781) (lf 1130504672546062372) (lf 123709622509781) (lf 123709622509781)) (lf 69827109511255)) (node (node (lf 1286173) (lf 900819991971561526) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 9372080982320913285148) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 7969660047360073564168) (lf 14967038111) (lf 14967038111)) (lf 138555110064352)) (node (node (lf 1368201) (lf 14227767312) (lf 1368201) (lf 1368201)) (node (lf 128106595147913) (lf 9371846808334429126708) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642313) (lf 8707908119275567382548) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 900814488306286608) (lf 15771984011) (lf 15771984011)) (node (lf 7315497029) (lf 9298122883533751631926) (lf 7315497029) (lf 7315497029)) (node (lf 7449976939) (lf 828752499308953636) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 98966985670672) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771093) (lf 137997837058056) (lf 134704738771093) (lf 134704738771093)) (lf 16175194349)) (node (node (lf 46732801122323) (lf 89620801388574) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056363) (lf 131955086458956) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 1130512370469748792) (lf 1810587) (lf 1810587)) (lf 13872496543863466033208)) (node (node (lf 1294492) (lf 1008916278633300040) (lf 1294492) (lf 1294492)) (node (lf 8412634141899923931268) (lf 900814488709169196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 8560262102494514708488) (lf 1925315) (lf 1925315)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 15906349229) (lf 1135006070465789968) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472097415308) (lf 1135017065582280776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68726792429645) (lf 8781541992974418231352) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (lf 68727329415221)) (node (node (lf 47830836371475) (lf 94568939372588) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 123159664394326) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1130534361642156102) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675216444)) (node (node (lf 10773348927598900822020) (lf 1008922875703066708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 810743595673223214) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 7231952416195958210572) (lf 16443580645) (lf 16443580645)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3342709) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 1135023662652096528) (lf 16040452263) (lf 16040452263)) (node (lf 6510190665) (lf 1008922871206674510) (lf 6510190665) (lf 6510190665)) (node (lf 9298240007367613317292) (lf 1062957272118689860) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43433863536651) (lf 13691543628) (lf 43433863536651) (lf 43433863536651)) (node (lf 828762948696850582) (lf 109963377180726) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (lf 139104664461525)) (node (node (lf 819742003734659206) (lf 1144009973803499566) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 783712102304301084) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 129750291808283) (lf 8523620447) (lf 8523620447)) (lf 17114833121)) (node (node (lf 12282355879) (lf 1144050655733727352) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745221) (lf 7379517383576880857140) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 8707745986390446866446) (lf 7449927751) (lf 7449927751)) (lf 3457327))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130480481410842632) (lf 16309215443) (lf 16309215443)) (node (lf 140203773485231) (lf 1071986461606002796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 16643981379) (lf 1140957193) (lf 1140957193)) (node (lf 516139) (lf 16643981376) (lf 516139) (lf 516139)) (node (lf 136904298930391) (lf 1130522264732368932) (lf 136904298930391) (lf 136904298930391)) (lf 69826975260727)) (node (node (lf 10478164998020038606860) (lf 1008913531129298998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 9371729702649489375262) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 8707538817509052563464) (lf 1843423) (lf 1843423)) (lf 3260675)) (node (node (lf 1351817) (lf 16643981328) (lf 1351817) (lf 1351817)) (node (lf 128107668906121) (lf 1008906378532094006) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757368004680) (lf 7969732112650693017622) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 810743593928343568) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 972867687385071652) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 109955995164688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 117659287601196) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470204565) (lf 1130504670935449612) (lf 134704470204565) (lf 134704470204565)) (lf 16175177961)) (node (node (lf 117108525670547) (lf 1008895937332641822) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575917) (lf 14227767374) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1130534360702631992) (lf 1728715) (lf 1728715)) (lf 16712016089)) (node (node (lf 1335331) (lf 1144024264971190339) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 9371846803936382615596) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1144014369366392848) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 9371909869724328706120) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 8781695115361749106744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112710479093893) (lf 11677319203) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424767508503) (lf 138550143057966) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1130485979774369812) (lf 119311441748167) (lf 119311441748167)) (lf 68727329300565)) (node (node (lf 10256632915856606773254) (lf 1008913530458210348) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130531064315183192) (lf 8389369885) (lf 8389369885)) (lf 16980549853)) (node (node (lf 15369412773) (lf 1008923975214694486) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964805) (lf 9150404811357684154414) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 972854493245538316) (lf 15906676933) (lf 15906676933)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3342711) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 94568469331996) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583932433) (lf 1135030259721961550) (lf 7583932433) (lf 7583932433)) (node (lf 69826572574799) (lf 9002983994349209714758) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 81605370723237347941498886) (lf 1597518) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737953558581) (lf 123157516910646) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 1130512368188047382) (lf 66526963769431) (lf 66526963769431)) (lf 9298276040563618513108)) (node (node (lf 963870386419851398) (lf 954862087988478004) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325151) (lf 7527172387765978988572) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815)) (lf 16980582641)) (node (node (lf 15503515783) (lf 11543085072) (lf 15503515783) (lf 15503515783)) (node (lf 5973286921) (lf 900818886352961588) (lf 5973286921) (lf 5973286921)) (node (lf 6912794663) (lf 8560262105793049591822) (lf 6912794663) (lf 6912794663)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 112160789856286) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (lf 1080995317913796782)) (node (node (lf 3422724115) (lf 17046683715) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558540946620442) (lf 13422411848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136903762026697) (lf 1130537657895387172) (lf 136903762026697) (lf 136903762026697)) (lf 113038991888536552793096246)) (node (node (lf 12684861581) (lf 1135007172595253302) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 8855337962174994251806) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 7305658325498614562824) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 1908921) (lf 85766202163216) (lf 1908921) (lf 1908921)) (node (lf 8560262138234951729288) (lf 7896107283534492270646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915977) (lf 7969822184643240591382) (lf 136904835915977) (lf 136904835915977)) (lf 3195205))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 7181017131) (lf 1134992876326060048) (lf 7181017131) (lf 7181017131)) (node (lf 15772262603) (lf 8855355989767643299894) (lf 15772262603) (lf 15772262603)) (node (lf 16712016101) (lf 8560262110191096102934) (lf 16712016101) (lf 16712016101))) (node (node (lf 1188989885118226436) (lf 548880) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64325255864357) (lf 131951999451166) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 972862740790706184) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946281)) (node (node (lf 14161191059) (lf 85767142006812) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 136352864600136) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1130522264866586662) (lf 761883) (lf 761883)) (lf 66528440295513)) (node (node (lf 10551960982613777399822) (lf 123156241842240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 9297969755648862617644) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 8560172030501967134728) (lf 1925349) (lf 1925349)) (lf 3260681))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 1135002771930857488) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 123151745400896) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8707691956389057855526) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 123156241842192) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322458773) (lf 139649520484396) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 1130537656284774412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 111830139851395719213236274)) (node (node (lf 117110136283269) (lf 1144003926154002462) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 16912449614) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 1130531062973005892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1040507)) (node (node (lf 1351843) (lf 117658683621454) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1116987273641574444) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 1062924286769856520) (lf 7852630117) (lf 7852630117)) (lf 3490077))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 11142112669538808283150) (lf 1080973869248479248) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5302231057) (lf 1008918473160114252) (lf 5302231057) (lf 5302231057)) (node (lf 139104127590605) (lf 9002902928456405270596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 12215148598) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633159703) (lf 112162266251316) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 1130512368053829652) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 100615985488019) (lf 918829992434565166) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 136355548954736) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 138003205767256) (lf 16980353237) (lf 16980353237)) (lf 14093884496544902398014)) (node (node (lf 8412526040113556504708) (lf 1117015863829921888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 9371846805035894243374) (lf 4899528713) (lf 4899528713)) (node (lf 9003074085041038983332) (lf 7969669057857863204878) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 1974447) (lf 10469621788) (lf 1974447) (lf 1974447)) (node (lf 12396716473472877428808) (lf 8855446078252865290324) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 69826438291535) (lf 8707908156658962727000) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 95667109314694) (lf 15033720928) (lf 95667109314694) (lf 95667109314694)) (node (lf 12416639157) (lf 13422362688) (lf 12416639157) (lf 12416639157)) (node (lf 12691792317210438565960) (lf 1130537656955863062) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9298276040562678857908)) (node (node (lf 1302683) (lf 1116991674574110772) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 9371900838335818137628) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114603743) (lf 8707493781512778776584) (lf 17114603743) (lf 17114603743)) (lf 139654890193120)) (node (node (lf 12416508069) (lf 13422362640) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 8855337974269622157364) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 86865713807376) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 1116992771199713334) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 1062931983351250966) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 89620801110032) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 1130533257969762312) (lf 117112149942421) (lf 117112149942421)) (lf 1657386792662171752)) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 116561923440716) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1130537658029604902) (lf 1810643) (lf 1810643)) (lf 66528306077753)) (node (node (lf 14966841503) (lf 138549404860480) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 9150404810258172526636) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 8560181037701221892104) (lf 1990887) (lf 1990887)) (lf 3244301))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 954862082686615568) (lf 11611185293) (lf 11611185293)) (node (lf 1062962225558880396) (lf 9298077857433082495048) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930637) (lf 1062940779444273190) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000833945388945089052676) (lf 139648916504592) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9002839869819446395028) (lf 112161863598126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130493675953225742) (lf 65426915254343) (lf 65426915254343)) (lf 1126034063570387122)) (node (node (lf 954862087049461892) (lf 819749701120606252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 131955623329876) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 1130522267014070342) (lf 8389402717) (lf 8389402717)) (lf 2056427)) (node (node (lf 1351717) (lf 136350381572174) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 9150593961442522431532) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 7969669056758351577100) (lf 7852564517) (lf 7852564517)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 11745452199) (lf 136347495546896) (lf 11745452199) (lf 11745452199)) (node (lf 7584096335) (lf 8855446073854818779212) (lf 7584096335) (lf 7584096335)) (node (lf 9298240007368016167084) (lf 972885279571116100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603766799) (lf 548928) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010591510958326464662) (lf 136351522422836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 1130534358286712852) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641205973)) (node (node (lf 118208171532423) (lf 1080959579020197934) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 139654620758136) (lf 8523341871) (lf 8523341871)) (node (lf 16980353181) (lf 138004279509096) (lf 16980353181) (lf 16980353181)) (lf 1148555359906676926)) (node (node (lf 10847144912193109418018) (lf 1117024659922944112) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5973286981) (lf 8265096203806836424750) (lf 5973286981) (lf 5973286981)) (node (lf 7047274567) (lf 7305739393590442262542) (lf 7047274567) (lf 7047274567)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 136349911810076) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 138001057775643) (lf 14430150867) (lf 14430150867)) (node (lf 140203907735787) (lf 1071975466489725016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 16107462768) (lf 9346855575561) (lf 9346855575561)) (node (lf 136351858475188) (lf 14362001472) (lf 136351858475188) (lf 136351858475188)) (node (lf 119311441764553) (lf 1130511269615927332) (lf 119311441764553) (lf 119311441764553)) (lf 69827109511223)) (node (node (lf 33537050976269) (lf 100066497511478) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 7379472335485979164702) (lf 581699) (lf 581699)) (node (lf 17114587295) (lf 6124994647185017716744) (lf 17114587295) (lf 17114587295)) (lf 3187075)) (node (node (lf 1908903) (lf 14362001424) (lf 1908903) (lf 1908903)) (node (lf 128107668906181) (lf 1008905279020580916) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205487820872) (lf 8781695095570539806740) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 918828887084204048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167947789) (lf 8855446061760190873654) (lf 5167947789) (lf 5167947789)) (node (lf 7449960491) (lf 7969885242734605287460) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624254603) (lf 100066497314832) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 112161729380396) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206597) (lf 1130485979237498892) (lf 134705007206597) (lf 134705007206597)) (lf 16175194345)) (node (node (lf 46732801187861) (lf 918823944785068062) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150015983770) (lf 136353133035596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 1130522266074546232) (lf 1827027) (lf 1827027)) (lf 16712114409)) (node (node (lf 15033680028) (lf 1080973872671359048) (lf 15033680028) (lf 15033680028)) (node (lf 8412670170696942895236) (lf 7822320301741961707564) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 8707836055084459556872) (lf 1925283) (lf 1925283)) (lf 3424531))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884133) (lf 954863182198259728) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 1144024264971239496) (lf 7449731143) (lf 7449731143)) (node (lf 68726792233005) (lf 891813889208533048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 10603749406) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1130522263255973902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727597867093)) (node (node (lf 47830836371463) (lf 954857689941966892) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980091053) (lf 131955757547606) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1130537660177088582) (lf 6241820701) (lf 6241820701)) (lf 14020088513050138345532)) (node (node (lf 12148121765) (lf 1117009266760155220) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575395639430) (lf 819750793988456494) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 7969885229540465754124) (lf 15638241477) (lf 15638241477)) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3162487) (lf 1543577607) (lf 1543577607)) (node (lf 12819226767) (lf 1144030862041055248) (lf 12819226767) (lf 12819226767)) (node (lf 7583932489) (lf 1144030862041055310) (lf 7583932489) (lf 7583932489)) (node (lf 1957999) (lf 8560262136579375169606) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 13690830915) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096552431766) (lf 112162400469046) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287348821) (lf 1130494776001740822) (lf 53332287348821) (lf 53332287348821)) (lf 139104664461493)) (node (node (lf 963857191810515078) (lf 819754099167117364) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325175) (lf 7822203199355556839452) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 129752774918252) (lf 6510338079) (lf 6510338079)) (lf 17114800369)) (node (node (lf 15503581351) (lf 1144052854756982908) (lf 15503581351) (lf 15503581351)) (node (lf 48933166948361) (lf 819754093462863924) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 7969885230639977381902) (lf 7449927719) (lf 7449927719)) (lf 3506479))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 95668115193886) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 1099008059370274924) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1224988445433233416) (lf 16912769148) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516123) (lf 16912449600) (lf 516123) (lf 516123)) (node (lf 136903762043081) (lf 1130531060825522212) (lf 136903762043081) (lf 136903762043081)) (lf 69826975162455)) (node (node (lf 85837127663780156267462668) (lf 1080963977066709046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 1843421) (lf 6789140484234552836104) (lf 1843421) (lf 1843421)) (lf 3293443)) (node (node (lf 1908901) (lf 16912449552) (lf 1908901) (lf 1908901)) (node (lf 1044953874296258756) (lf 1144014369366474806) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282196226605860044872) (lf 738672810179985430) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 819750793317302288) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 9372062982216054931510) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 8707908128071660404772) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 112161125400592) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 123156845821996) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 1130512367516958732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1974509)) (node (node (lf 117110136283283) (lf 1008913529518686238) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575901) (lf 14362001486) (lf 4362575901) (lf 4362575901)) (node (lf 2056403) (lf 1130537659237564472) (lf 2056403) (lf 2056403)) (lf 16711884985)) (node (node (lf 303139) (lf 1008918477656555596) (lf 303139) (lf 303139)) (node (lf 47834057990151) (lf 8265060173910305767468) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 109955995140112) (lf 25841409253391) (lf 25841409253391)) (node (lf 52232104501263) (lf 9298239987019668127816) (lf 52232104501263) (lf 52232104501263)) (node (lf 130307900154029) (lf 8781713129760258621496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 11678277678) (lf 112711552835717) (lf 112711552835717)) (node (lf 30239992635415) (lf 139649654702126) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 1130493676355878932) (lf 119311441748119) (lf 119311441748119)) (lf 68727329169461)) (node (node (lf 10256777031044682629126) (lf 1080958479508570156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592311) (lf 131956428636256) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 1130533263338471512) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 15369281669) (lf 1117010366271782998) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 9371765740242601426990) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 8707908114877520871436) (lf 15906676901) (lf 15906676901)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 7584096329) (lf 1144037459110920270) (lf 7584096329) (lf 7584096329)) (node (lf 69826572574767) (lf 8781695123058330501190) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 96217938911371) (lf 14228414548) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524279136309) (lf 131953610063926) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882121) (lf 1130522263792844822) (lf 66526426882121) (lf 66526426882121)) (lf 9298276040563618513076)) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1144019320927797406) (lf 9298059818845317169180) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8523604047) (lf 138004682162286) (lf 8523604047) (lf 8523604047)) (lf 16980582625)) (node (node (lf 100617059360903) (lf 11677319184) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028745) (lf 900818886755680308) (lf 7047028745) (lf 7047028745)) (node (lf 16040927463) (lf 972855592757166094) (lf 16040927463) (lf 16040927463)) (lf 3506487))) (node (node (node (lf 1188959098322862084) (lf 3506559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8929043885775664726162) (lf 10603839518) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 1130494775062216712) (lf 46734814781461) (lf 46734814781461)) (lf 1144046262788374702)) (node (node (lf 5570207763) (lf 774708756574732316) (lf 5570207763) (lf 5570207763)) (node (lf 1564861) (lf 116561655005256) (lf 1564861) (lf 1564861)) (node (lf 136904298930377) (lf 137999716106276) (lf 136904298930377) (lf 136904298930377)) (lf 2039929)) (node (node (lf 8117414155484147122316) (lf 1144014371850010678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 9298059819944828796958) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827459) (lf 8707610875103090622472) (lf 827459) (lf 827459)) (lf 3514795)) (node (node (lf 1908873) (lf 900805692213133328) (lf 1908873) (lf 1908873)) (node (lf 1044953874296258696) (lf 8855337975369133785142) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016103) (lf 828744802727559190) (lf 16712016103) (lf 16712016103)) (lf 3293509))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 7181033515) (lf 783713199668314128) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 9371864823832450269238) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 9002983967960930648086) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 1597456) (lf 13490004103) (lf 13490004103)) (node (lf 64325255864341) (lf 136350046027806) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 1130522262853320712) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7584211053)) (node (node (lf 12013723795) (lf 1008895937198424092) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 138551887888456) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 1130531060959739942) (lf 778267) (lf 778267)) (lf 66528440295481)) (node (node (lf 10671546511) (lf 131952334995520) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 8707745983091911983112) (lf 1990885) (lf 1990885)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 819754091852234768) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 1144037459110920256) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 8707745999584586399782) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217707533) (lf 131952334995472) (lf 42334217707533) (lf 42334217707533)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834291348) (lf 137998105493516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16443662547)) (node (node (lf 810733704834072708) (lf 783720896249823267) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094009373) (lf 17046683726) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 1130533261996294212) (lf 1810525) (lf 1810525)) (lf 2072827)) (node (node (lf 1368227) (lf 123156241842254) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1135001672419491884) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 6789041407241773760524) (lf 7315693637) (lf 7315693637)) (lf 3522845))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594852390) (lf 1144024264971190288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510207049) (lf 1080976068271784012) (lf 6510207049) (lf 6510207049)) (node (lf 139104127590573) (lf 8560262135479863541828) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453707914) (lf 12214362166) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93696104730989123407855654) (lf 12080234548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917878962176198) (lf 1130522263658627092) (lf 999917878962176198) (lf 999917878962176198)) (lf 139104664576181)) (node (node (lf 118208171532435) (lf 95668451000366) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 138554572243056) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 1130533264412213352) (lf 14832803997) (lf 14832803997)) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 8265060175009817395246) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 675618017350172686) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 1974445) (lf 117658213859356) (lf 1974445) (lf 1974445)) (node (lf 12396644405983100600336) (lf 9150666047623862812768) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 69826438094895) (lf 8781695132953935151192) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 95668115988618) (lf 15033172035) (lf 95668115988618) (lf 95668115988618)) (node (lf 136901614297269) (lf 13690830912) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987498068) (lf 137998776582166) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 69827109511283)) (node (node (lf 1269907) (lf 1144013272338382900) (lf 1269907) (lf 1269907)) (node (lf 175926223028280) (lf 8855446047466539712540) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101321375) (lf 6789041405042750504968) (lf 15101321375) (lf 15101321375)) (lf 139654890127584)) (node (node (lf 15637733541) (lf 13690830864) (lf 15637733541) (lf 15637733541)) (node (lf 128107668906183) (lf 9150485879449511854132) (lf 128107668906183) (lf 128107668906183)) (node (lf 1071984270166769830) (lf 8707745989688981749780) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1116979577059786768) (lf 11745452171) (lf 11745452171)) (node (lf 5167996997) (lf 1135007169977630774) (lf 5167996997) (lf 5167996997)) (node (lf 16712016073) (lf 1098960780370280470) (lf 16712016073) (lf 16712016073))) (node (node (lf 1006739467) (lf 94568939094032) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704738771141) (lf 1130534357481406472) (lf 134704738771141) (lf 134704738771141)) (lf 132507192107241)) (node (node (lf 1220629) (lf 783715955963707422) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 117661435084876) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 137999850324006) (lf 1810635) (lf 1810635)) (lf 66528305946681)) (node (node (lf 8191210140077751713934) (lf 139648916504640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 1008900880973955116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 8707754990291166740488) (lf 1892515) (lf 1892515)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 1080962874132037648) (lf 15906218149) (lf 15906218149)) (node (lf 1062970472097464460) (lf 954873077803106376) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930605) (lf 882806689953775672) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017446539126980612) (lf 10940022812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 11677581358) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1130494775464869902) (lf 48934106488855) (lf 48934106488855)) (lf 2007157)) (node (node (lf 954862087519248516) (lf 94568939257900) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685058205) (lf 136353669906516) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 1130531063107223622) (lf 6510321693) (lf 6510321693)) (lf 2072701)) (node (node (lf 10773132750418740527108) (lf 138549404860494) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963880284776317062) (lf 9298167914032467279916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 675616917838544908) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (node (lf 16040452267) (lf 138546787237904) (lf 16040452267) (lf 16040452267)) (node (lf 6510206993) (lf 9150593979034708475980) (lf 6510206993) (lf 6510206993)) (node (lf 9298240007368015970476) (lf 8707908145663846449220) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 43432789811215) (lf 13422362691) (lf 43432789811215) (lf 43432789811215)) (node (lf 855785096552530086) (lf 139650057355316) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999917878962077846) (lf 1130537656821645332) (lf 999917878962077846) (lf 999917878962077846)) (lf 136905641205941)) (node (node (lf 118209782210711) (lf 1080959575597277230) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1130534364192292972) (lf 6510338135) (lf 6510338135)) (lf 17114833145)) (node (node (lf 10847144907794593103878) (lf 1117024657037197379) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 8855446057362144362542) (lf 7047028805) (lf 7047028805)) (node (lf 7047274535) (lf 8781478919489890746382) (lf 7047274535) (lf 7047274535)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 3691405331) (lf 138548935098396) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 138004682096667) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735783) (lf 1098997064253997144) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140973581) (lf 16107044931) (lf 1140973581) (lf 1140973581)) (node (lf 516157) (lf 15033172032) (lf 516157) (lf 516157)) (node (lf 136903762043093) (lf 891802896575283236) (lf 136903762043093) (lf 136903762043093)) (lf 66528440148023)) (node (node (lf 10478020865789331144716) (lf 963870386754863158) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 9150359766565317345310) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (lf 3195139)) (node (node (lf 12416508041) (lf 15033171984) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 1080962874132250676) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282196226605860044900) (lf 1062930883839623188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1008900880973791248) (lf 1417261) (lf 1417261)) (node (lf 6241755149) (lf 9371954895824997842998) (lf 6241755149) (lf 6241755149)) (node (lf 109412288176133265261412394) (lf 891802894092255268) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624270987) (lf 10939269136) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 11543363628) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1130493675819008012) (lf 121510330671253) (lf 121510330671253)) (lf 16175194345)) (node (node (lf 10182981059645083369476) (lf 89620801503262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130531062167699512) (lf 1827019) (lf 1827019)) (lf 16712114393)) (node (node (lf 1835166) (lf 1135017068199903304) (lf 1835166) (lf 1835166)) (node (lf 8412670172895966150788) (lf 8855337969871575646252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 8781623031379431981064) (lf 1990819) (lf 1990819)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1116992771199516688) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 9150548940839411433544) (lf 5302181903) (lf 5302181903)) (node (lf 110016382146554406048989228) (lf 972878682501349432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835723) (lf 11544059948) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772698647) (lf 131953073193006) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 1130531059349127182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 68727597867061)) (node (node (lf 47832447049751) (lf 963864889196724268) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091037) (lf 136353804124246) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 138001997807686) (lf 8389369933) (lf 8389369933)) (lf 114852565098911132447113276)) (node (node (lf 15369347237) (lf 1135023665269669972) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 7527091332868290822190) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 891789699952721932) (lf 15638241445) (lf 15638241445)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 16040452239) (lf 1135043453861691408) (lf 16040452239) (lf 16040452239)) (node (lf 7584096333) (lf 1080987063388209230) (lf 7584096333) (lf 7584096333)) (node (lf 69826572574827) (lf 8707836089169320017990) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81604190059559036492267526) (lf 1335374) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855784546461073558) (lf 12214452278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1130504671606538262) (lf 66526426882133) (lf 66526426882133)) (lf 139104664330421)) (node (node (lf 963870386419851410) (lf 900818892459933748) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819226783) (lf 7379517370382741323804) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 129750627434604) (lf 6376054863) (lf 6376054863)) (lf 17114800353)) (node (node (lf 12282290311) (lf 10469212176) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 7896026217641687826484) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 8560181040999756775438) (lf 7986798663) (lf 7986798663)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 10603724830) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130484879457419272) (lf 16309182611) (lf 16309182611)) (lf 1144046262788374758)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (node (lf 1007679) (lf 17046683712) (lf 1007679) (lf 1007679)) (node (lf 123709622493385) (lf 1130533259848810532) (lf 123709622493385) (lf 123709622493385)) (lf 69826975031351)) (node (node (lf 10537312397) (lf 1080963973643788342) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 9371765731446508404766) (lf 1663171) (lf 1663171)) (node (lf 1843417) (lf 7969732104954111623176) (lf 1843417) (lf 1843417)) (lf 3350935)) (node (node (lf 15637880997) (lf 17046683664) (lf 15637880997) (lf 15637880997)) (node (lf 972888033719779464) (lf 7527172402059630149686) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860028488) (lf 7305658333195195957270) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 954858784151683088) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 109956397858880) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1044925281423130660) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559947) (lf 10939383824) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 1130531059214909452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1974505)) (node (node (lf 99516339626117) (lf 1080953531370700830) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 15033172046) (lf 8389140541) (lf 8389140541)) (node (lf 1728667) (lf 138001058283576) (lf 1728667) (lf 1728667)) (lf 1121530463204868280)) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 98531217821735768226848834) (lf 954857684640317484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 1044909888260341768) (lf 7852597349) (lf 7852597349)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 116553870213136) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 9372026963314640552008) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091597) (lf 1062950675048923192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 11677491246) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633258023) (lf 100067638165556) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 1130494775867523092) (lf 122610110881991) (lf 122610110881991)) (lf 112434528969722038816768052)) (node (node (lf 10256777044239291965458) (lf 1135001675037114412) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4362592303) (lf 136354475212896) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130534362850115672) (lf 15101305037) (lf 15101305037)) (lf 2089087)) (node (node (lf 99517413499013) (lf 1135024764781297750) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 1144009971319963694) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 1062926485793112076) (lf 16443547845) (lf 16443547845)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 10469507100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510157841) (lf 1135043453861691470) (lf 6510157841) (lf 6510157841)) (node (lf 62129856700463) (lf 1044943973120802886) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911367) (lf 14227767363) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769429) (lf 1130531059885998102) (lf 66526963769429) (lf 66526963769429)) (lf 9298276040563618382004)) (node (node (lf 237595) (lf 1008905283517022260) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 8265060165114212745244) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 138005084815476) (lf 6375989279) (lf 6375989279)) (lf 16980517089)) (node (node (lf 127005875364007) (lf 12080021520) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 7822320306140008218676) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 8707908115977032499214) (lf 15638257863) (lf 15638257863)) (lf 3178809))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 1130504670667014152) (lf 64327403610181) (lf 64327403610181)) (lf 1144046262788341934)) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 1117015867454570708) (lf 1130504672680280102) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 66528440393833)) (node (node (lf 1302559) (lf 109955995164736) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 1116979577060179998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827427) (lf 7231952413996934955016) (lf 827427) (lf 827427)) (lf 3547567)) (node (node (lf 1044936279761125512) (lf 85767141687312) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1044953874296242312) (lf 9150485880549023481910) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15638257865) (lf 8707745990788493377558) (lf 15638257865) (lf 15638257865)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p25613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b6431882d0b01215643088549f6f126c14f86e09f6b02440724f59833e015c042c5d91eb1020e041800101093ece1f186109f630dac01783809f5f1a3c2ee867a9f5b12a47d5c2b302b10fb61b983ec9f53084418a4f519ea21fea7d3c02f08fd3e9624c873b0db53e8e0cf85d9058a07421f6c04d07d93e860cf85db03a10fb61f683949f3f201c7ca81ce9f3b05dc02280c88baf0db42eb84ad07453e6e07c813a907f20fc3e34f7f856e1c3414387df1efd3e66005801b0b7e123c1ca42318f020202113c231044e0c527cbc26516053e5640f87c49f2716742f944c1898212f42924f919e7617ca7c7c5f307423cee798883488ff0dac2d5847f070114561ba83e51e75133e13f86e0899b133428a84ce9dcf01dc7734f8d88da132a7c5c48107013cf62df848f1e793a361b98e8c9f130b147bf483f8fd620fc2f74f878bae12cc1d14f859ef201647c1c83d0f0f020416ac81f0f0d0b4e169830505a93e0601e8f669e4b06747924f7f833e2e123e0c19f057207447a785f48f231f0442b87909efb130c1d94f7b833e073c5198080970b173c03081d0875b0dd41d6486d833e03e415b81d102821e763e186e590921e72158c07107610ab615882ff0559056e18f831906362e120abc15b002e055a36fc101024d194e37285870dbd193e32985850c9d213629f8432814f1c8c29b80a71e3e18d4112886d0f9b21343e64f798b9a17ca7bbc5c303893dd624685249ee702440604f7186e6170c0e281190246009405a83969edf04040aa4c4588a2118c22d8c449d0f09243928e869edb1fac41f41b1833a00cc10f81b09ed7048c1554f69812203827b3c09101893d9639487270ec93d8e072820b012208e23f4c2fb0fee1fa23edc87910be1f6a7b0c7291d713d7e23786ac90a3218c4284f5d8122038a7adc1a9041600927a6c0591e993d6615c81d09eaf00642cc4f558bb60e861b683a09ea701340944a53834e178c2cc4a339d161e02516c7490cf91ae635c8a330d6a28b235cc6b70d72294a3d9c7b31ea3218c3c14f4f9d1620d2405cf3110153d361b683a11e9701fc7a4c8011e8f21843c04f17802e3c5a7a2c3dd0786320a7a1cd1d0506333a7a0c4871e7f21ac408c85f10213cf61b983ef1e77010c1ca4f3985f61fb443a87e29e6f0cfc1b04f35863e1cc21bfc36b06fd3cce1b6839e9e6321844004f2f833a06c2398c7230e613cb6034808a9e5727b44f0813713b13ca639183250e611a9e39586a69e4f0dac2d083cf06fd1a9e35385249e4b0a0c2d1803703653c8e2d083d30be51f7e17187bd10c21f7a064c1010251031e063800d01911dc63b885709e43150c1c1842a9e1705841a580d503091b4e19f8f0a8d8b1b4c36285989e3f0ca431a87348ee30d94097c825104e1fca095c12b001e04ba3b7c0090ee21dba78ec87310413c6e1ac874c9e3316d41c743b58b4606c2074ced50bca0dd4074814f0769125633d86190471122e24584950a493c5e00e80e29e2b09e418a4f138a8610ba788c6d10e3d3c3e13882ce9e1b01340964f0b863e0d92784c49b02593c1e43088349ddb058c7764f0582020562781c31b1cf51d36394874c8fc321243f04f0186e6069402780249dff11b4292479790c61e5a422c86110893bf677b88369df7170c02783928ffb207c3fe4ef9830e054c00e80e09def218c3d94ef5830e039a779c27f05d93bc62ef8eea8f77012c152812c8eef1ddc3dd409b82d2026a40bc849102d3bbe04b80e29ddb1494181817c875f0dd41d74eeb86ea0ec2773c3751dcd057600e815c9dd3186433b41e18e5207842f1874c9dcf17941d84ee5834e0782771c10102a53b8653b819114bd3b7e090811b00493b762c886dc9db7150c24f4ed986ea0ed276bc3750bca0ed276ac1a70bca07823c6c8570f193b4e133876a8f3321243cc484390ae210a40ac53f0855204e43187fa8f9721a43e547798ef2204a3eec815104e1f72768c7fd103e1ee2767c60f07fd3b3600380010b420dfc2f98ecb8ff6218c41b4ec982ca05a40714ec78d6e0c943994ec58c321932761c58d0b2219da760c5830b0a19da425c36910dd1dee3bd884a9d3f0c9c74f4ebf90e62192759c3231d653af616b8ebb861a097a75cc1a903560c5273dc7250cb639ea75bc4070a493ad639383350c961cf2747c7231d1d3ace391853b0d6e1cca758c7ef0f4321a43d04eaf9d2a0d82756c31f06362e62755c7ef0faf21a43eb4ea986ee0de42924ea789ae11ac2444ea5817a06fc11c4ea3821e1abc2504ea18c5e089274fc53b0c5e1cd274ec2711d352d7618f831d16b93a6e104832d06293a660af853b02e13a5e39182e10d6e0d843988e9590ce1fba749c2e115853a4619681b504713a3e29d87329d1b16fc1ca4e8b90c21ef233fc79305dd19f633e858b0cfd3a260678e7c81cf039c00a80e8905721fc3fac3610eff1dfc3fa476d8eda20ac2c04e878e8e21ec3e9c84d0fa51f3e43a87ce9d0b11b4250486790d2219a741c06701c539f63928e7c9d0305841a08365030a39fe3f687a990ea1ea273ec55f02c2196c1a78747030a21f643e87af904e1eba439c87510e539ee1a1855d0e8e1e961b2879390e621d43f6477d863a057c1b280a30fe605cc1b4c77d0f490d9e3d088690f250bbe1b482ef06cd39e60af852f063a05c273bc4050851) (q (ReplayFast.packedGroup 6 0x3cbc20682171f01419e0f58e2ca0cb07e40f98e3f1c421c442d185f2a0c7019c3448e7320c3095c7da505f808200fc01e8e211bde36fc01a87ff0eee3c940fc8e3ea0bb02247298e6b1bc201742d085cf03f238fc38890391f1617cc15b8def106e38344098ef7020207cc710901980760e040d9847b2031416e1db83e11ca61a247bd50598b9e073a219c0571fdd10b6216850f08653eae7458fbd1f4200747d54fbd8bb601947458fbd039d37d612e85e31dc937ce6f984af1be9415e0129055828a0382829c35305a13cce13f812a900b20147994fb780c63eda828c2110b31413e24d83969f1f17342d08f8e8c43188404982149c2f27ac26b89f29be3385c6f84ecb9d9617b2826cb4509b62cd2405c4131e4d119e78c880b08cd412e1aa8314900b205c4025049870604a2823c5e11db141160308fcc8f3b0b14258879ca08714f424f504189b627b281fc1330edd40f62b78ffea07714fc21450398b421c440e85037823a043278fc59f0e1a17ca01ac0351e3d16ae2d58380a06b12441ca50338b6a0e4a80fc043203d37d62598e1a9be737cc2568df4a06309cc08646958d2a1842817c543205b127c28d842a9c2f12bc2588e16a0370e4c1c885bf094117de2fb85790be9403624d8e8c9fe301ac1d747c18e0e1f027f3c89f088e22927ebc56d031d33c6203809a99df33bc67885249d7b0d4475e4f9f882a0dfa7cac4db15fd3e1e3d481829f0b17341d04f7b8b4217c27b8c5e107653c7e20a8f269d433a8478c4ef98fc20b8a763c0db0f22073a750c8090f8e073a74fc761160900263cc800890eb17941d948698bbe0eca3e0c5cf0f81218e02b8f7a90bf0f2c7c2485b834a3dc242cc0452035215e2e7900c8ba7174c7cf47df80ae1f7a053c329014d213e0368ef883c3069c0f0484986523a82420c3c71fe120ce15c885a9063015c7f3457f80c215fa417c0651f29209e1b68f86904b01947eb43b5833a0ed240fc7231e3d05c60af8170830305840c0418582c2061239bc7230e6d06be0ce81ae836706740d9417382be05ca0bac15f02e905be0af816e86fb0dac1be418382c2060a0e5c19f03950e8e1b683a2839f067c0e741cd833e07323a1c7250e851d163928744903b1c8c74f47f78e463b1a399c7230e651cd639187348e8f1c943a347a78fee1e9a3f5c82710491e263f587888eeb207c3ba40ff90be03fa3cac8690f291dce43487728d4b21d4352461790ea185a3f2c8750fc91f6643a87d89037212442c480d90ae20323c5c8630f151a9642786a48c2f210430b45819066160240cc8310b011f9e41785808a13207428447e5903214223cac81b0a110bee3f382fa8ee71f9417d40ff8f2a03fa004c77300111dd63ba8008a057164432650298bb60194813c43707413eee2f083ac887f017c21f4fa180ca3e827bbc3c91f750ac61ba82b09ebf06947bb4f558e563d7a0d8c5a903613c660328f549e17157c78546ad86e63c62086c1670219188e39586ac842b06a410a440b86ee102a0bec16302f907160d281c487230dcc1c8439786e60e5a23cc72d0c450ece1ba83b284fb06ac13e437986f211e20c7c165031d1cf6393873c9d1f0cac747439386e60e4a1c7c373071d3b5603b8ed49df70dcc77d4eb58a923ad2812c30d060e0b3a7c8c14f03a6039a1cfc5cd06da3e441cf502388da131a7c5c3d31f1507462e7819f20160742810c29906292e1634285ec8f3b01840cf81410f3a2e1280fc06b011540760358eeaa03705dc093801d01813c1e2f08eea8f7b17343de8f071ef13f062dd8fc09d3b0d4474e501984fe04b27d6c18701c11f1e3f587c690030d5c0cb47bd833e0db43de880103a23eb41d15017807e3cb280ac407085d404e00680e4a0233d3c2f8500f8ad23c6a7c5c0391e463b2c7c5500d8e0e0214805cf4f0be53cee79d85f0a01301dc775480f90d2203a7c5c36b0b423e2a803c02f010140160d381fea00705fc0cb50019d620d7a7dbc36d1f6d3ffe0bb81989eeb125c7ba4ffd865e06621c0c36b07013fee0cf81d09f9b067c2e78fcc9ff30cc418a4f9f833e10fc1218f9e9fef03b403f4ff58ea209a27f9c177024d3fc62cf870b1ef13fbe01580809f6f12bc1d14f478b7e3eda3c7cf470f1d3fb603b8ed69edb1e247b685f09fd73db43c44fe9946601f21f3c07507cd0ec61ba83b090db018443643b1876e0ec242dc0570bb21c0c42d4fe7850e1c0c3efc2b90fbe0212430c8610f1d211e42b884687db16d41f648538f8e1afc3f588529fcb061c0aa4fe38086022a1f6c49107d91f8e43a87e305f53f8630285989f67177c7d94fdf865a0aba7eec0bf02513f6e1978314887f174c21f83a09fb3164433d4fd7856e3e827eac03f0115216e04286a1094f1bec42d87c68947128c28684a69f9701947e5439586e60e527e9c5850cf53f4628d8517098d3f3e01e808a8f3721843cd415d82ba03822bfc57f0af23f3615b81d09f830dcc0248fc085370a6c14983149f97175c4038085833e02127e4c6130c6d050607c81409efb05dc0c943e78bbe0dd41f38f7c81c7061c0714f9586da0b147c38fa1100f3e544034fc7830e3d727e2c05701011fee3fd88631f871e0c0404fc1884e0e4a7dfc425083e14927d9c5b51f653ef611d80e4818705dc02280c29f7701642eb4fb98e721d8a42dc7eb10b5) (ReplayFast.packedGroup 6 0x17c6d2879181e6020a2fac02901e601fa2e9c43f00be36940018dbf0052015404087911c42017c6d28055087e000c6df8e73046239c42e4878305aa204c41e868920ea174c01a85f51cc2166c2cf8e531cea013c7ae8e3f0e2239ac82d848f07293d763c88f0183e2388276bc1f11c7d216e02783948f23017c6d28055087e000c6df8e73046239c436fc5a30ba700a42e480f30d1212067b6807e887f08c4738822980be0f746d24047897e12ec2924003846239c402f8da507ba017c6d2800300a6378402b8e2d00a209447da4003846239c40238e210b46000c73985c900be369404082d5107a1a242f8413d808a05dc7ce86df08f609fc2408380808f000c02f8da5008e37840298081008e08a46f04047808e0694001843f1cc20dd41188e7100be36940488071004a03dc7ae817f0f2202043c08e8b0f36174c2548147027a38323c8c05f1b4a015402b8e0d1c5a051c76b45d380e2039476c823b0bca174a114c05f1b4a014c1188e711ce61e0474581e31c5a036e1219058800710fc73082311ce239cc02f8da50002009c001802d005e00ac7108e531bde08a43c4885b1bc2078c716824301b61e4482c485b812201c4116880990b603023c4c05f1b4a03c48408de0845310fc7308001046239c4739843b1bc2024403880e5047608a441a8e8b20b20944716422980be36940158def005e394c0168e21087e39842e18e730876378404880711e02040c0728f5d06ae08c47388689004e17246ac8d550be217d42cf86fd1cea126c1528653038a0cd41148314887f017c6d280591ce608c473885c9087e009c0248047008a394c7108def0b421e247c185f08f13017c6d280590f120b547f74789846239c434185a10f8a1ee479383b51c7e085c13481e90476174e82c8e2c887f017c6d280591ce641ec6f085d3087e38b44048789210f020402f8da5005a42160f18e20a107126c73588411ce941ee02f8da520f600b40158e211bde42060bb822d1ee53cee2e48689086a3cea83dc2311ce2017c6d280591ce6172404087811e6210d41d05063809a40323dec05f1b4a0f6c1e887bd1cd53fa6142907a8f3316cc38a8610846339cc02f8da520e21e646df802903f607b471f8e2d0baa08c48318de101da090c7f481cea0ff01d47785063876e017c6d290791cc201c443484a907a20f6c7298e6b07da0f9c8318deea0f3017c1e28da4846339cc0f68e2d0baa07ec71f805f1b4a1e646df802920e2419c6f09079046141f62d7837ea0f33a2c0e78efd20f1419e2ea802901da419a83dc5ad03653e7e2d78f9ea0f308ec83bcef51c1941d601480f3086a3d32839c40508f141c602f8da500ae07b47164fad876e03123ccce7300be36940fa81fb03da388471f8e2d005a17547d683b707a20f141ed8e531cc239ac02485b507da0e541f38def08f6383407c82831dfa045c3cc87c29f5b39cc0f68e2d0baa017c6d2805703ea388401681fb1c7e41ac6f0809120e202043c08e8b1dfa38340368faca0e3017c6d2823b10c541be0c38f7ca0d7175402b80f120cf090c03f90659466073a82fc3e71cd541761f183929f7b404c0454f3b9e760e82793c039050606ca77ec061056e3fea56cc4c31fe1200e01d83bd03663bf47bc47ff84e20d4416847fd8a16132a3bbc5831dd51a5601d85af07e60a0c240c7ff0eee06ca1f9c48107010fbe22089e887d7019c7e741138bba1a52062c5af1e5e3b441c0405fa0ce031473583eb00be37bc0fe81f903e639c471f8e210b9e3c9477e9064818b0fac7de8de100ba067c02f8def0ffa0fbc1f483f31ca63984738836b00721684814880310263bdc7938035070210346df803d15b20314046876f022607cc7f1c1b31c412b6610b822d076a38823fec1f91c7e0fac7de8de100ba017c6f781fd03e639c471085cf1e4a168c01b87b10f723bdc74587fd106e2b642f88e5306fe3e3e22d89e495b33f8c7e680691c190fae1db81fd1ce20f0c1e78e61203e394a02fc05f1cc201ac1f58e6b07d23f523dec3ed1ca5017e0f58e2d00be3f540fc806903fa38fc1698e0d1ce20f0c15b8ad280bf0fac73583ef1ca60fcc7388fbd1bc2017c2e683b7086e0e8440188090f8e3bdc2d081f903e638fc7c78fa11c420b7401d81b287d700fc7de8de115b23834034810107d6398402f808b076e07f40f581f903e639c47168e3f1c421c442d187bc87d7134c0348fbd03d6022c1f58e2c95b3134c01f8fbd03d638b456c8e6100d6022c1f5c3b707ca0fac82e8e7095b307ac0fc84d302620e6426684af1c5a38fc16982b715b13ef60fe8e711f7a394c1e7905ea0c721b4706505f9f7a394c0fe8e7120be418a7dec1f31c4207f473885a320d607e471f81eb1c5a019c83783b707de0f947358e610e22419403281d1106a0adc7de8e0d003a1ef2837c04320db019c045506b8b9e419a831c067011607f40f58e711c5a418c83585cf1b7e00748368e6b20ca20dc4098034a0db019c1f48e61006a3ef43fc506ba0c636fc0f98e210066168c0f58e2d0b9e07e471f80350ffe204c3bb88371e4a06cc8328def04fe0a147358e75092604b2834c01d0259418e01e809120c607ac0f98e2d1c42173c8358e53079e41a2835c06720d60edc045506b8b46173c03385f1106a3ef473083e5011541a601d85a30be220dc4098ef706fe))) (q (ReplayFast.packedGroup 6 0x2bc73583ed1ce205b4710802d047a03fc120c05f01e2369211ec5a3005a173c02987830f023bdc74583b5036641647fd826d064208f412081af8fc61f24112416d887e38b4055804d015e39ac24880ad1b7e017c6d28de10b863e0c7fb8395081a39841db843701e240f423340af8156378402f8da502da39c407887bd015d05b602f8da51bc20f7c07880af815e3e92089ce75054a126c07dc1c5072e034e05f812a815f10fc716805f1b4a3784029878105aa3a2c41e80d31ce2173c1ef80af1ff611f407d8e3e81a71e1440b87811e6202ac026843f1c5a378400185dd0b6a1ef48148e6107c60e5423d83ad095213a437e8112815f0b5441e87811d1602b46df80ab009a10fc716805f1b4a378402980031aaa173c1ef90591ff617cc2f8823b01f61bf438586831c7e39d42df849b1e8e0e5c2c68591084a107c33c87490d4d02b6055804d087e38b46f0805f1b4a02bc73885cf01a6403473a859f015a39ac1ef870b1eda3fac2f940ad815e39c4055804d01a6403473a859f00be36946f080ed011e00a40298491072a0e442e1840d1c4202b43c180ff87ba01fa056c05f1b4a00a43c58ef7015a06cc0b58f3281a710fc716805f1b4a37841db8f6d0f023cc40698e6b07c240a473040d3887e38b402f8da5015e39c42e78de1076e3db43c08e8b00a63fec16a883d01f6034c71f40fd8b1a3f6207dc43f1c5a173c055804d056e1c4470685f30202168c2cf8e211cea0a9478440d3887e38b402f8da51bc2014c0578e710b9e3db43c08e8b1ff60acc16a883d015611f42f986fd0e160bb414f8e74815f378402f8da501da00a4055843f1c5a014c1f68e6b01a639842ed83c9015e3d2c81340af81560fb4735805f1b4a034c73083c9087e38b42ed836d0b6a3784076808f00520134087819f00a6354c6ab8393081a3db43c187810f161dbc7458f31015e02b40e78fa11f6e0e8c193823d048209bc25580ff05f5034e2da80ab07da000c2ee804d07c60e5424680d30a2e3bc41d680750995034e05585b5009a0f8c1ca849720ba027421740ab9bde017c6d280d31c7e10fc716802b1bc2014c07d85790afa03c403e87830f023bdc74581cf1ff608ec11e8241056a03641348217015606bc71040d98d32000a055c05f1b4a37bc015843f1c5a378402980f100fa1e1440b878110c23cc43c1878b033e354c6ab8217045a36fc04780af01561dbc20684150822105c0b680fd0222394c3f48efb0a120edc21c902901b239842ad855507c2139473541af850606ba07dcdef00be369421f8e2d00563784029800301e201f416a883d01f61a0c34b8e710b9e0f742f840fb81f639c402f8da51bde00ac21f8e2d01a638fc6f0805301e201f43c08e8b0f063bdc114823b039e072c15b8e0d0512176c1ed905f1cc10a260698e3f087e38b402f8da51bde00ac6f0805301e201f43c08e8b0f063bdc07d8e71045208ec0e582b71c1a3cc440990291cc20f9c73583f31ca60f8c51e81f505b63f8a114c26903ea085c7978e2081f7017c6d28def005610fc71680d31c7e378402980f100fa0b5441e87811d161e0c77b85cf1e4a0f7482c8ffb1c4217cc11d826905ba0b7c0da8a2881a737bc0fd8e7108fa07ec738843f1c5a378402f8da500a6034c73583df086600ac16a883d0b9e17cc37e8f010b9e1e047458ffb05661e0c77b8ef30365034e02f8da51bc203c426981fb1ce210fc71685cf00be369416c802b033e378402980030caa355c114807f0f061e0416a88130f2e3bdc745883d20b23fec11e824101a6398407d80f9057a103c72983e1051211f62d18f0085130b642f9828908fa0a2c780447d80be369401581b3022e388423d843d8b86216a144c4d300be36940158d531aae39d438985bf091e21741ca87e3009e388414481b2881f0dac2d0838106fe17cc242847d081e1c4c42e86170d4a1db207dcde103f639c402f8da50056014c21f8e2d045201fc3c08e8b20b2067c16c85cf09a63fec12080d31cc2000c2f08e0d00ea130c76c40d38056014c03f87811e621e0c1b68f4d074610f4069876f01f203f407d82c90fba12e280cc5af203140d6354827ca04f017c6d28053076e0f8c8138e60a0132c842208b3c9fef0f8481a4fa580be020c6d24f838b86013c1cb4f5d8fde0d8a240c5cd079600b42d18480887f10fc0f68e70887f000c2f18de100be369421f8f5d076e0f2c8048e609ebb017c6d28053210d39ce0168080887f42143c18ef70006094c2f1805f1b4a00b42d181b304fe07a471f8fe91e4a39d46f782311cc201dc1d880030d32000c129805f1b4a178c2d1802d0f063bdc0d9827f03d238fc7f48e751e4a37bc1188e6100ee1e1440b843e8e77124c38b86530e76149402386a7020a0de221fc0031db23bac33d867d095216442c2861f087e174c73584e908f61b843a786e28ba7124c27a86e0887f35646aa86fd0e223e940238e6a84630b5441e800300be36941e585cd1ef217c437e87110d0639ac33d849301d316442c286e08007000c2e98e0d046238b4039805f1b4a014c02c8de11cc20944074423180be369402b800380be369473982311ce2000c6df843f1eba1b7c7104f6d8052014c7fb4f5d8ba6383402f8da51ce6078c7168057087e000c6df90671bc23d743c08e8b046239c482c823b1de93d7621f80031b7e) (q (ReplayFast.packedGroup 6 0xe4a208c65b0e8d103e375874487e706d415443ed88da13221f3c6af05550ec608782ac86db1ad435b8bde85f70d3c3a282b590fa061214ec6670e8d05d604e8174848314cc35a8732847b15740f3421d8d6a3a3a10ccebf0e6507de37b874483cf0d240f2c6ed0e8903ee1908531015204540ba40f78926194a075c075075d036606c80eb00ca018c6b640eb81b235ec0308d6e81b3015402b80591bed034e02b83c90bb602047a483a2815727a44ee80d513b1017e01d8fe91da211fa001c0d3000607ec71f4003815603dc0f2800301f603ac06985dd00be369404087831dee3fa473a80d90f3102ae00180ab01f605b483c8e6081ef000c05580fb02da398402f8da5078a034c71081f71c7e017c6d28003015603ec0b68e6103ce38b42ed81e501d60874431878104763a2c79880f681f70edc075805f1b4a03ec04081e581a6017c6d2802d03ea388209dc5db039d044e37086db04e23fe207dc7811e623a2c06980fb07c639841db80eb0156000c0f6825703f638b471f85db01ef20947d083a301ee383207dc0d30c1a183c30383b700061774055805f1b4a394c017825703f607d471f8e210b5e19ec2c880fb0f06204c77b83811fd206cc23d84cf1ce903ee075821c81ef0acc254815c81d741c4069c05f1b4a086471080d300ae044a069c2191c4203ac7308e710006178405580710762017c6d280d31bde00ac10e87811d16095c0f881e31c7e38b47e6907681a703ac73080030bc202ac03883b100be369407b8dbf00521e1c73880fb1ca616840758e6101a6000c2f080ab00e20ec410c8e21107a17cc2e7811383c638b207dc05f1b4a03ac73080d301ee36fc01482191c42012c73880030bc202ac03883b11ab23554120807f0f020b54745883d0bee1a0c12b81f103c619ec5168e3f1c5a187c7e68f751c1a3e0c064854b085d03de00180ab00e24182069c2191c42012c05580eb1cc201c400185e11db205b47388d591aaa03dc71f87110e1a39ac73a83e1097e13b42e082a50f76174c39d801d0b22102c069842c81ef086478040eb80be36940758027005e00ac0148e531bde36fc07b8e7100be36941e580eb004e00ac6f780291b7e0864710883d05aa1e2404140f7843238842e1805f1b4a39c41e585cd01ee0a7407d8491210503de10c8e210b8639c471f8f1f0225034e06981c481d7017c6d28e71079617341b682191c4202ac001821d0f061e0416a8e8b1e621e6c41e83a3047a3edc735813b20b238b4037825d03ca092c71f82b31e3e39d405580eb02fe03da075c8bb01d629d4046903e82770864710805f1b4a39c41e5821d0f0208f474580ab000604ec159824b1c5a209476b424b80de37d209dc2191c42017c6d28e71079608743c08f310b9a08f47db8e6b1d160e8c1d082d5107a1e6c3c1836d0156000c32a8fa11c5a01bc0f28e3f1e3e39d412580f79f3604ec6f780f709261eea125c23b019605fc7858133069603ac3d6808d0fa61dbc0d0824a847b39c42e6805f1b4a0f2c10e87811e620e8c2548e8b0156383411e8e2d1f424164159823b02bb061c036815c847b02ac036805f1b4a39c41e5821d0f02173479883a30952000c6fa825d047a007482a423d815608c60368fe4843b017c0408da4843339c405580cb0006195402f8da51aa6355c016821d1cc201641e5821900de38b404085a3005a1e0c3c08ef71d160ed40d990590642080c0e5421980be3694738821d1cc20f2c11e8dbf046238b413782188463017c6d283cb0156000c2f1825d03d238fc3c8805f1b4a168c01687831dee06cc7f48f2504fe39d41188dee847b02ac8308002843b02ac0018071047a000c2f080ab00e20ec402f8da5043a09be3dc82d50f21087600180ab0bc201c41d8805f1b4a0864716821d0f0a1e4210ec0ab000601c46fa82b304ae178476c84a900be36947c880e70dca38340bf805502850866738805f1b4a00b41da8219043a085c2d181b3000602ac12b80cb0caa354c6ab85cf03963a2c41a85f10d0609a20e5c5cf00ae41647fd826d068a072a120c0ab00e2000c02f8da501e608f68308dbe84530d1410181cb8ee61f44124416d80e23c1a057c02f0ff611fa056c4850b5502ae0e580af00be36946f08053015a394c017816d00fe0b5441e87811d1610fc71682291ff60acc11e8e710b4217cc37e82ed039602bc02f8da51bc2014c0568e53005e05b403f87831dee02ac13f829d1fc508f60fd81ca8453072c21f8e2d0b9e07ec73841cb815e017c6d28de100a602b4729802f02da01fc3c08e8b0f063bdc21f8e2d000608a41598ffb039615e42e78240845302bc02f8da51bc2014c0568e53005e05b403f8783102602ac13782290af20e041bf847b1f3a10546df422984de02ac0808e3f015e017c6d28de100a602b4729802f02da01fc16a883d0f023a2c3c18ef7087e38b400181cf04760ad4730807502b2130c73582891ce208f411442b5815e017c6d28de100a602b4729802f02da01fc3c0843f1c5a3cc481442898b9e1c44791426f9c7e02bc02f8da51bc2014c0568e53005e05b403f87811d161e0c77b843f1c5a000c70682b71f9a15fc0e582419ce208ec114c697045108f60568e530b5e168471081f51ce105b61208de0815f017c6d280ad07a2394a056c0ab087e38b402f8da51bc2014c6a98d57015a) (ReplayFast.packedGroup 6 0x26a482e891c8cdb09cc0124621865a3a6c75c82750b310a461488aee8a47150c1c1904f09390af6785834b0d2d091612282bd0301045e194853b022e40e2148cac921121a7414845138a9605f21c4c6af055d0a4618f8b431592422413382d904ca0b941758b9d06be1fbc3d0886707120a442918383085a02747ce8a6885230a441bbcb51032e15b43a64215880a101c10a42918712152c1bb832f0a261834394866d0cde18841488b5186b6065a148ceb905220c521c4c31f05b20b945ce835f0fde1e841758bad07122d445af903917150e2630681970ada0d6c3a681630e5219b433783888a472ea481c8b628a27144c2918e53085d2da602483fe96c72da47d28b6297733ae4828831496eb0d0419e8b748c43188410a8099813210ba148c295052209d481a859887130cbc75c81230a8e05f47548621062a0a4413a83890b312e7619f8bb897170c7c5c58b9d067a2d447ae4bad9752029c1778c4f18961fbc4338fa497530c7c5d68b8b17520cf47578fa4a13740e484cceb105dd2d4643387a10ba63e445a84bb9867a2ee284bc27506291716066818487130e2436c85c4a01b4034157509590861ed2849c3151d7208342cc50919dae03927b1cf63212201c41fe509180ce3d8a847c049072d42360338f6ca1170ffc1fa806b1db12d9e62680bf16cd0b2609882c8a1130bac3b55087870610a2842c0cf0abe061281fc543207d420e32a90818ada0d6c3a6507d824605f283dc31f20f32cf43528b10a0ef19d42cc5075841a41ca813c4fb204d41c619e8eaea0cf156c0c2505f8f520d040c2505d819e3a0282dc67320e5029e18f85d3014e21c417990598efe0d9282ac3530629414e09b855b0305413e28d8428a07f066481ec32d024602fc0be46a58c5a1a9281cc53b0f5940d61c285c4a04f0e0c2515019903a14ec42587aca02316640ef82cea01b0c3411c500b852e08e27edcfdb03313fe612487cf0fd93fde13890529f73152c3de4809809e20226b7c3bd1add201e2ed88069e770f0c79d4e2d80ba38b27cfc69d1f7138362e78e0c9aab0f246aa48038b5e200a7cac3d3207112e61a684b8970b17245c24f478b3e3d1a3eac55d0fa92f7e0158bde85f7158417d43f3865a0fca219c3df0865036e02b80da917700cc7cf40c580760312270c4e11f290c9e19388ba9fb315847ec41f7869207da7cec32b1f393e9e01d907c8277019409d44cf8a66133a056c3d51f4d00e601c80ac904f01347fb406380c6209a74bc31f1d2d3ca67578f2882070a640814f4b8b7e3d2a43ac07710e93d7e0278f5e9fd70d3c3d48561030604c426548bb8a7222ea7f2c12102f93f8e3bf86d29fb30d3c3a243e7865614ec3d0886702e20f9c74741f78ab207da7ebc31b06bd3f3629a87ac9f5f15843d4887303060aec3a24f918a723e42018c5530ae10026047803100113c762b88f1d0e893e9618f82409f3b14ec0b94dc5895a37127bac04d1eea12327cdc56f032d3e4605281729edb0d6c7eb4423883a108c2924d6d8b7235b26b7c02f0b421734040885f0f061e044098f310702135c6b74103820640d27abc05720b13d364098ef720313d2e026904e970b16745c24efd80d23c12403cfb7100e3bf27a4c5e10ced3d1e2e586ff0be53cee0328f3a9e67002c7754f2783e20aaa791c38307fd3c2680881ce9e03402c0e74ef3856e074276ac2d11da93a860328ea09dbb00ec2d78f2e9daf006c7ab47879d8e1e1c3dc4ea18bb63a82763c5af1e4d39d64ef811513ad39c62d0837e8283016c0a0459382ce05a42c98595004939ae01f81289cc3095c0734e538a46058c2898169018e030471fc049085138b612185d508763b1a710c561030938362ce85f09bef14ec19587349beb39fc1b146df87ba1b7a6f7c7cd0fe137860b181650325045e3d388710e690026004811681a712bc0694dbf8c323eba4feca4113fa02a45094da585062b0a0cac16302ca06526bdcedd0c991fee02587fa890301642404d6f80b20e8a6b6c61914a535661b9837507f5355e2e587050be5355602c80809aa7162c328426f84de06c25efc05500f928f620d83d706fd28b602a814094530d041b148bb815205ca42ec56b029e132a42dc72d0c3e149240fc147029a00922fcc63f0a9211b427683830bf2127473b86c490231334268846d0a011fee152879686ef0dcc1bb84288fd3154c0f28f1d0ae11f5610180d10fa91f762c685830dc11f6e1ff83f70bbe3b623eac34d0cce3a1a3e8c52f0f5907961a481e48f7b05f4831842c8bf317e41d283f48f5f02ec0be45178a36145c26547ad864e028c0b9479b86b61da232dc31b0cb51e5e2e081c48f1711ac3f2478983a60b4a3c2c66704911dbe1b0876d8f261d123a4c1ad04411cee29687f68e6f080c053471388ea0432385c65d0c2f0d3c2b0874687cf043c1f340fb864e03ec35e87a710e2185a352c5370e691a5e12487af0fa907962a981e48cb7080c11246178c6a14dc39b45d38a6e207a2d5c5650e9915fe1a1840f8ab2103a2bec6af1d1d15e61a187448823157420844e590e20872267c3250d7a1cca25fc1b5054d12e632e8746895709c415544978a2e10ba243c8110802121c1bd842a891b16ec1ca44859d5e1cca23ec13105a5119e0eb82cc887f3a5439a44398942109628d842e882f1f6c3a244158b7e)))) (q (q (ReplayFast.packedGroup 6 0x2e3e55a8b8f18d2044c6b38bae971f2e3c5a14bb186a642924cfc99d133e00925c7cab521622e3a4b9c6d112e52e86368854721192e3e55a811317620d345d08b8e984b309461350b5854e170415550b386a60b3a111c353044542c63ea8b1ea15f01d40ac4c4f865e02740bb8c4e984b1f546124ba18da62e843f6446786a6119a82ac27120a9088e1548315035a0804111508d82464232856c329048142ae2a4863f0e79312e0a78c4aa1530d0c1b250a184060882846c4ef1d092fce13582710fc60d145f950799d2a3a3a3c2c34d01a21e1282cc2712149104e2098fa69d53044c54e4e918ad6053c0c74d678faa316a5d0c873053a2e8260bc345069a305a5c5c65f05792d9e5c5903881eb028c07a42958a3a144424f424b81e6359a089c24b02263ad458881e1888a2c7a089c26104961b5436386d70d9606642a681630e4e0cb414a864b017e144c0cb82671d220a7c14c811f02321da43cd81a90ada3aa408981e120b10a5612581990a9a058c393832d16ce0a7c14a817d032e41e41ad8226a0f3099c12586cb0ed12d9e12586d50d8e1b5c365819902c606d4393832d16ce09c415387bd0232065c474811386a6119c7ad811296cf092c39c824b0d96099c0cc854d02c61c9c3b4819716ce15b47544b678d961da436a86c702c605ac0da8727065a065c3cd856d03c23ae482c830d16ce08e282cc56d06b6058c0da832d054e1ef418a820d023216647ad8c1503fe41462ee874ca07b0c748284fdb8cfa179a7c8c32b1f21319e1958e988497092c5774c6588e6094e361825298b30d3c2b08fdb0c2d312e13882cc982b01a48464c09865642825cec09d1739142e195853b0a152f460348152979f151c81e44e586563a643d384e486cf0de429240f59f3a0d9c07a41378ab60d3c0fb81371fb52f361a58620978f0a5c18a4b9d86d23e723dec32d037e047c153474380d2056209ec03b0279188632e85c510fa185a233c14b08cd092e1258b408a4f0d64310437789061cca163d05910e1092e130831f04ce0664196824b06860d943f687ef10e6219c3de82d9036a0bac17282c71cf61a941bb852718110dde1bb8bd1178e3e9481e8bcc8a4f19743a186ed18b10b1e3ec887306860c7c3918bcf18ce305429381e70dda048c28185070e861ccc16386af0fc609ac1574b758ab212e23dec19904ce0c7c125834306ca1fbc43381b520f1149e6338fa518c9092e0cc832d04fe092c0da8b9d04e20b941f982a702460c7c5ba86af0e661cc429385370a66189462580bf0f792e760da8267063e06645ce90a905b20d943f7886720f142a65ce8267063e0d7c3f78867033242ac17590a8a1572e74133831f06be1fbc43381b5033241e683c80bf0a9640f459585330e6a1ccc31286af0d2f1a5c74850a9863e2cfc83c8fa50a9640f459550a786ae3a6a852c14f05a1428e3f68873214541f62a3907ca1470a7458f4c5784e2070474e872b18ad428674c8e8f0713043c1c4509f829a133221cc543087142762b6835b03c142263f786d29e270c7c3994c5784e23a741a8872d2021313e62782208ceb19d478d46218cea19cc310465b8cb60c6c3e58f1296cf31145b3844518ad421e5af8f90859309ac164507b83720a9a0f0c1e12101419e18e8f90a0a314d40b9429d8aba0a7281ac1d3059d3ff61a090849fbb0e9c2664fdb90fa060a7e9c43d1ed7143428d84309ebb1a7c38f450b8e6a212c7ce44978a16125a106c72d041a0c520e0c32d03821b3c154424582c21ea43e782450fc50dde2a5854706ed17162b085c48a2702fc2894f138fde0d924e0c55b13810be604e8f12858f0be411f82c69dfb0d2c0c24e5382ce09cc74d4d6d8a760cac5c5817084b7037c12d4d59823e1eba627c1ad054d3136066834b20cd2eb603780e49717212c74747cd8cb61e8e3e687a28497065c5a18b8b04952eae357873297531a7411c4b8b8d3242025bac8710efe1b4c55a4b638232047c012457d90ce15f25afceb106c92d462a19086938739fc1b249c18bc60d924d4c383085925ce1978f6a8bc739fc0c2424b84961daa1bbcc4f1f4a312a125cb4304960dda127c1230331092e127824b0b27160c7e9424b96862b24148824f0b2609a20f0c24b03c201cc0c745938e961ca42c9860f063e2cf45ce83650fde219c4b9832d0e3e13ec0da83f30d2e0ab4139907b135208e431285e30e6926a60228fdc92e71abc36887330bc714cc2288c528b270cb413882d1059e01cc0da83f30c1e0a9c36187170b2607ac6ac45938bc6069c6b68599041a0c5411c80450b25093e127837716851a5e18683010551096e06e8024849f093c3b5425384ea188a127cb4315920a443398261063e093c312864d0b7216f42d882ad0e3e13d427d825b04ae094c0ff8efd1eda2dd41b287ef10ce19be39a85331655096e1388ffd0551093e564869713822d0c56482910ce619d413083590e522cf412d89730c1e1c7c27a8de11352095c1278fdb04ea09cc76b859902b23db43374973863e1abc361893b0c5e378439889a910e216643bf8973067a0d9249dc9391276166212dc35904e20b3c12d87291bc23f6a4e0c6030d9e06ec81a49a992723ae480c832f120d24764e089c30b311a5e1308c45189a029c5d5466f923a19bc2af89a8846f0cb4091854702fa08dc156466f863e) (q (ReplayFast.packedGroup 6 0x34d47bf8cc48d670ae4393886d18262f5c37d86b3199d38b60478e2ca29b170c413514b898603aa382c7050e22347a8a4c2cf109d451e27a84c6a28b344c0328cfe95b31c1c3828d1487d30fa456c51438e5a1cac0d283730b8616628a0c5cd0b9e340a89fcd2f1a4a0efc645513d8b420ef47bc513b8b9e17ca89cc6870c26087c31b4f098b9e3c22895c3430a5a44aa89bc4df0a5200c2293c7290a4d44d616f90a48b4f00bc2d38380a2670cb474d820d0cf54186202842e9cf301b48304281805a01fa114c321050210d41144b5f96be39e23b6c3430ab21db488651318f42319a615d0851641292628d850f0939114e6158a4508a62922615c45f08b230aa897c5430939290622e846314813bfe00b8efe9e530c643178f28a25b15040be4e858a7a13ac742500d865a06d480650b7a16e0bba895c31f00623c74411882910ce1dfc789870306c544a618f862f087e19ba893c6cb222944962ef83aca24718e48395121869e103a82dc54f09b615c26b7c0591add3e7e38c8f9e9aab00b46aa44778422416a14ec34d053909ee13d84769f5701b47d5505780da415a5dac3491769288618e8a20977b0d0c19f833d1779447e6c183cf1b25447683182a6a2370ca43995001803a04a2510d00102e50aae24782aa940f28845034efd819a3bf288cc0150016030288bc5e50b31423e213908ea217442c4f24479842611e288ac3310e79444e2a98578a2230414094510f8a9a1cf283ec32f20f940de23890368d9309d4364505582ca4152886c31f2151442e26c89ec95f3116422f8af8a21316d41ca441785d61d92165c417059544161a182c69c4737ec71b82c51c453c762a98f1c88531524214427384e64412883c719055d4416188827506cd440e2a58428a00b0694802503784e640da6a9c5831aa53d561a08364944328741a38a208d931b247aa5041a08227ca849c32d2125423e2dd908e966f0c1417e82ae8bc70d042f14b29966e136c26f8b28a0971ca4138904a966f2cdc26a8b2ea2030c3418082aea1ff15bc0cc50fd86360c7c49f466d865e058c75c866d062943ee74a82eea1f316342c186da858f0c7c1638f12a1ef3e9418f8eaea1eb219c2e950f395d6137c57944e189c22cdc26c8b04a1e327cc16f89e094330c6c18f8a18a0f71b0483d50ef864e3ac43374ec58b623b12876c31f1d01435e2e086dc8f0f00bc3c34021a1ae00842cc50eb8b32004c0e250bb801a42ea010ced70042038212cc25905ad144e19985129fcb151c19980b91fc917161a685c4a1d315ac7c6428f86320a3a873c62f1d2d314e2678c52a1cb0c7c39a50e388e6131a086c475021a0c442925069801a41a2870c0b902f940d61a89034a1bf141439a50dd8d4e1b8a86dc3350629436617482cea1af007c00c80e0a1ab007400b80e4a1a7161436e50d18a86149420f84a4a0a70cac82950cf8cf64202866c279059d0a36136828c90570d0c415447788ee188a3fac7f50e8d432e18e8e7aa193163c2ca86769e4713ec79150c78632430a0a1c2670ed104fe18e8364800b050c002813ea10f0c7484350c58646212c2674e9986ca3ac419147f5865621dc43f8e990fe942de85b87eca1870d0c1708362a1831fb4439840ea17f0d543a650bd8bbe166285dc00b01c93a461a98e90a173074c75e4e9986563a62812c25704d135ee2dc8d7a849b093481250b78f52359a858c7a710e23aca191c3230a6a04540b850a5867a0d8a829cf9110961a921a3c34720a5428e2c186dca12f0d242084e998f42219c74c82871d1d42362d986dca1130c7c83cd07906bd41ee3668598a0ef0d0c2084f279e4e0aba7facc1503fd19ce33990769f5f21cc2bc4225863608927d4c33d0dda15743b682ee9dff002c0944ea98556012c1544e218ac20d3c0c1454586621b5c2a2873c9bdf0d3c7d74d67869e3882092c38d024a3b6a6acc3b71f4d31a67588fd698bb074c78740998132099458f8451167931461d283fc989f083c05a8cf0984f086c39843b18d5e0ec2612c3430aba0d8c3c981e6982f13b42368bf387063b6a5d7c5b90c99070e08f81c3055920ae4158746856b185c1a7856105692eae2de864c8d8709c436786c320210b063968fa8852311b42768543070612720a5c58b0c9905160a581450049088e1a485611fb20b040c142218e56425a089c5431dfd026608980991fea088204ccb410132088439f827f0522088a4e5cc1501151f262a5832f1ab1088e580844b163d08860898ab5153a42c45a14099822608847fa8197033208842a68727065e058c55a8ea90f92026439e862515de0cfc18d866f1bde088a04cc19902c60cbc1108727032e1f241a98eb904e20c5455a854d1d52080c39c8c25067e0c6c33787ef0f96313c0be811f0232119c8588c5d13961114012809918a12e3e23a852492e70cbc08f907a8f932d0c55a8ea9182e1f24851866e8f933094754422384e2088a337c31b06c908865a0819904422ad4754876b167a18bc19482030e460cbc337907d12e62e3c04e8735109214143e487cb21122fca337c221156a3aa459e862f065219bc5c7c8710efe1b4c577422196822ad45c781990eaa3aa410183290e460cbc5d7907d0246027457786d3067e1fb43f787cb10ce313c110826b035a1f8c2828bab05592ebe57786d30fde219c5958fa5167d) (ReplayFast.packedGroup 6 0xa1c64980850d42214a219c065076e0aae42b8c92838b07cc64383c71f96324a076d1430b8e07cc06c830b0e520c440768c7d190617841678c93191e1c1c15c913d038a2eac60c8c8d22aa20d474581cd0cce302a0e2d1430b8e07cc133869d1ebe323413f91551df220ea076c43301da0aac69840ed886603640e280ed055634240018d3d00ae0f7c3e040ed86060c448a683e1087a123c7938f5f045e34240768002886703640e28005101201d42db91430bc201d42ce85c708661c1c2bd85ef1a0a20f41ef82d50f22020c64c80f11f8e32ba219c59d2286171c6878d5d1a8a015c1ef87051f263c2441e824305aa32e4219879119a21a1465348098b3a03640e291430b8e340c2bd8d368d0b08b404888088af71c1c41f8f58838b0dec3418bab038a340c69880570b3a1a1469b8857076e0f7c21e881b0922123c66288311a6907168a185e1038a35743428002838b450c2f0837b0d12353c685859d00ae215c1db83df087a206c8a6848f199a20c46ad40ed999620c46a840db87be3f1206cc00503e60c2c1888c7f19fe0364688914301da344c2ef85e1059e345c68d81c52286178468d85df1a2e171c02b80db0af516de26183e1075d15ee8a185df1a2e0f742bd40ed81da07d468b40ed81b234448a185c703e631fc67f8057000a0f2c076857b106a20f47458f3105aa073c814823b196201b47da85f5193515ee7068d1905571a745d540d999fe036468981f51a2e16840f98c7f077e176c017805701da17c441b8835107a204c79882d51ce23e14222807e81db1a0c5d5868b1a310366396872b034a0dd406c8d170b6e42f206cccff000a07cc63f8d1f0bb20c4418582cf06ea0f5c06c85e11a3603b47bd81c58d061a145d58d1881db015c06dc8351d16073c06d823b109e32c206cc5d903e631fc017872d0e5606942cc85bd0376346407688371026202a002c0051a3e07cc0028c7f19fe015c66b81f51a2e0c0c1888f890f8a3a2c16a883501b207141db83df07ae0f2c68a8d111a2645347af82ab087907167a38d1d0ff63fbc66040ed8e561c9c2d083d70be63d1c37e90d71a3903660fa80051a2e33fc66b8f891d1620d43df88130b9e07cc63f8267045e08b468c8c9b00c6344406c83b707be0f2c21e8d151a26123c4178d1d1a361bfc8aa40d98b3a33fc66b8f891d1620d42e791410be220bc3428d1a80c700a42ce8a3c800b07d406c857b00c6341c66f80571eb21f1416a80051a4a00bc1e88080800b07d46838f590f8a0b543e186e505721cac39385c3228600147af827f0fbe1bf438187091a9634ec24786da800b07d468380570e52099c1168261193e00a43c8807d076e03b465b8fdb01ce01c40bf83af09520012031c0d906220c2c1668063038a2eac5eb8cd51a120aec3428adc97af07145d587070b9615ec02b8f590f8a3a2c16a883522aa1f7c13f8bd722b6349a5ebcbab1ebe08b465083dd0f210716383857b0d06099c0e283dd0bed1ace5eb8f5e838b1c1c41a883b107a3a2c3f082d51eb2335402a82bb05c6456c13f8f5f1a01018e06c857b06220c2c16681c504ce018c34c8d0a80c7018c38385cb00ae3d643e08e8b076e0f7c1eb83cb106a206c2f7859b0d662f5e13f87de8d671cb439581a50d663d7c87585e11a5107160318bab17ae167467081c51a112f5e38385cb0bde20d47458bd71eb2338c6854bd797ae015c42b4bd799aa0aec56e40638e0e172c3418bab17ae342466a8d0b0b3a338c2f988351e62018c66d4ce38796336e4178d0297af1a0c5d587070b96015c0428e8b106a07146718ce11f260f2c4178cda97571cb43938baa838b015c0428e8b106a1f1416a87070b961f7c13f8bd710ae02043c88f930b36009c0e2822f045a32825ebc7070fbe09fc02b80850f8a0b548ad83b707be0f2c40d86b3105e34a421e914d091e33347bf8d5a905f1cb43948f488d67146428e84d11a4210f423d8491091e1aca40dcd2d1a4634fc2f091428af707d40f98c8b18fa31e42e7870717ae15ec89e8c8f0bc2320c41784b322ae0f1c643457b9f123a2c41a87c31036018415c87070b9e07cc3e085ef076e15ec2d0859f0df6320464884b1087a123c643513d8e5a1c9c3418685191a2eae1178baa97af3e2474588350b9e07cc396872b0e5206948a18c810b4244f42f78c830d060dd42cc85bd191a1a1433b8c8e81b307d40f980d91926343c02b91510b8e353467390450f8a3a2c16a883522b634ac8ac83b707be10f46a28491091e2f5a8adc3d7200d454602b83750e5a1cac0d291430b32166c2e091511a9a339c6af870d1de545466a683d71a5503660fa81f322b6450c8a880d8904b0f2c1eb8d2081b303646498ce71a1e457441290451a5d45763e282d5010200bc695515b9a1e171c0f980d903ea35346498ce71a6e0f2c82287c51d160b5441a91598f22020478f8ca70056357c11687fb19a1455e1db81f3191631e41de886d190231dc248843ca2ab167434285eea2a734ec1e58c86a2a3324c69b83bf1a55453e15c82c519ad450667f8cd71a2620bc68f4fa19f4232041e48d209f430eec1ea8c82999f0f641e78d229827124c36d4bd799a23dfc6af46b3a2821acc66a8d03197e343415d84b3050e2f5a359c70705721acc6728cbb19b6167c14386a110a63e82359c707208a1f0c40d86b30966))) (q (q (ReplayFast.packedGroup 6 0x158c26344339d7e3e92218c5630991006e2598dac8027004c1db801b011610c41ba83730866360c1dc8d8a88670dd41b983c507a23902218c3db06ea0dcc1e683c11b010ef61de8c66883709c419684be882b06840d1877287af033c6b343cb86860d8a1dec84b1bed0e8e357810f1ad90e6604e850a870300f45b4437f806a0f3c76540c582ee010c88c80c10116007482440c382ee030c063801d042e04a423d80c481ff014c07880fe8567015473942ab8b4617c214ac3290c5e14b439a425780863a32118c70905c507d624f8415094107c601d838083c73edc66b41c58a3214742638c7d1926320c64382b9095a2fea0decad90e0a35120ddcd331aba12b469f40ad8aee02b20dcc68b0d0e35220dbc6991d81057612b867c81b31c743b140ad8e3a3d92040c6f31059018e0318c8307b634b2031c3c50782321a027c82519060ef4640402f8e5a1cac1ba9116800b078c0f8800480570f64643400586160c4400280d90056018c0fa8d07015a1bf41678d4d02ba34bc017804f010207140dd8cc8810335347ac87c505aa1484288822f045a327c0148081085e3bea040c3b71f8900be1ba8d4d05721cb4290872b0a221ca40d28d25005e099c0db822f045a09842cc8d470862327c2f0841b176e3524603865d180900be01780751a9a3d643e282d50dfa015c3958727038a332441881bb0102352c00781b9037a0f543718d3b09de05620e2c1010ff61c7c26190ae837720c43ef8d4b04fe1e5a0aec0d9005607d4683806303e635347ac87c505aa015c1cc815d1a4a44fc803415d83ea00ac03180d91a0e02b41cc87292286179c0ae81bb04c219f20ddcd4d0dfa1aca0aecd4d0dfa099c35940ad83ea018c01580d90e5a1cac0d2815d228634941b580ad06ea16642cd85bd0b8206dc6a38d4b1a0e067c185872706220b3c6a685d905723d6438186a10f8e306c5c686290b0102b60fa802b02ba450c6928d0700c603640f9830b0e4e0c4489f82cf1a9a02b415c8f590b7a17040dd87bf1a8e352c40987030b4e306c35e8bd882bb160c05640db9e2e08c2056c02b03ea341c03180d906161ca418882cf1a9a0ae406d82650d323d946a480ad183a2eec3338c0c815b1cac39387030e12352c69d86db09ee123c05680ed87a2349206dc7270e521d8a056cad305be2b92031c02b03e607d464540398e5a1cac1ba90bc8057036400281f306160c44015803918fa32042e785a100c6320c056800100ba31d41678c930e0e0ae406d913b0bde0edc89e816d191d036e0f98c930b42173c3958727106e20d44098e8b10aa073411d815d0952130c37d8c870d420f4c7c58c91070231dc2e083a2815b07cc05688351d16021464940ad83e6018c64180750b42173c1448c870986324c38388570bde0edc89e8f71191d018e2d081f300ca0ef4155403980560364076803900c600bc2d0885e80c70f2c02c8d011a563d647a78062807303b401580d90072340402b8d2b1eb23a2c41a83dd00c7173c3e08f930d062eac693403981da036400285a107ae0a540568039102620dc0314039800a03640768295015a0f5c2d0803905aa20f4031d13b1a1d00e606c80ed052a0f5c03181c51a1a00e465f40638b4200bc1eb837f081a3ec423d800501b203b414a80ad0e5a1c9c02581011a1e015c06d81d1056604b409481bb036a19442198d3102ee018c64e4433a15e130c6a240ad87ae168418583110b960b3c2f98837106a204c7458f591a06343403a80ad0072341465f84c31e090a561eb85a1005e1cb439587270b820a542e585f3106e20d441e88131d160b547d8837f1eb211ec20686e3037206d43288d0900c6020464c80531ece32ba14ac5c107ae1684396872b034a34dc1ba85990b8e17cc41e82d505290e8e23d82a50dc50a5668781c580ae456a076c02b0dfa0364383870d1abe1cac39390d7054a170436d82950dfa020e2bb8f648057036407681c5074615ec01587110e1a350a015c0d901da07141d1857b00560f2c2198083005216dc2ce859f1aa2170c7e245b78052217a2bdc02b093615ea041c08322861c9c2ce859f194a354411684271aa5020e06c85e901da07141d1802b08660f2c02c83992286171c0028857227620d441e8e8b1e620b540e78f19010603442f38ca71cf232e2219cd05086600a464c822d0ff6343442088351e623ddc68744338866217c117859f0ff63432015c3cb00b216dc6828cbf0e2200ac7f784330b870b545d5883d0d0617da2dbc5b70e221c1c6a245b7879601648a185c70e52170c42f808110c616743c082d504763cc441e8f190bee1a0c32f867d0b6d170e1e5802b198e3f2c66845b79756353a2bdc3990bd207cc1fe843c886734242ce885e874703b40e283cb00b2170c06c80050e561c9c1d184330b6e15ec68645b7a286343c38385c70b86013c29085110e52167c78f86a1106e20d44288f31074216dc1cb8437195e095c0368fb50cfa1a4c21745b788f6124435f8287197d10ce1cc91430bd2179a1d1c0ed038a0f2c02c83992286171c2f480d9000a179c21985b71abe3c7c41a8f31074612a48148fab197116de2e1872b0e4e15ea219c3cb00b21ca438387c10d0619f413086b2838b03b42e181f301b21cac3938c7d038a10cc2bdc48f0e2e1b6a219c06503e632442cf870d086610f423d849118ee) (ReplayFast.packedGroup 6 0xa0c76387b10f6e3a2c3f08d4d010a0ae403282311a5e0fa469d4051800a33d40038d1706060c4466f805104fe0aa415390631a4a07ac2d7803b1a0e01840d987b11d1602146a6405199be001467a80071a2e014414282831a963324831803f1a4a07ac683808b007e005c035812d1a5e124c69d83bb100d014600381eb19be345c1858311059a341c15b8abe8057022c01f817c800f0014394806d000e168c2ce859f1f3e33da003c08103d207ec06c802b00da01440038057000a03cc07f883d05aa39cc67e40ff8b9e1c9c39480fe81e701b40f481fb01b200ac0408051000e173c393872901e620dc07fc5f1035e44ea079c19d01fe01b40f481fb01b200ac0408051000e173c0cf8ef701e620b20cec1e903f60364015806d0102014400382c30b9e0b6439387291336266437685f312fe20d418f83611d161fb47ab8873053a264207fc1e903f60364015806d0102014400382bf0586173c16c87210e4e1ca435086e90de617cc6208c43106a1c647458c711ab6308c7ab823f063e3ce41b040f383d207ec06c802b00da02040288007057e0b0c16c87210e4e1ca40798c4318460c7c1b087ed0fde219c07f8b9b04c2099c5e28c3f040e196463787e281ff081431490df0fc503ce2e780050e421bb42f98835107a3a2c16a8f570cc6081c67c8c6f005a06cc1da80ff0642072a003c0050e4e1ca46748d0b033a168c0168689039e17241558007106e20e477b880d076a343c10b80f3105a184c684869d0c9e30fc3b3840d0cc215bc23240f38e521a8437486f31a1a1c646204051810201b401581fb03d2036400287270e52014467c8d0b0b46173c02b81d11ff61bf47458763106a1a0c1554051810201b4015800500a2015c0e481b919f9014603685c9010200ac0f480050e5a1484288872719d200b434482ab106e20f477b82d5076a03fc10b81cf00a2015466a8281193206c40798d08850307a4657802b030e3e5c7b441cf800a33a401685c90d120aac41b8ef7076a085c2d181b304fe20f416a86df193221647f78cbe83931724002872900ae3fec74588351e8e06e467d86891f3e383467b41b98b923fec74588350e4e1ca42d182ab03a206be34186fd0ec5020600981f900da00ac0fd81e901b20b64002872118fa323c63d8c6b033e173c34485a305563cec41b88351906204c77b8e8b108a02b463a807102ba027404881b9000e000403081b3076a31e41908217192602040e6823f035e08ec7b48269029e1a741d98c8d0b1e104c82b8049190106be390872918062fc43a0866306c220b43f686a30fc502061908007033e0724161826d035e020433441af8c2a184c0d741b9800a31ec2e782ab106e3bdc0ae8071106a3a2c2d18f0904763da46498f89030e31e20aec00518f61cb429085110e4e31cc01981b1076a323410b80f38d3a1dcc32640ad84860174784406d83f620940fd802b03d2341c06c8d49015a34ec0028cf5005a41ac65b80f300e201b469780d319bd03ce015872902ba2c240fd8729005607a406c8d49000a33d40ce8d070baa015c016906b196e1c9c3b187191a9616b46a686a101e6327c16c82e903722ff461082c5216e337c0c38b7a8373015c0028cf51a9217540ce81b90cae19746a381cf1f821efc692836b105903ce07985f5148a291c44d87830cae20b20aec1fb03d203646a4800519ea341c015802d20d632dc29085110d3a351c0ae8f6504ce09941408c9f085e03cc20c821f14290a0629085111ed206447b98e3f018d05760fd81e901b235240028cf51a0e00ac016906b196e02b46a68d3b0a3214741748265109e337c26584b115fd00ae0fd80ad0055036639387290d321d8c06c86fd0e3207e40ae82808b3f00142d1859f19f50a06394867900c619f411d8281105e320c63a8c7d086e3a8233cc0050e5a1ca42f08679047600ac140882f192631ec63a8c7d0b96168c02e8f00905f20bc2d1802d106244ec2f985cb1a1d20c641a883d1d160b547ab80ff195d20be0028ce919f633f47ab8f4f1e8d0a060028cf51a0e353465b85d900ba322c0788280805700ac69d83db104b07e4645402b83f20f7401544819a9210d46974313800a0c4c21a8cf9191e328c0798480862700141898521060614443938729186a30cc6188c1f0d3a2ea47568343085e2e4c1b08c2921ea1fba411cf4519160f14697481b996e0f0c65948098a22147480d47fb87b23412140d06505011f1e37e86528f83010c796479786160c4416746b3800a1cac1818727062216cc359908c8e071c0c15c8bd88f231b4c73f85c486030c3418082a68ee7193c2dd842a8e1b1c9c394871b0ec50366393872901b11c1e14e887d1e151c1626d8f1c8df71c5c75a45bd863a44d2009c5bd0025170e1a185530a5a170a1e5c31d07950b2e13682ca802723a42bb80128d7f04b40be46b398260a9a349c79322191a161a0866e8ca30cfc1b245f78aee0662027c04f227d17be0fe83f4827f0d0409f45c3863e1dc22e0c2e90f11114e2298457148104be09783628b7b236c2278886857b080c06a82bc8b6f3a5451445a1868616822d3c33702f9168618c90c12185121618f84848b030c9475784ce8af712cc70344c99d6205c21bac2eb036a0ab21b9c82310ce133a009c01309920dd41b981fd07ed13261b9837507ea004e00988d0897f)) (q (ReplayFast.packedGroup 6 0x166017803500b23b9c69685e903d6454a02cc3df078e3b9c0f58c82806b00bc2f48007000a07fc0178007000a148428c85110e4e147403d80350d3a099c02c805d0196019c7ea83eb1dda10bc0328c9719ee10644fe8c2d172203d45ad4065806a1a74133805d000e00bc02c80671faa0fac34c80ad0b9e1a0c2d182ab106e3bdc28885210d3a10bc28e85191dda00141888303054e099c032802703660664042876101f50196288851d0a321484776800506220c0c153830b0e4e2024796849f059a01f48a780651a3d02b60028cff19d234146848d0b0e222e1441b88131dee104c79281b11a0232fc64c80c51f010176003802f006a016413382650d321a7434180050e4e017467f8ce91a0a34246578d0b0e222e1421d88371866290c5e08b9310263bdc077873708263c9464c8c291a02031465f405d800a017467c8cf7195a1674056405d8b9e0aac41b88351dee3a2c02e8cb11e4a41146549017195501762e782ab106a3a2c2d1805d015a3fec68d82b91ab90166667804320da0c2c28c8ccf00863cb4132818f00b21d840cb40598ff617a428c830b0622147416681bd099601647f8914f103628dc5dd80d1181902be16d90a480b30f646a24035805e001c393872900b202bc2d18035202e030c0de80d91a1e33fc65f85cb1e4a3e2c3db8ef71a02205c41b80430b7e17cc3b38395078e15bc23d8d0301a6139a06cc035202e02bc06185cf01da1f0406c40ed86220c2c01a9017000a0c0c15382cf015e030c07680f30f821c442e7872b0a221c9c28e8cc3093e0f4c7ca8ecd0dc630045fe85b90c5a332a07dc72b0a221c9c28e86dd0ca616fc24f40f385723342076c7110b463c9477b883707b244ea061d0171a2a34146638f250f623a2c06182b91a89030e68285cf06160c447fd81cd00ba08ec8a48cb4806b02bc3968727006a34546828cdd208a1efc4098ef71e4a331c8318d2300763b7410b8baf0103202c69e403586160c4416680af006a33fc66a8711018632fc8318d0107a6020456940c39e4a0a0c3db87e101020b8a01ac0af006a335c0618cc10f3a347a06cccc1000a0c4418182a70a221c9c28e8d11093e1f1c7c540c3807e418c68883d3011601ac8a0403581b203b465d803f20c6336414483d3007620dc4098e71081a030c01a8c9481db1c4479282830f6e1f8417182b919cd036638885a30a32147403090451de61efc1e38ef71e4a132c66790631fe23312057c00519d2173c6758cf30e2202bc6699017197a3e2c3e08cec81a712a407540af8b9e001415b80611f2a33b48318cbd10da12c467e40638e3e2f9a02cc007005e17a439387290e3e1d8a02bcd15050a350a028cd35050a344a017c02f03fa00bc003805700b2321c63f869f000a1cac181830b0e4e0c440f68051192203643cc82a70bbe418c1678fa10389014663e8c87000a31ec63f872d0e560c0c18583110d5e1c3c14282a91926004c15c82cf12aa01445ec4059800a31ec63f830306221c6c35981ed0552324463e8797050a1c0c6494057805e1a7c386802f000e07b4002805919e60f6c0768cfb000a33a402b8ceb0a421464288851d015e33b42da806319de3f2c67e4063800a33a4675830b062200e41678cfd057225aa02cc02f000e07b4016806301da03fc02c8d1f01f6343a02cc02d00b203fc188830b059e001418182a901a63454682828505722f4a069c5df000a0c4418182a901a61c2407982850fbd03fe68e8d0d1abe3f145198f5881e73434142805f12ae34042da803881a700b434f8d1d19fe015c7e180130b5a1cb4395872710263bdc23f8f2f1a22085c2da80550b3234644ca862f132d0166016869f0e4201640798c6d1a3a344c67f91450b5a176c0698cd701fe1e0c3c08ef71d163cc40d98f2f02763fec81482291e3103fe7f7807f0bea33040788c9b20de32c202cc00506220c0c154802d1a2a350c6968d05050a3fa402c8be50f621ee479882d51e32114403f40f3805a03cc69a8d0301f73fa43d98fc481e700b402c8d550f061e0477b8f311fd2175c6af40ed805e1a7c39387290e2a1d8a031c063005e001c34f87270e521d8c34f85df0f3207b4396872b0c0a3b5c43484a907b634546a18d451066341206cc71521190216002808519d633ec1438cbc810b3d0c142828b198101562d8805480cb019415b80818576343a03ecbd316ae2e1c5fb8bf901f63002032ccdd19761a5466c40558d361932028c5fd1fc1013e0028cfd05063342017c005000e01440ff8013000a33d4645802d1a2e1cb439581a7009e337c02a806505661e0c3c088131dee3cc47f48d4b00fa00bc52985991a5e12042e383a080fb001467a85bf0b7234942098d4680cb322c027882301da069c0178d1719be01540028cf5005a0c2c18885bf1a963fa43dc82d500fa03c465b82511da9013e0d38c8b009e21d401784c31a760f6c6a68d171a761c240028cf506060c440328d250b7e0aa46a5806d8e3e0a145f340658b36001467a869500be33246a585b91a8e09bc036404f9a2e208c027800519ea345c181831100ca418c1548d4b050a2b0a032c00519ea345c1818311054e3694664404f991634bc02c800519ea349402785af0f0e3324032806d827a327a032c00519ea22ec7a885f480a3001c02881eb000a33d468b8d071e5a00fc0218cc91a4a) (ReplayFast.packedGroup 6 0x1fda232c1a703560d5486c445d8a5a3c4a1bfc16506fd10fe1a0833d12210f4e19783d2882739ec4d643eb8a5a15c21f4cc6707bf043c74243d38356069409182ae878f1fb42818fae8767062c14d43a1865e44b21cfc52d058d0dfe394835b1d710d264c585890b2e1b6c4c182290a520d6c3f4898e86270c8c7e6892a85770aec46e4311833208a43b2430b9dd62042181c54d0b4d08c611888c485c71f544d742cb92b21adc4d142c38586256c35a896485871adc35e89b4857f25844e686b713a10aee4608115115d05660d38019004606ac0aa90b302b10ae614e87931e6d0ade48a86a5123d08d611a8924856724f42e989a085570b6c177428192260a044c7428b8eba23d446083250ec2232c476875711f239ec46b428991ae0d040678411114d0a1e4598191115d0a160bf819285071fbc1e54281930e3a244c0426f853a245a12dc34106862492128c2e9047f183c38f42379be637c470a4235915a42144d8423191820b6c465422b8022008c0d581a505520a9c36881288453058c39383371d71087e0d382d284231fb42818f86840f15840e4420591e2230435b88f483e3178c17741e98ce21d320f1c1e3148a113452141e388be11742238a4a83b3118c2278ba283ab0744231844d13d107464f8844f1641073e2b781cf20122c4a0e7c44d08ae2c2a079c02d01e617741fa41cd9bea060a0e5c53d0706205427b851b093d029629c80a5144107261a089c31df907161089122837b1b5c11b8544837318d40a241af8da639fc785419f8a9e034a0cec475028e132a0aec40f0f260f2a0a2c31f087e0d92090c3370a9a04843d7413d863a13241e5413b821e44c207fc7a110ce319c751873281f708ac11a831480b3162c17382710b1a160c02c40f7a1321eb207ac071075d03ce30c85e1005903b6353848b0dc5036618f8f5481a714a42b840c5830a002663380091f39030e18887270606001415386e2815b158c81140858092423c1cb85bf0e79004e00990928107004c336408180262d8a03ec01320f501ee009814480e7004c361406d802619ca032c01304b5018e009852680bf004c5dc405d8026315a02cc0132021015e009881e80a3004c2fc404f80263b7a01ac0131eb500be00986c4805b004c2cc402580260092003ceeb0b16102a000c02d000200bc2f48007000a0c0c28c830b0a22013c0ff8577032e063c03490170069013e003802f005a17a400281ff00ce000418185111faa00d62fb8fcf02f900b60028311000e0c0c01682a700ae000426987270e5200d40428be917d615dc5f185c317b500b60038001000a0c0c18881eb005a0aa401ac717010500b6003802f0002014402b80590e4e01742cf8ee70e5215dc02780831ffe1a0c34e86990dfa00d42f688371dee017c01683131a2500b62cf815d005a3fa47978ca5043e354202fc00519da0dfc64b405d8e2e03da02cc30b0622013424883950b063c3400b810105a23b9202bc02f1dce07ac7a2405180021c9c3948265009f15dc3b3403780860e4201ac5cb0b923572000c0351dce017402b8059006a00bc2f48007000a148428c85110a3a06f40008cef0b9a013c13f80130a3a148400285190a2233bc01b81a70e5a1cac3938729098e30dc61d871f0b7e294c2cc86e319f2075423d8bc309d2199c402404f80ba000428e8521000a14642888cef006e001c01781bd00ae01642f483030622131c61b8be1223a1c7a01bc005095a33f2000c013000e00bc01a81bd00ae01640d380050e5a1cac18185190e520c4428e85a300a216fc8318599054e171c2f984c7106e3bdc0008beb17c206cc0ec803717a61bdc6684001802600bc2d18007006a06f402c872b0e5a069c02b80510b7e16642e385f31076205c41a8f31106e3bdc393800506220c0c83182a70dc611ec28e8519098e1abc02e8729009e017c2eb84ad000230ec61c839f09c60ed40ea852d22362f0c43288730539017e68982831989013e0278d1e80a3004c01785a3000e00d40de805d00ae01640d381c70bd20014396872b0606146439483110a3a0aa402f85bb0b32171c2f984c70e3e20d461b8c4117ce3cc42ac81d900a23edc5ff84ad06920b2a02fc00506220c0c00382a9005e06f402c85e900be34640368d5080bf00141888303000e0aa401785a3006a06f402e805700b2017c02880850b9a3de40268837106a20f477b8f3105aa06c47db80631936335c0808ff280c70a146aa8ce5192201cc045405f800a0c441818007055200bc0de80590bd2018a02ec05700b200d40178007000a33cc68a85a300ba34b40de8f79106e3bdc7928cc720c6350c7f4802d03d6321a02bc059006a00bc003805f1a463b9c0028cf30076168c39587271a5a06f44018f7904fe015c41b881303e211ec37185b90101017e02c8035005e001c02e80650b4606f402f8d211ef220f416a8d5503d6320202fc1bd00be344c2e685a31ade3de47c58c7f106e20d4660807b1e62078a02fc5a30e22017c0f580ad1ade34d403e803b0b461cac39388131dee07c40d9847b04fe1b8c2dc880b1a6102b62d1872b0a321c9c28e8c831922200c7bc827f106e204c77b81f11f4e3b7423d86e30b7232342638c930c6a12b461c407d906e355c69b407b820200fc7a64065800a148428c85110a3a33b46778d6f03d631ea02ecee70069))))) (q (q (q (ReplayFast.packedGroup 6 0xccc11c45c991263a5c454828b03e222922e3c8910b6f3c2c44f45af88da13ac26545a99352226220cc337221d06c620c85a90362425489c4211868219bc10891288b3f0d0c2a987f48b3b0c743b8407385ce01ca061c72b018503ee00280fa8b33059485345498d1e3b12056c4eb015906762b5819c83d30d640f445118c7a41d2122c345048901ce1a8807289c70cfc32d4273861e09ca209c2df1f510176173805c84f309e4311412f825e15c21afc72721b506360c6888286970d6418a40238022006401181ab034a007c39890e50d5e14b429b82a9133e0a2c165419b834a0cbc0cd88ae869319fc385431385b609b4147422b84560d2c4a14311929603444d3422984520344067890e8453251c0668916831b104c393818d066a08a40ca8eb8847b0c745af42298b3e0d5c1a9833b062208f4114431184ce0632114c41312e208a44e4809912be261418c82db06be1fb443983888453063419a837f0b3d0636008801f031a03041148413062209a43a8875b0b3e0d4c189851105de1fb443983490712154c27185788713269c14e894a869316b44e443118022007c0c6859d01810636188818d04790c460c6859f08260c441ad83890f350c462098229033106362cf85990826069c0d5863f0ea21d6c0c6854506260c4449c895f1392269c4e287d50b420b847d4894b137625c41ab814f05ad0c463a8875b08260c442cf87510b3218fc0c682fd06760d5c85585b70606126c2164313882616ba0c6c75b0b32152431f87510b3e104c0ca8727035206ac18980990662415488a831506760d5c2db818d12d243cc1a4418d8b3218fc2a487510eb60c4c88a8413013206a4393819503560cc418a833b0b3e0d5c2db8303053e06340c49055034e144434f842f085a401428d8f3d09962ca471188c48b6f16b42d385b711fa240c3ea88fe8b6f14bc3be844f12650c4e20985890b2e1b8439e8317066e0c4c2d7c9850b4f113c4c043138b4e16b41a183650fde1e84189844f12050c4e3e88313126916b622789b08b4f257c4d989c9138a241c29a811505c204f22cfc413032d167620988010451166620988d308b22392209c75f1196104c114875d0b320d5c1a883590a220bbc3f6887311f222cc2718fd88b33104c0c88753082608a419d88ed11f222f431088b28a730a7c176434b8696244a273c343067e254a209c8cb0eba1d7c457831d0a72139c20989cc89cf1d7c3a988af063a14e41a183650fda21cc8648193034e06a40d588d70aba41dc273874506ae097c376818705ae25d229cc75311f10fa68429077123d0e262ca858f0b12165c3ae8985123a272404c895f063239ec4d3423d88c623b2115c943112e261c4898621131d07c62968144839b157c19d82fd0356069478580d50f5207c43f682d906ca1b4c1788319171625844e88739055104ee06289c6826b06ac0d2832d054d04ce19682e70455031645781cd026a23d409980c5034e06ac1f483b10712069411e813b125a25f4161875912e904ee18e833d214a04ec83c43e987d2144647882df11890fa60d381ab07620e2617e82ce843f0d4c62540c591ea04d406288af0b1200440118597043d04ce47a8135018a22bc2c480110046165c10f88f5039a04cc45742bb834e06ac167413585160734115832d115e23d445b87610269073645781cd07d223d20e6c0c5115e162400880230b2e073436e81271d0a0aec47a41cd915e031416c831d071223d445988f1068228a487b90790fde237435781cc871322bc16c838889d3053c874438991ea14ec44180f7116e0cb41c4837f11f10fa63ab828b05ce1d841f443df8d5e0f7a1f4c2d90a76231447c833d0a220e2210fc6dd024e3a1415d41cd8f420fa20cdc53b063a0d9409d82c682b3251448a80cd113904ce19683b0818b13a445788f502b203141bf88f102660b84460832d116e1d6409ac8ed2032220a099c8f509d222bc0ac80c506fe14ec0998205065a22dc07b8882826743ec74740c5804600640aa831d033623c444088e311660d042ad821f0a7228a487b81cd04fe1fb43f78133026a1ea43d080c4843f23c416c82df043e231229cc53b063a14e443882050e6514e618e877f145222ca288c32d0a210b0e87d881c85770b0c15d8d6c8a4f06ac0d28fde8a2322dc89488ec89d31d5c0ac415d85ca31720acc8f511f20574145815905b222bc0d2853b220a443409dc6af0fde04ec15644e7a0ee0a744a643b1835606941d1c2a907460a9a11ec343063a14ec11e415982ba0a2c4578159065a23d414588f907130d0c1c4415982ba0a2c0ac88af11c60ec447a8343063a14ec1b187ed10e607dc496877d11290ec64ea897d128222b419e8c6920710e2618e81ab034a14ec83c8389027908f683c83b1027905660d382e702b10576457823d11e2069c0ae82d902b30564169415d91f20d0c273815d137d139e47c8343063a06ac0d2853b09ce41e409e86af0d6e043c4ae82af065a24dc07b88a289cf0d0c0ae423d915e0c740d581a5047a27544be89d309d20cf42de90790fde1abc35b87a112ce319c08782af065a250481c88ac847b0d0c28883cb0fda21cc273840f12de08f44d2451191e20b7c4bd896f0dd61db2274c97d05be274a273c9bd03ee25e2271c8f10dda2312245c31f20e21cca240c7ef226911fe18f82e10b6e) (q (ReplayFast.packedGroup 6 0x189429142358d6a3d02114c8b502bb08a43a988fb02ba2212118c8bf1d3a231a0aec2290ebe1d741a788d9019e11444c489cf0e0e421417d894f0f521bb43f68977218e0d440ae8962845323dc4668341063e270c466834104522212115c36b06e21ad42998f411f4908a684288d884471fb4886421b8e460dc41b780210a1108663ab88fa840b15ac1f641cd83a60ba41a8824d04bd06ae032818e83531d2415741a7889e2c8a0d2c44f1649024e83e812304e20cbc1728973054e001482a8093034a01ec81b41a584e20b944b984670049066e2a18d6d1d1e043c4378b9d2059065631c802c831b0b7c16e8ac0830b2b3416d8af282f309740488bac82b30f84268413b86860c7c895852d06c61c243878219222504d625884ad1bf104ce1828eba803318b400c40f39bf237f42568dfa81a72b0c530811515f903162dc861b0059004600880f280b3004402c4039802200e2040c011010101f6008807c80f7004403d4073802201ca036c01100d90196008806480bb004402e40578022015a028c01100a1013e008804e805f0044017402d802200b2012c011004901860308fa281072d4428d8bf280bf199c15e4023869a3a1a010c77f2219007e05487cd064d006629b8144802300841328011031a23d2008c159004615bc0cb80230ade06343b3805f00420d5c011856f031a00440d48019003e1ca4041821b018a11943b540c584620bbc3f78867018a113c22688a6818b24cc14a89aa80bf43fc011c0230332008c0ca81ab0b1e06343b387290b12165c010835900be229404c895f138e26143b58595123a086c0bc893b014e11944ce897105b60cf42c08f2913661abc81384611325008e0c688f5031a04cc3b1828b11960314122825b0046073429980d313721b441e940d3831a0734281831f06ca1fb443987a9048a034c144818481a70acc446402391960c7c0c682450266096c1b287ef10ce1d8c14580c5065e15d42ca8589002206a400c81ab034a007c32682eb01a60a9c011808302ee14842174133804209840c688f5031a04cc39481ab0b1e00841ac85890b2e058c02f83170eae06a400f80190022020c0c888b711da063446588b30c5e1a143f78867040a1cc2099c0c5120224bc4c3889720322632010c18d0336069c3b3818d0336069c099813b004204d411541a7831a04ec0cd8133034e00840acc897130e11444c0402191ea0314122843f063e0d943f78867039a140c29b8533004205645e78919114207244a44159863e0adc0ac90ec8043165c2c485950b1e008414582310dba0bb41028dd10e62056431280bf0b95073618f83650fde219c0628145058e189435785cb02ee02fc293828b057e1a9416541a78276065c1bf8333033104ce0d381330331069e09d819b02c60ccc0d38133031a1d9a099c19b0276063409981350326058c1998763034f1ca41aa8eb8826b09144654133833604ec14582e7026a0cb43ab818d026606440bb822b0b960aec0e6831f034e0ec20e6c951124207344d7421b82c60ccc75c419b84ce04ee09d818d033608d42d3818d21fa04ec0cd82350452086c39f82230aaa113c0e48946833704ec0c6819b046b22ac44b888d11221b4c3f687a90b6d069e114821a833709a409d818d0336069a10dc25b06ca1fb43d48873046a359c137890e834f16542c785890b2e24bc49f821b12761d644a0419b84d204ec0c6819b138e261419481a683371d6445e819b131a24844ea90fd040d066e124825b0da61fb43d482350faa1e4448b413b8276066c1348897125e250c4c289810faa1d644c74249931e1f544c0419b8276169c441413b8336063409d824512961b4c3f687cf1272080c19f88a5134e0c443ea89c921060922122c191018904ee09d8191138d066e0c68245031a0a1c134869d050214b42b7888f11220cfc0a2819b0c6a22847f385a911390a1e87e8011003e03040bd837f09ce0d943f688730502224444f829d11590a0622788d6848b22ac22789ae844722344898269031a43f44928917089e1d640d3421b92521e4448641a79296246c4d3855f0391034e069818d034e09a410d8897131e260422787591309086e17e821b03220dfc4e485ad1159086e87e833b06ca1fb43d4823506aa086c2e3888c843743f41b287ed0452086c4d7894712da245c49987230406091210dd0fd06ca1fb43d4816b210a113c143891a834f06341ac8357115a263c4ea89b1124a05862af80cf21d9034e39f80d3112e24bc4c087d5128609941ab828081a70cec0c690fd06ca1fb43f787f310e6219c3f58161034e0644134818d0e7e004400c83890d3e4014045876501a61c7c357845d11562544171893e81a7154c26984fb0b86034c4db41a782c2063487e833b06ca1fb439f81a706ba086c446890d121e1f5448b421b8f52158423e818282c3063487e833b06ca1fb443987a90e4a16542c481a7034a09941ab83510c9a0fa449f892112f605842b08def03063f6411182c50fc6384410d8e2487d30d5c132833b05fa0fa444783b1114e18bc2e443e984ca063487e83650fda21cc3d482b387d2235a011c2b300461a943178930876306ac0d282a705520ec4357888902c6048c45085330336441419d8f611159066e18f83650fde219c0d581a50a66133c7d282c7112622a435782eb03360aa22e5c1a9034a) (ReplayFast.packedGroup 6 0x65c2b5818f060a06d41578719054d062638e84cc810b062404283030b9102162f8856f0312114c280819702b20a1c1d580850b9106fe35a8488810b065c0c581630e4e021420c81bf05321b1c36a801300ce01c42ff83f88943113c22c8c4688a715bc0cb810302b20a1c0c483ab0316114c2e44397872e3e0c2da85bb1ec5114e2b781bf076701c426643ab831217242b781970ad6040c0c7830702b20a1c0c485f1066610643dd85ac831315bc0cb8159020606242ea435f8666058c01a85cb000b00145e341c1860a0bac0e041898eb6062427a8452831315348938c6509420c0c08f86cb0e4e0a1c0b184cd0a2e0eac2ef8081006a1c7c1d9809a820715bc0cb8159050e05340c485b7020617240dfc16306be0c0a081c56f032e16dc0c38159050e0ccc28781bf0a1e15bc0cb856b0206130c2d785b7031205340ac82870666058c08f8035062a0a5c2e5450f8bae040e2b78159032e0a1c0a68189030e16dc2f981030ec90c061a185f6820715bc1998159032e16dc143814d0312061c2f98103037f05f428785f5037e0c022fbc34d17690c063b38ba9061a441c18045f5829a015c01a809a82073194143814d0b6e053c1998163023e020401a809b0a42102414d831502063f4438f85e31de117ce0b183030be60d7e08f8419006a0a641af45b7816616da2f9c54d224e319425086cb0e4e058c181811f010200d404d829b1fa2177c38f45f18ade05645d0828b0ec914ae296852b162d17b657182db159d179e28684750d7d0fee786803f07f5178e2fd8603005906ae1ab81aa8bb711cc26545d789ea1d6c229458f889e2c9a003c0070a4905662c7856f02b2175a2cbc55521aa165a2ebc56f0bab099c3b345d3871644ba2e7c14d030e015c249c03519e1056628980bf0a96065c2b5864b040a124c2e785cd0a0210bc28d8159085917362b585cc8b9f192c2b586fb0b9b06742658f0d1ed5124e2898197040a192c05f81471e1a10b2102ceb50e4e144c2a5856b02c611b47f284930a4a101c2028057009e00bc1d582048b972ea43b345c98ade1d922e3c459089e118c62345b78172015a2d7c51d228e00022d6c739047116a62f3802c83b70eac0ed85e68b4f15542cbd013025912e605984b88b2b2c8c26f8b1a8833106432087688b1f11642278b0a8b13113c22c8c488b0319c4807455f874e0fda2aac017001604b2284c22306e21d7c2848b34894b157c2524527870613dc1fb450993da114458e44e7866e3ad405f864b1f7112e605c8024894b0c6c82e411b88e2046a250c6470c7600b222ec2e5036a09c422e9054891b0c641b5446782ca0b940da82712096117618084670f7a082c08c802487cf161c81543df87ce3f221e9c3d307bd088e59c89ed06e22bb42528b3b08ba2a0411187a907ae2c7222ec34308ba2a6c33787ef0f42123222ec4a1042e0644533853b068623848868145058e1fb42d2887308ba2c72252c4a513d9123681c848c894b2c742288759166912862508a810682029c54d84a5156600641318b3487c315841a080190a6e0c7c0a282c706ca18cc31387ed0f5221cc1eb85790c2e174435083e0894b128454081af163912862508b3b068606448438a66894306443ac8a6720a62cd2246c19114cd08060b1832f20fa09c418a809d0402212223ec4f70a45119629990e488bb157420887470af219843328fc90d420f9a1f0c66b108e0f8221fc55d105510e63958f1487d318dc1f3c84307c1057627b82448013057400443e182ba1f9a1efc15d10310f4e0ae87748763082c03d43a3a2323f3a1ccc5b104dd0dc61b88b32871313ec291437f8c8602fc4d4437193da113c58e427784ee0192179c33f04063fe47eb4245848a1cca112c27107cd02a6877863101520c9c17987a304490dbe19681b504e20e8a1b5c3430f4a12e21b1c34306361e9414e435d8fda2084432836307d61c3c22e432984e20b9481a4317863e079e0f387932269046e08d8bf286271abc312843886230c7485442fb80e23db214ad08108da15b47b6829509950b8e19f908685971c0439942bf8ad6015c0c742bd9d560c4a15dc0b50176009215bca49085505760ae8885089e2362145c46d0a8e0a2c36b8545024641f47e084a4856715a4236835b00ae42040c790e9052b1344276816c8517153423686d7024613b4250428986b641620f4c1e90ed505760ae88e6850f11d40a381192061021619b854d010a0c0c0268f4b072e16ec20c428180861232137d0510c21097e43387a118ce0f7c747415d82ba233c46c844b1109096e2b185ae849b00042924231875a0ebc2c1800b0725086e1c8838f00161dda10cceb305c243ea0aec15d116a057410c821b049a0644445875f046109364918191121508c648484511209086e11887530ebe233418e821b11f508c610c88f6845707ec0fc83fe843708c44774219843213dc27e84d3119a237c11588f28433086c10c8761119a23bc18f82319cf6236210cc219043508a61388bb08437086c11481911161086e442824d119a221410d815d116a23cc47d81650e52237c7d286b5218a21c45b388c311721dfc36985bd0461093610d819b11f623543ac845b11dd066e1c1819b0d5e148c524862507323c8210dc15d116a0644458853b0436157446c424985be43da10dc8cd02be086a122c6af0e6a))) (q (q (ReplayFast.packedGroup 6 0x1b4c1d8832704c229d44ee906703222972193c31f0d4a21bc1b485f513b2276c193819113ad17d618f86a510de0da483380a714b617360c88a72876318b429b834102890e765788ae708b6278a1aec35d073a2d0c57b8b1916922d3c00c834103222a2a1cec35d07620e745a085cd03222a222e6c9f50b5f3a24592439d87620d740b5839d15de3b844f18e8915d10e761ce83b08957064453d43e1832227621d8c35d16262cf44f883b103222a121d8cb4715e223ac3c883e086bb0d7458c8a7116922d3c82989f686bb0ec41ae8b1715ea29bc1a1908713e90d761ce835d15cd0e7618f839d02750ec65898af114d60d0c84389f0873b18b429b834302890e6e8438a6e86bb278c8298a5e85830e6c1ce83d2844b09c40da832d058107761738224810302040be4005865a05941a982e704e212ac75482a903ba0012165c32d20a902e6006800b01721732160c8670f4230220eec3b11fed070e3f687a91ffa2c2a09dce7b161501ce18f83430aa644ac09d835d0fde21cc43382cb222501661a88163065e0b9c02c827118ca16bc0ee82c1005a052403990b503860094154820f000917ce5748a97164202a4532446988d21f922d7c2e70ffd14660f180248887110c59340ed81da1c7a24ac45708b227c222ec035092901e6043807885430ccc22e410d82ce04320b6c4c302d90016150800489ab14642d74297865a0a5a0cfc4d5033d0e5e1a083968be301bc28445e787ca407a02cc35100b103b62df80ec8023186400845e3867e0d0c1a08b72825f14b418f812e88831104585844f13cd1106220845913d1175e31681f08bab0cfc33741e585be07943c9831b1e6d174e18d89da8b9f3194367802c88f3102423c45cd81020c0a2e5c71d099509762b4825d217d17262768f8c852b053c14a45c794461bb450e45bb9446035452645b794463c2c526448989122f240678b708b5b2b5c59181e5164d097612e82d28b2f15a485f43ed88da127c1f6808a893f010c01f849e87db01a403583ec8a8f11cc13c41d794ea033c5574079874e075c03c44c1819a1302287c01d001e435415f4501a0fe131a26fc20d08a513060678bca897b019c7de44a1819a034453e41dd83ba05441694495804a12e404d4493955e1114556448981a203345bf446795d23a2453b4453865a3a92226c50d209d106608e8bf287f71b642e943ab88da131c03a8f8c872f0d0c19e8b7686bf1ad4163434b889a28ba14dc46d09de217214cc0bd0859070635c81c0850f0c7c18e8b6a838307045284205863e0c7450241e382ce2e3a037c06f21fd076e0ed8143816e0092074ce7513d502163948209069501be2b7819700de02140b187290ad211b42a385251fca03a4159840706190216133856f010a065a08fd0f113c50216042856f00de047c7b6814301d20c320a1c5130ed60a1c1308596810b047c03780e9010a13d40f14085810a0a6a08fc2670ade065c074811f00de15a439481630ade051c1028143097a42043b5854d0982216c14c828706190a66096800d0816098475a87dd0cf5050e102806f01d2047c2b781e3053216dc0a38fd1028617d401f804d07ed0a662b48163098a0e94840876b0a9a216c149c2610cf508162db811f0ade0c0c3b5411f8ade065c08f84f5072d047e0379081028e0d6c2b4872902c60d7c1cb811f040a178478683e322660a64149871e840b01bc1af8397029a0ccc0b18204872f03a40f1435f81d2144c186429b82da1332102c19d06b61ca430783ff007e00d4096829b062a0a6438f40e980de03a40c5c75503a9047e0a785b7033a0ccc0b184c71fa214340be81870bea047c87183fb04fa062a042c755033a42041ad856906660abc26584cd1eda17841d384b902fa02141028ecf009a06ac1cb420589720ccc01f85e7006a06ac0da8494810b0ccc157817d099611cc2668085041a17320b6d08102da3db2074c56f032e01bc1d580e9040a0d7a074c56f032e01bc1d584190ea2171c3a882611d6a1f7407490ce883315bc0cb806f07560a1c1afc4630ea21282143c28706b615342b480bf0c961f242e78f6d010a0d7a0c2c419030a2b4220cc185083110ae0a881490049106656f82e1157d0fbe199846687671a4484043ab8ade3b4a1afc42509a101be037826713d211344f8422985ce08a2186c3ef13cd0abe28687fc8383295c35e8a30831b07044f54185831a061214bc30d20150836324863d0059076e24980248383137c4f9418b841a178a0acc407009d050e0c38196810b144c08c87c90666058c04240b38c963ad43dd8238810b01c40598035044101be2b78143010a144c0ac80bf00de15bc0cb856b050e1f242e7818f060e33c404083330356070463281b50472190c31e867d1dae17f40ed406f82b202140818c650ade065c143856b031602cc03741038d963ad2059c7c90a2602fc2a5833302c601c40408035080e001411c86490c7a00b41d28001016501be2b7819702b20a1c04287c9031615ac05f85cf0a26040c037835e82072f3c28980bf02c60a5c07d84cd09a213d47e9406f8ade065c0ac8287010a1f24632856b017e173c0d5806f00ce0054175826703fe19f430285fd0a224242059c42b1eea10ba042c56f0286021427a8af8810b056408180850ade065c14380b3017200941d9833302b2040c04281770ade) (ReplayFast.packedGroup 6 0x1b4c0f8839f0fda1fbc3f986250d5e1f2c3f5844f012616541f5850703520d7c62a8103173d06a62a5832f02ca31845d281038e520d6c10187e304d60c5410a842f013a05dc0d4409388da093c83e8c170002434203cc33f089e024c2f8806f00f22f3c17c40798a5607945a580790e09024e2278103048a024c17c42458a56079422c8b1683cb01cc2c4409381260794296831f0da6170c3f784d309c2219c12241e596962a8c0f28ae08207113c220810305f316542e18b24820715ac227833f02ca15bc236824f012641f460b800121a21abc1cf8c5f181e07945d3402180420c1c17c8aa70642040c22b8aac86432a343a7831b157a39ec55742f9860e0084341832105f2277c081849513cd0c8618380210e9e118c4fb89db0aa60c6c1b54307804215bc17c89dd13be27d419f852d0da644a42eb87f313b6279c3f585f1033e40fc4f542f988c6008601082f915962adc5a38307092a2c4a183c1030e9e2a7c5a4836316410be63ad82a9834a27d20e8c52f0b3900860e8831f0a5a15bc0108acb13e22adc11486d3067e0dc43f787f30a9e125422f88670fd61dc45898b03033e134c1228b2c804315bc3aa82a9154e277455e822906e20be4010882885f314b422c8031033e2ab426984d915622aac049819b14b90aa615489df05f23f8c41442f98ade08a41b882e70eaa27dc2968031033e134c88589eb0c123c42154c33f0da61fcc3f5844f158e0e7c35787550a5a1cbc2b7822906e2153c154857084e3184c1ef41d183a209c44f0844f15ad09c63aa827085c72774166c44f155d09c619e8271059a0b64146839f0b861abc2698f5c859b0c7c296872f0ade429424587f30d5e1fac14680310553134c30584170e3d0a362c789f684e309c4513844f17a909c6138856f055217b455386d30fda21cc0fb828d00de0dc2154c31f214a1fb443982a90be20a3450d844f17650aa60fb8ace851b2b3c5478363158d09c63aa8aca84db113c563424784da0c843f782470fae0a32123c7230fda1fbc3f18867184d08e631282f8844b080488f420786720c52100c3cd07b20f6c6c241e1809a0e4a0ebc1011ea5074e1d383f8805f00bc855405f80be00b20e3d1270ed1068e2038024834306840d187e2838712840eb41bf8ab2157458e41bd88d606fa0dcc3430866103a07fc5570f1503e656b86f7163902a655c86eb1565029653686eb14cd01e65a586eb1671017e1a881d305d24332011c32b01fd007e0118267004609940528023003e2a545738aad0eb203e200fc01f13ba1114557401f80f21d6402f801f01522a944ed87910b99017e02f833f03721d7c1cd41b98ebe27d202fc19100be276c2228a9680bf1d6402f831b0ebe2d3c1038a8880bf1d644fb89d900be27a200fc1c30c6a007c4eb844514c903e658c8363161502a629b81b8814b2c440f089ee804703e40528023015206f20e1ca5b05c6276a054c2690152278c0e18ae681531d743a980a9038e110c0c8820114e63c0c53e42018402276c7448a96840308041a18f030cde1fb43d488731c42359c30b8fd90262032c32a86ed21722b5a100c45b13e502a63a980a9038f2a5458c8f03161502a605485f31cf63c0c18e8a5a81532a940548a708047008c0decb1313e211145904023814a1d74011413b86323a62011c261014a008c556813b13ce1d4c58c8bcd095504ee5738a63063a1d4c09d8b18804709840528201004601e60e189e28047089401183e1088a064453e4023844a110c0118bcd0925008e2b08343066a27cc4ee865d0e160d241b58c5910ee21ec16c82e105be0bc4098880f0fa6277c4f08247004606d40de8271038e032c15489eb054e0b3435787390a62043c08c83071d4e08e428484b900f20ec2112c22508aa17e473d84450bed17e64f482e314c917de18e89d688cf119c4f1445595ee29c417189f6876311547c7439d95d60454560436987fe177c1fb435d95ae2ba416f8b22844b2aa455e834304490c9e32f865d164d089655489dd210e2972100c7530149070e2228ae8814b02945a389f508a22c92052c0a501f32c444f7845b167902961ce80a506b9002607c800883730cfc0dc41818d6e0b8484440a5863e029458989e7064e1d5c58a81c3155a1b4c19f87ed0fde1ea44338241161a060453d83690eae2c540c88a63044a0ec20c0c0cd189a0604587813104b5070e05283270eae2c541aa8b1313ce1ca40e18a952032298c25583410d0a44a487387ef0a662b143e582011619070e3ab8b150e52070c53d816503223a7453183b184322b120e1c31f0682070a193c0a51626279c1938a7b06d2279c1938a7b063e2b5419e83650fde219c3d08757162a0644531853b02e205cc6fb8e8f0432043c04e86250d5e40345624369952a40640c88a62864f0c7c56a833d0387070c1b240a782c60ccc04240a58e520c9c4f880a7153e029456e83550eae2d141b48a850bee05940c88e9d14d62b2c858906686d3029c54f8537063e0d0423f8acb04e20da474d8ab705c60724163835f14d6156c3578b2d02463a1459a436982c60da2052c0a507622a122fbcab705c617d60c88a6a87630cf40c88369a10e29aa052c0a50eae2d12052c33d0a6e0c7c16f913521ee122c3f68b2d0d5e1adc3d48acb068e2cd474280a5024629aa193c31f0d4a21bc43883690efe)) (q (ReplayFast.packedGroup 6 0xa7c15e811505ad07660ec820686eb1ea45098ffd1725033e53c85090ab60c7c4f28e81019e2bea069c16b01a6319c5f4435d83222982181ce9f16050b2e1ac85aa843f11ac432886b090e03fa0e9c6af021e0b2a0bac31d1e2637dc357862506ea0fcc0878175052d011e397868306ba1c9c0b2854d0d3e074c10f83f9008e025c13280e4843f07e40f58265043e3ed4183830283a7019c0e9435d854608f4146809905570b3415e82a9067a1d443ad82a504ee0aac37687ed10e61d142ae8224868b15741a2434d829e09747484203869a080c1ae8d8a86ff0bb4329812b01d207046f24377866643820cac64503290dce18e84c90ca10dae172841a86c30d8471e868b1c750d8634386891c710d7e5a48ab716421c1c542432796420c9c55743518c920d421aec34d0786364a1a8c38510990d3610183d907823632101c3dd07b6080a09ac1351c690d2e57a8ac10d7a2baa1a4c4ad095e382a136c53b0e46057c3f6826d0fdd0d161a1876e85971ca40da910105950ce62368475025900262ad8008866b1d5c582433186822702123c331048e1d7455142478132091a198ca9f0662142418f876d1cf61bdc5c44331953e0d0c34984110a122dd41948b82864313ac2744315813208f20a5c5830295082e774820a861b0b8c11282a50faa0be2183c3531d22143c2d34301868209f217fc2cd04ee08f417080990579004e0098a8285f3004c54e42e380262ad216bc01316550b360098aee857b004c56442a980262b6a152c01316850a8e0098b3c853f004c534428d80262d0213bc013167d09660098b00848f004c50b423d802627ba112c013163d080687c879883bf13dc25141d58706305c0808ee317a2157a0e8c72b0e5a00b20dec01318b6314c5f641a9844a08041ee83d11c8d02be18c80ae834b14cc894419f867a0c941b084850a0a091a0c5c4d71e7e06f204cc013013104be0d281a881bb0d5c03d81df1d7a09dc16b408381ba313a017c337005d01ce12c84388027004c0ea40518b5e2a22009c2650025008678189e880270b8c010828d069a154c7cd801304fe01442278ae914ca0a7c29784590efa074411e8b0b152e134c22f810f035a190c0418afa80a300841468f9b0026278c15489e913ae199c2cf4021851a067c22785531f36004c13f801f15d20c6414f818b0fda1fbc3f9887310ce1fac0978b1b00422c9429687330e6a01cc357862508be2c8c1c48afa80433e6c0098165004215bc393875b164616b42d085090ad6044c0288e91029e101c0728071102104be2679137025e2c920cfc2a9051a3e6c00982a3054a0af40cf830d017e190c4f489eb1352111c4f242a9851a0aa415ec5f105490aa61468f9b00260a8c4fa89e30eb616844f942a593b6278c1b189e885470a342a98f9b0026278c24689f0851b0084146429f96421234563418b86321942010cf9b0042062c1328012831b10ac26540218316008209cc6f902720f4a02dc4c100b5062e0c5818c83e30984554418d831a1d440ea41a7857626a20c6c18d034e27ca0c6c2a90e7621c43bf829f031900860f8802085431ea461541a98352296202dc05b144906b608a8b1a806b06b401a429f85c20bba145c1af164d0a261808bbf068a2fd20b8c53b02e106f629981bc803f110400f41d982160762018c0b7006109f6299835e815f0af4057419f86e6067a0bec2ff02f909b62348022849f0d5416b402180420d2c515417186561e84433837702e109161cb836483d315b40f442238546408207cc0f90e8908562388418841739dc33b4203878a39520f8c1f103a907de28684248233046457b41f184fe09940f841c38bfe181c016411d89da305c066811d0049060e03a81ce81ab083c67840cd88da0492055c1c301550026004818280b703540668a4e8013016c004817083e3004c7cd41e58b1a428a0ecc6ab04f900862318020839f411c84041c78c4a114a0c6c18d15d106a63778a3a834b1bac37b8a36800b001408cc1f715a1004e0098119031b113c4f1412f8eb62c8a08cc01315d1040e2d283e881730e3415940938dfa0d72037c2e5051100d618d90a08063082c67840138062004c4ee403180260b32010c44f17dd004e00989df04da004e018806f0042004c19f90ff012602e4284854f006a14a44f5854520fa189404e84e313b502e614580b90a5227aa05cc33f006a15444f440b386c62952049c18d0516410201ac5d30ee100c6018806f0042004e2b790ff04ce073c05c854d06621c9c0b2864b1d6a02fc2898bcf038e1b1c36a879b02320a5c14f82a5054215b400980b3213a41447fa803480f300f47b9403188820754037802121fe01e43a880310a52113c58d40318062113c54b40318baa1fcc3f5844f0b2a00c4593407986621b5c2a2907d2156189404e84e303b101be010807921fe024c03782230a9e0cfc4f989f50a5a01bc8208102812728644f989f5067e14b403981650ade0d941cf835f13ee1fcc357856d0fd6416c2848441012627aa081c073025e27dc16f83ef13c101e601090ff00f217c42a7806f067e0694296831f08c61dc42278459209a136c59484e106fe312203cc33f0ade01e41b8854f034a14b418f81f1073e1dc422784590c4a1abc26984db165213842918c4880f301e4197833f02ca15bc220856b0a960694391852d063e) (ReplayFast.packedGroup 6 0xada155c0a710ed0a5e14b82ab096212cc6ea42ab9b8a370a14bcdd91bba12bc6e3428f817e064a144c4270d36037a13cc279030206a46eb42799baa06f46ed42758ac6044a135c061058a129a12fc1771dfd092e0058394826b0e7c3f640f381e604d471884b31c6d04d625781348193092c064425d825a36520c5c18b048108d611a8fa48497092c2bd8e6e84b312c46d541f58a7a07d2125c4af095a383a03fc3b700fd08fe1db837c80330f5400c423988960062110c449003108262308018840f0f4400c4203879e0062100c3db0031072626e8018838f0f2400c41c5878a00620dec3c3003106a61e0801883470efc00c41a1877600620cbc3b9003106361ee801883030f6400c40cf8bd6006202cc0cf00b105f62b4818c82f31c541004173977a0a220b6c75f0629008e29d8022829b3fc489280de81071d5c041412d879a0062041c197047a020c3aa82a30ad213bc23684c707564204783812d0e320a44622412d810615a4277846d098e0eac8408f0702ca08f43aa82a3025a2fcc622412d89de11b426385e1075604b403e849910b504b678384ef047d020e166823d032e1d54151874f025a0534748808302d905360cc819706b64204166812d030e05340b982d901060b4c12e82d1060e05e40be4173859a08f43aa82a30e9e04b40b6c2ef0fde219c22881bc829b15a428682af09a213d40b6412d8eae0c52093cf8d08da1402067c3491c0a12cc73440c99cc6396c70184cd0962142202cce011caa12c472f403f807e040427e805900ea0ffc0268025019e0324834854103223dbc2b181730e3d033e01f84fd07fe126c38f405989fa01ca01fc10109fa00fc02c8e6b024e0bac78840598202016417480ce80b3040402c80cf83222f4202cc19109fa1c7c2a08069020200fc01281691ede158c02c812d0672033c05686cd074a07440a6802c80b301a47b7856309fa1c7c2a08761020200fc012805902e63f4413480e708b905ce3678169074a13142e781d1029b102429240d780a6035a09fc1f7092e132a069c0d30496369a09ec46d1fa21492097c4890b76283a090c7dd1dd5037e0d483ff0031037609789ec81a703c40778d60819f1b0413c408385520b6c15e407387fa080c00c4047833200be19b8165062a0af400f82cd0632034c1718357010603643a8875b055642ac15282ff04ee08942d0843f0a121954748814f038a037c0398047019e00ba023c56b066e42ac3ad87dd0dc2011c18540738d5201ca023c63f066e42ac2df8429008e145a06cc0d90479034e11e80d301b30a8c228822481a70b3418a82bd06321d443ad82a505fe3cdc3f68873053a0892067c12101b902061978080814f150c29d832b0f42219c01181731bee146c11c401995ca04f458480a7160e0064069833f014e033c5ae836506062c143f7886714c22074747827d0f423e7404e8c67021e37dc3128259003e03642bb831281b31abc1b6900d1729033e12c8191014e034c09f8b06803300645558259019e03640c8813f95f606bc53c40d9960607243a88b06819f033c069c0191555033e12c81c90eb20cfc0698a61019e2c145228181187a14ec369877d058e05141b987ef172e1abc312810f0f423e7404e900c81a7029c0e440cf86060722004c3650fda1c8c0af81a10a7608643f787a10f520024198401993ca033c1038018819f04f45848a7904b20d7412c87591606029c00c89e520322c1a066c1650aca1ca42758113028e053406681a2814f1d4c12c401981a604f412c80191736029c3a98b98814f03645b6401993ca034c12c81c90eb2033c5308a79160609643a98b0706820c7c00c83650fda1fbc3d487d71ffa30a4053833302c609641ac85650412144c05f813f04420a5c33a820c827f043c1358259066a3a4c09f86b717b904fe1478bdc819f034c53c825903921d4c4f280d3038e04fc3f687a91ffa033c6194181987a06045f241c784b204fc3f687ef04ea1ea412f8ffd038d09d612c8757160a1fb43f787a910ce3ff40e38fa5185d071e3a98c3281b303641ba87ec81a705941d88a61152600040e482e501a63a7456140d394c207241728ad306062c1419e82df0b7a1fbc43387ed0fb209641ab87530002159c0e385090cea034c729827500ca0afc018801e84eb000413a40d38f4209645f4825f01a509d61048ac3003e166413a84de838f000410486ef15860b24583801f038e37da164c3571ca6166416481aa86071d5c12c42e584b21d4c583821906690726584813d839229e44f2813d040f129457d413d827a2a4a0e4c9e5027a2a4c12c81c9068619bc3f787a120720d7209ec13d03930e24583413d863e096409e8a610322072209ec25905ca2b4c09e8b05040e1d84581413d8a760c7c1a1825905be0c5c844813d21ee30942ac86af021e14247428c2e85cb099c181820715960b941b7430386060c640e4c9e5040e2c0c53c82630ac20724555430387122c1c12c820706860644530818106050e2612c875f1606081e1a1820707110e6e1c680568713298418887ed10e6104457d4207803e0f4c273838907363a241038b9287370ec4273839b16d90e26273838914250f4e4f283d307622df47448c3287a70c7c73d8afa8763064412c439f8f5221cc71091210262096c284439b9e062de21c4cf031485081e7818afa822b)))) (q (q (ReplayFast.packedGroup 6 0x4a190c32100250cd623e801283430684009405580aa004a06ac0d500250cbe218801283eb07d4009432ba086004a13ac275002503360668012807f00fc0094325a076004a191c3510025096e12d801286330e8400941cb8396004a056c0ad00250c5e8968012862b205400943139dc2004a188c56300250c362758012861713e4009430789ee004a181c4f300250bfe278801285f714f400942f98ebe004a179c75900250b962b2801285c71d4c00942df8ec2004a16ec567002506460c8801285b71d7400942d78aea004a166c57300250b2e2a08012837f14fc00940f9837e104407c42c18596004a15ec6eb01310ae60098563024d0aa6009853f0bba36fc73b867a854b12fc00942a38b060e52150c64d0b6216e438f429f8aee004a145c06b208d00ee01d8fac84ef004c2bb807284df149c0094235846a1842017c00b2065004e801802f002504e62ab82c1096e04e425a4097812e024440a42499b3206046ce423d840206a40968d80844b08941008181191108961128c84838f3bfc7ea4199867a092209ac135218d03b611a826e808f03b406f402f808e00bc1328199061a08f2015cfcf00550666133802f833200bc3b340998ab20d0c3d28578808f011c04c41a38e5215b429241a18a7e405200cc1a3003236240d08d908033071c00c8e448347392c72d81a31b3109ae2ec826a846b180409d8607059101fe1708a2908fe1fb4281905e80a7014c03f41258b06049400a8eea80ab037c02a842c844b063469c42159bc637046d48e2d1bd9015640a861b00a9082618f82b8839f073c6ca41e99fda0b3a0e7c1c51cad067e7dd80eb1d79062e7dd874c8307081c1008e48824b16141c5840a822b0c7418d8a5a81a307b478740b983060bec0e7407181320a3439f815d003e01c40c880b9059213dc0cd845113ad02e65748b2314ca08645634071803e02640c8828d017201c40cd89d708a22992038c0b900e2007c04c82a10e7e0574341856d06b60a2c0688073073209bc1c5903a81a330547e789cb00863f5481740b98aee0262038c099003e1cfc0ae868300e101ee10489e880e315dc28d81250a360fec20382a10ada0d6c038818300f602e410a89cb04de01ca05cc1830ada0d6c3a180b880e3146c1fd84070ada0d6c7b69037004a305403880b980e6149c13740998e7e05743b5801f01320c5415e873f02ba09dc068829505520b740b287290ada044c20380b9051a1adc16683b3085a0a7c0cf82f881a30c5416b80990e7e057413b828d057a0c9417f82cd1f4a21c43bf8f370b020b8a04cc23d044a1cfc0ae8277051a1c8c00f8371059a02642ab831f057a1adc1d980d105ae13fc3298fa508d614cc26b818b046a350443287e5022a0dec200910281a308f41128239003e0ecc4d4823d059a026415e873f02ba0bfc1128277051a0a7c17c81e921020b8c32a80d0853f0b3400f80bf04320a7a150c0cd04b50a364fa8b25051a1d64228813a8537098407e428b9f7642020e9c1d3027627642288a7c81ab13dc1c1811b07ea037c035808905760094790809701a9077e15d819283a71d64009416f9d1227ca09dc2a3027605ba068c0d105e504ee0e98b4702762b745788b210546104c3ae8b4483a72c844f88af102762b740e988eb0546007c206819114d6077c2ae83430fda1fbc43987a110ce15e43a386f30ba2198408141dfa21a2bc209dc1d3054617d409d8b4515e20d0c18e81df166a1e942bf41df93e2077c09d8b4516421574578834303a6059447582a3003e10340a7828b0fda1fbc43988670af21d1c14e85d10dce198455b825b02062cb45a383231f9a1c9c5658e9d153d0a2e1888af083bf04ec5a28b2103a62bc43cf87a110e61fbc2bf829d07962cd455b82d9029e1e2209dcaf10686074c15181df04520a6c0c88acb165a04ec53541df83a62c842ae8af106860a8c475801f081a2cd40ef8b4713e244343b687ed0fde1bd437888730f42219c3a386610bea040e7478df72072040a0efc75d0545074e15181d302df028c3a9816e83a71cfc5428b2115e20d7c4f884a504c22a7a0b7cb4715e2074c0b78a8483a72d1c5788341063e27c47aa82a10fd905be39f815d168a0a8c0c88a6b04322b2c4f8831f02de2b740e987ef0ca20ca455b41d38a761e84433903918ce3c4c0e98a9e82df1cfc0ae8b45054606445358219159614ec4f8831f067a0b7c852848b0efa051451087ef0d5e2a7c312809d0f42319c0b6c10f2019014602889f482bb028c06cc7570eaa0362051c2db014627dc11c8b268147028c0b68b4f054a27dc1458a8b02de2a943b0819114e214ec81c884b15ee2d3c18f82a5003e2d347d2815d1661028e0518aa505b605be152857715ee0a2c545819114e21d7c3b08b4f169a05bc3f786d304c22af20b7caf7003e219c0538fa51661028e4fb828b15162bdc15280a30ebe2d3c0c8909b14e1028e5a48af713ee0c6c1458a8b054a007c2bb819105de29c43f780a301ee40643d0816f0a6a2d3c0878b3104120e0c5f981df0e721132145c28b05b72d244fb8451164d0a2e16d8aa50516098c55e428b95ee0a943af828a85b70b6c57b428b85162d3a16dc9f7094a2c9a0b6caf70eb605b45a682e1159d0b4653e8a7714e63c0c54542c9841208844f442b7886a10dc6e7407d870613ec03e82af8a86) (q (ReplayFast.packedGroup 6 0x1a74216401584ce0e8a001c2df05f211ec13b82751dce10f40ff823d002a43e434e8003053e1a642c183950092013413290bb004608e40178181031a080470c8db90362399a0c0c47b04ea10f412484831aee358c0d88d96805f08540c681811ad50056069819308f610f416f8eeb056200540058eff1d223a3401782be82073e44081417585d605d20ecc51d03b107560ea815683eb01a40fa430384c23d7a109c46d04250b960da869685bb008c19342b785fe3142144c29f1d9d094614f8250801b0fd400641a382ca068a08dc307023509b61838bf284c706fc73b424385960dda118c2fb0939087e14f871e841706fc10f41758a7605d20ecc51f03b1075618381d484070bec13641c5837e082a0c4c7d50045034e06982df05f20bcc051818913d627cc4f1823113e9062617980a305f2034c0c88189038a29dc54483430cde1b4c539826314e9071606982f905e6028c0c4834f04861eac133886705be07145798af5152242b457541c585be19bc5518aa11f4a2a620c4c2f905be06443f687ef0f52219c121813594ee29fc5448fa5150d034e166801f05be0644165816303120c3404b846d05e6071412680a3071a0a2420f82b720fa0614176813501a60994073413585be06444ec89f313c604d44ef418980460be4284823913c627d418f818905be0af44f941c58406037c0bb81c485130be41448643083a0152138c867063e14cc2328f13082a1aec138416f82de2c8a16bce8916350b5607580f5024109be777852481030b2c040421385ba05a41cd418985e6028a078c3110282062416f801f0b9611d414f85c90bb60e9c1d2808305b207e406f8387070a009401680f1045e05741378193035609a2078c02504260aec847819301e241ca137c02d042604ec00f819105760a1c2338cf105a2032c85b421b83f201ca0c1c29f0435021e044808700490476063911905fe0c44022885908da09bc08e83fb074a060a15bc1bf202a10ac09f4225844a0cba120cab11576090455c420780460adc1038e3281631e3405842c581be0a2c1fa4045808a400406042b98086272a155c29f0019089e0858226850f02fc117428385ca42fa009c0131d05095612a80e684ff0bbc74a846484eb0a7c06f426b859a08d212fc31118a20e9c0e88518845f06fc016820d20c108b6117822d08590976289819284b306740c9424b83a20e14000419787ee065a121c3d7004508d60df81d11db200b400b840506cd07262ef8234825b033c0e4812c837301d403941378b22434a011c2df16462ba4011829f05f20bcc09b85090322007c5928b2704862994155857e826f142409b8ae916362c940dc8b26826f14244f48ae914fa2c945938137026a1e4456b8ac706522aba011c2cd053e0bcc574824b0046064c236801f14fa2c9c1a08feb026a1fb4563866f179e2a5a011c29f03220b5c125846d15d20bcc17c84e90126008c00f8a65164a029c141402398c60a1c5b08c1100461202125cae905e60be4121cb1b164a2c9c118c5330d6a441210dd0e30b51025e1868096800f037c00380728413021c03942078876373200dc2070412006c6da4209895a0962103cdaf1b7612bc6db4009868209f400441cf840208c40c084b11ae106ce0df842e83530c44265419f8bc643dc5bf8b7104122e020c7ca7f142228341958a0e830707440b4414185be01ee110807b0275048616e818e81e306ac33e404b8202012c0124061837e178410540398b6e283a014c3850859000e0018039040200a201cc0031b1e06a4014c29f039d000e001829f06f6060c12e4003803e048401c819f0282081c7738e2b1bc2086c8a58e0900060b1403087bf0f863bdc37280f109520c4425d830d145a3efc21e8deb1b7a387441380290b36160c0d98eeb04fe1552078c21b00063b9c715914b1c1201843e282d5047a03d42488ddf1bd603c45ef421b84023992103c141003e048401c8de1224a3bc483f800b221209d410d869f1f6505060908e4f040e379c2ef82b11ba641fc8928ee71c4e37fc254800300c20b143e186e50281086e1818516840f04847278ef1224a007c0cf842d03060c3412f40399a8e349c2da8038833f04846c38d9b0b6a4494778800b072a0c3415c4121831a361c09081811b2904860cf830d0436067c186843d1af2168c2618d73000612ec1818311095232346f08fbf1aca3b9c0198d7d00c21efc77b81b304fe081c6d18f990241081e37f8206833f21d46be823d0616123c6d180f51ad2452c7dd8d730006368416286ff048610ec606819f179108f61d783ad0b06092a118c1810402367a08ac115105508962369110840f1a8413541f5837e3b6c24f81010049078613d854702a504962ee8234806f420485f8ee2805f2cdc1764007800e00bc7784007806e08c4000846d06220bec1128525024a0e4c0f0800b000d00de356838f006e0e442c18f3300e5025e18882fb07d900360068096838b1a6c2164197847a07146c181971b1507160e282071c8104b67148e670486376a04ac0c1018e0254192400d830206a40968e42800f0bec0fa8225001a001a110c221047227c2180ca0313f628141808a0082d306fc0b48eb686570664505420388da0caa0dec203030206f472c42039cce06a472e4097812e39040de8e46812f065c1018e548027025c0094135826a) (ReplayFast.packedGroup 6 0x8c425182af0c9211bc00890811ef9009e013800907060a7c01080d905c600ec84080312116013c0f24031859a0a7c010803b0e9a0cec18490811e3614440048383004e012c357803113da0b8c06c81bf0bd207f41b4802d08de1b24353826d0802043c02980bf023e10b4312800113c627c417787ed0fde1fc43d488670ef6281c79a868d0cbe293a029c29f13c6025c102855706ca1fb402987a9015e0d1c504405393f2080c51c404f979e064a01dc001053e00241c1802700760b12018c0310505012e2c185b3211500c6000838301b20b8c018819301720fd401dc261055100c600080bf20fa0abc13081e5026e19ea013c2cd00120084394846d182e05a40138295014a013c0c94027859a0024236829f004e07542654027859a000401080d90012047c1488c170a721ca414f8de1022611b40b4838308f60b8c10b840d02fe0d6c0ce90810a2e02141d582b30152033407181f500961b7401380fd047600c46bf803b1ae900c60188db31b96023c06b878f00a500c601d823f1b9236c43fc808f10c2035a00bc017004100261668021001242fc00bc2e301210026004816700421ca43a58063044e0b340048017037e0a7c010872900c602fc12c904705c603643a5803102ce216c7df81c30019018e16680210e520b8c06c8009053e1d2c01883230db608bc03690510bc243541fa806303ee131c4f680b7038203240808e170a2603a46f440b7802e007404080b703ae403205bcf6d0325018e166816700420b8c394829f037e107421181e3020a042408589ed019203ec7ef81c08063000407e827b1ca6194a004c001053e00240188063085a0c8c14d801080c70a3c010829f00621d2c00480630172065c00180b3017a050a059c0b30629018e000829f0322059401080310e96002406c82e3010a02a421683150022145c07e814f00c6047c1bf40a9817a02dc01280571fb9021600083230b2602f405b8065057d00c601082e30151002601080c7001242040c940098042031c004841d037e00c40d1819280630e14010803100da002428f86ab04660212018c00100420a7c004841d0c7a06fc33d80fd0bc200c477a80e7099a0de40d140c78002002431e838500420b8c0b181910a263c3405480630cf6039c2f0803081530b3401090bf0123278c01080d900ed0026166802101b20b8c4f18009217e01de4f589f513e606644f0405b804a076c04881a080130e1c1c2829f004206fc05485910b16187c23b822f050e02dc01280090326068c84f83788013000416689e300420b8c1c28287040a08bc05b8387053e03640df83e51f66097c03a807713da02e411a830f049e063c198830100b6002409740a9800202a42f08292815300041668021053e1d2c1c387290062398403281870cf603f4266905106f201cc0b480868063008414f874b0062021c166800100e641441494097949e025c4ff402380020882010c001004627c4051802113b227a473e8261015500864f1800113e200844ed402393c606444eb8001063a27c401180a2814b0bfc0a88fdc813305240ef4097860e066a024c9d713d608744fa4035800209a2017ced11ab1008e73d89e880030bcc0118509005e00d418f80a3057a0b7c4f9802f00020bcc0518343004614242ac801f081a00d418f8723053e1a0c04c90a90dea1bc43f687ef10e61d1c0248a87032202940af853b03361df41388b2e80930bcc051802f006a0c7c16f80230a1202643c88265015100d601780230a120be417982df01462d2c1a1857f10fe1dfc3378267154500be133803505e6028c4f181891521008e011802f006b09945544023804600bc13382f30146278c3ea8a90805f008c017826504ce0be417980a315460d8c55d402f84ca0be417982df063e031c01785e306ca1fb43f787a910ce028c0558d67026900be063809705b20c7c132826705e60b7c0c8801f0046034c0248e9102e606141b282c70fde1abc3d087cb005e02740228f9d055a296c01a8a5c805f000434e802f053e10b40d08387033a0092024c69d04ca00bc02440c781ba0644063801e81bb03940c9409781ba064c04b80e5803e1a7401780010236069a04bc02305de1fbc433831f04ca0be416f8097035e090206ec0230d3a09940178191003e031c06e8e9100933ed40d0804881bb0bcc05182ef0fde219c18f80d30e661e843f6887304ca099c16f86830aba04541a2829d0ba219842e386a114ba040c07b892681a7099413382f30a7614cc52d8b5506c62d92063c69d04ce0a7c000860d16a226a42038381018102ce2038086812f0bcc16f819f14fd0126072802f853e000430683a70411005617e8316800f0b3413982a68007019c034812080030004069819280030994011829f0d321a7c0008277037a12f421d827880031a7c34c829f05e60004284802305be3fc407580f505aa0d4c11c81cf01ba39b421d8ddc800306441338003018e44641d182cd1bc20a7c34f800100e609d47df8eeb009211b41514003859a3784133800305f60c34236809705f2093400380550a42084c265400380460994133800305e608e44ed8a1f016628fa003c30d0d3e001a001c69f059a034c23d82df0006071c00a843d04ae179c0218f2d072a022c83685830b0a005c0c982b9035604843408353166e0bb40c28206802b007c0698003002a))) (q (q (ReplayFast.packedGroup 6 0xb2c0408018802b0a7c00580070036004c16d82cb01be01ac00a8f7d017e108415d809100ee422a00ac29f01be01ac01182db062a146c2038081004a422c2c685830029009614f81a880470e0c791811b00d60aec18a81590395006e16c82ef0fda21cc00580f10e32036401140138016036400d802900261c64078802480530a7c06c809900720d8438c802585de1fb4439802384a20e5c07c80a28037001c14f800b02c60b2c16c80130b0e16342c880990046006c10f8041083e422a00dc2d901b210b403e83e51fda00d40ff805f06060e5c00d40238b22163405f851303ee01f476c82530aa9004e00382db002602fc1918287034210b41d4808107060056371821e8027001c14f800b01b200542c183850052037c0098f7d017602d4035908b011e009438981eb026600d200ac29f05b6036400a83a50bca087c1698397006a0354371801b85b603640ae805105a2022c0d280a4802b058c165802d04c610141c183e5070e06cc05a825f04d5001e14f800b099a0a7c005800d070a0e0c16d8509053e00340398163059601643448015003605ec7be841f03e607e40038019810a087a00ac29f0a1201640b182cb006e0a5c0fc806703e6087c11b801500ea06ec77780231e2e01041bc4015806610340b5821704c20ed407087b5011a02c2007c60f0001002e16482cb053e183c04b811b0202041c08485130032037c03983850016055c1748163043e030c031801503d1002e14f80df070a01cc084800f003a01a416d80d902920e9412f800b080a02dc016871903c1006604b81010a260424083811b0c1e0b6c165829f0166179c00c8149074a02e403c83250e5a08ac04f40b981b2023c16d829f080a08ac05bc29f043e027c2e7836102b617b41228e7b0fda010c53e4019853e055c1628019006902ce14f800d070a02bc0ab82e90166030c10f40b382c60a7c00680af02ae0ba4031831705fa07ac16740af853e0a9204bc29f0c1e01a416d8163059605540a982bb015a02bc00684d5012e3f441c2825105d2021401f8318815f0aec2f380b2815b01a406f8073056e0e1c262824b01420092034c069037100260b08008814b0b5c004407b859a060a000c00100f50286166816880c30004030409f80020a82023c2cd008d026616685da812f0b3409e40918002052a047c0010389022e0008246810b0b3486e4079859a078a03bc2cd021901d6000902480db1df40044063859a3efa02ac0011af5014e3c28008809f1714004404b822e0022024d0190011010e1668fea80830b34353403d813e002201dc0a1001100e60008ec2806f03bc004403188a20022015c0010cf9009e000876280470b34764826e8043000409d40178002005c09d4019839a036c2e0401795e6119c0ae401195e62c8c53690cb01450026004801e8017000430f86768013008417189f5004203644f98001004e0b644f880090042004406c89db0c5e00641c18023032200c417b82f505c627a400b800b069a275c4f5804913da142c29d86b51c2e02741054027800227c4004801113b618bc011819100320e0c4f1827f05862802011c001002200641c189f113c6002401089db05c628644ec8f550fde219c011862f08ca27aa011c02105c627d200cc29f0042004417180090046015400c8027182e05dc08e40278022006414f8023032e0e9c01082e3001201540138325002e145c0a78098804f0b3414f89e300420b8c004802300aa027406f89db0c4a15242718f1b13b9008e0008019053e008400882e30012278c01183a5074e009c21683150c4a0f9c0628407052200ac0c98031067a00dc0a78516806f278c01080d905c6047c51c827f146900c64f18009004203641718a1906ca1fbc433804913e500ae4f18009004203641718a19032202044ec81c11eaa1fbc433873113e9009e00883a713c6002401080d9053e0b8c01e80270a36101c0be80c1010e046c03b4027859a378439481bf0a4a078c26282bb032601e47b64023853e17bc008401980220a7c00c85ef00020064010800905160b04134401980220a7c01087db032e02e403a8fed0456000401089e30012276c17189f103a627d410882d31e55004601189e8801700041348009859a002c00480210022036401382e3005600c42cb8019203a01ac87c874d01163f5408f804104862cdc1bf4019800200ac14f80210012004406c801880630044004829f029900ae0088027001208f400580210b2e009c00b400b8002002400880271e0e002c015839504c2164a015c0010022008414f80091e0e036403580198392037a008c02101b20b34000802700120084171829f0062004409280ed02f2420418283f3038200ac0fe80188057442402682430325004614f8073006e00c40138009037e0a0412b8011017e144c199802b05ca1552008c021001200dc0218010806f00241554031853e07ec10d4027806207ec00082cd004200240188027024a4204141829f024e44944f6829f023e055c07940318042036416689e3053e00840048031006e01cc77380f50172062c7dd835506b200e43d487ed023e0bba01cc00113da0a7c4f88039025a281a01bc00113da0a7c4f88ff105560e3479680590442033c5264031859a02b47c683ab1e0e00dc840825c804f036401040119396064a004c00907060a7c0108027066a) (ReplayFast.packedGroup 5 0xc008800f073a006430782db053e02b4078801a80230e141c381bf053e04ac00b812918ca0e941f1801d005a101412f400f85b6004c003800f1ada319c3cf887302ba008400d834b212e0b9c5684003800e0024002801f028200341c2838705b6004c00a808303220fc42f38017015e11d4008802b06ae01940018e9103b60afc107802303b1004600380af08ea0644009801705b62bd40438011073a008e175801a80230ef46b686250d5e11e403d81ef043d00360038009000a007c0a08013002a020c14f82890c1e003400880070046161c14f800d074a0e9c16d819101122bd4012842d012a067402d40258c4a08340258a9080470a7c00683a505b6004c0c881d10112008c04c80f1005a10142888315008a006a011c4c50142015a00dc02115d62bd4862804915822a4411481b502ba00845758af515a2431484b8ac110ee15f41564019828e11d48184017853e005c30783f4802f075c0268224802b05fc1894011836e145403040058012001c0bf831305b60014010800915ea012400f815d1522004443b829d03e1004614f80a6800b001c004817f06260024002800f85b62bd2002c021000e14240048165000a3e74633803b007a0e7429d80490e46057c2ab88c915222bac196846b0222003c43b887910ce07743ca81710ef237dc7478ad1080618ac3588138801f057439f829d0232017455440058042012439780070a1200243cf87a710e621c474786af02ba2a44002834a8013001c0c880090022003a009c291182e096c38c8715007d00460ae80211cf60c7c18e82db14dd003e00480070322007c0ae802114ca0c7485487ef0f42219c16d8b2500922a5c0078175158d003e3d08c67053e029c0d640099646008400782e3003e003c3948009063a057c0038071051a2cbc39180490a7643145508acd002214240098365028a1fb43f7862501fe1e84200903d013a06ca009c00702ca0cfc19e8ab91d3a2b7a008c007218a2b340248aa10a760c740378adf067a0d940a282c70fde189435787a1207a319c04e816c801f001c0c880108013001c0c88a6c800f001c01080170012003c5bf801305c62e02009ce7b20ee3c0c178887b16de1f4c130805316e1003e00482e30146001c0b780208013001c00b800f164600245a5400f800e2a1a005c7290e4e009a003c01f0326008400b800f0592002c0b182cb000e004c00d8023002a0e1420e801907520e9c1358041043d006620e8427070a0f94011829f05b6058c1658019004a0e9404c824b005a011c30e821f0632026c12a8222804b007416d8ed91fda024410f85130f7607fa00cc41d084e0e1401182db02c6)) (q (ReplayFast.packedGroup 4 0x360038011001a2ba454b831b032229940048b2505c6028c1a190a9078e01b2008c00700060644010800100220e0c1c3803114ca2ba458d831d053e003c171828d218a13940cc8ac7021e0dac56b400f800a000c00380010146009c15e864b0a12003c0ce80a880230084018822d042e0a7c0018007081a0004574822b002600447098e1b05c2024c3888ac706a63c3c0f68e1e8027000c0038ae91c9a38bc38882e101263944563835301a100460178edc800f001c0068a7c801f04fc0d08056801b00c40104007804200c4010801f15d2000c1428007001a05fc1a0831f1eaa09f43f7886716360b24002872f07060c1c0078f7d02460abc02a842c801f0c1c1c1826d0946113435786251e69001e0038a65000600340bf8ae9003e0d0418f827d16362f3c1308ac7015601fa006cb25001a05fc54b826105c60b7405582b501450036592800f001a0002007c50900062ba418d82bd001d003657482ff0d0a1fb43d4800d001e010c710847508e604c426683a5074e007c17f8195057604fa007c2e301450036003800d05c62d82006c003000e1a143f688730f520c6c2b081e71c42359c027861716b204c40658b530caa42e2004ca9700920082003c16b0509001637e800380122bcc0048ae90012001c0c88005002a007c0a08013001a) (ReplayFast.packedGroup 2 0x1f004200c4003800500022ba4004819114ca0c7414f800b0006009c007864b070e0a62001c007000637840108ae905c601c41468b1b0332086413e8ad7158e0cfc74e8aae8013000c0038a9715d200340c88a6500122c9417180a30dd60d0c376850900da2b5c29a83211635))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25613 : (runProg 6 (evenMask 217) (s25613,get4 s25613 0) p25613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h64 h72 h76 h80 h84 h88 h103 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z4761 u72 72),Z1042,Z1042⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u84 Z2667 84),Z7364,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z3899 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1316,(R (R Z4931 u12 12) u76 76),Z1316,Z1316⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,(R Z2839 u103 103)⟩,⟨⟨(R u65 Z434 65),(R Z4146 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2294 u76 76),Z6412,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3055⟩,⟨⟨(R Z745 u16 16),(R (R Z4522 u96 96) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1736,Z5311,Z1736,Z1736⟩,⟨(R u49 Z2505 49),Z6839,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R Z4820 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1960,(R Z5713 u96 96),Z1960,Z1960⟩,⟨(R u113 Z2720 113),(R Z7559 u123 123),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z258,(R Z4022 u72 72),Z258,Z258⟩,⟨Z1350,(R (R Z4963 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2185,Z6084,Z2185,Z2185⟩,(R u49 Z2895 49)⟩,⟨⟨Z503,Z4246,Z503,Z503⟩,⟨(R u29 Z1505 29),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z6536,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3105⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4606,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1788,(R Z5483 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z6874,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1165,(R Z4859 u72 72),Z1165,Z1165⟩,⟨(R u40 Z2032 40),Z5787,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2775,Z7734,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4070 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1376,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1376,Z1376⟩,⟨Z2222,Z6192,Z2222,Z2222⟩,Z2975⟩,⟨⟨(R Z536 u12 12),Z4366,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6641,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3229⟩,⟨⟨Z927,Z4694,Z927,Z927⟩,⟨(R u40 Z1823 40),(R Z5543 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2557 113),Z7047,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4911 u12 12) u76 76),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨(R u40 Z2049 40),(R Z5836 u103 103),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2801,(R Z7789 u123 123),Z2801,Z2801⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4097 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1426,(R (R Z5000 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2259,Z6276,Z2259,Z2259⟩,Z2996⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4454,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5171 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2398 45),Z6720,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u128 Z3307 128)⟩,⟨⟨Z988,(R (R (R Z4739 u12 12) u72 72) u76 76),Z988,Z988⟩,⟨Z1846,Z5611,Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z7165 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),(R Z4771 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R Z5682 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2671,Z7383,Z2671,Z2671⟩⟩,⟨⟨(R u84 Z183 84),(R Z3978 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1324,(R (R Z4935 u12 12) u76 76),Z1324,Z1324⟩,⟨Z2159,Z6006,Z2159,Z2159⟩,(R u40 Z2846 40)⟩,⟨⟨(R u65 Z447 65),Z4175,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3062⟩,⟨⟨(R u80 Z756 80),(R Z4539 u96 96),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1752,(R Z5446 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2510 113),Z6845,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z4827 u72 72) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u104 104),(R Z5753 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2743,Z7612,Z2743,Z2743⟩⟩,⟨⟨Z267,(R Z4038 u72 72),Z267,Z267⟩,⟨Z1355,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1355,Z1355⟩,⟨Z2189,Z6104,Z2189,Z2189⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z507 u76 76),Z4314,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),Z6556,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4632 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,Z5489,Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z6911,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1172 u24 24),(R Z4872 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2036 40),(R Z5793 u103 103),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2779,Z7749,Z2779,Z2779⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4077 u12 12) u76 76) u96 96),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R Z4986 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2237,Z6212,Z2237,Z2237⟩,Z2982⟩,⟨⟨Z554,Z4394,Z554,Z554⟩,⟨(R u29 Z1566 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2363 109),Z6660,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3245 128)⟩,⟨⟨Z953,Z4706,Z953,Z953⟩,⟨Z1827,(R Z5563 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2576 49),Z7084,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R Z4916 u12 12) u76 76),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨Z2809,(R Z7821 u123 123),Z2809,Z2809⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4104 u12 12) u76 76),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u84 Z1448 84),(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2266 u12 12),Z6352,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3003⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5184,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2420 109),Z6743,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R Z3315 u96 96) 128)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1853,Z5615,Z1853,Z1853⟩,⟨Z2628,Z7275,Z2628,Z2628⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z4782 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u40 Z1928 40),(R Z5686 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2675,Z7490,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z221 65),(R Z3994 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1335,Z1335⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,(R u128 Z2868 128)⟩,⟨⟨Z466,Z4206,Z466,Z466⟩,⟨(R u93 Z1495 93),(R (R Z5024 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6496,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3072⟩,⟨⟨(R u80 Z807 80),(R Z4559 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1760,Z5464,Z1760,Z1760⟩,⟨(R u113 Z2515 113),Z6853,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1135 88),(R Z4835 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1975,(R Z5764 u103 103),Z1975,Z1975⟩,⟨Z2750,Z7698,Z2750,Z2750⟩⟩,⟨⟨Z272,(R (R Z4051 u12 12) u76 76),Z272,Z272⟩,⟨Z1359,(R (R Z4972 u12 12) u76 76),Z1359,Z1359⟩,⟨Z2199,Z6128,Z2199,Z2199⟩,Z2952⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R u93 Z1533 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),Z6584,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z906 u20 20),(R Z4646 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1814 u103 103),Z5502,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6948,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨(R u88 Z1180 88),(R Z4886 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u40 Z2040 40),Z5810,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2785,(R Z7757 u123 123),Z2785,Z2785⟩⟩,⟨⟨Z310,(R (R Z4084 u12 12) u76 76),Z310,Z310⟩,⟨(R Z1409 u123 123),(R (R (R Z4991 u12 12) u76 76) u96 96),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R Z2241 u123 123),(R Z6228 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z2988⟩,⟨⟨Z558,Z4414,Z558,Z558⟩,⟨(R u93 Z1590 93),Z5097,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z6680,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z960 u20 20),Z4714,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u40 Z1831 40),Z5578,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2586 49),Z7125,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2116 109),Z5942,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2822,(R Z7835 u123 123),Z2822,Z2822⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4110 u12 12) u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u29 Z1470 29),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2273,Z6368,Z2273,Z2273⟩,Z3011⟩,⟨⟨(R Z694 u16 16),Z4494,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5232,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6773,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1860,(R Z5653 u96 96),Z1860,Z1860⟩,⟨(R Z2651 u20 20),Z7311,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z4811 u72 72),Z1101,Z1101⟩,⟨(R u40 Z1940 40),Z5704,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2708 113),Z7546,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4010 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R Z4959 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2181,Z6052,Z2181,Z2181⟩,(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨Z491,Z4226,Z491,Z491⟩,⟨(R u29 Z1501 29),(R (R Z5028 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6516,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3091 128)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4583,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1765,Z5471,Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6866,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1146,(R Z4847 u72 72),Z1146,Z1146⟩,⟨(R u40 Z1986 40),Z5777,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2768,Z7718,Z2768,Z2768⟩⟩,⟨⟨Z290,(R (R Z4063 u12 12) u76 76),Z290,Z290⟩,⟨Z1369,(R (R Z4976 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2212,(R Z6164 u123 123),Z2212,Z2212⟩,Z2962⟩,⟨⟨Z532,Z4350,Z532,Z532⟩,⟨(R Z1552 u96 96),(R (R Z5045 u12 12) u76 76),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2338 45),Z6630,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z923 84),Z4670,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u40 Z1819 40),Z5527,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2553 113),Z7016,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3855,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1186,(R Z4902 u72 72),Z1186,Z1186⟩,⟨(R u40 Z2045 40),(R Z5829 u103 103),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2791,Z7778,Z2791,Z2791⟩⟩,⟨⟨Z322,(R (R (R Z4091 u12 12) u76 76) u103 103),Z322,Z322⟩,⟨Z1413,(R (R Z4996 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2247,Z6256,Z2247,Z2247⟩,Z2992⟩,⟨⟨(R Z562 u76 76),Z4434,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1594 93),(R Z5130 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),(R Z6684 u123 123),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u84 Z971 84),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u40 Z1835 40),Z5595,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2590 49),(R Z7143 u123 123),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨(R u93 Z1293 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5968,Z2133,Z2133⟩,Z2835⟩,⟨⟨(R u1 Z408 1),(R (R Z4118 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),(R (R Z5012 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2280,Z6388,Z2280,Z2280⟩,Z3019⟩,⟨⟨(R u80 Z709 80),Z4502,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3333⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R Z4756 u72 72),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1867 u104 104),Z5665,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2660,Z7344,Z2660,Z2660⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1044 29),(R Z4765 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1885 45),Z5671,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2668,Z7367,Z2668,Z2668⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1321,(R (R Z4932 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2152,Z5996,Z2152,Z2152⟩,Z2840⟩,⟨⟨(R u65 Z440 65),(R Z4158 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6416,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3056⟩,⟨⟨(R Z747 u16 16),(R Z4526 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R Z5423 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6841,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),(R Z4823 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,(R Z5716 u96 96),Z1967,Z1967⟩,⟨Z2731,Z7581,Z2731,Z2731⟩⟩,⟨⟨Z261,(R Z4026 u72 72),Z261,Z261⟩,⟨Z1352,(R (R Z4964 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2186,Z6088,Z2186,Z2186⟩,(R u49 Z2908 49)⟩,⟨⟨Z504,Z4247,Z504,Z504⟩,⟨(R u29 Z1506 29),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2326 109),Z6544,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4610,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R Z5484 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6875,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z4860 u72 72) u103 103),Z1167,Z1167⟩,⟨(R u40 Z2033 40),Z5788,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2776,Z7735,Z2776,Z2776⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4071 u12 12) u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1378,(R (R Z4981 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2224,Z6196,Z2224,Z2224⟩,Z2976⟩,⟨⟨(R Z537 u12 12),(R Z4378 u96 96),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1557 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6644,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z929,Z4696,Z929,Z929⟩,⟨(R u40 Z1824 40),Z5545,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2558 113),Z7059,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1231 88),(R (R Z4912 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u40 Z2050 40),(R Z5837 u103 103),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2802,(R Z7794 u123 123),Z2802,Z2802⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4098 u12 12) u76 76),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5001 u12 12) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2263,Z6280,Z2263,Z2263⟩,Z2997⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4455,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5173,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2409 109),Z6724,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z7221,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),(R Z4772 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z5683 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2672 84),(R Z7386 u123 123),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3979 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1327,(R (R Z4936 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2170,Z6008,Z2170,Z2170⟩,(R u40 Z2852 40)⟩,⟨⟨(R u65 Z452 65),Z4183,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3066⟩,⟨⟨(R u80 Z758 80),(R Z4542 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1755,Z5449,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6849,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R (R Z4830 u72 72) u103 103),Z1128,Z1128⟩,⟨(R Z1972 u104 104),Z5757,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2745,Z7618,Z2745,Z2745⟩⟩,⟨⟨Z268,(R Z4042 u72 72),Z268,Z268⟩,⟨Z1356,(R (R Z4969 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2191,Z6108,Z2191,Z2191⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z508 u76 76),Z4318,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z5037 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2331 45),(R Z6564 u123 123),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4634 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,Z5499,Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6923,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1174,(R (R Z4879 u72 72) u103 103),Z1174,Z1174⟩,⟨(R u40 Z2037 40),Z5797,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2780,Z7751,Z2780,Z2780⟩⟩,⟨⟨Z300,(R (R (R Z4078 u12 12) u76 76) u96 96),Z300,Z300⟩,⟨Z1386,(R (R Z4987 u12 12) u76 76),Z1386,Z1386⟩,⟨(R Z2238 u123 123),Z6216,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z2985⟩,⟨⟨Z555,Z4402,Z555,Z555⟩,⟨(R u29 Z1567 29),(R (R Z5054 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),Z6664,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z957 u20 20),Z4708,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1828,(R Z5564 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2577 49),Z7118,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R (R Z4917 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u45 Z2084 45),Z5874,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,(R Z7825 u123 123),Z2810,Z2810⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4105 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u84 Z1454 84),(R (R (R Z5005 u12 12) u76 76) u96 96),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2269,Z6360,Z2269,Z2269⟩,Z3005⟩,⟨⟨Z671,Z4474,Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5192,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2421 109),Z6757,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 (R Z3316 u96 96) 128)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1854,Z5616,Z1854,Z1854⟩,⟨Z2645,Z7278,Z2645,Z2645⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R Z4803 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u40 Z1936 40),Z5696,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2682 49),(R Z7520 u123 123),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3998 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,(R (R Z4956 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2178,(R Z6024 u123 123),Z2178,Z2178⟩,(R u88 Z2870 88)⟩,⟨⟨Z469,(R Z4210 u96 96),Z469,Z469⟩,⟨(R u93 Z1497 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z6500,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4570,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨Z1761,(R Z5465 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2516 113),Z6863,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1136 88),(R Z4836 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1976 u104 104),(R Z5766 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2751,Z7701,Z2751,Z2751⟩⟩,⟨⟨Z281,(R (R Z4054 u12 12) u76 76),Z281,Z281⟩,⟨Z1360,(R (R Z4973 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,Z2953⟩,⟨⟨Z525,(R Z4338 u103 103),Z525,Z525⟩,⟨(R u93 Z1534 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6588,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z907 u20 20),Z4654,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,(R Z5513 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6982,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3849,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1181 88),(R Z4887 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u40 Z2041 40),(R Z5818 u103 103),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2786,(R Z7761 u123 123),Z2786,Z2786⟩⟩,⟨⟨Z316,(R (R Z4086 u12 12) u76 76),Z316,Z316⟩,⟨(R Z1410 u123 123),(R (R Z4992 u12 12) u76 76),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨Z2242,Z6240,Z2242,Z2242⟩,Z2989⟩,⟨⟨(R Z559 u76 76),Z4418,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),(R Z5107 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),(R Z6681 u123 123),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u84 Z967 84),Z4726,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1832,Z5588,Z1832,Z1832⟩,⟨(R u49 Z2587 49),Z7132,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z5956,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2828,(R Z7844 u123 123),Z2828,Z2828⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4111 u12 12) u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u29 Z1474 29),(R (R (R Z5009 u12 12) u76 76) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2274,Z6376,Z2274,Z2274⟩,Z3012⟩,⟨⟨(R Z695 u16 16),Z4496,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5234,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6774,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3323⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R Z4748 u12 12) u72 72) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1864,(R Z5658 u96 96),Z1864,Z1864⟩,⟨(R Z2652 u20 20),Z7313,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z4813 u72 72),Z1102,Z1102⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R Z7550 u123 123),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,(R Z4011 u72 72),Z244,Z244⟩,⟨Z1345,(R (R Z4960 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,(R u128 Z2877 128)⟩,⟨⟨Z492,Z4234,Z492,Z492⟩,⟨(R u29 Z1502 29),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6520,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3095 128)⟩,⟨⟨Z830,Z4587,Z830,Z830⟩,⟨Z1782,Z5472,Z1782,Z1782⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z4848 u72 72),Z1148,Z1148⟩,⟨(R u40 Z1987 40),Z5778,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2769,Z7719,Z2769,Z2769⟩⟩,⟨⟨Z291,(R (R Z4065 u12 12) u76 76),Z291,Z291⟩,⟨Z1370,(R (R Z4977 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2217,Z6172,Z2217,Z2217⟩,Z2963⟩,⟨⟨(R Z533 u12 12),Z4352,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1553,(R (R Z5046 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6632,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3196 128)⟩,⟨⟨(R u84 Z924 84),Z4674,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1820,Z5529,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R Z7020 u123 123),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3857,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1187,(R (R Z4906 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u40 Z2046 40),(R Z5830 u103 103),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2795,Z7779,Z2795,Z2795⟩⟩,⟨⟨Z323,(R (R (R Z4092 u12 12) u76 76) u103 103),Z323,Z323⟩,⟨Z1414,(R (R Z4997 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2248,Z6260,Z2248,Z2248⟩,Z2993⟩,⟨⟨(R Z563 u76 76),Z4442,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1595 93),Z5148,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u128 Z3301 128)⟩,⟨⟨(R u84 Z972 84),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u40 Z1836 40),(R Z5598 u96 96),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2591 49),Z7152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u93 Z1299 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,(R Z2836 u103 103)⟩,⟨⟨(R u1 Z414 1),(R (R Z4119 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1483 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2282,Z6392,Z2282,Z2282⟩,Z3023⟩,⟨⟨(R u80 Z711 80),Z4506,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1712,Z5273,Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6809,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4757 u72 72) u96 96),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1868,Z5666,Z1868,Z1868⟩,⟨Z2662,Z7346,Z2662,Z2662⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1051 29),(R Z4766 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1905 109),Z5676,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2669 84),Z7377,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1322,(R (R Z4933 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2156,Z6002,Z2156,Z2156⟩,Z2841⟩,⟨⟨(R u65 Z441 65),(R Z4159 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6424,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3060⟩,⟨⟨(R Z748 u16 16),(R Z4534 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,Z5441,Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6842,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R Z4824 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,(R (R Z5727 u96 96) u103 103),Z1968,Z1968⟩,⟨Z2734,Z7583,Z2734,Z2734⟩⟩,⟨⟨Z262,(R Z4030 u72 72),Z262,Z262⟩,⟨Z1353,(R (R Z4965 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2187,Z6092,Z2187,Z2187⟩,Z2916⟩,⟨⟨Z505,Z4250,Z505,Z505⟩,⟨(R u29 Z1507 29),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),Z6548,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4626 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z5485 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2527 49),(R Z6876 u123 123),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1169 u24 24),(R Z4864 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2034 40),(R Z5791 u103 103),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2777,Z7738,Z2777,Z2777⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4074 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1380,(R (R Z4982 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2230,Z6200,Z2230,Z2230⟩,Z2978⟩,⟨⟨Z550,Z4386,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5051 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),(R Z6648 u123 123),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z934,Z4698,Z934,Z934⟩,⟨(R u40 Z1825 40),Z5550,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2574,Z7061,Z2574,Z2574⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u40 Z2051 40),Z5843,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2804,Z7818,Z2804,Z2804⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4102 u12 12) u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u84 Z1441 84),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2264 u12 12),Z6284,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z2998⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4458,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5177,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2411 109),Z6726,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u128 (R Z3313 u96 96) 128)⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,Z5613,Z1848,Z1848⟩,⟨(R u113 Z2617 113),Z7245,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R (R Z4773 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,(R Z5684 u103 103),Z1924,Z1924⟩,⟨(R u84 Z2673 84),(R Z7390 u123 123),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z194,(R Z3982 u72 72),Z194,Z194⟩,⟨Z1329,(R (R Z4952 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2171,Z6012,Z2171,Z2171⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨(R u93 Z1493 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3067⟩,⟨⟨(R u80 Z760 80),(R Z4546 u96 96),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1756,Z5451,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6850,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),(R Z4831 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1973 u104 104),Z5759,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2748,(R Z7625 u123 123),Z2748,Z2748⟩⟩,⟨⟨Z269,(R Z4046 u72 72),Z269,Z269⟩,⟨Z1357,(R (R Z4970 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2197,Z6116,Z2197,Z2197⟩,(R Z2942 u123 123)⟩,⟨⟨(R Z509 u76 76),Z4322,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6576,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z883,(R Z4638 u103 103),Z883,Z883⟩,⟨(R Z1812 u103 103),Z5500,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6925,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1175 88),(R (R Z4880 u72 72) u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u40 Z2038 40),Z5807,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2782,(R Z7752 u123 123),Z2782,Z2782⟩⟩,⟨⟨Z308,(R (R (R Z4079 u12 12) u76 76) u96 96),Z308,Z308⟩,⟨Z1407,(R (R Z4988 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2239 u123 123),Z6220,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z2986⟩,⟨⟨Z556,Z4406,Z556,Z556⟩,⟨(R u29 Z1568 29),(R (R Z5055 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2365 109),(R Z6668 u123 123),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z958 u20 20),Z4710,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u40 Z1829 40),Z5567,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2578 49),Z7119,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R Z4918 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5910,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2815,(R Z7828 u123 123),Z2815,Z2815⟩⟩,⟨⟨Z354,(R (R Z4106 u12 12) u76 76),Z354,Z354⟩,⟨(R (R Z1462 u76 76) u96 96),(R (R (R Z5006 u12 12) u76 76) u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2270,Z6364,Z2270,Z2270⟩,Z3006⟩,⟨⟨Z688,(R Z4482 u103 103),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2424 109),Z6766,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3318⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1858,(R Z5627 u103 103),Z1858,Z1858⟩,⟨Z2649,Z7279,Z2649,Z2649⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z4804 u72 72),Z1091,Z1091⟩,⟨(R u40 Z1937 40),Z5698,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2694 49),Z7532,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4002 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z4957 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2179,Z6040,Z2179,Z2179⟩,(R u128 Z2871 128)⟩,⟨⟨Z478,Z4218,Z478,Z478⟩,⟨(R u93 Z1499 93),(R (R Z5026 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6508,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4574,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1762,Z5466,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1139,(R Z4842 u72 72),Z1139,Z1139⟩,⟨(R u40 Z1983 40),(R Z5767 u103 103),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2754,(R Z7703 u123 123),Z2754,Z2754⟩⟩,⟨⟨Z282,(R (R Z4055 u12 12) u76 76),Z282,Z282⟩,⟨Z1362,(R (R Z4974 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2210,Z6144,Z2210,Z2210⟩,Z2958⟩,⟨⟨Z530,Z4342,Z530,Z530⟩,⟨(R u93 Z1535 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6592,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u84 Z920 84),Z4662,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1817 u103 103),(R Z5521 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z7002,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3850,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1182 88),(R Z4888 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u40 Z2042 40),(R Z5822 u103 103),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2787,Z7776,Z2787,Z2787⟩⟩,⟨⟨Z320,(R (R Z4087 u12 12) u76 76),Z320,Z320⟩,⟨(R Z1411 u123 123),(R (R Z4993 u12 12) u76 76),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2243,Z6244,Z2243,Z2243⟩,Z2990⟩,⟨⟨(R Z560 u76 76),Z4422,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1592 93),Z5108,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),(R Z6682 u123 123),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3295 128)⟩,⟨⟨(R u84 Z969 84),Z4730,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1833,(R Z5590 u103 103),Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z7138,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2831,(R Z7846 u123 123),Z2831,Z2831⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4114 u12 12) u76 76),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1475 29),(R (R (R Z5010 u12 12) u76 76) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2276,Z6380,Z2276,Z2276⟩,Z3016⟩,⟨⟨Z696,Z4498,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5253,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6795,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3325⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R Z1865 u104 104),(R Z5662 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2653 u20 20),(R Z7318 u123 123),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,(R Z4814 u72 72),Z1112,Z1112⟩,⟨Z1956,Z5706,Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7552,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R Z4014 u72 72),Z247,Z247⟩,⟨Z1347,(R (R Z4961 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2183,Z6068,Z2183,Z2183⟩,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨Z495,Z4236,Z495,Z495⟩,⟨(R u29 Z1503 29),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2323 109),Z6524,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1783,Z5476,Z1783,Z1783⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,(R (R Z4849 u72 72) u96 96),Z1160,Z1160⟩,⟨Z1995,Z5784,Z1995,Z1995⟩,⟨Z2770,Z7723,Z2770,Z2770⟩⟩,⟨⟨Z292,(R (R Z4066 u12 12) u76 76),Z292,Z292⟩,⟨Z1374,(R (R Z4978 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2219,Z6180,Z2219,Z2219⟩,Z2965⟩,⟨⟨(R Z534 u12 12),Z4354,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6636,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨(R u84 Z925 84),Z4682,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1821,Z5531,Z1821,Z1821⟩,⟨(R u113 Z2555 113),Z7022,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z4907 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u40 Z2047 40),(R Z5831 u103 103),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2796,Z7783,Z2796,Z2796⟩⟩,⟨⟨Z340,(R (R Z4094 u12 12) u76 76),Z340,Z340⟩,⟨Z1417,(R (R Z4998 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2250,Z6268,Z2250,Z2250⟩,Z2994⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨(R Z1604 u96 96),Z5155,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u45 Z2396 45),(R Z6696 u123 123),(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R u128 Z3302 128)⟩,⟨⟨Z979,(R (R (R Z4737 u12 12) u72 72) u76 76),Z979,Z979⟩,⟨(R u40 Z1837 40),(R Z5609 u103 103),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2602 113),(R Z7156 u123 123),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3885,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1304,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1304,Z1304⟩,⟨Z2145,Z5980,Z2145,Z2145⟩,(R Z2837 u103 103)⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1484 93),(R (R Z5014 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2285,(R Z6396 u123 123),Z2285,Z2285⟩,Z3052⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨Z1734,Z5275,Z1734,Z1734⟩,⟨(R u49 Z2493 49),Z6813,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3337⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z4758 u72 72),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1869 u104 104),Z5668,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2663 84),(R Z7351 u123 123),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),(R Z4770 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z5679,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),Z7380,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1323,(R (R Z4934 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2157,Z6004,Z2157,Z2157⟩,(R u40 Z2843 40)⟩,⟨⟨(R u65 Z446 65),Z4170,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),Z6428,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3061⟩,⟨⟨(R u80 Z755 80),(R Z4538 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,Z5444,Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6843,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u88 Z1124 88),(R Z4826 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,(R Z5746 u96 96),Z1969,Z1969⟩,⟨Z2742,Z7592,Z2742,Z2742⟩⟩,⟨⟨Z263,(R Z4034 u72 72),Z263,Z263⟩,⟨Z1354,(R (R Z4966 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2188,(R Z6096 u123 123),Z2188,Z2188⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z506 u76 76),Z4313,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1508 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4630 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R Z5486 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2528 49),Z6890,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u24 24),(R Z4867 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2035 40),(R Z5792 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2778,Z7748,Z2778,Z2778⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4075 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1382,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1382,Z1382⟩,⟨(R Z2236 u123 123),Z6208,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z2979⟩,⟨⟨Z551,(R Z4390 u103 103),Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6656,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z936,Z4702,Z936,Z936⟩,⟨Z1826,Z5554,Z1826,Z1826⟩,⟨Z2575,(R Z7066 u123 123),Z2575,Z2575⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z4915 u12 12) u76 76),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u40 Z2052 40),Z5863,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2807,Z7819,Z2807,Z2807⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4103 u12 12) u76 76),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1443,(R (R (R Z5003 u12 12) u76 76) u96 96),Z1443,Z1443⟩,⟨(R Z2265 u12 12),(R Z6288 u123 123),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3000⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4466,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5183,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),Z6737,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1852,Z5614,Z1852,Z1852⟩,⟨(R Z2626 u123 123),Z7252,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z4781 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u40 Z1925 40),(R Z5685 u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u84 Z2674 84),(R Z7395 u123 123),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3990 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1330,(R (R Z4953 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2176,Z6016,Z2176,Z2176⟩,Z2867⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨(R u93 Z1494 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),(R Z6444 u123 123),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3068⟩,⟨⟨Z776,(R Z4550 u96 96),Z776,Z776⟩,⟨Z1759,(R Z5459 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2514 113),Z6851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),(R Z4834 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1974 u104 104),(R Z5761 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2749,(R Z7695 u123 123),Z2749,Z2749⟩⟩,⟨⟨Z270,(R (R Z4050 u12 12) u76 76),Z270,Z270⟩,⟨Z1358,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1358,Z1358⟩,⟨Z2198,Z6120,Z2198,Z2198⟩,Z2946⟩,⟨⟨(R Z511 u76 76),(R Z4326 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5039 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),Z6580,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3158⟩,⟨⟨(R Z904 u20 20),(R Z4642 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1813 u103 103),Z5501,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6930 u123 123),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1178 88),(R (R Z4881 u72 72) u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u40 Z2039 40),Z5808,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2784,Z7754,Z2784,Z2784⟩⟩,⟨⟨Z309,(R (R Z4083 u12 12) u76 76),Z309,Z309⟩,⟨(R Z1408 u123 123),(R (R Z4990 u12 12) u76 76),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R Z2240 u123 123),Z6224,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z2987⟩,⟨⟨Z557,Z4407,Z557,Z557⟩,⟨(R u29 Z1569 29),(R (R Z5056 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6676,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 Z3291 128)⟩,⟨⟨(R Z959 u20 20),Z4711,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u40 Z1830 40),Z5577,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2579 49),Z7124,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1266 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z5938,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2818,(R Z7830 u123 123),Z2818,Z2818⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4107 u12 12) u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u29 Z1468 29),(R (R (R Z5007 u12 12) u76 76) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2271,Z6366,Z2271,Z2271⟩,Z3009⟩,⟨⟨(R Z692 u16 16),Z4490,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5219,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,Z3319⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1859,(R Z5628 u103 103),Z1859,Z1859⟩,⟨(R Z2650 u20 20),(R Z7285 u123 123),(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z4808 u72 72),Z1095,Z1095⟩,⟨(R u40 Z1939 40),Z5701,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2705,(R Z7537 u123 123),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4006 u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1341,Z1341⟩,⟨Z2180,Z6048,Z2180,Z2180⟩,(R u88 Z2873 88)⟩,⟨⟨(R Z483 u12 12),(R Z4222 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,(R (R Z5027 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6512,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3090 128)⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4582,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1763,Z5469,Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6865,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z4846 u72 72),Z1140,Z1140⟩,⟨(R u40 Z1984 40),Z5776,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2757,(R Z7716 u123 123),Z2757,Z2757⟩⟩,⟨⟨Z283,(R (R Z4062 u12 12) u76 76),Z283,Z283⟩,⟨Z1368,(R (R Z4975 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2211,Z6148,Z2211,Z2211⟩,Z2959⟩,⟨⟨Z531,Z4346,Z531,Z531⟩,⟨(R u93 Z1536 93),(R (R Z5044 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),(R Z6596 u123 123),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3183⟩,⟨⟨(R u84 Z922 84),Z4666,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨(R u113 Z2552 113),(R Z7007 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1184 88),(R Z4901 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u40 Z2044 40),(R Z5828 u103 103),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2789,Z7777,Z2789,Z2789⟩⟩,⟨⟨Z321,(R (R (R Z4090 u12 12) u76 76) u103 103),Z321,Z321⟩,⟨(R Z1412 u123 123),(R (R (R Z4994 u12 12) u76 76) u103 103),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨Z2245,Z6252,Z2245,Z2245⟩,Z2991⟩,⟨⟨(R Z561 u76 76),Z4430,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1593 93),Z5128,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),(R Z6683 u123 123),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 Z3296 128)⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1834,Z5592,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z7139,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z5964,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z2834 u103 103)⟩,⟨⟨Z406,(R (R Z4115 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1476 29),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2279,Z6384,Z2279,Z2279⟩,Z3018⟩,⟨⟨(R u80 Z708 80),Z4499,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5257,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6799,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3328⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1866 u104 104),Z5663,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2654 u20 20),Z7323,(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z4819 u72 72),Z1114,Z1114⟩,⟨Z1957,(R (R Z5709 u96 96) u103 103),Z1957,Z1957⟩,⟨(R u113 Z2719 113),(R Z7555 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z249,(R (R Z4018 u72 72) u103 103),Z249,Z249⟩,⟨Z1349,(R (R Z4962 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2184,Z6080,Z2184,Z2184⟩,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨Z502,Z4238,Z502,Z502⟩,⟨(R u29 Z1504 29),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2324 109),(R Z6528 u123 123),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1786,(R Z5481 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2524 49),(R Z6872 u123 123),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R (R Z4852 u72 72) u96 96),Z1161,Z1161⟩,⟨Z1996,Z5785,Z1996,Z1996⟩,⟨Z2774,(R Z7725 u123 123),Z2774,Z2774⟩⟩,⟨⟨Z293,(R (R Z4067 u12 12) u76 76),Z293,Z293⟩,⟨Z1375,(R (R Z4979 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2220,Z6184,Z2220,Z2220⟩,Z2970⟩,⟨⟨(R Z535 u12 12),Z4362,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5048 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6640,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩,⟨⟨Z926,Z4686,Z926,Z926⟩,⟨Z1822,(R Z5541 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R Z7029 u123 123),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1200,Z1200⟩,⟨(R u40 Z2048 40),(R Z5835 u103 103),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2797,(R Z7785 u123 123),Z2797,Z2797⟩⟩,⟨⟨Z343,(R (R Z4095 u12 12) u76 76),Z343,Z343⟩,⟨Z1420,(R (R Z4999 u12 12) u76 76),Z1420,Z1420⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,Z2995⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4450,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5160,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2397 45),(R Z6704 u123 123),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u128 Z3304 128)⟩,⟨⟨Z980,(R (R (R Z4738 u12 12) u72 72) u76 76),Z980,Z980⟩,⟨Z1838,Z5610,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z7158,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1307,(R (R Z4930 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2150,Z5988,Z2150,Z2150⟩,(R Z2838 u103 103)⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,⟨(R u93 Z1485 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2291 u76 76),Z6408,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3054⟩,⟨⟨Z724,(R Z4515 u96 96),Z724,Z724⟩,⟨Z1735,(R Z5289 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2494 49),Z6829,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3339⟩,⟨⟨(R u84 Z1039 84),(R (R Z4760 u72 72) u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1870 u104 104),Z5669,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u84 Z2664 84),Z7357,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25613 ok25613)
