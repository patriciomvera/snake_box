import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s34580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345131196) (lf 9445624768634053771300) (lf 57349)) (node (lf 794653) (lf 1144021517400522768) (lf 794653) (lf 794653)) (node (lf 12819292335) (lf 1144006674530418712) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 8265105227498765598796) (lf 14832803997) (lf 14832803997))) (node (node (lf 9740205138888510980100) (lf 3424537) (lf 7305793459875714990136) (lf 9740205138888510980100)) (node (lf 1044936279962468516) (lf 123158389915744) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 1008898685977493532) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 9445363544462503018504) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973577) (lf 3342661) (lf 1062977062656868440) (lf 1140973577)) (node (lf 3288702993) (lf 1135023662652096579) (lf 3288702993) (lf 3288702993)) (node (lf 12322920488879407054918) (lf 918829992770109486) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 13429788191944845590572) (lf 675616913140924428) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 100615582834835) (lf 3162479) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 9371720687753653223440) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 7527091332868290822190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 1044943972181000206) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 2105473) (lf 7231952430489609371686) (lf 1204363)) (node (lf 55528894341157) (lf 900827138058944536) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 7895990173451506008088) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 936823494652682248) (lf 2089183) (lf 2089183))) (node (node (lf 7379382255801213173892) (lf 3309863) (lf 9076861034940148318264) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 918829986596020270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 7822203199355556839452) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986815079) (lf 882780298319101960) (lf 7986815079) (lf 7986815079))) (node (node (lf 13959831692) (lf 3539279) (lf 13959831692) (lf 13959831692)) (node (lf 31339638464533) (lf 1144037463741677664) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 1008922876038611028) (lf 15101206733) (lf 15101206733)) (node (lf 9298226494919463764140) (lf 891789696731316236) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 31337759301653) (lf 3416479) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622761) (lf 9297969740255699828752) (lf 12416622761) (lf 12416622761)) (node (lf 53332287348809) (lf 9371909855430677545006) (lf 53332287348809) (lf 53332287348809)) (node (lf 65427854778423) (lf 9445561709443177447444) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 882806686598234160) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1143997876692082712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 8264961083723387158552) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668560) (lf 108856349163547) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143932933) (lf 3375413) (lf 1062957271447437380) (lf 42333143932933)) (node (lf 95119232770189) (lf 900827140072210486) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8264961085922410414108) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 9002893888271801679880) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 3227993) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 9371630615761105649680) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 8264952087519248678956) (lf 14295916691) (lf 14295916691)) (node (lf 17248936169) (lf 8707745985290935238668) (lf 17248936169) (lf 17248936169))) (node (node (lf 48932092846089) (lf 734170311808974864) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 7896125277042280857616) (lf 1548459) (lf 1548459)) (node (lf 1007699) (lf 9298167918430513791028) (lf 1007699) (lf 1007699)) (node (lf 16577896681) (lf 891795194289455126) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1543626759) (lf 3293449) (lf 1062958370958917680) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 1008895937198424092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 9298113859841822457880) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 108857557303323) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049477) (lf 3391803) (lf 1098987168514900038) (lf 95118293049477)) (node (lf 61026184060943) (lf 1135017065582231619) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 9298113862040845713436) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908905) (lf 1098953083654438920) (lf 1908905) (lf 1908905))) (node (node (lf 117108525670533) (lf 3162467) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 819747500822282256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 8265096202707324796972) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 936838887815544846) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329101) (lf 918813493921603600) (lf 1946329101) (lf 1946329101)) (node (lf 4094009373) (lf 6420169582758764707864) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 9298167919530025418806) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 90165859450916) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548871) (lf 2089087) (lf 8781587017975575740452) (lf 548871)) (node (lf 794641) (lf 92369916723224) (lf 794641) (lf 794641)) (node (lf 17114325167) (lf 7379472332187444281368) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432583) (lf 3440925) (lf 9002893914660080746552) (lf 84122371432583)) (node (lf 1044936279962452104) (lf 139651064332414) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 6715389547731715719196) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 7305577260705321746440) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 3260743) (lf 1153051255569743960) (lf 44533509398543)) (node (lf 7717969971) (lf 1008923975214694486) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 918833291304992820) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 7674584201973245181964) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429659287) (lf 3195253) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 7527055287578597376016) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 9297978763947629002798) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 1153035862406725646) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 8658067553) (lf 8560172046994641551398) (lf 1597587)) (node (lf 10773348927598900822020) (lf 954846689523949592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 6715425574329711493144) (lf 1614019) (lf 1614019)) (node (lf 53332555800657) (lf 1130531059214909452) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379454317793767399556) (lf 3391789) (lf 9445840952411284226104) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 1008901984982138926) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 9371729701549977747484) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449927719) (lf 1152996279987863560) (lf 7449927719) (lf 7449927719))) (node (node (lf 5570224147) (lf 3391829) (lf 5570224147) (lf 5570224147)) (node (lf 93089501971846011145191444) (lf 5756068777307456864272) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027399313) (lf 1144052855092527228) (lf 14027399313) (lf 14027399313)) (node (lf 8523735087) (lf 1062926485121531916) (lf 8523735087) (lf 8523735087))) (node (node (lf 31337759301641) (lf 3539325) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 7822239221555506102288) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 8264961099116549947444) (lf 53332287332377) (lf 53332287332377)) (node (lf 13798732086115580952630) (lf 891794095985967124) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 1062950674377408560) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 878296495806578716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 7822320290746845429784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 135247849455643) (lf 827459) (lf 827459))) (node (node (lf 86321394720907) (lf 3506485) (lf 1153029265337024580) (lf 86321394720907)) (node (lf 130303739076749) (lf 954870335600754742) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 7822320292945868685340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 197919140266084) (lf 891787498916200456) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 99516071190675) (lf 3391835) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 6641530507245635469328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 7822239236948668891180) (lf 1744981) (lf 1744981)) (node (lf 15906709713) (lf 8707754992490189996044) (lf 15906709713) (lf 15906709713))) (node (node (lf 101715094462601) (lf 702640711203520528) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 7896161305839299887120) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 7822338321638029361206) (lf 1827037) (lf 1827037)) (node (lf 16577798329) (lf 8560172038198548529174) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764917767) (lf 3244301) (lf 1062963868517138480) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 1144000075715338268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 9371909843336049639448) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 1153059507275825232) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3522875) (lf 9445777909713082318918) (lf 7526974222789667537028)) (node (lf 91277957943850287122169894) (lf 954875284275494988) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 9371909845535072895004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 9076861008551869251592) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 3178857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 1008898685172187152) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 9371909854331165917228) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9224480056519836713138) (lf 5905973262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 103364630315148) (lf 963849490866135056) (lf 103364630315148) (lf 103364630315148)) (node (lf 12685058205) (lf 7526974227183351070744) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 8265096218100487585864) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 7674674287159932289060) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 115457138711704186634616894) (lf 1044925280483475492) (lf 1138821)) (node (lf 352291) (lf 783709902542848024) (lf 352291) (lf 352291)) (node (lf 1056831) (lf 8264916047727113371672) (lf 1056831) (lf 1056831)) (node (lf 778327) (lf 9371954912317672259668) (lf 778327) (lf 778327))) (node (node (lf 84122371432581) (lf 3178789) (lf 8560181064089500958776) (lf 84122371432581)) (node (lf 3154468875) (lf 918841537910636588) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745161) (lf 7895981168451274506268) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443613413) (lf 9445399573259522048008) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398541) (lf 3391821) (lf 1153056753127964760) (lf 44533509398541)) (node (lf 12282388627) (lf 1135024766928781398) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1144013272673927220) (lf 6510223433) (lf 6510223433)) (node (lf 15906676941) (lf 9445471633052583362572) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 3277175) (lf 12282159251) (lf 12282159251)) (node (lf 3825639449) (lf 9297942718657935556624) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553951430) (lf 7896125293534955274286) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664330421) (lf 1108015258624950286) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1409359877) (lf 17249067233) (lf 9445624769733565399078) (lf 1409359877)) (node (lf 99517145063557) (lf 1008889885857439768) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 7896017195049270280216) (lf 1613893) (lf 1613893)) (node (lf 8657838161) (lf 81367081902100) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624254603) (lf 3522861) (lf 8707755023276515573828) (lf 13624254603)) (node (lf 59926672416805) (lf 900827139937992756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249731208) (lf 7822230220953321111580) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 3539285) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 6641512492847125954576) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839167571) (lf 7822203208151649861676) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7305739392490930634764) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 516139) (lf 9371765723749927010320) (lf 516139) (lf 516139)) (node (lf 12691760790363645214744) (lf 7822338320538517733428) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114783975) (lf 1071938082557329428) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 891820483057057840) (lf 11074183301)) (node (lf 100617059377319) (lf 819740898585133084) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9371846792941266337816) (lf 1630279) (lf 1630279)) (node (lf 843811) (lf 1098979471933243419) (lf 843811) (lf 843811))) (node (node (lf 112710479093899) (lf 3424567) (lf 9445795923012080205892) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 1135014320695902262) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114897932) (lf 9371846795140289593372) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 197919140249672) (lf 9002902895471056437256) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 117110136283283) (lf 3539291) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 7822122127965194256400) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 9371765739143089799212) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753462198504) (lf 1044912086343942156) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 101165338640532) (lf 878296495001272336) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 8265105194513416765456) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 9371864823832450269238) (lf 1827027) (lf 1827027)) (node (lf 17248886969) (lf 9445669796933746163734) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 130849266401328) (lf 13355786375)) (node (lf 101716168335497) (lf 95668787241006) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 774711505353801756) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 630578715562180616) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980976582788) (lf 3506497) (lf 9445831952908610863174) (lf 7527046286980976582788)) (node (lf 104465350082726) (lf 1135019264605519939) (lf 104465350082726) (lf 104465350082726)) (node (lf 8707854109071898083468) (lf 783720904437121068) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 76969035284492) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 3309929) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 6641602564839673528336) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 6715425586424339398702) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 891813885987192846) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990895282651824268) (lf 1008895936393117712) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980091037) (lf 9297861658262689251352) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 9371909869724328706120) (lf 6241755165) (lf 6241755165)) (node (lf 70926889558125) (lf 7674728330355460833316) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 891803990382477350) (lf 1138823)) (node (lf 1400995) (lf 819744752580083736) (lf 1400995) (lf 1400995)) (node (lf 1056825) (lf 6715398552731947221016) (lf 1056825) (lf 1056825)) (node (lf 17114603743) (lf 9372081014206750490710) (lf 17114603743) (lf 17114603743))) (node (node (lf 110511187435657) (lf 3326245) (lf 1044936275599753272) (lf 110511187435657)) (node (lf 11611234443) (lf 1008900880973979692) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 6641611578635998052380) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813))) (node (node (lf 82209907429028706310520840) (lf 3539277) (lf 9445831973799331790956) (lf 82209907429028706310520840)) (node (lf 31339638579237) (lf 1135030259721961539) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 963880282695057480) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906480301) (lf 8707610877302113878028) (lf 15906480301) (lf 15906480301))) (node (node (lf 14429905047) (lf 3187075) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 7527082309176361648144) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 8265096203806836424750) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 828743699055116308) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 2483134469) (lf 17249050849) (lf 1071947978161979430) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 1134996726496591896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 7379517368183718068248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 91262686642203) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217674763) (lf 3522863) (lf 936856480538820676) (lf 42334217674763)) (node (lf 90673421238059478307651620) (lf 1008905279020490804) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 7379517370382741323804) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 882780299661443080) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822104113566684741648) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 7379508371979579588652) (lf 5839151123) (lf 5839151123)) (node (lf 1144045712696983726) (lf 9445561705045130936332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48932092846101) (lf 89620398759960) (lf 48932092846101) (lf 48932092846101)) (node (lf 352283) (lf 8265042144118633463824) (lf 352283) (lf 352283)) (node (lf 761931) (lf 8265096207105371308084) (lf 761931) (lf 761931)) (node (lf 16577781943) (lf 9076861015148939018260) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1153029265336860720) (lf 1006706695)) (node (lf 127005875314855) (lf 918841536836894748) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 9298077831044803428376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925349) (lf 1130512371275055172) (lf 1925349) (lf 1925349))) (node (node (lf 112709673787525) (lf 3211577) (lf 9445669823322025230406) (lf 112709673787525)) (node (lf 26941189349415) (lf 954873085252239432) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 9298077833243826683932) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908965) (lf 9445669789237164769288) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190661) (lf 3473761) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 9371648630159615164432) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 8265060173910305767468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753327947984) (lf 9445777877827245113356) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 237595) (lf 878301992559493136) (lf 237595) (lf 237595)) (node (lf 1024061) (lf 9371954874934276915216) (lf 1024061) (lf 1024061)) (node (lf 2056403) (lf 9371900852629469298742) (lf 2056403) (lf 2056403)) (node (lf 135256306679992) (lf 9445831926520331796502) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1122313) (lf 3162391) (lf 1153051255569743920) (lf 1122313)) (node (lf 128105521160357) (lf 116561320149076) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 900812294920405020) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349))) (node (node (lf 1187857) (lf 3195205) (lf 9445777915210640457808) (lf 1187857)) (node (lf 130854635823270) (lf 963886874261880899) (lf 130854635823270) (lf 130854635823270)) (node (lf 7449698375) (lf 963864889532268588) (lf 7449698375) (lf 7449698375)) (node (lf 68726792478765) (lf 1062926485121253388) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10256777027746147745798) (lf 3244397) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135802505322663) (lf 7822194185559232315408) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 8264952088618760306734) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662549) (lf 1044942872669356046) (lf 16443662549) (lf 16443662549))) (node (node (lf 1818814) (lf 1134986279256612880) (lf 1818814) (lf 1818814)) (node (lf 1040447) (lf 819747501359153176) (lf 1040447) (lf 1040447)) (node (lf 16980386013) (lf 7896161338824648720460) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672121417788) (lf 7674737337554715590692) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))))) (node (node (node (node (node (lf 155653) (lf 9445872513900345000124) (lf 936838888352776228) (lf 155653)) (node (lf 204817) (lf 734172511369134104) (lf 204817) (lf 204817)) (node (lf 1564855) (lf 6420241640352802766872) (lf 1564855) (lf 1564855)) (node (lf 16980353229) (lf 9298167931624653324364) (lf 16980353229) (lf 16980353229))) (node (node (lf 9740205143286557491204) (lf 3522841) (lf 7674728341350577111096) (lf 9740205143286557491204)) (node (lf 1044928033423917192) (lf 138549740724348) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 1144006674798854172) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 1152996279987585032) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3162439) (lf 1071984262045827160) (lf 26939175854089)) (node (lf 1369121227842879504) (lf 1135023667417153620) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12322848423588385046542) (lf 954858789789138990) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 13429720636300764741676) (lf 738667307924226060) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925142) (lf 6641611572038928285712) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215052822) (lf 7822239238048180518958) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549845) (lf 1153030364848504846) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335435) (lf 70927023841377) (lf 9445561719338782097446) (lf 1335435)) (node (lf 10773132750418740527108) (lf 918823944382414872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 8264925054926368129048) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 74772696489992) (lf 1843297) (lf 1843297))) (node (node (lf 7379454313395251101828) (lf 3326247) (lf 9445795916415010439224) (lf 7379454313395251101828)) (node (lf 1417261) (lf 963865983540813870) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 7895990175650529263644) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 891787497708060680) (lf 7047274567) (lf 7047274567))) (node (node (lf 13959831688) (lf 3244369) (lf 13959831688) (lf 13959831688)) (node (lf 64325255864357) (lf 1144052854756982908) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 1008923975550238806) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 936825693676109836) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346069) (lf 3441021) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416622745) (lf 9371756716550672252944) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 9298167915131978907694) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390102) (lf 7305793440084505690132) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 891813885987192880) (lf 9463472261)) (node (lf 1368103) (lf 1144021517937393688) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9297978751853001097240) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589652176) (lf 129749620228123) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 42334217805837) (lf 3391797) (lf 1071964470836396100) (lf 42334217805837)) (node (lf 130303739125925) (lf 918834384642531382) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 9297978754052024352796) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 9076680864566774104072) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980732527781374738436) (lf 3277145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 756690508969115664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 9297969755648862617644) (lf 16309215443) (lf 16309215443)) (node (lf 16040927441) (lf 9445615748240659480588) (lf 16040927441) (lf 16040927441))) (node (node (lf 84628054252196339615170568) (lf 684626312694005776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2056381) (lf 8265060158517142978576) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 9371954894725486215220) (lf 679963) (lf 679963)) (node (lf 16577896633) (lf 828744800714293270) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617368583) (lf 3326217) (lf 1071965570347876400) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 1008892084880957468) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 9371900836136794882072) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 108859906261062) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093893) (lf 3440955) (lf 1153030364848652358) (lf 112710479093893)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 9371900838335818137628) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 1107960283043397640) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136348821) (lf 3195235) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 900812294115098640) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 9371900847131911159852) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 91265370996750) (lf 16443662547) (lf 16443662547))) (node (node (lf 85837127663780156267462668) (lf 918841536031588368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 6641530511643681980440) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 9371954895824997842998) (lf 6510321741) (lf 6510321741)) (node (lf 1007731) (lf 1153011673150652452) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 155659) (lf 70927023792239) (lf 9002947946860493013028) (lf 155659)) (node (lf 1335331) (lf 774708756306296856) (lf 1335331) (lf 1335331)) (node (lf 2089151) (lf 7527046284777389129752) (lf 2089151) (lf 2089151)) (node (lf 6510338135) (lf 9298122900026426048596) (lf 6510338135) (lf 6510338135))) (node (node (lf 92918464454791) (lf 3473693) (lf 9445615772429915291704) (lf 92918464454791)) (node (lf 1400875) (lf 783720897659125804) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 7379472334386467536924) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 666607517547266056) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140957193) (lf 3293511) (lf 1108016358136594520) (lf 1140957193)) (node (lf 12282405043) (lf 1008923970718318659) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 954862088324022324) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639757) (lf 738667310608580620) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615582834823) (lf 3277173) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655861) (lf 7822203192758487072784) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 9371765740242601426990) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443416757) (lf 127550328864782) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 7158066364012550996100) (lf 17249067261) (lf 9445615762534310641702) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 954870333587488792) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 7379508360984463310872) (lf 1630403) (lf 1630403)) (node (lf 8657838173) (lf 1062926485121359884) (lf 8657838173) (lf 8657838173))) (node (node (lf 1006739467) (lf 3440941) (lf 7674737355146901635140) (lf 1006739467)) (node (lf 59926403964965) (lf 1008901980485607470) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 6715425576528734748700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798663) (lf 7231952413996934955016) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 3424597) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 756688309945827344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101206673) (lf 6641611587432091074604) (lf 15101206673) (lf 15101206673)) (node (lf 13503584176538450182190) (lf 1107962482066325516) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 48929945346057) (lf 3359103) (lf 48929945346057) (lf 48929945346057)) (node (lf 499739) (lf 7896026197850478526480) (lf 499739) (lf 499739)) (node (lf 48933972287513) (lf 9371765743541136310324) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783987) (lf 8560181044298291658772) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 1098979471933243440) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 783712101566103580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 7896107267041817853976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827427) (lf 140746078683163) (lf 827427) (lf 827427))) (node (node (lf 95117487743115) (lf 3522869) (lf 8707908145663846449220) (lf 95117487743115)) (node (lf 846771849111306380) (lf 1008906383028650038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827885064449117683724) (lf 7896107269240841109532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621353597059760200) (lf 8560181037701221892104) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 6715317483540607893520) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 7896026213243641315372) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248919761) (lf 9445624755439914237964) (lf 17248919761) (lf 17248919761))) (node (node (lf 101715094446217) (lf 878287698908119056) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466539) (lf 8265096187314162008080) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 7896125297933001785398) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 9445615753738217619478) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4765048839) (lf 3293453) (lf 1153035862406725680) (lf 4765048839)) (node (lf 101716168335525) (lf 1144021518205829148) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 9298167903037351002136) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 1130538762238869612) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3350935) (lf 9076861042636729712710) (lf 7527046280383705464964)) (node (lf 91277957943850287122169870) (lf 963882476215304259) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 9298167905236374257692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 9445795890026731372552) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 3211625) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 1134999474738790416) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 9298167914032467279916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 135247849455630) (lf 2007157) (lf 2007157))) (node (node (lf 120956816359564) (lf 963859940119330832) (lf 120956816359564) (lf 120956816359564)) (node (lf 16980091061) (lf 7822122132363240767512) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9298113886230101524552) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 8781478931584518651940) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204357) (lf 115457138711704186097745982) (lf 1062939679261392932) (lf 1204357)) (node (lf 417827) (lf 810737553325326360) (lf 417827) (lf 417827)) (node (lf 4094107697) (lf 9297933715856727310360) (lf 4094107697) (lf 4094107697)) (node (lf 8523604055) (lf 9372081013107238862932) (lf 8523604055) (lf 8523604055))) (node (node (lf 92918464454789) (lf 3195173) (lf 9445624779629170049080) (lf 92918464454789)) (node (lf 7181033515) (lf 954857684640227372) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 8264916049926136627228) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 675614716802023432) (lf 15906676933) (lf 15906676933))) (node (node (lf 3288473609) (lf 3440973) (lf 9076861061328427384936) (lf 3288473609)) (node (lf 16308953267) (lf 1144031961552699459) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 1008906383364194358) (lf 5436416017) (lf 5436416017)) (node (lf 15906676909) (lf 747674507178983436) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642899) (lf 3309943) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423445291032) (lf 9371729694952907980816) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 8265060175009817395246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 134705544077493) (lf 1153052355081388046) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483101701) (lf 17249067233) (lf 936839987864404006) (lf 2483101701)) (node (lf 125906229469349) (lf 1008895936929988632) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 8264952076524132401176) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194929471084095537232) (lf 81372115238932) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 111062084059275) (lf 3359023) (lf 9002902928456405270596) (lf 111062084059275)) (node (lf 59926672416781) (lf 918833285130903604) (lf 59926672416781) (lf 59926672416781)) (node (lf 630859) (lf 7896017197248293535772) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 9445561702846107680776) (lf 16577798375) (lf 16577798375))) (node (node (lf 945853788350218387) (lf 3359063) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99517816152213) (lf 6715299469142098378768) (lf 99517816152213) (lf 99517816152213)) (node (lf 7718215763) (lf 7895990184446622285868) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 8560117989505461846028) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 3473791) (lf 5972893717) (lf 5972893717)) (node (lf 516123) (lf 7527172381168909221904) (lf 516123) (lf 516123)) (node (lf 12691792317210438467608) (lf 7896125296833490157620) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783959) (lf 1098959680724205588) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 936856480001851440) (lf 13221666949)) (node (lf 96218610196615) (lf 900805692213452828) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839069255) (lf 7822338305145354944536) (lf 5839069255) (lf 5839069255)) (node (lf 942187) (lf 1153059505665212472) (lf 942187) (lf 942187))) (node (node (lf 112711552835723) (lf 3506487) (lf 9445804930211334963268) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 1144014369366499382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 7822338307344378200092) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908967) (lf 9076689871766028861448) (lf 1908967) (lf 1908967))) (node (node (lf 86321931657349) (lf 3318163) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424767508531) (lf 7895909104260166680592) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 7527172396562072010796) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130857723298000) (lf 1062926485121859596) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 828746454143238280) (lf 810727102260609040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499765) (lf 9298122862643030704144) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 7896161326730020814902) (lf 1827019) (lf 1827019)) (node (lf 140753999134952) (lf 1153003976569585686) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 140746079010864) (lf 11208417415)) (node (lf 128105521160359) (lf 107214062026798) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 783718704608559132) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 6051162634893771505672) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154255887) (lf 3522881) (lf 1044949469739286608) (lf 3154255887)) (node (lf 1071961176664260774) (lf 1135019269370642508) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7449747527) (lf 810742502201393196) (lf 7449747527) (lf 7449747527)) (node (lf 9224444023324234301610) (lf 891789696731037708) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237015) (lf 3342697) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 6715389541134645952528) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 7527082325669036064814) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 1153022668266995726) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1556630) (lf 1008885487811190800) (lf 1556630) (lf 1556630)) (node (lf 1135011022027194524) (lf 9371648634557661675544) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8389369885) (lf 9298167929425630068808) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 882795692824231972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 91265371078694) (lf 1204359)) (node (lf 1466531) (lf 819738699561877528) (lf 1466531) (lf 1466531)) (node (lf 1056817) (lf 7379481339386699038744) (lf 1056817) (lf 1056817)) (node (lf 1843423) (lf 9372081019704308629600) (lf 1843423) (lf 1843423))) (node (node (lf 110512261177481) (lf 3162407) (lf 1071957873766629432) (lf 110512261177481)) (node (lf 15772000427) (lf 1135001675037114412) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 6715398554930970476572) (lf 114912455614601) (lf 114912455614601)) (node (lf 15369543845) (lf 738665111585325064) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 3359055) (lf 9445840980998586548332) (lf 114908697043081)) (node (lf 31339638579221) (lf 1135030264486920288) (lf 31339638579221) (lf 31339638579221)) (node (lf 12396644407632368042000) (lf 1008916278968844360) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127590605) (lf 9445480640251838119948) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 7822230214356251344912) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 9371900848231422787630) (lf 53332287348821) (lf 53332287348821)) (node (lf 65428660084791) (lf 882786895388868628) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 4630618117) (lf 2105569) (lf 1153012772662607910) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1134990677303123992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 7527091320773662916632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709958095056) (lf 101163324604464) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957921293) (lf 3178801) (lf 8560226106682844512324) (lf 24740957921293)) (node (lf 90673421184014633310388236) (lf 1135014320561684532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 7527091322972686172188) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911047) (lf 8560172030501967134728) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 3539287) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 7895891089861657165840) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 7527082324569524437036) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040960233) (lf 7305793435686459179020) (lf 16040960233) (lf 16040960233))) (node (node (lf 3825410057) (lf 107212852977692) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558540946620442) (lf 9298059812248247402512) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761883) (lf 9371900851529957670964) (lf 761883) (lf 761883)) (node (lf 16577650871) (lf 9445831925420820168724) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 936857579513495600) (lf 1543577607)) (node (lf 100617059360903) (lf 954848888547205148) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 9371864807339775852568) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 107758045659163) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3277113) (lf 1044943972181147718) (lf 95118293082253)) (node (lf 26941189349391) (lf 963880284506996808) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871693) (lf 9371864809538799108124) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638241481) (lf 1044909887320686600) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235077) (lf 3490145) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633159703) (lf 774711504548495376) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 9298077842039919706156) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 9076861010750892507148) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 900809545336029200) (lf 221203) (lf 221203)) (node (lf 4094074925) (lf 9372080975723843518480) (lf 4094074925) (lf 4094074925)) (node (lf 2056395) (lf 8265105215404137693238) (lf 2056395) (lf 2056395)) (node (lf 140753999036600) (lf 7674593222366639472676) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 40133852274697) (lf 3211543) (lf 1108016358136594480) (lf 40133852274697)) (node (lf 128104447385737) (lf 117659019796566) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 918826693429919772) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 7305541231908302716936) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3227973) (lf 9076861048134287851600) (lf 9346855575561)) (node (lf 3288719405) (lf 963886881576763476) (lf 3288719405) (lf 3288719405)) (node (lf 5033746447) (lf 1008900885806055468) (lf 5033746447) (lf 5033746447)) (node (lf 68726792429645) (lf 1152998479010840588) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 84023517546404981246148614) (lf 3260781) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322647) (lf 7895981161854204739600) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 9297969756748374245422) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 1153029265336860686) (lf 16443662517) (lf 16443662517))) (node (node (lf 14899724438) (lf 1135014318145765392) (lf 14899724438) (lf 14899724438)) (node (lf 4228309039) (lf 900812294651969560) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 8265096220299510841420) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 891802892078989348) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 548869) (lf 9445872513899808129212) (lf 8560226089090658467876) (lf 548869)) (node (lf 6509764625) (lf 702645109250031640) (lf 6509764625) (lf 6509764625)) (node (lf 17114325175) (lf 6641602569237720039448) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 9371954907919625748556) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205143287027277830) (lf 3375389) (lf 882806687940509752) (lf 9740205143287027277830)) (node (lf 8560118005452542083208) (lf 138551552704636) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 6420241642551826022428) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 5534689829625983565832) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 3211591) (lf 1153049056546455640) (lf 44531361898505)) (node (lf 1466419) (lf 1144030862041055299) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054862) (lf 963865989043896366) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16980484331) (lf 7231862344203410636812) (lf 16980484331) (lf 16980484331))) (node (node (lf 10268893319) (lf 3482023) (lf 10268893319) (lf 10268893319)) (node (lf 9076626847213796245654) (lf 6715398548333900709904) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 7896026214343152943150) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980549813) (lf 114355115524110) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597579) (lf 8658083965) (lf 7305793449980110340134) (lf 1597579)) (node (lf 10773348927599370608674) (lf 918817891968114712) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 9297942723055982067736) (lf 614467) (lf 614467)) (node (lf 53332690018385) (lf 137997836812296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379454317793297612932) (lf 3244331) (lf 9445804923614265196600) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 963877534318641198) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035209) (lf 8264925057125391384604) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274535) (lf 74772696662024) (lf 7047274535) (lf 7047274535))) (node (node (lf 114358941221000) (lf 3342675) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864341) (lf 1144052852273938499) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 1135030262674980960) (lf 14027432081) (lf 14027432081)) (node (lf 8523735147) (lf 76971719917580) (lf 8523735147) (lf 8523735147))) (node (node (lf 1677910025) (lf 3473789) (lf 1677910025) (lf 1677910025)) (node (lf 12416524441) (lf 7379517363785671557136) (lf 12416524441) (lf 12416524441)) (node (lf 48934106505241) (lf 9371954891426951331886) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798732086116386258998) (lf 882786896731209748) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 10000343173) (lf 3227907) (lf 936849882931986480) (lf 10000343173)) (node (lf 30239724199943) (lf 92369916755996) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747289221) (lf 9371765728147973521432) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 130849266073627) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 3424565) (lf 1098986069003272260) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 918841538581725238) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9371765730346996776988) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 9445615746041636225032) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 3342681) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 6346382602065745772560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9371756731943835041836) (lf 14430134419) (lf 14430134419)) (node (lf 17248936145) (lf 891789697939456012) (lf 17248936145) (lf 17248936145))) (node (node (lf 84122774184073) (lf 878285499884830736) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 9298077826646756917264) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 9372080995515052818484) (lf 614427) (lf 614427)) (node (lf 17249001705) (lf 9445561710542689075222) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764852231) (lf 3178765) (lf 1153030364848504880) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1134992876326379548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 8265105198911463276568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 138001997561926) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3473723) (lf 8707908146763358076998) (lf 112711552966797)) (node (lf 61026049810471) (lf 1144024269602144328) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 8265105201110486532124) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 1152996279988191240) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136283269) (lf 3228003) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 954855489643642896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 8265105209906579554348) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662515) (lf 1153012772662198286) (lf 16443662515) (lf 16443662515))) (node (node (lf 103914386137229) (lf 954842291477438480) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 6715317487938654404632) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 9372080996614564446262) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 7231952429390097743908) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 115457138711704186634747998) (lf 9076734923155465437220) (lf 77978150488493595035746308)) (node (lf 303139) (lf 774702703288090648) (lf 303139) (lf 303139)) (node (lf 4228325425) (lf 7822194189957278826520) (lf 4228325425) (lf 4228325425)) (node (lf 794719) (lf 9371909876321398472788) (lf 794719) (lf 794719))) (node (node (lf 92919001325703) (lf 3490077) (lf 7674737348549831868472) (lf 92919001325703)) (node (lf 3154485291) (lf 810742501865848876) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 7527046286976412385308) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 8559955857719852957704) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 3342663) (lf 1153052355081388120) (lf 26939175837705)) (node (lf 12148170899) (lf 1008923977362178134) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1008905283852566580) (lf 6510223437) (lf 6510223437)) (node (lf 139104127639725) (lf 8560027917512914272268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118207768879239) (lf 3162487) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 7895990169053459496976) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 7527172397661583638574) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664461525) (lf 130849266401294) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1089541) (lf 17249067261) (lf 891803991590617126) (lf 1089541)) (node (lf 95119098552453) (lf 963853888912908312) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 7527082313574408159256) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 129749620056078) (lf 6510288977) (lf 6510288977))) (node (node (lf 2885804043) (lf 3457325) (lf 891820484265033796) (lf 2885804043)) (node (lf 59926403964941) (lf 1135002771931029550) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044945627757707400) (lf 7379508363183486566428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 6346364587667236257808) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229187940496) (lf 6715398563727063498796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718443) (lf 1152998479011119116) (lf 17114718443) (lf 17114718443))) (node (node (lf 48932092846103) (lf 3383707) (lf 48932092846103) (lf 48932092846103)) (node (lf 1007677) (lf 8264961079325340647440) (lf 1007677) (lf 1007677)) (node (lf 53332287234073) (lf 8265042163909842763828) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577880279) (lf 9445669795834234535956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 1107986671322202160) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 810737553593761820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 8265042148516679974936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 1044936275599491099) (lf 942183) (lf 942183))) (node (node (lf 112709673787531) (lf 3359031) (lf 9445777908613570691140) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 1008906378532118582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939109294114947084) (lf 8265042150715703230492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059760200) (lf 8707754990291166740488) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 99516339626131) (lf 3473755) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 7379400270195359711248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 8264961094718503436332) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886993) (lf 8707800028486463782924) (lf 17248886993) (lf 17248886993))) (node (node (lf 828746454143238280) (lf 92369916657680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056363) (lf 9298113855443775946768) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 8265060179407863906358) (lf 1810635) (lf 1810635)) (node (lf 17248985273) (lf 891795195497594902) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 127550328864816) (lf 10134560903)) (node (lf 92919941079177) (lf 94569275613228) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9371954879332323426328) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 1153051255569743899) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582794) (lf 3375425) (lf 9445795924111591833670) (lf 7527046286980976582794)) (node (lf 131403384971431) (lf 963882483530252364) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 9371954881531346681884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 9445804897225986129928) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 3228009) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 1144006673993547792) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 9371954890327439704108) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329415221) (lf 140746078683150) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 120958896808084) (lf 963849490866397200) (lf 120958896808084) (lf 120958896808084)) (node (lf 12684992669) (lf 7895909108658213191704) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 8265105225299742343240) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 9445561718239270469668) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 1153011673150980132) (lf 1335429)) (node (lf 1351843) (lf 810731500307120152) (lf 1351843) (lf 1351843)) (node (lf 466993) (lf 9371720692151699734552) (lf 466993) (lf 466993)) (node (lf 1040479) (lf 9298167937122211463254) (lf 1040479) (lf 1040479))) (node (node (lf 92919001325701) (lf 3227941) (lf 936849883469054008) (lf 92919001325701)) (node (lf 90068884478223274941366282) (lf 963864884029186092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 9297933718055750565916) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676901) (lf 9445408580458776805384) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435957257) (lf 3457357) (lf 9076870070726705397868) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 1144031966183538774) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 1144014372185554998) (lf 6510223377) (lf 6510223377)) (node (lf 16980484301) (lf 7305658327697637818380) (lf 16980484301) (lf 16980484301))) (node (node (lf 12282159239) (lf 3342711) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974313) (lf 6715425569931664982032) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108007568553951382) (lf 9298077843139431333934) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 675621313871790100) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630585349) (lf 2105597) (lf 9445669805729839185958) (lf 4630585349)) (node (lf 99517413499013) (lf 1008889885857701912) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 9297969744653746339864) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 141302345490641) (lf 90163174998043) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3408175) (lf 9076689904751377694788) (lf 1155085)) (node (lf 59926403915789) (lf 963869282075697204) (lf 59926403915789) (lf 59926403915789)) (node (lf 876619) (lf 8264952078723155656732) (lf 876619) (lf 876619)) (node (lf 15638257863) (lf 7305793433487435923464) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 7379382255796850196496) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 8264925065921484406828) (lf 5704933395) (lf 5704933395)) (node (lf 17114718383) (lf 8707691942095406694412) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759285257) (lf 3506559) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 7822320286348798918672) (lf 417835) (lf 417835)) (node (lf 12691792317210304249880) (lf 8265060178308352278580) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17114783927) (lf 1153002877057957908) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 107758045659184) (lf 13221798021)) (node (lf 127005338443943) (lf 900827138327379996) (lf 127005338443943) (lf 127005338443943)) (node (lf 6912925767) (lf 7896125281440327368728) (lf 6912925767) (lf 6912925767)) (node (lf 106994141370981130044981282) (lf 891820483057057819) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 3522871) (lf 936857580050448454) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 918844288233209928) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082829) (lf 7896125283639350624284) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 9445624753240890982408) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339658901) (lf 3375457) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 8264843985735028801552) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 8265042159511796252716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753462198480) (lf 1152998479011446796) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 101165338640520) (lf 878300893047848976) (lf 101165338640520) (lf 101165338640520)) (node (lf 499757) (lf 9371909838938003128336) (lf 499757) (lf 499757)) (node (lf 2056415) (lf 8265096208204882935862) (lf 2056415) (lf 2056415)) (node (lf 1153056760913526968) (lf 9076861016248450646038) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 1153049056546455600) (lf 13355901063)) (node (lf 128104447402121) (lf 100066833752118) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 810740302372831260) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 6124949611188743929864) (lf 1876069) (lf 1876069))) (node (node (lf 3154239495) (lf 3547567) (lf 1107999865461997648) (lf 3154239495)) (node (lf 130853629149350) (lf 1144026463994478659) (lf 130853629149350) (lf 130853629149350)) (node (lf 5436399631) (lf 900814494748966956) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 76971719639052) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418983) (lf 7379472327789397770256) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 7822230230848925761582) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 891820483057057806) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1818774) (lf 1008913528579162128) (lf 1818774) (lf 1818774)) (node (lf 516151) (lf 774711505085366296) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 9371954905720602493000) (lf 15101305045) (lf 15101305045)) (node (lf 114852675792889672658419772) (lf 8560172045895129923620) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 1107976775717486630) (lf 1335431)) (node (lf 1351717) (lf 900809545872900120) (lf 1351717) (lf 1351717)) (node (lf 11806492702015303909424) (lf 7527055291976643887128) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351))) (node (node (lf 110512261243017) (lf 3227943) (lf 1153022668267257912) (lf 110512261243017)) (node (lf 11745452171) (lf 1144008871808360492) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 7379481341585722294300) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 9445471630853560107016) (lf 1892455) (lf 1892455))) (node (node (lf 9731932296) (lf 3408207) (lf 9731932296) (lf 9731932296)) (node (lf 29140480991253) (lf 1144037461594194016) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027432137) (lf 1008918477992099916) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590573) (lf 828739301008605196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896017190651223769104) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603593) (lf 8265105211006091182126) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975162423) (lf 1153002877057630228) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 9076861025044543668262) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1135014318682636312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 7822239225953552613400) (lf 117111747322053) (lf 117111747322053)) (node (lf 140752589668572) (lf 107756703318043) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143965709) (lf 3244337) (lf 9445669822222513602628) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 1144013269854871604) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 7822239228152575868956) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 8707745983091911983112) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 3178841) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 8264825971336519286800) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 7822230229749414133804) (lf 14430150867) (lf 14430150867)) (node (lf 17248936173) (lf 882782498684698636) (lf 17248936173) (lf 17248936173))) (node (node (lf 5972893705) (lf 123156241842243) (lf 5972893705) (lf 5972893705)) (node (lf 1564861) (lf 9371846788543219826704) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 8265105214304626065460) (lf 778267) (lf 778267)) (node (lf 140204310192311) (lf 7674584207470803320854) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2617319431) (lf 3227913) (lf 108857557303344) (lf 2617319431)) (node (lf 127005875364007) (lf 954870333855924252) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 7896161310237346398232) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876163) (lf 138001863344196) (lf 1876163) (lf 1876163))) (node (node (lf 112710479126669) (lf 3309881) (lf 1062958370959065158) (lf 112710479126669)) (node (lf 26941189316623) (lf 1008916274136809539) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 7896161312436369653788) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 1062924286098604040) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136316053) (lf 3514795) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 783718703803252752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 9371864818334892130348) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 9445795892225754628108) (lf 7986913395) (lf 7986913395))) (node (node (lf 221195) (lf 900799095143686160) (lf 221195) (lf 221195)) (node (lf 4094074909) (lf 756690509505986584) (lf 4094074909) (lf 4094074909)) (node (lf 1126021967398977738) (lf 9298122883533751631926) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140753864818872) (lf 891802890870849572) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 9739988966106397196292) (lf 3277079) (lf 1153052355081388080) (lf 9739988966106397196292)) (node (lf 128105521160329) (lf 117660831776854) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 954855490448949276) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 630578720528236552) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973581) (lf 3260741) (lf 9445804936808404729936) (lf 1140973581)) (node (lf 26941189365777) (lf 1008922871206674499) (lf 26941189365777) (lf 26941189365777)) (node (lf 6375923727) (lf 819750800967778350) (lf 6375923727) (lf 6375923727)) (node (lf 68726792233005) (lf 6051198665889813790732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777044238889312262) (lf 3309933) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135801968320663) (lf 8264916043329066860560) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 9371756733043346669614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664576213) (lf 936857579513495566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 237593) (lf 1144003925214478352) (lf 237593) (lf 237593)) (node (lf 8523341879) (lf 963862689435271192) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9298113888429124780108) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 8560181053094384680996) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 155655) (lf 9335178535360133824700) (lf 8707800041680603316260) (lf 155655)) (node (lf 794649) (lf 878287699444989976) (lf 794649) (lf 794649)) (node (lf 1564847) (lf 6715389545532692463640) (lf 1564847) (lf 1564847)) (node (lf 16980353181) (lf 9372081008709192351820) (lf 16980353181) (lf 16980353181))) (node (node (lf 9740205143287027277828) (lf 3391773) (lf 8560172056890246201400) (lf 9740205143287027277828)) (node (lf 1044936279962468488) (lf 139649252352126) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 6641602571436743295004) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 6789068426640514777096) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288473615) (lf 3227975) (lf 1108015258624950360) (lf 3288473615)) (node (lf 3691421747) (lf 1144030866671910996) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879004368910) (lf 1008901985317683246) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 15906726093) (lf 7305649320498383061004) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282175639) (lf 3473779) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651826838) (lf 7379481334988652527632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 8264961095818015064110) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 1044949469739221006) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 8658083937) (lf 882796792335859750) (lf 1335443)) (node (lf 10773348923200854310916) (lf 918841536568459288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 9371729699350954491928) (lf 680003) (lf 680003)) (node (lf 6510338137) (lf 137998105247756) (lf 6510338137) (lf 6510338137))) (node (node (lf 7379454317793767399558) (lf 3375405) (lf 9445831945212029468728) (lf 7379454317793767399558)) (node (lf 26941055131661) (lf 1008901980485435427) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747652) (lf 9297942725255005323292) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449927751) (lf 1044909887320358920) (lf 7449927751) (lf 7449927751))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 1144052856904466556) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 1144037461929738336) (lf 15101206729) (lf 15101206729)) (node (lf 8523735143) (lf 1044912086343614476) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 3506557) (lf 5972893719) (lf 5972893719)) (node (lf 833265998702641304) (lf 7527091316375616405520) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287332425) (lf 9372080992216517935150) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798700558169410289718) (lf 8560172037099036901396) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074084997) (lf 3260675) (lf 101160975794224) (lf 11074084997)) (node (lf 56628540203047) (lf 774708756574732316) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 7527172385566955733016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 134148203610139) (lf 942181) (lf 942181))) (node (node (lf 81000834017446539126980612) (lf 3473717) (lf 1107993268392230980) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 954863182198366262) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 7527172387765978988572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621353597059760200) (lf 7674737322161552801800) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 6420169578360718196752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 7527091331768779194412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248919785) (lf 8560181039900245147660) (lf 17248919785) (lf 17248919785))) (node (node (lf 101715094462613) (lf 734172510832263184) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 9371864802941729341456) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 8265042165009354391606) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001657) (lf 7305793441184017317910) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2617434119) (lf 3195149) (lf 114355115524144) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 1135014318951071772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9298122867041077215256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 1044949469739221019) (lf 1892515) (lf 1892515))) (node (node (lf 6346382602072256233604) (lf 3506491) (lf 9003056051943247773766) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 954875276826345539) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 9298122869240100470812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 9445777875628221857800) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 3309923) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730988573316399126) (lf 963862688898400272) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 9298122878036193493036) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880275) (lf 108856349163534) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572181645) (lf 954870333050617872) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 7379400274593406222360) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 8265060189303468556360) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 7305739405685070168100) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1106053) (lf 115457138711704186634747966) (lf 9445669804630327558180) (lf 1106053)) (node (lf 319523) (lf 783715955561054232) (lf 319523) (lf 319523)) (node (lf 516145) (lf 7895981166252251250712) (lf 516145) (lf 516145)) (node (lf 8523620447) (lf 9298167936022699835476) (lf 8523620447) (lf 8523620447))) (node (node (lf 110511187370119) (lf 3522845) (lf 891813887195267128) (lf 110511187370119)) (node (lf 7181017131) (lf 810742495423397932) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852041) (lf 7822194192156302082076) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 8781316786604770230280) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473613) (lf 3375437) (lf 1153055653616320600) (lf 3288473613)) (node (lf 16308936883) (lf 1135024762163740739) (lf 16308936883) (lf 16308936883)) (node (lf 5436448785) (lf 1135006073419169844) (lf 5436448785) (lf 5436448785)) (node (lf 16980484325) (lf 8707601870102859120652) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 8264925050528321617936) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 8265042160611307880494) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461493) (lf 140746079010830) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 872488965) (lf 2105599) (lf 8560181054193896308774) (lf 872488965)) (node (lf 125905692598437) (lf 963877532842246168) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 7822230218754297856024) (lf 1728707) (lf 1728707)) (node (lf 8657838169) (lf 140746078511118) (lf 8657838169) (lf 8657838169))) (node (node (lf 11476770955) (lf 3506477) (lf 8560181070686570725444) (lf 11476770955)) (node (lf 26941055082509) (lf 1144009971319988270) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044949476249747592) (lf 7527082315773431414812) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6912794663) (lf 828737104132898824) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 6420151563962208682000) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 7527055302971760164908) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 7231952416195958210572) (lf 16040943791) (lf 16040943791))) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 9297978747454954586128) (lf 516147) (lf 516147)) (node (lf 12691792317210438565960) (lf 9371846808334429126708) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577880247) (lf 1044916484390453268) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 1153022668266995760) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 819744752848519196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 9298059816646293913624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 1062950674377408539) (lf 843843) (lf 843843))) (node (node (lf 95118293049483) (lf 3408183) (lf 9076861041537218084932) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 1135007169977540662) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 9298059818845317169180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 197919140266056) (lf 8781541966586139164680) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 117108525670547) (lf 3490139) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 7526974222785304559632) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 9297978762848117375020) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153052362330144976) (lf 9445669791436188024844) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 84122707067016) (lf 774698305241579536) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004373065187498) (lf 9371900831738748370960) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056413) (lf 9298077847537477845046) (lf 2056413) (lf 2056413)) (node (lf 16443580601) (lf 8560181045397803286550) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11208302727) (lf 3244303) (lf 129749620555824) (lf 11208302727)) (node (lf 128104447402149) (lf 107213927809068) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 9372080980121890029592) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1153055653616320539) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3408193) (lf 9445804931310846591046) (lf 7527046286980775231620)) (node (lf 131404458746023) (lf 1008918473160097859) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854107422429315212) (lf 9372080982320913285148) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 9445831918823750402056) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 3260777) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 6420241635954756255760) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 9372080991117006307372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727329300533) (lf 882806686598234126) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 120958896808076) (lf 963877532305375248) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091053) (lf 8264843990133075312664) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 9298122893429356281928) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 7305793448880598712356) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 141304358953199) (lf 9076861023945032040484) (lf 1597573)) (node (lf 1368227) (lf 878300893584719896) (lf 1368227) (lf 1368227)) (node (lf 8657510449) (lf 6641611576436974796824) (lf 8657510449) (lf 8657510449)) (node (lf 15101321431) (lf 9371954913417183887446) (lf 15101321431) (lf 15101321431))) (node (node (lf 92919001391241) (lf 3309861) (lf 9445669815625443835960) (lf 92919001391241)) (node (lf 11745468587) (lf 1008900885470511148) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 9371720694350722990108) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398537) (lf 3490125) (lf 9076897092324469669996) (lf 44533509398537)) (node (lf 1482805) (lf 1135030262339436640) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 954873083440300104) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484269) (lf 747674509863337996) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974297) (lf 7379508356586416799760) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 7896161322331974303790) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 7674584206371291693076) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 17249050849) (lf 1044926379995103270) (lf 1409392645)) (node (lf 125906229502117) (lf 1008913529116033048) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 9371756720948718764056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 1130517866685792292) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 42333143932939) (lf 3457327) (lf 9445624786226239815748) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 1008905283517022260) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 9371756723147742019612) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 7674728314962298044424) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465171) (lf 3424599) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 7526956208386795044880) (lf 103916265447589) (lf 103916265447589)) (node (lf 7718232147) (lf 9371729710346070769708) (lf 7718232147) (lf 7718232147)) (node (lf 140203773452463) (lf 8781478918390379118604) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 48929945329673) (lf 3539327) (lf 48929945329673) (lf 48929945329673)) (node (lf 417819) (lf 7896107262643771342864) (lf 417819) (lf 417819)) (node (lf 778333) (lf 9371864822732938641460) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 8781695095570539806740) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1044942872669356080) (lf 1105927)) (node (lf 100616656707719) (lf 918820090991370268) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839052807) (lf 8265060162915189489688) (lf 5839052807) (lf 5839052807)) (node (lf 1892581) (lf 891820486613844036) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3178809) (lf 8560226107782356140102) (lf 95117487743109)) (node (lf 1433647) (lf 954873077803057219) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8265060165114212745244) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257833) (lf 936823495189987336) (lf 15638257833) (lf 15638257833))) (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 9297861653864642740240) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 7822338316140471222316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753462165712) (lf 8707908114877520871436) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 101165338624136) (lf 819744752043212816) (lf 101165338624136) (lf 101165338624136)) (node (lf 499741) (lf 9298167898639304491024) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 9298113876334496874550) (lf 1728715) (lf 1728715)) (node (lf 140753999134904) (lf 9445804904922567524374) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 1108015258624950320) (lf 13356032135)) (node (lf 101716168319113) (lf 112161461657676) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 819747501627588636) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 630578717843881992) (lf 7315726437) (lf 7315726437))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 1153035862406791248) (lf 9961448974183116652550)) (node (lf 130854635823274) (lf 1144026468625399884) (lf 130854635823274) (lf 130854635823274)) (node (lf 7449747471) (lf 918828893258481708) (lf 7449747471) (lf 7449747471)) (node (lf 68726792478797) (lf 1044912086343335948) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10256632912558071889926) (lf 3195245) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642742935) (lf 7527046280379342618640) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 7896017207143898185774) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 107758045659150) (lf 16980549875) (lf 16980549875))) (node (node (lf 14899724438) (lf 1134996725959720976) (lf 14899724438) (lf 14899724438)) (node (lf 516143) (lf 810740302104395800) (lf 516143) (lf 516143)) (node (lf 15101305037) (lf 9372081006510169096264) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658288700) (lf 9445615761434799013924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 1153012772662280230) (lf 1597575)) (node (lf 29140078338053) (lf 900803493190197272) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 7822203197156533583896) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 1130512367248523272) (lf 1827031) (lf 1827031))) (node (node (lf 6198790635083801870468) (lf 3260711) (lf 8781695115361749106744) (lf 6198790635083801870468)) (node (lf 15772016811) (lf 1144021519279570988) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035269) (lf 7527055294175667142684) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9445480638052814864392) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941221000) (lf 3457359) (lf 114358941221000) (lf 114358941221000)) (node (lf 64324987412517) (lf 1144037459110920259) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724066449) (lf 1144026466813460556) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104127393965) (lf 882782497342357516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1677910037) (lf 3391869) (lf 1677910037) (lf 1677910037)) (node (lf 101716973658265) (lf 8264952072126085890064) (lf 101716973658265) (lf 101716973658265)) (node (lf 48934106603545) (lf 9298122879135705120814) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975031351) (lf 828743701202665492) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 9445804913718660546598) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 1144003925751349272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 7896026202248525037592) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 107760394469424) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 42334217707533) (lf 3309873) (lf 1044942872669519940) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 1144021519816441908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 7896026204447548293148) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 8781532959386884407304) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 3211609) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 9297843639466133225488) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 7896017206044386557996) (lf 16309199059) (lf 16309199059)) (node (lf 16040960209) (lf 8560172032700990390284) (lf 16040960209) (lf 16040960209))) (node (node (lf 5973155865) (lf 684626310546522128) (lf 5973155865) (lf 5973155865)) (node (lf 1548467) (lf 7822338300747308433424) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 9371909858729212428340) (lf 680011) (lf 680011)) (node (lf 9372058511608756486326) (lf 9445471638550141501462) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 1044943972181000240) (lf 4764803079)) (node (lf 127005338427527) (lf 963856087936163868) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 8265096191712208519192) (lf 127008023044231) (lf 127008023044231)) (node (lf 1876131) (lf 1153029265336860699) (lf 1876131) (lf 1876131))) (node (node (lf 112711552868493) (lf 3359035) (lf 1071965570348023878) (lf 112711552868493)) (node (lf 61026184060967) (lf 1008916280780783688) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 8265096193911231774748) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908937) (lf 1071931485487562760) (lf 1908937) (lf 1908937))) (node (node (lf 99516339626117) (lf 3539297) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 810740301567524880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206597) (lf 7896161321232462676012) (lf 134705007206597) (lf 134705007206597)) (node (lf 111830139851395719213236274) (lf 1153003976569045006) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286173) (lf 900827137522073616) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 6346382606463792283672) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 9371909859828724056118) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 936838887815643172) (lf 1024123) (lf 1024123)))) (node (node (node (lf 79791760533807327459983364) (lf 3326231) (lf 1153056753127964720) (lf 79791760533807327459983364)) (node (lf 828755251310133384) (lf 123156577935456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 963862689703706652) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 8707493781512778776584) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3293509) (lf 9445831958406169002064) (lf 26939175854093)) (node (lf 3288719377) (lf 1008922877850550356) (lf 3288719377) (lf 3288719377)) (node (lf 7449665551) (lf 900815594260594734) (lf 7449665551) (lf 7449665551)) (node (lf 13429788191944845590604) (lf 666609713886167052) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268893331) (lf 3342701) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 9297933711458680799248) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 7379517380278345973806) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576181) (lf 108857557303310) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237585) (lf 1143993478645571600) (lf 237585) (lf 237585)) (node (lf 8523341871) (lf 1008898685709058072) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 9371900864724097204300) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131228) (lf 8707755005684329529380) (lf 9445872513900345131228) (lf 9445872513900345131228)))))))
set_option maxRecDepth 524288 in
private def p34580 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fe4357806d1d3211f42118f61032e015c203840b037a0404042886311d6243422c84ff0ae64a1e804900d250b1ae43df86690e714a0e36691ef12d14a060de8084a4ff0b7c125527d88421a1493dc54b087147e620a8fde8b3310ac24b91f88b2f165c2e88598a4f301dc89652778ec21a5c33952758a9a10e24c6c98d0922400a89bc429226d26364c688790d4249d43d386470d9a25c44a9886124ee06ac801527780b605ec0018082a4eb15dc801527391d625cc3645271806600bc784526f884611640bc9257121149b60d58575189549ae355857b08b149a691e805f12e2020c933c95310c1499603680a4870f1afc0388466870b0e141e28386a4c701840bc51e9841a47a292dc20f24b549861078357049a480c367525f841e0b7412580f7113a49764c7886ea4b71a94033824ca4b310ac23041a1841e049c0d08355049a05ec44f9257930621f21a6c23102ca0d261a683bf069145e603b9178a4ab062430f8594a4a7055c30085689a870f641e983d51a8534a69298829104e34a2929cd25104a349a928c5cf0b92101440e455f8f6a157a927c215009a08e2926c12b02cd492e2939232a49317d431d5247804203448a05245907218fa921c7df0bde02fc2dc86fd24830af491fc9a5115b261445648b191ea22c291ec6a30d9948ee34d8240a47315742ee52378c3607e2134c403080e09a291ac40106fd48ce41d8640a46324444d0891ca2530bac3f09128a45f23ac4b9522d825605b2915c3a10689487e0a7921ea453085c913c6c104d1190e1018a328c83190c2e4864091d326dc1dd88f511d148961b09223936223464cb88d0a44310a434b844f0c02158c0f6521f8c0207b28ebc20923ad487630d863aa43714fc3b4521984320a64015521786ae093290ac01d0ce5484e211806b08b1262e4c1898aa4230c2c1e7520f842e1af4339520d849a482e8998858a41309c435e806f04c9224e44992079336216a4b6c96d117b263c45e52058d96092c901d13312d148064cc88baa3ff266442c51fd8aa647ee4d1892b932e24aa8fcc049089947de029844ca3eb0fdc20e51f387b21fd28f8c421086d47be4cc8902844f083411347f58fbe1fd23f9c7df0fe51d8e3f58762a3db108433d8483086d47ae0f08bea8ec71d8c2ee51e9864219f401e8228a3cf19ec24386cca3cb0e4c44d899911ad478e3c88802a3c304ac0b451df8966178c26440f18c42102c40f40ed81da00440785139880644e28eec5fd087a13a23dec7e90c3a1ef440e478d8dbe14743ac477d8f1a1df433945b987c61bf43fc44d192b6257447844cb899616e426851db8bc2169c31951d98fce17fc3c18806a3af080c0ff8bee900b180c40241718fce200c40287610d2219ca0b5c16b002605c2054c215008e1a6419d8277047d029e054800f014d210e0298448908300344218840a3ab1bbc25d44d58162135407551cf80ea473a8e9c7e90f5620742e88768a3a326ac4aa4881932e22028cec009000246728e7c42b0b1e1afc23451cd8d1a111a8e5c21706da09cc13351c9810e16c48cd885ea38f19f4113455f880a206a2adc55b0abe177246dc6b704cd212634f86ce907f235c46d883f109226344b787a70c8e1b328e2c313079d470e2fe84eca3831e2c3ec51bf86160e028dec05302d946ee029856302d946e64cc8968a36721244a185b0800f001c00091b3072546de095819aa36b260c46d51b3828a21d446c51b18a9216c28d7c69309c2111a8d6c495233d46ae34984e1089d46a68d486cc90eb266c43a4981933226028d4d1a312d5469e34d8055089546964a988fea347266c44951a18ae216c224cc499233f1ad48cb4899825a0f3a427c84f113146762d891710871466e4c18942a33310ac231519788561192896c42b232d247e896891ea32f1b0c23251958d82099a8c9c21704d146462fd9120a31f0fb488f518d897202ca8c5c161029e00aa0adc14b02b600aa8c4c29705ed447e300911ea30f17f42b35185885611a28c1c42b23031b0c234517f842e1b0c1344869931e21a24bcc60102ae15ba48dc9ad123521de4c188769197263c4bc485790ae232a8bec7e7100945ee4cd88f8a2f31b0c1334933935a24ca429c853123d22a64d088a8a2ef24cc4d6899ca2eb234c2c2493992ba24e2428c851126d234e49c895d11a545ce47f8953112d45c647c899b127d039630280e4a2d7181c8b5481b8fd2206a8b7c6cd22db23e44cd896aa2d70fc40f75169918a265c4d15167852e0bca8b2c9ab1339458e07181eea2c3086410d83cea2bf0a5c168513d8fbe44f289fc3f5227d221e4d08886a2bb452420e515b84560f9c165515991de230e4d088c2a2af10b421785dca2ab14c42ab51538a6216028a8c07508c9453e185914aa29b0f641eb8ccea2970a5c1f383cea293267c477514787d245160aa81eca287450c0fe82031699450e59a81ff17cd45060f781eb07d205b289fc30706c144f62f987f6a27705740eb5139830e07da89bc697089944d644891339332226a898c9b7225f1074479c85711e522e642b88b892c320fc4b08654a25344a4409512d930a26ca895c2eb225326cc45bc985116d22ce4d688b2a24f14f42b4499f9342267a4d5c9ad1355449605a82d0a2470f9c16640e581ca44861f681ee90ab2154446511f82ae07b288ec09d03ad) (ReplayFast.packedGroup 6 0x49ae08980848e8f101c0f9456f9ff2108c02b8fe90e8e01b4037856f1f791ef64c1887d02f91d1e7f48ff900ae3a6480181c10e8e3f6c3de8fbd1ec204047fc86af20063a642118057010a218c43088eb12a624344508459253a15c41a791a1a5124a1a3dec5750f791d1e7f48e9900ae01cc7de8f6102023fe480185751d3207043a3900d0f8a403c8d0800324c618bc43f92ad0b6546862ba81c100fe218c47589450c951ef621187bc8e8f0d643a347bd8d5e1ef44c4c355253915be7ed820f0d5e0d5412688a311d6243422c8575200509ce1398e99200a15bc482c42b0d6a12742324773842e45e22d7c0870eba1e9c8d088a28adf09cc74c90051ff247dc13e87d10f921f3c801900f201a402c35585730eba15bc7de81c925363f6c0359297120a242c481899b12a6266447c8989132624f43d1926b014a128c7f886850a961dcc41185aea4d700b4024927d1fe115be355842300d249ac485895313261e9c1a7835b1fb6085c46d456b8ad6172c2b752ad91d62512955c7bb0b2d4aa614e80cd23194a960d98f96a54706cc8014907834e400a437c86f120d4a3601d81270a9a07840a1526f80ca108c2ba845924de241c005886f931e21bc07b52818566401a93dc4290899485e0df90028f7b1ef422c52078c0207aa900c5d70ba616428fbd1f91fd13006900889a90f300fc2a68127087205ec47b8437933221e2139c43704e515ee32486470c8a15ec935835911bb242c60087a6810f083c04346dd86ae0d5436e900c902f1b9c38147bda51a242a3d2c42b0d16013c24a84e50895138e27184d90bb910de0898fde84e7401413984368c9b06f4325c62f0b6509ce32586470c8a19348038817201a09cc7ed805d0f7a3fa43e887cf20064a04807900b08561ad446e868510c63fc44758495132a119c2b887a50f451ef602e8357049a226c4cc8859010a07048014273902e47dc7f482730f7947de35b821700f20e248fb8ff90856400c0e086df0dc2119c5fd8267031e075240bc7c9102e3fa28e5c7ab0ce5193633f900b0f9e1f2c3268fe886f3017c94b437586ea0de41e747bd8f9e402c801900d042e1adc13391cb069e3ef43a38ff908564a8c0d5805b0f791d1e0d586ab0e8d47262b88468a34323ac4ca49639336258c32a4c0192a6264a5fec21704cd1ef601a927d240e01fa3a3c05f084615d422c8903121226644c1885910fa01fc001817a886f401421b868b2392400c3a38fe90f9e402c3de8fdb00ba237442d8863133623ac47c8945037a46823dec7c9201a1f4480786b5042e472c1398fbd04ce06ac2bb836b073a2ff43de87a51801468635a91a1092a3fc4210803524f5468621584672342152495240878d5a485a042c0850002021a938c36f04cd472621b90051ff2017c9388fdb041e1abc80192810f923fa40e0808510c2254c450824b0e76472480452a78ae215d47de92a1838e46da938cff9200a085c35b92711fd2472c13987c920063ef4133900d0b2e06ac2bd9298a4e33fe48fbc05f20060704042886311d6243494b900d102f1f1432647a590161cec80447478e8e193680784171fbd10de8029007102e10ac80184371fb601743268fe911ba216c4cd89890fa21f243e7900f201a402c3ae87f10ee615242a5854f1fe21e947cb51c985be3f7a46ec6b5085638dc0428081035606dc016803524e23ef47cb8ff1092a1a34226844b08ce14f42b084d90b1a1772326c05d20061ad421581c1010a216c430899b12a623e44c488a111ba19341aa83571f7a40342c792a08c9b083c215824d07261934356900d0f8a1f04807900b0fe20c943b98f970a92152c7f887a5892a1a348fb46dd8b1e3ef221bd0030d6a085c21b8fe9239609cc7de826700b606ac1a7836f010a4034431857711d625144ca85b30f4a1f44413900e886f085c80390030d6a10ac0e0843722f23f7c36e86e508ce15c48e48001005a00d40428ff110c611344758549128a16c28e4c1c12392152420b900f0f96402c952c54b0a9e3fc48fb8f968f530a7c1e74437a006085c35a842b069e1ea47de837306ee10dc951cff1092a119221bc1c1006a10dc0439207a40e23e221bc1c11c6e108401a8439086e15340438549098a3e5c4308f090256254c02588dd00560e4c0578317079e07940b747a9869e400c0e0805b010a216c42c899b133223e443c92a3201a15dc0be47a58f5219343d252a38d6a10ac3dd92a18f82119c80584951fe24a7e01a927c902f205c802529d841e1abc126529b8d6e472a906c20f03520d549068084a52b0b741254817902e1f24940cff92006017c80692971206266442c9280902f3fe494a8fdb0d5e083c801805f08463fa40e0808510c621844758953121a228494b8459049a092c8068571069e0b5c7ef82df20124a1440b8417201d4a568018ff9042e1adc94a82732396099c7de836f0aea06ac2cb9299873a2ff294ad0031ff2017c7f481c1010a218c475890d128a4a5c8069299252a3ef294ccff920064a5c80685750b6618bc3e2900ea52f108c355857308b14a5635b821706fa1b841335293862e0e4a948c40b0c4207da939d27311454a3e19e816ca51b254c450528b8cee1b32943c20f0d5e11f42118f6103f206f40808621010a218c43088eb12a624344508459049613fc2b982d7250d4a260398fdb00ea)) (q (ReplayFast.packedGroup 6 0x1d743d3426784e201bc10b92090d7a0bb41778266a5030dc490bd2171fd149de15180c4a4e304ac9385275862e05b2600d2a306e124f60378271200915ee47588a286e3068449e8371039647da1b8c0571ff2400c23d86a3084615ec1b849938b9616422bdcff92006015c23d857b034224f4351806d0256240c4cc89690d9d240e10784231136240c1268459069e15c40cd457b83423f6c03780571ff2400c23d86a30af609c4802900d0ae64a5c485895312e2264c36381a104e201bc802900d00ae191c33c87a720160d3c60051bd842e0db49508261236f187c8a8c40703f115ee7fc9003127a3fa48de8fbd00ae1a8c211847b0aea1164485895312e2085c8a8884923ce48f401490091fe215ec35e91b7201946f68018ff9025649d4485895312e2454602b847b0d46479c91e9151251621247f886752016401c80484290ac61ba48de877b241d49d60d0806f00ae11ec351842308b24a5c2b8900d24e30df40cd426784ce0da41e7493d9ff2400c8fb8f97127a40343e387c3201e402c2a7805708f61a8c367896f1306250c31785b4927b015c23d8573252e240c4cc893d0b62153c805864b8f9a192c8074c01834209c40379005201a085c02b82670d7a402460087a390161b1c32387a286e33ef42ba84591216254c4b88370a2db00fc8f3916d244d49b690186cca32b085c1be9194a4d7085c13481f2a48f18149235005842e4012930c99524731e9c32386c8925326844945227884219ec93a520d88464aca8ffc6a524c1001e71b8549000e0c942ad900aa3f301dc8c151bb8ac248e28dbc0570d9a4a2c33c9007201649dc37488492011460621084389d33083c126498d81f60202127c073042e0df491341a19fbe3a6480181a10ae2093c7fc898d1f7a163c0de8057201a1a84248918111d6218c9355181a3f2015a4c6c057092206ac93580570922218c475897306e2191436843718d9e015a127c0570922108c351805f08b206f412741a180ae3a64801849106e226348c0928103423ef48d08fdb0d4a46dc451889b11d626644b988591a323e5c0e3812b23ce1b347f8867920160cf48dd51a1842e49c20d0d28100ae12440d591a11fb646dc0d0889aa36f015c352842b252a4abc23451a1842e45e41b7900d0aee4a628c0c3710856015c362828300ee460268cc031036e020a600c7cd201d26361b8842b00ae3a6480184910d8a3fa4144898d1f7a01d4956807500ae473c80686a1230649847ed498d8382015c2488d191fb6085c8bc8c01069e403493591ff1319346602d805709221a94089920c98031afc215928886e3015c74c900309221b147fc84af0d46017c95891b7050634642b9900d06e23e5c01881b70106218c4758c0086e3015c2488d190ae640342ba8fbd06e246dc7ed805f23424a9a8dbc05f00ae1a8c24891b71f2e00c40db8083049e218c94b88eb201a30064b98c00a36f015c24892b524da3ef4039836d236d4ad602f80570d46108c248819d038e093c7de92b38aea1162958c0570d8a12bc1448e9900ae400c248811302462d8a957c6c30d763f6c804927f841e49fa956c05d23023f6a94ac05700ee3f6c9378f60a503017494082171fb54a2603b8468926f171c49b899712954a0602e805b1fb63ef4938c36d22f149be3529286a45f02c42ee51f992e61b3a8a8c67924794016360927098031f0c4c8c6cb0cf2402a3aec34f04cd1ab68b6923c84e7218c91786ca849f015c23f89030343266442c926a80af015c139846b200a1ad42158c01049e019c0d090050f924034356820f06b61f3c805875d200615dc3d389911306227c126456f839615ba45fd20b00f92186430830312a622fa784c46b232d30068a88fbc91b710ac03a858f08cd093e80280570d6a10ac139846b049e3f6a2d7c5fd0ad1118635a844d885611320d0c057200a1ad4139846b08560684226c07108c9068646d8fdb1fd2015c215827308d6401474c805d1802003c03a8fbd06aa118480686ad200615dc24485af03423fc48058f970d1a158c2264461980200740078e99200a015c35a842b04e611ac71b900309123fc4346844d089617f423085870b161eb42ee84b70ce5118602b842b200a09cc23584608b5f017435685ae9803015c139846b233e401246dd00500ae1ad4215827308d6093e03b846480af40147fc88db00ae300474c806d00de3ef47ed8f61041e1abc8fc8fe90f921f3c801900d201615d41ad875d0f4e26444c1889f049e0b747ef4c019ff209cc23e900296134a047844977933625da46dcff904e611ac80291f70fa21f24801900f201a11f423785731d323fc413e8049014a07241ce8fbd0b2e19043178ddb16120d6c46d8fda91bf0d5c8f2808690db2664436481785661a04262881691bb3004181456f808a0292005c00b02ed0de64d688df077509ce802827300ae0de403b807500e23f6c7de8e990ade1f243e79003201a402c0d5835b0d5a15dc3ae87a7132a23ac43f817c8adf01d403880771fb63a647f480571ec23ef40d483550ade3f7a230c6b508c115be107810305ba0214905824886f309cc02b90051ff215bc1bc806d00de3ef47ed86af0f921f3c801900d201615d494b875d06b62372326c1a724dd0de680282730ade3fe474c87d10f92400c807900d06f215cc4818999127a1932943c20f2529) (ReplayFast.packedGroup 6 0xa024b2c90d0af6092a43bc87700192576361846692b71ad42334879834621e24a9c06324bd254623f9268929f06cc946494d87c6490a4a5c7ed0bb9021e2148086929301cc938494780b249ba4a1c05d250d24fe0358988925f08348e345b98fbe16e2492c7e723c5248e28691de922f18148b147fb8fbe1fea112c20d0449088e10682228453083411441e383b2078a21ac421086910ee210843a91eb0e2c89f4249841e092222cc42308b1092e107824a901f1f8440748158fc22052408c7e1102120363f0880c8fef1f7c3fb47f98fbe1fe2409c7e1102500fe243803e91ab23d446a488f91ea223a441c8f5110522964ae88a4922b25744ad491192ba24ba475c95d122d2136475884c90c723ac431484b92a6212a485c953121521ae4a9886a91ff261448a4871930a21c2462c9971189228e4d088a2908f268442348f99342244245dc9ad117523364d688cc852b263c14a48e5931e248a433c99b10cd20f64cc883c8ebf261c3af465592ce1952471c9650ca9171e4a885c691c3252c2e348db929a171a45dc9470b8d22964a785c6914725242e3453b924a14ea1ddc8e30775226e47283ba908f23841dd4295914a0a52006c84700192116422800c907b20f4006484b90960032426c84d001921f635d9258908717ec90e483f80d64a7240fc215247520763f5921a903310b48ea48058fce2012403c4291085200e21491ae900310a48e647698fd61da2150c21905411ffe3f488188de71fa440e46dd8fd2207a132c21704c9098e10b8262897710b425d4241842a090211fc215047d08ee10a823a847b085411e4261842e0982224c4290891113e214844e8b1b1fb437945898fce200a2a3c7e7100111a63f387fe88cf10ac233431584360c52232c42f0a8d08e610a823888c71f9c403444b87ca44f2223c429089510e6214844686e301cc8ca42d58d7e236a134c073253503c63f480f0834301dc8bf417d8852469a043c4df0895015e1e583c7070100060008ff906e201947b0400782fe00aa000c007034205f4000887f242d000602b81a1010e125c7f8900308d63f6c352820f000e06748b691e71f2e25ac4b4899b133223e444d82691fd210e4000824b1fbe0b747b04269a00606fc00340879fb6001c21581a102fa01b423184650b12163432b86bb200640240df8086800f09a40d0817d00da44b4134842b034205f40368fdb08c611942c4858d0cae1aec8019009000e021e7f48f61034205f40e480570d4a083c215806d1c6e018c173824b1146226c475899912e622ec8f38ff10092166422580a10bfa03e42ee8fdf09b2135c5848302800f05f413481a100da400c02b8fdb0d4a1b141c48469010e3f6c134842b034205f403684630dba015c80182d502fa06840e28f9704d210ac03684630306119432b86670b1a01242cc844b005612e400340879fb609a421581a102fa01b423186dd00ae15c48e7900d0d4a021c45188eb12e64982234c469009201147f88f970c8f121c8b644698502029216acff1090e0b52134c1a102fa400c3238fdb10fe3fa443e81c502560114361826900ae125c7f8867b08d610ac03691cf08d240342b886a10d9a20fc4b7839313060c5c4a191b102d921fe13891a090fb068480186471fb61b0c02b84971fe211ac215817d00da3e5c2a6803f11f2266c49f89908c971d843df464784d2068424b8ff108d6191c0318f608c8f015c33d824c887305f409581a1008a015c33d842108710936352820f24da0932134c1a1085605f403686471fb6085c36184690b1a09a40fc464788d6068480184971fe2015c0be91cf201a0b541ab8fe90d4a0d3c33d806d0c8e3e5c022812b254215c4366896f1306250c2d885490a96453a323c46b0342400c24b8ff111fe015a16ac0570d4a05f40d081c522da3e5a0bec17d23ed0b3e16783c105a90e1e09a81d082fb400c7de81a700ae3ef40be8387034201bc0348ff90d8624f480685770d42465c23584971fe219ec8ce86c70a9625bc80589831286192a0becfbd034e3ef40d08387127a40342bb8271042e0dc48bc834f1802015c803846b0d4205f443e887f130623ac4b789950c8d30061c381a104e2085c1b89179069e01bc361893d201a3ef42bb805703963e5c6008ff1092e465a1c3cfbd1fb63d8402b806706e206841c384971fe219ec23586a5041e3f7c16e9204a2e349f48b885b4887310e493e8549229f4a3c80548ff807e23fc4a989710cf61a94365500f80e246123d1c5c707761e8c4a743878342019c1b88071070e0d6c80686bf232d0e1e033837120060e1c0d0807100ae1a9492d88a311d625cc4ca919700ae1afc91c900ca00f0dc41c381a100e2015c2b780a51f2e01247f88c01884219ec2438878870f10ac0d085710aee0e1c8064991a39216c201fc03f244d241e03888e78d76465a3aec07122590dc61b89003254a06844738fbd00ae0dc40ce804502561d7433a86790cee19ec80590071fe2158c2148169089e46ac27291408ebb239c7de812b034201b402b8ff9200611ec3ae8371033a240e3518903237248f2473d003034e0dc2446c401229d1e9e44683bb0f472574473475d9fb60dc46008f970eba4a02323c1a1127a403413880570c8e403c3e689908ebb06840378271120e46f47de4647834201bc10b80570f461b1c80486470d7a))) (q (q (ReplayFast.packedGroup 6 0x50c8679107011e3ee42a6800d007e025c04c804120ee05dc1578f5b023643ec0d18982811f023c01f41a3a19e441c7dc854d1a2e17d42b385d10c7500fe01f8fd5220e068c87d81a704d1068e01f8fd5219e0874006910720ee046c7ad82cf055e069c5fa809b0116068c604440d908a4282134d0cf220e120401f800d0c5a3f7c04d8ff8807f433c0069077007e10347ad811b1f2247dc0e490cf220e43ec240806d09e240f443f826904e2129c05244f1a0ee13c427a911321d6127413e80a4881b41dc01f806d00821a2400680f9220e0abc1138895112e21a48d281a30d8a46047dc8549038a47840ef80c501563e420d1c143220d00fe10e800d220e41dc0228043012602447dc8f5b059e0abc0d98bf4801b441c83b803f21d6189480b800d005a01240228043219e3ee47ad846f0a9a0abc0bb400da20e003401f90eb0c4a10348899077034618a2362c54d230118a6036920d0141104e0e281c921420c847dc440da02e01b4351847b0cfa103431490a10d9a25ac8bd91a323d23ee40e2812b0142265c20990ce881b41dc0168049008a010c8678fb91eb61534157840c8c53072433e806d23c60284138903d00d611ec351806d0826240c867812b235518960068047108a428413b91e288271284133d1c921f500fe006806d220e41dc01f802d0092011c0228043219e405c7dc8f5b0a9a0abc13382af013e1036243817684cf11ac0bb409fa33e444a01fc00d00da441c133846b092e127486791130cf621e481e86cf12d645ec8d1803f1f720714095809f04da4682133c06d20ee02840d1c1c923ed003683b8fd5001a3d6c0218f9100c2242c87580710346444c24e8e3712b60284051903d0ae2067413e82dd21420d5412487bd113d068e48590eb00e21d7434e9197220e242c87580710eba1a9481e869f222a099c8508fd5035a1b147c8907708d6125c24d90cf21f60424367896b22f600fc7dc81a30eb21f6441d8835105e20843b58b3d167e2d0420684130c4a18a43fd91651025068e04e81a284cf39ac1338965877a07ca162c2c504711d7648590eb00e21d742b891830ae221e44cd475d921643ac0388fd51f2201840068f5b008641dc3ae903d05ba092c44f925710f202840ce808f229d21e623591de8ebb242c87580711faa3e4403091070eba11ac24b90cf084219ec4b28773069e21e40d18fb892cb125c867867b093643ec235827104da479c850901712d625bc0d6804122f6466c2d9850d23e11d76485875d21d5242e7ea8f9100c200347ad8043220e15d44858965207a01bc71b80a3222609b4351847b202e116433e900892cb15d4030804320ee0b74357896522263ef4486857b250d453e8a78fb89f7b15d422c8fbd08de43ec867868d010d2596357847b12ca1162485c46b1faa15d47c88061241a444c3518459121625c48e490fb0942479c867520d9f2212948e34fbd8aea11d422c49bf84ea40f2006c00d1f2121be13b91f6908b105483b4499808e0b3a0bbc689044e45cc8c041438902121c23790fb0932444a006c0b51faa441c83b80ab01fe050c235800d02ee068c04e8845207a09c413690a1202e0b3c0d682af1659211683b89530d5e1a94875849d2225068e022808f013d05de030907700e201bc875903d0aea1abc16e886f08b1023e9019076801b41dc07f80ab1faa3ee409381a3006e003404e808e801b01844df89c3001a211492b925d02ee05e407b834f0aea0b5c16e90eb034240f2047cfb920ee03fc05a808f1f7a07cc0f0903d077a101c16e81e9168d481635b868f227f2ff4132823f111a08f27f8c69b047d050e83b80ff0286029c7ea9107240a44fc59a81ad1fe20e6c850513f814e3f544cd90eb08f644fc889827d2141482617d8b2ca40b3f5488385970c3e01c42ca80a10a7a012402290cf1f7215340d18b38828741dc0a18fb92407072c8fbc415214121de1e382d0870f23a44074143833a41dc07f80ab1faa018405a8127006e0e1c0f08143202e0b3c10682af139e0314434884482873f54093910704ee011c05480a3222e01c42a790eb0b2e050c211857513d221da8f6c0490942028a8d9c69b047924268bf8575236624228f1c06d0392027a8efc497234d47568e390eaa39b239c88a51c989ea3e428e3c4f521f524160388904a37b13d48755183a30640f224cc49921d546e68d1896b0d9146c602484a3014546be0aa83e90c0a07b28d5c6471f71469e8678f9109e241da8d0d017132f01048c082290a9249d2278c6a5132d13ae27585cd09e1467635e9192a32b100c1c1517f80d248328bcc8ad113544fe2ba913ea2db1b041325163853e19ca2b1c563089d453e0939262a27f06b459d4f97a52e15cc7cb513d8bf211a289bc3c103dd44b635d9184932f265c4ca500d8816402e31081f8a01347bc4b4923ca00f25c4367498980762622801c0ab12a53fe64d68c4c9fe32edc0ba8ba49fd3012434684469fbf26b45ff4fdba26609227dec1f30806101c1304f979212466c2d94f61861a04ca71bc27500de028a600c31102652c2630281ea8da30e741c246cf8da2191436749ad8c3607d24d0c563226d266e0389198933301c44ad4997a40626424cac06324dd264633d86ca931f07b40774989898247b24c3c7dd0ec21f6a4c2c693088d260e3168d1a92e7032401549678dc2) (ReplayFast.packedGroup 6 0x26340068ee90102021401981c1137e405a177c67d00710bb634d8055089d0b16370911284733e4483b83970472444c3a0841b223508e60068ee902060e5c35e805904720cdc176901700660b12176c397001a3ba4176804d00aa01447ad90cf1f72122c0da8085082e216c88d917b0e8a262487d42ed872e1af413282d7001a3ba40dd800d1dd20bb4875919708d60bba19bc00d1dd201dc03990eb1faa11fc0d482ef931a0212176c47f0d46021442e9267117a25c418186cb054619d411e4239801a3ba408183970d7a016473590a10472098c3b98bfd05de0bb4875801b001e01cc68b8fd5202e3ef41e7832f062a196c11f4239a14200347748103072e1af402c8e6b06da0dac1b48fd512da0b5c176825b079e08e40168337202e013402a80511eb6433c7dc80ab0842122c33d81270102216c933884112e219443654337805a003477482c59a2e43ac8cb846b058908e6850800d1dd2040c02c8fbd21d6465c2358239202e00cc162c98d010108e60068ee902060b1419b8f5b04721b0c15188609fbf22f41814fbd801a3ba402c8d17202e0b147de8f5a9a2f1a8c23f8d1692db0db47ea836906d60e5c35e800d1dd201641328019001e01dc875847f0d4625b480b8d17806619f44c1496d9cd6345c7de8f5b058a25b27dec6a3001a3ba423f86c310b247bc8bf91069a2f08e411e83370cb20a841e7498da4ce401a34fc67d0d3e46a401c484984e61b0e017805913190e5e424854d072e3d6c0068ee902161b0c04248498a9a44544378849222533fe02a927a930709cc040454d801a3ba4437854d22250e5e4379113001a3ba41cb854d8922441a1cbc983001a3ba47c88059072e040404043979f220e5c875911510de444c34f926712e2264436590cf0cea021c2a64849a4ce25c442449bf84d642824c1c39721d600347748035219e00cc80b869b010e43ec88a84f71f2125b616083ce810f124c0434397872e44524adc68d093e021a497c0531341021e0278086921717a4481c531112f1334446c8ff11b521fe343803890f31a3431246a98d5249fa437d077082a106c85087d1223521ae03b91ac8f7b0c8c3de486580ea467a422c68923e11ef634382288ebb12dc2c646cf86160e0a361c1bd220d1ab60068ee9091e441a326c7cf222d18a60399204836f06dc8834625892a111a2a6c4f721f50e5e27f8f90858b0cdc162426780de02920a1c6af12a502a68b791f0807300e41578226813f24ac470403f8d3208fa006ce6b007e405c02380a900e2050c1338397207a1dcc00686c304ca223411e86990fb202a40a1800d072e40f41cc8772801b0e5c81e907704ce444c054809f028601c401f9017008e003407c8239047e0a8c32b826505ae0c0c4b686ce872f02a41cb849704ce444c04f91a689e317242ca4397828602a4038803f202e011c1cb823f0827195c8cb4397a0ee02a40388267028600fc80b8047013e00348cb86c30d7640f488a875305be046c67f83970cae08f21cbc3e722bd099e48280a88307037c275409f815201c4235809f015201c40a1803f202e011c23580a5085600348838487091a433c87d869b24f6046c11f823d02ba0f9c4cd82d10a7a0f2c90c8133830604ca0a1c03f202e21bc83b40a9807e405c83b814310de02a20a1d0eb001a046c13340a9828600fc80b80471eb602a411f83e7072d02a688390eb0826444c23d86a3015200fc80b80470d361a6486791170fb200ec93e88f723de45fc1348fd4872f050c8af82d1220e43ac209911308f602a401f9017008e41dc1cb903d09e23e421cbc3c7079601bc13080a504ca0e5c1c1866503024862278c2dd19fd104e05490eb007e405c0069107082611bc23a90cf21f614940be44139f2239ac01f9017044640f40a1827b008e1a3c11f83e70152003483b82dd237a43ec08d915f19fd09a603681c90149088e13d804700de48120d1c68f0479050e01f901720ee21bc05490eb007e405c0238239047a1a3c34c8143014a0e8c3ec4143807e405c34791130d46441c34d90cf08de003407c907700de01b481e8fd51f220b7432640a9a1d600fc80b8047001a441c235809b0132050c867822321f6046c2528f911eb6444c01d80ab0cf602a411e8699222e1ab493e40a98d46433c7ad803b007e405c023800d01f2441c15180a9047e1a6488b927d11ee23ec8f7886922fe03147ea81df03c249347dc40a99eb6433c01f9017220e0f9c20680a90672445c7dc856b03d215440d14223a39243aa0d1c1b323d5050e25090fb03463e4201fc03f001a41dc7c881431faa01b427890fb02363d6c01c82af044643ac2099113125e22448998995207a105413444138942467a111cf91001a13c487d811b1eb602ac83b82af007200fc25081431faa01b402480f9220e01942a691131fd212f4063886510d644cc44b8227044619142099287137e02922a6c67d125e11ec8d1896b247913c60a18fd51f2200fc03681a309ea13dc8e690ea84d321fc8504143807e3e440a190fb034613d4875807109ee47320d1c4972379050e0b98f91007e087400680f9220e41dc08d84a11eb60b3c15781a7011e3ee49018c0903ea26b430f8c110b42303a047c0ab055e00e4030820d024e0784062886510d620f444b8649044d002e030886d086e002c07b403fa19e441c006803f0112)) (q (ReplayFast.packedGroup 6 0x4b5a970c4030c3e06640fb52dfa2d6181c1f881ed0096113c910870f08c54b76201818703e54b6e30f818903e94b6630f818903ed4b5e17e92d587fe1ca489444ef880606540f943a98e2a13ba15fc0e303e10aee15f83a905754b4e2f587710ff647ec96752d187e21622967c5310b3e155a34dc5ef0d36497292dc60724b54a9630392a4a5870f5417d92c2a59b181c1f888350b114b2e04b81248cd319a43ca52c98c0e0fc441a917ca58f1a6412052af8c0e4aba17cc7b30c3a1bca17ac2f9078e0bd2962c157240d4a061f492808b73178c7c885b8a5870a3415e52c18e2a139a95fc53111754af61288384a57720cc95ac73525694ae6262908aa56f055c2b352b588121b72959c5fb228d4ac64d88810a55f055495252ad81ba45aa953c8370c814a961f881eca54703740f5529d907618f294dc825234144ae394912b10294a6610e82b6a52b02d40f4494d851a0bf44a6528f8ee20cb2946c0c305794a2616a895d0701481690289a2a50305540f4527f8d2a08f2362c2eb0d8a1412911d223102949d634a823aa4e31ed43795169a2d20caa937c5f510b949a609a81e8a4c7094417952618d321a54231525f8e2a201292ec6fd0bde1fea92dc3f122f9495e30c88310c79490e2f785b8a42f0fc488f43b187aa485c477841d07620ebc15e832d2477231445552179152230c90b42a5876a0a9419552398ee2265a913c097074a1b84144521d826a155290dc4b30999485e15e83b50659483641b8920a40b24ac2ab520384b648d28fbc84b0ca947ae38987090ce547a61fc8810a3cf26d48f1c9150a1a18ca8efc3df0ee21fda8eac6b10b014736115830d068542861f680db03d2051c0a98089012e486485051c981ae472241cc3ef10714726065802aa38f0c2c1a351bd8ba613b28d6c8a5134d46ae8ae87f6a34f215c498425784ae0dfa8d0c41d22921fe28c1c8d306c145ce35684c6a2df0d848a7d22310213fe641d8ff8a23712cc263511782ba15a288ac8331ff1444e183899787be265c3fb48398bf220e2883c697088d098e35e8262a1d70fb4875483990723ee287dc8391ff143ae2fd868ca143036c0f482d10596054c85050cf8596428634a823ea0ef1bd43fc503d82aa0d1a3fec7fd0599405e1158344a013036c8b5500781b607a27fcc52b0c813f562fc885c9f7b02341444fb98e2e45f27c8c9a7122a18ca7adc2dd06b93c2630d91389dd348fc15c4e6b916e0ba243ac7e10f3e0c1c43a4cff880e48da4dfc6bf24b1160e469858293431854259899093331ca44094997a2d20cb24c8c813123e14124c6c3cb059926260b181ec92db1ca4437879f0d6220524a3c4b30c2a14c449b886e928745943fb493991d626d2490c7850b1123a645289b4917324ac2a948a18866167486348938f06162243ac8e9102921be30a84530f3e1674298857c90c31e7c408485d8c2e18f2424c3db0bd2030c420c14103c51d962fa863c8d871b0c0f146c591722482361c8ff11151ac649c89b48d5b23ac4d3469b934a23fc266468d81b607ba326c5690aca014c4c2412f80a204ba322c1e11f49189612882f08ac317ec0f7454d80ea466224ec689007110363478047047901f624e899880b30164081807c872f01043de917324f90da64938558825f04bc0b342798c3e07da11cc2eb116e226a080c08124ce25c491e400d8a9a00347748f9100b20404867803504f202049338971047221bc4c89112847310342a6800d1dd23e4402c8101219e00d413c808110b645ec11c903d0d4a444c0068ee9006a1f3c883927d222d04060809106828b0de445382bc82030da47ad8f91001a3ba4080911312b643ec08286ad028904060068ee91f2212440808145828a003477481bd0109051611c903d001a3ba47c8885922660514889894720ed051642f919b06d23d6c0a280531f220e5c0068ee90d621a344ad90fb0d5a13d4875849524f615248cf925900ea15c47ea81ab0b610da60a28053047240f47c8800d1dd20da488986a50ac2268488b8679220e1244424456188d608e481e800d1dd23e441b491130d4a1b0c42c9133128641da1b4cf9106d205143468397016a014c93d84470ac21914346814500a6111c31290eb1f22134c8e346258d1a05141cb86b100a6125493d855d0c4a174c8cf925900ea1652312c1450d1a014c24a927b0ac218941cb80b50c8b1d0c27641b7809a08f20a2c14521f63ee41cb8743036d05167dc800d1dd2051485081b500623e4402c810500fa21648999077047240f47c88397132a444c3a08417223505167dc8145036f444c0db907684f309e47c8433b8d3633fa0dbc239207a003477480311f22016408189951142499c0db807c828b003477481b7001a3ba40a2901700623e4402c9077020619443264145828a41da13cc00d02023ba20a2c00d1dd206dc7c88239207a0034774810304f21a3c018805900fa216c42c917b22664a1c322864f0d5e43ac8838145024e3f5403a919f08d6125436290ce828b21d40068ee9006208e481e820f1f22016442080ab1eb6013411f8317067605142a791168ca31a1c193807d112608a21b6c689132d0dae30f81f886d3125424f91d4862b1d9418a4337926a15f2162c04f089108e60068ee91f2241dc081805904720b141b490eb08fe0cda1b4c3970d7a01dc7848337a20e) (q (ReplayFast.packedGroup 6 0x188435c8170a7db0f9c11a93eca7fb174c06780b2a7f705540e653898a861eb43bd9388a7f30f9c0af80e103d14fde4ce93f5935621829f9c5d103ed0b8e1a882e2a7e3010c05040fb81f63ce2199c333079d0e1e466888485c70fec1ab82e3070d4fbe036819a86c723441b153ed80860b2a9f5c25d05e54fa60378bfca7cf0a24140806f24514676037919c84af065412b53e58a96422a8a5c40722954c863899320a2a7167c8a948b3916623349f1c2e910160d7a0ccc7bb03320e0a261c5ef09861fe29f0c1750f3e0d8a9efc19703e94f765ff838f1a254f6e186812b06854f661ec87f6a7af1e1496653d584860bd29e9c5bd10214f461f5878525a21c3c9c353cf87d6203e41a925e85cb0b9440753cd878a07e29e5c72905d14f263c5815d06914f1e35c87be81f703ec75953c584560b3a9dfc835277d4f0e36f84aea7831bd415e53bf8e2e4b429dec78904660d229ddc719059d2546078872d12a105c68ab8170a7731e5c1af53b784620d0a9dac2310691266630a8998a767013c2b353b18dca1f729d7c6e10ea14e0e10d9382a75b0a5c20493ab8e6a0bda9d4c73501e145161f39145274f17248a85077933e41da8dec5c923790a6e3f6829b079d08de1f382370f120d129d2c6df0fb1001e0c28006a74708743b583488a27144c2298502a7431b841158280a73f02d48e142e5876a0b941af539da06a3f441aa9096a737490c356935a857f057c15f5399850201bc1445397833607ea9cac14d02be00aa9c9c82f27231ed4995532d8dc64cb29c7c43d09d54e368d9856aa6b717bc37e935a887f10fc807516387960f048b1538b87960f041a25389861e1da29c3c345068e014411e53858bde17cc66b5383861a00aa9a8c5fd087a4d442b2538182ba4d229bfc25305e94df60a6802aa6f746142575379860233ea150c4b709720a829bac1ed26ea07ba8b1d16122c60f3a9bbc2ff060234d20d1c04d03454dc61fb9370a6eb012c075537384560a0a9b8c3f51b0d4dbe18783cea6db10a421584a6a6d70a6c3395369846e0b3a9b3c04f089d4d96010819aa6c725ac8d18224a6c30bfc68347678ece19ca807c4b1201e129a9afc06f04c14d7621e84e6a6b702fc90dc50f24354d1637e9344a6b3100c1e7535784b20a029aac8ad25854d4e14d858c93130fa44c453518bae139a9a7c15d0ad54d363d7928aa6971c8c1745349887a15aa9a3c6730f7209741c047b98f5e1ee43395345817e0af29a1c8eb115d46561859194a6834a2c3a8533f87d207b2996c09d0fc94c861f38237052e0b32945c72f0e6619ca850d3352141194601e865086cb11c41b244a5894a4c8202cc05d00b118a6352928a810711f404142a587b60a92137c26f0c51491e0089246a61b1e2c98653258c164cb2114c68704514b4e1ef92d2a64714f495b52e78a1a4b9a978c61525ad4a1e10492f08753180c1d4503d87d240f20bbc04102ed1f8e03192868ebf1f8c3af453b884e14ea14ac211052921861fe8860a5a30fac992449b80e2126a422c0411089477e2f591dea53f122494f525d87c64972346c3ed0d192626300898889c31a542704335866a4c8a2b1c6970ac546ce02a91b29fd3181c968440d84f610324aec4a31fd101de03b895c903f015440f533d8c3618f299dc1ef25e603aa99cc16103e14c36185816326191e461f5815d0f220d1a91ac251246921863098860a66f1ebc3dc87068c7317dc29086388d9b25ac366533581b64a02999c0dd25894cc639a882f01e14cbe20581f8a65b166c8a9462588021892995c62108161bca2e3c4b30bd2171a994c5c90ba2445e3c59116a64f061c201837ea64b1e142a3498d87ce26341a2501787ce0e84115898d202d201630281ee8e3f1c7c402523d88121cd440d51cb8f62472a4a8c40b0c4203c4379873123951f96115828889c30134164824089af135c27085dc875f1a449074365806a19ec4a886a30cf648f401a896b12d245ec8f791810b3e4c221b1c365075e0d8a1d6c7e30fca25821d5c3ad0756236a991c12d0629126e24d886c86db45ec8d1836c8ac7014c2b1446189461182990c5251c6d4c7e036812b038a066a114c327045149b6936824a849b0d541264fdf820e3f7a98ec0410d12089a90ac01f24294c1624f9304a6374c6c598813b16914c6e0a0813d16514c6643180848927124c982520b809a1a54164823c80b30b740d4835500b2482c124486d8236010c05140f790da03da98bc5f307ca1fe246ec2df11ba1aa298ac35519f94c0e3d9859089431a4c02484a126054b4e09e92d2a62720ac2c4531197662d340618b74a61f1ddc3b448bf80ba22fc354530d87320d1a975c05125d54c2e4f7859b13cd260e01a89829a2f017c68b530980be1162907c6e9241d4c1e08e89cca60b1a4c98146cd8d421b32981c4dd088d020e02f81c101054c063308720a5ff2dd464580bd1aa5023e087808e8203017c33b847f020147c64be91a523e14bf604d86e309554bee3a18282930719ec4c149258bfe0fac49252f9874a1b840e9805105111c1e38387110ce54bde30f87bb0332165297ac83507e2181c968917d0eee4b92979d16b00964a92978c201040e2ca2977c193032e00aa976c53d0acd4bae1a092c6a5d30a7417b52e78bc6486a972c70f0e0a19ca971c77f0f1e19ca96bc28d01e6) (ReplayFast.packedGroup 6 0x11cc848552991de1072a86d50b1db73ae4a868edaaa4f01d40fa55259d4e3a842388ea2aa47195c23355218bae17342b4551f878a0ef41a2551d8042004c075550f842a543aa8dc209040e2712a8cc60708c5541e2d69506aa2f17942f38b56aa2b05740e955138bce178c5a75511a72a07b2a85d50b217e11cc86d550f84320b32a86c4711d91542e23f848b2159542619d84eaaa0f168459d41338a8a04caa82c30105fe3212a81d243194d54062f185e1177d3d3615882af1e9953fe0be8439100e1a5c1a454fd8c1e16e28a7d4f508910d9e1fe914f06cd53eea7d8c610b46382aa7dc5a90b36319aa7ccb8105f62e4aa7bc5e70bc617846694ae98bc6178457454f587d2057c02781e8a9e70fa49c18347068a08549ca54f18c0a139aa77c24f0b2153b60d588be84ff085413f5449a89203ba91fc6fd051a48fa06cc0d900550c3632f866d0e4104ce1868132a603195c98047938f260d12a75c5e50bce178c66c54e98bca178c5e254e7841208045a654e5841208045a154e38bca179c2f08ce084ff085c13f46938d2610e29b3c69326cd53861eb83d507b23252a6fc3cb07820d2aa6ec1890b2553365c482fb16ed2a6e1ea83d9153540e617082dd207133c667894cca9b70b9c83854d981ba2012a6bc99f24853f8679282b51fc153561fa835ea9a7043445f4dfd8bca178c2f08dfca99b53345ae4cf186020bfc67854d187aa0f645bf54cf8c1615f29b2c01926c91a6e37e83e30d35533617d8b5aa897180434647798ef2512a93ac097024545e62ff9178a49f46cc93a924f09d5532e468835ea99345943fc54c78d161a443ea53238c024c8aa62c60103dd015e1cd825100ae1892a61c69504815306689838b1a194ef61d093bc8fd318042b3417188161fa41f8916102e152fe070815303d152f6205939105f2066a07dc0fb1ee552ee0ff8a608ecf455c3b385dca9731c743c08546a96f07fc65a54b583fe33aaa59c8a9056d141630a80f30a090c661d88319028921061ee8840a9630e940ea48418bda21020e6c26126be01cc0e654af8bfe1592a56c6910f29528e3028153294552ae8988860a2930f641c591df111745248fa431b83b2222c18d81e2a67318041f680e1267150ae1fe942aa8ef04e4a3b54a9816a45aa80fc2e7203d529e1e9832ca94b0aa419454a381c607aa9e9c18703a10b964d587e127a60b92a50c3d90ff1527e974933aa93b1eb42a18590a9371eb43db91eaa93304f49675497851a0bf4a0b5495851a0f6c42345058e5214123fdc3df0ff5524e008802102d9524695292f302d90c7e4548847063e0ae2a47c5bb0ff11c7e1f7871ea91b0fbc1e7422f845e0b3aa45c3a529131b841435487871a0d82a42c2eb0d8a22d42de8846a9071c5c01f854687030c4c1c05481860e0caa912c3fd28561e7c0ba9224a4470ff49118366a8ff1f6c325c64b0fb9045ea3f8111022e3a02a3fcf4f021a3b62a3ec93310dd51ee3b885eb027a265aa3cc723101950ae309942aa8ef04f466f53b9a7721f62a3ac00f089d51ce1169471812a0a22a37c215042e0a02a36c22f0f2951ae3dd87daa85f50bc58b48938bfe224a282c4b30a1e1412a34c175027d519e1888382a8cb1c5423454638f3e23d2a1ec3f507f2378a1d4c429085a50f41d4471b8c061c6aa2cc28128b20a1aa30c7830fad1c6e38d945f8f0211a2a2ec7830fb945e63c184689c6738c4719884686370c8418d9179056d222e1ed888aa8b723141dd431d863a0ada91ac625079648d2a2bc38b1bc5222e442888b06f222b4a2b5459808e4b1aa2bc3b506320ada426c21d27ce1f5209fc3fd0f3e48944304137826e04fc426545586220f3a347c68f047d514e3bc881ca71f14749c75451a866175c8ee528f82824a3aa27c5f3028248e2a26c37905160b427f8c0551fe1512e3c38672807f0b44166804d007d252e4a5921492430fac4905449809a012c1a154478ba607e2a22c82d2751510e1ea82b8a8830f5415e541da3c25072a1fc34700a20d12a1ec025002e039a8c3c44502ca461aa1dc86118c906de0aa81b72501132e26586ad248550e627a8f728feb0a74068918c85570aac3fa54378862133aa1ac8251ad950ce21e9186a7ff1b4c9ff543180e60bd2a17c825163950761a1941d047950b612a82f4a8571e7c40a542986161e243bd93468f531fb43d45427832a06440155425a842508e03982f0a6df1fac9b7542185ee0bc435e8bfca6270fac3c29312a83f10cc82a41718c0e496c0b886e901e10afe30283e9057d4ede358857ca6fb0fa40af93b6922f26241f48605235e245c923937d267d06662018198a827184c3cf88610b3e14c40ba91d4a4e31e2c3009412836f50740db8342880b1014938541d86861a641a3541b88060e02a0cc3e902be0d2402681e8a82f0ffc07987290c2a143c25986c4a47f0f8c15e923f0ff5095e2018256a6b30c2c9ac5415826a4a92a09c163224d50461a28695270d44ae30a912aa81f0a04144806f232550361469404a8170af40a288af0b8a23ac26653b58c061c5423151f782b24ed2122c247048a47da172c3fb135623341728378a8131b7c3ee54078bfa139aa02c3e324ba48fc9a254038dc21d62a00c73110354e66067939900554ffe36087d48dab1b543a949918a1e268235cc615132105c63f3932b01e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b64223927b0bfa10a435987c90f821f1403691b1014a149499981c51e9e031c7d685af2a42078429f84ed0e0e1c646f78a4c800701f43e486b30f8a02147e881ad0aea000c1a793e92739000e3e287c10f921b640638fd121fe01f40348e690726236446b91a3226610dc49f817b206a000c11187bd0001031e18b823f2a8d021636c844700fa1f1425287430a4a031c0428fd709fe3d7a042c5750109031e81f84ff1ec902161aa8b670f762d8203ec6d90f921f1484e807d010a031c7598461212611d484b87432a9a4292063c46b091e11f484b9093010e1d0c16a886b01f63ce482790a51f8a408c01794ec810b01f43e487c10f8a429c84e86d9010a3acc024895d0946118408a927b2126031c0828fc500da092c13d82751fda413c8118687086a124c09581771e7200e4448913323de20fc088834f0ae24fba0bbc4612126256c0bb44938bfa429c7d085af224e08a42a0819b11220d3c899883e886b3fb404b81c527923e841938b96849701b44ae84bd094601248d880a50a4a067484b862d0b6a146c4728940820b1f143e4807d010a3acc23090930db242743e090a7094604544ae804908521acc082824b00de3dcc81186af12120674053852509ea425a125c0a5033a242435786a72046429410b93e9269a45b2082c27520461abc0d38908818f1f143e4807d010a3acc2309093213a128c02480f91c6e408c03586af018e3f148bf890d0af6092c82782dd1ee5031e07c807d0f8a1f240428eb300da1b848d840858f8a1f2484e80851f8a06ac02d81051e7200bc063807f021a413a063c7c50f9242740428fc5018e424c2ba81ab00fa1f0485386d910be466c2d88115093e05dea1c9096820b04143e287c900fa42740428fc5018e424c0d587c1214e1b6436f8115086a4c644a241058f8a1f24082807c818f1f143e4807d018e03ec082c95b212e04147b940fb80f203ea063c7c50f9201f43e08079010a42747e281ab092a05dc43c84bd00b61b6424d9097010e124c79c90a31ee600bc055807f10b6219c06382b3209d126e3e286b30f821f2436c807d010a125403c909d1f8a06ac0bb88790a12126c93d8e5309ae136426091ba89af01f436c84950f8a1f043e48079010a42747e281ab02ee49ec3598879093615742fe8e53097e135c260c58b24b112fe36c86b309da26fc8cf84b70f5a485224dc079213a3f140d5817724f617f4893925882ef429c02980550692074c7d08fed064e30aa08ac5490a9e49ec0298fa0810b01f43e487c5010a424c24a82d4810b01f43e487c10f8a429c84e86d9010a15242a78fa100a61b7c93d40858f8a1f2402f807d213a126c4a28863037a05dc79c895b212e0454042449b8f8a1f2425f849b204512fe3708370893701f43e487c5213a126c42c91330d5e1f243e2904f0fc63dca24dc05f037a16d4316909712b63ce40bbc02f021601fa03ec7c90f8a01f4759904f022605da21ac1ab0aea16c20bbc7c50f92422c84e87c1214e01f4759929f1202218c01a8fe502ee408c040805f00b6424c7e282d50dca0dc20bbc05d010101f63e287c9209e1f243e2909d0936425c316807c82231abc909407d8f8a1f043e4909d1fce429c84586851fca126c84b807d1e72130421a88fb11ca044428d407d8f8a1f2424d90971fca1f04845909d008605dc85186e1214e12fc7f6804124fa240442788f72266194c811873b214a13cc354909300ce01f42c78fbe8ca70dc47e2862d034e45c225fc27b241505de3e287c90936425c7f287c1214e422c342909d1fce12fc21a88fb11fa232c4c591f10e06194c3ba831702ee3fb413d868e82ef1f143e087c9213a3f9c8458fe502ee47c615182b1081a3fb224dcfe50f921f043e290a721161a1437087490e86428c85291f109363ce28f8c4c5007647c440b449b8936424caa6c4ff1ee53f963e487c521164274359846b1fc9552e849846f2115420e846846f21053f6685e846f21b13efe7ec8fc51f7e01043de554988a63b22825d04b0a9641029f2c40b03ed1dce87182d50ee63f4c1aa903a9fcf4f948534fe588de1224759844d21253ab67f2846f1fcd3aae755846f1d5946962398ff2a233175c2e68564a1a3434488c443ba34a10eaaa3c00121fe0c8c84b407780ee1eec3b951718a9645c2868d1090a964342862d0c521921fc48604ee19dba3b943f88ee0aa8b17d42b295438ba218f27fbd00108de3fdaa8bc5f5224d51a61839468aa27179c2f08b512a2e544caa0c7152a7154fe1c5841caa7b102440d46b58d6a4962a9dc8350e3d54e641a91788e171c2c3ae5205a3be1dc4902552daa5a122c23f9050a7630e949d853a187424e8295bc601256d020e0198082a9730fbca5c51f7873e47da9c2c5e5270926661ff8998a61b0fa498652f98bea4cf2114c03d045121d61fe8874812b025497c528980ea4a229c1c3e9272a4e0c1a554db97ba168c63f538d8f761642955c3f907ee0fd46c54f63a0363d8c7c682df1ed1406e81c94db2035063e0c792aa9bdf05743c5938d279137aea9c8def0b3637aaa9cc5a10b4e382aa9bcafb15b6166c56c53c987464f22a9ac019001e03ba57dc5a10b4e2bea099c149026554ce2b1938a81cf006400780e6aa63013c223536789ca4d9aa83d507166a168c5db552f9d5611c4756552da0ae11cc82f552ba10e) (ReplayFast.packedGroup 6 0x3cb42848423022203fc68b80811e0600d40be8f1e81ff18441fd89770cee03cc07f828d05d61b1445b85bf096612d437f89630fe20c243cd875e81ff07fc6454031810614ac29080ed0e861cfc293850901fe040c08a81130d46017c03c80ed16ea2ecc5a68b6309660f84141817d130617c42648f4112320404447803103c50456290852b0e8a1d0c076810588363d62081c47f020903fe295852101da1d0c29380ff02061aec47392590032003c30b8819022e38a47a88489022a3cfa08bc48b0922185c79e8e27022b112422391bb021b1a5ca8b41039e8e12447a240ff810614ac29080ed0e7e1d14293811316ea2ecc07f86fd177617e48be83bd07820bec1788b8681ff106c7ae40838a56148407687430e7e1d14293927901fe020c7a58f211e923d1424881030213105c79841038212040c779410996c62dd413582b11e0d020e29385210a561d1439f874301da03fc351847f02123ca433b86cb12d225c48f7926701063c94984857100be4a5c8bf8d191e563c0477f836f00e64a82041cf1d1e4a0d940418f1f02fa3c0a084c5270a4214ac3a2873f0e8603b407f811308fe345c5b18b75176604241358f0f02021bf401a803117763c1477e85f9125e11a2084c079051205f40848101006a3d0c20b8f2e82133d7420b8f3481ff49e47ac8f571e4e3d1c07f8105021209ac20b8f3282133c9c78682b116ea040c77b410588fa3d4207fcef702062d6c5b182b108e63c340be8f3e81f71a94364896922661f8c73840c78a421d1407c80ed1cee106c740408788f639f2042c82723d101de352926c80ab0fac2fc920c8073021407d8ed4805b1b84016402fa3ca20fa016c46b0db21f0435987c50006005c0078015005e014c024802d00ee09945fe80ff0f721d243a1829f0eba1634a908800805b1f1403e8003005e014c02480c70f821f2402a8349009e00b400786b308d604143a48743059e00e404381091dde3bac7548323056233ca084c10908fa017c88790731f6a3d540868650821341948188f4b29a643ba082c0c7069211ac07f845105aa119c0e987bb17ee2fe4aa38773091e3bbc1918e9c81ff03fc08290e308f243da082c47d091e436207fcee51db211d476a40c7818e3b940dc8e90818f07040da8fb4810f3a7480a847d200100be001800f0d6611ac3e2802f232e016e08a90d9216e1204871402f800600bc021846b0e92011c16787c10f9201141a4856b001e01f43e28039020a016402d832106463eea02dcd0b19e60ac48684059a0e64194237905880731acc8cb402f8d6611ac001800f0f8a0214043919701f5000e36c86b308d61f14001802f00b61d0c3e0807d0072021c07d80c700ee0b5417a805921a640ac82c8fcb05c20d5467e87bb137d01662448035207641cc02c8fd281f742dc24490e2818f3e3c2448f7a810f1d0c03e87c51daa3bb47548e8305c20b5474a89bf24f21eec74f82f52629016e02d8ec51dca120476c405b80b6123c24490bc80b7432424290f6805f1f1435987c10db201f4001803908d600bc77290e310d60b5481d8fd306aa06a402e90731f1e0b7402c82490066227c80a91b525261a3a017c46b0db2111c3e286b30f8201f40018039010e123c0e0805b09ba139439d90d920d6045c7a790fd10d600bc45f903480b71b6493d84470bfa01f43e487c10f8a016c4ad87430a4a134c063906521da3d2c877802f0566043445f903106e22d6c59582cf2a2a1a3a063c6d90d6626fc8cf87ad0b0e162c4a5405ba1b2031c83582d510d63f449ce903507263e2402d88d705ba3f6a043c7c51daa1f144358e9f05aa3a5403386d924f6111c2fe8ea9010e13743d2873b0e323a0408b8eed24fe23741578e9c810f1f1474f807d1d520b5474a835500ce1b6477580870e863a0c76c84bf05ba0424124889d117a0c0c15182b103463a72043cea91d3e1d5477680870a4a0b7c7408e8305ea03fc5ae403988d60214214927b088e152425e80fb08ea11f47778ed912b64c143a18e811dd63aa477682b30cfe1b9c381897b12fe262c42780391d3a0854347823d062e0f9c3ba82d10eb64daa07dcee508f243dc3a1910d09fe3e3a042c0851dca11cc864408588de11f4762400380fa1f1400180fb010a11bc095c41520b1045608a90c908da43da08ac45108ea3f62082cff7202903ee00186b308d61f1407d844d08d642dc87184811fb21d0c436811b20ca01bc7c182f520620b740838b5c81f7000c3e087c501f642dc87190f11e961a14240854b00763f643a4874320ca43b48778817098a10ec4be40fb8d6611ac2264003800601f43e2841508c24192001c07d0f8a000c07d847512b603f620a906a81f701f43e28085882a41ca001c7c50d661b64235844700063d5404280fb085241cc082903b00d603f439d8719221a103446e82af202903f63e290f708d61b64223927b0bfa10a427685d3096e18e407e4105842e01bc9f4916d0f5e4cdc945875481fb1b64359851108a6348c53f87ad0ce503ee25084a50e8641cc884903b221a0acc03588dc810b3e3c07f9072800711ac36c844724f61acc3e487c10f8a11d4042800301f238dc8d880a7003a03ec250874309a60bd4082815d047e0b3c6788f6d01fa3cb2082c5fd0b5e449c2e885d90a7e1d9c3ae83cb078e0dfc36e87be81f73d3c07e8f88810b)) (q (ReplayFast.packedGroup 6 0x2ff41328a6f080246221b8c1b9085210ac07881030cba01743a680390e9203ec00b823f25a22a141b7c82915010176214842b01e21b84081403d885610a4856902d21ba437c02e82b1007a1aa21b2c24b01e210ac21491a51ff506d612580f1085610a40da905485d700a400b8429085e0dbc0b6424b849610ac21481b901e2040c3a6803901f61b845428a8110461684544810b14f9092e214842b01e2040c07d82130dc229e42d38a808207542c23e8491091242ba078c1b901e21d341b2824a81e303c43f781b90cba005c21482eb1d72092c3a487430dc24b4476e8ea51dbe08fc34086e71d360104158870112fe213c08142eb885610a401c836505d61f3c755837108de105c7504371882e3a8a1b2c42b08520d94190c46f08f63aea175c0fb01e2084c0b781b9085610a421787490dc24b4423485c90b220bac3e48eab2982169c53c42138f06084a078c1b901f610ac19083711642042c5869549161a10ac21480f10e86114c1b2437181f60c8458d842b085200e40dc837b06e211bc23d8ebb0e921d0c75e8ebf0fe2202c76087c11d850dee07d8321163610ac21480390372092c3a487431dc23b7c3e0880b1dc50dc621584291d6a121c76587490e863b3476787f110163b443e08ed286430c842158429105200e2190c32115090dbe2b2860102cd0c86215842900720c842d085a70b5a1b841b787dd1d5620a45818b11147a1e2c0c78abb07162b42190c6e1049506e60dc832086df0e944148a3c849710ac2148eda842710a421794ae82df2bec586859d15fd042e30e824a81f710a4085816f08fa11bc21580fb0372084c01c841b1d410d9675a8341890e3b2a0b7c10b037210a421580fb0426042c2158429007205bc215842909120c8e20d905082df10ac214803908363a8a085c429085603ec190821300720c8c215810b08364172085c4290856542c1098029002e009423983650bea17dc2fc85fb0a5603a479e810b13f6272c4f18645018605bc4e88749218a0d041674365885a10bc30d85dc864710ac76484291d7203ec190821306ca0c8c00b80250a423a940878e7d02f603a21b2c52b06410c8e109832308a627ba191d26f0c2e279c8ab84330bee278a190c42b08520c8475c8ec908da3b5a190c42b08520c8423c848521590c862158429217211cc86a4309885610a436f809909590bae215842f2719084e216842f0c6a18dc2ee41b9837210ac21482131d6a11d475b4213890211bc76341b9891206e2108c2110426211a135c5f322e64c5a08ac42b085214a408a424b885610bc9814249885610a4372809d09590896215842925f9088e2599172841b01e425541d38a1a289a0e0c88f0b8d06e62158429091e11f485541b588e641720d6c5d7280d06ae37486ed05ed06a61708f768347068c7bb84f52171068e35180f902363cf482a8f770156068c1368953204d068e82a811b1e7a3ddc27f90c301561a8c02380f90a523ddc4a990270d7a01bc9f480a5030e49aa0bdc5fb267905dea969524822f3fc43c5833a822b1b7c25341118dbe4db2082c4f9117504068eb9287167a07f45aa40fb81f6389473284731cb903ee07d8e1d08fa396207dc46f0912387a063c5d5079207e2043cbbd03fe3342040c6af0fc600f689a931c8063148429587450e8600c407681051e4d00c6018852b0a4203b439f8527010200f40638e7f0cee03ec0438e7a81f749e407d8e74818f00f4018852b0a4203b4040873f1cfe19dc73881011cea1d147408527018e2dd420b82b116c639e41358e7280ef01ac03b41038562089a041d5430ad100f60418527120e14ac29080ed0062020439f8745007a040c08a8049088e044433a8f491e321a8c0844115822a11c420d8f42822b106c7a541118cee241c0888f150d4a0422088c6a308f60442089cfdf1139044678b8109a4e62652081cef308f63bd201ec52b0a4203b42938509020619f408486a502021b2c77c896b0562468c01e41098cfa3c6478a82b10d4646a401e41038a42149c0818f191df23c3c080817d0cf63d02081c67702063c54779810180c60402081c10308363bea081c67700ca040420d8f1a82030b7403b40838a4e241c295852101da00c404087430e7e1d1404181010206042420d8f1082131a8c21180ed0a12083433e86cb12d625a44b7917b234647bc1d6919b007a0ac47158ef900ca116427d84fd021201048c0890b1089042603786231e823d4c0248449014215240ce85b4807b354c6458225044e4c7425985f107ba00f436184c88207020c7a58f491e0e0ac467a827102110406037810308f6121c0808f3a820701bc7a284711e7a0406024844723da1a5c13887dc81ff0ac4785408380de011c13680a28103149c73b89071e42020429389071e421d143a1873f1e5219dc0418f131de2019407f8f250d7a1a8c363896923de116494b85711e56093c49e837d0e6a192a07fc6a301fd020e0418f25120e3c84352806b0d8e25a48f7811122fe4a5c2b88f011e56186c99781f906f6101c94240ff9e023c94941917e8107241c790808188f63c92018c52b0a4203b43a1873f0e8a149c04180311e4e3c4c794808109223c92040c7230c4618a44b7919b01023c8435d88e724b201d42b88f011e4a06ac2d940818d4a0174314896922663a644b8926723de25ac33b8077041e) (q (ReplayFast.packedGroup 6 0x2940ce811b01f2000c01e847b0076197421480f104d215bc82b8f791e7e3f247d38065015615d409381e1011e00dc0bc8ff510f608f44339276807b00ec019846b0cba10ac00f80170852018401e80a510da03dc79d90511eea4204134856f1f8e3e8c0478fef074608fa01ec429007610ac02c90af00c200cc031908104ee09c48288fef204a1a940b7811b1eea00f479d416f806611ac00f8017074a0282031c429007610ac03140f7885610a4031c41520a10166030803b085610a4078805920a10186214803b0856002c001802f20a21f4402cc415210100ee001846f090e1204019846b0856007c00b803b0146016403090d704fa4232030c01708d6007c01980a10146000c005874d074a017202cc00b000611bc24384810856016201dc00b000611bc2438481085600ec02cc059082a1d3482f4059882a416a01dc0030902121c237800b085600ec86b87d1211900ee01d8003090e11bc215904301e2417a01dc033023603e4001848708de002c235842b00b203c47a38f81015600ec13b82711ffa40bc24e806305ba03dc448403b88563d1c055803b0cba107c00f8017014a09a42b78fcf1f56253c030812703c2023c4398ffd107a08fc94089ba81e300cc13e816e80b3121c237842b0e9a4242005c003085610a400580f1031e05bc02c4081883202020c7c1130346063a0b7c46b0066007c2b7801704d2028c001842b08521f3c3e4852b0ad6165c0b741a3890e11bc21581a3022503c60018033085603c413e8113031e11bc24381a38836417a0c7c42b0852063c23d8322831f106c82b41138852063a078c003085610a402cc0f10226105402c418f831e11bc23d90cc831f10ac21490b7090e43a2089c42b0852552a084c5fb0c7903c6001842b083203c420d904281e310a423780818836410202ec42900ba11bc23d908680bb10ac2149091090e420202dd05f090e4142005c003006610ac214805b001611bc243848121ae020413e805c8103000c0058487085611bc24090d70852016c040805d88324232005c42b0852016c0018033005e01740058081802e007c019846b000610ac21482690ade1f3c3e485970ad619040b7405d805e10ac214827d0017002c20b905108ea414a017c42b085200bc857848d215500be23d84752175002e2158429210611d484040038852002c01780f10dc2000a017c0030dc2002c0848f8b005e1d140d1402f821201747c59105022640dc0058003006641b48828429217e0204017818e8103020401790108227000c01982712132105c83641098016000c01984290d4611c47bb81090226409c138908520aa13fc20b81a92185044e214905505ba044c3f14109801611c4214803300063ddc02e90c102123fcc1589054821319dc351826d20aa042481341a98e8a43220d1c4ff220503ee20392d8805f09dc017405d801610a43a4873f00ba11c486184ff1eed017688184ff1f1500be20b9098801700cc2158003005e40b4138800a805f10ac21490ad000600cc235801f002e00bc7fd805d211e09f482e90db09061a9486a83a50142046c7bf8f45007b00f43f1405d871200bc1218967000500f689a82ee805f000c01982770856002e017905c800700cc235865d0856007c00b80a5001608fc02e83a3000600be20a908e800711ac00b801f0066028c07c80a5033a002c02e80fb0cba08fc33283a3034611b40638003005e44fc819402f81f601743a1803c800711ac00b801f0066028c07c80a5033a002c02e80fb0cba08fc1d181a308da08f4151806b11ba000c84a87432135000e02e8017003e11ac01980a301f2197407d806b001608f415188dd047e4efc54280a5033a0e8c0d1846d062e00bc1ab81b50352000a0dad0f50e86442a0d1c65d002e08fc11e8665277e0a8c18b80c7003e10a4842913f204e01ac46e8a85005e430c1ab873b0e82431c3e090c481f7002c00b801f08d600cc051842901f606d40d190be836b00cc00b801f08d6028c21480fb01e221b400580c70cba199489f805d01f211c481b8f510d5e400c7c540fb802e002c063801f0cba1994214842b227e0174019846b014603e485690db205a120c35290d510da3d148018f7e80bb10ac214805d018b06e482e405d885610a482e81b50e863da427f9070801710ac02e905d08d610ac02e800b21b63fec00b801f0066028c06290d501f60ac486e873b1efe13dc86f40fb88563fec21490ad0d12010407c8665003e089c44a88bd06060b5c132902d05ba3dfa062c46b0856017400590db1ff610a48568017003e00cc051886d0e9214947a282cf21ba0abc07d400b885601747fd8429215a010400b801f006611ac052819d014603e4332848321aa21b47a2905d1efe0abc17780ab112222548998869132a031481681e117fa09947d4834f05ae07140058fcc837341b42389054836b419c236905483533fe41b7418fa0220ac4880410b855e3d4a07dc4c5152103c607890b908e243ca078c47708da42fa02ec017003e00cc23580a508a64b6c53e403d802e007c019846b014a1994215845314fa042c0c78a8917fa0bd453990390e523e32019c42b085203ec0dc80f10206092c02e87430e921d3401c81b506e20d940198a81007a11cc86090c30d060ac435386e70352089c4488981104e1caa01ec6650856007c86e803d0562) (ReplayFast.packedGroup 6 0xec0938201097d11e608a803b08f2049a21ad21d254910be4958912885b4a9409a841f8aae089e3b592cc820b089c00140298c261f8429885e10c6625544d58933102220342be83b30209000e01480032a350f761f7871723b10eb64d589988493101c8c440a98a12092405443938dea4b2215ac40705ed000e001803b024e04541038a2084273db480f907c83a7036c16540f18a5203c2088c823248503f6307860b162903c636f875680ef0ad4157906880b30ffc39480f30d7100f68b29242806b17ac298813d240900ce019841901f900ce84b841b2089009601280298076049a012c723201a00d402c81d3004a0824307842b085210bc4f180410bc60fe44098207040226d44e289cb122a18cc95b80f12615009602c8827004a00f401a862300520f7403b840703f2084c30f811100661212014c025083e0094014421383a6016430783930c6500a6014821305d74f5ca48427b812e522a012c6650cd6403439c803d006a04840919275003e005c012840703f24b7496d81f30b92508498f83c1052e263a0e9c03d006a09ec0548435006a081c0e940a98a1a02a213dc0350227145428689e28153144456a4059807a403410482071402290c091809900062b9201ec60d201a00d417580a90e8a1cfc13d80590e86044c4ab899f041208041038a0114d6290c92d93350079044e284900d0c6608240898a010a522b92175c60f006a1d1439f827b00b21d0c284872305d60fe440989b5122a18cc08982f90412081c510852913890bae30780a9006a1d1439f827b00b21d0c28483930c66044c104820105d6262498585292a6d0e4e391849f12a909ee1ee925b072502a60548035201a09ec1d68af7201a2afc593865d085619bc2148209040228045358529044e0be45728795160e2c54219877108a642ca1d6c03504f60f7405480590e861d1428487230c1e0fe44098209040226bc4da899f122a18cc08982eb044e123c29489d513ce477c4fd42eb939614a452a427b80b21cfc3a285090e46496c8bc827b0c1e0fe44098209040226d44e58a5d122a14a48ed8a5484f740341008a6a8153016439f8745006a40343918207144e290c2f1860f07f2204c20f80a924b628f2054ca1707be10a44d7899f23be1fdc515876b05d615aa02cd00d015214a40018058815308240204077a01a19ac332873880b3209c5724041904e280201ad00d006a2084020873f0946496c13d4041a01a01642518035875a12f4806866b0cca10ac2168429096a120c30284c129e213a439e90bd21b243e424a86a30cf60104000920b015200d476c826d0e7240d416b8076898312d4241824b075a403439187450a3a1cfc92d820913f628042f2860d07f2204c4d589df12aa044c319449b9d8a126c76a44b5840212d2020c67b008202a225ac3ad085610a426084b50e7a1cec24a84a714a9130629284be896b10b421484b509cd12fe10489ca896b1724806866b0cca12d21d6d00d0cd6199421684290a120eb427385c9096b454439c43ad84021c6437a850900b2403439183ad049229ac5338a490c1e208c2f283e30ff2267424fc9ab093d0eb62848059201a0eb4251c82710522c9a1d6c50900b21bd425183ad094b1794a5044a3a01a26744d584a30a2a2802251c7230c1e127e1fc8812893b02d40904249885a10a4124449b88e23b9a24ac42b085242f486c847121f100f601e8b2684931814124449387364af2242c4851441123e5588ae323be2b62242c5a315b5120e21684290e861ceca784481885610a425984331cae22ea23cc00304022952236c8ff12b1119e3108461a97a4f9222cc82f04c910ee2298500875320a49ec427b84f61c7c1d444378a5210d604c8122883f081c1008a06881b1c5492d43dd8bca178c57943ad8a2a27ea1c9c5e70bc629621bfc79706fb100c0c386ce82f31e2c9a74127824e05e21bdc0db024108fe2198f9a82f308fc51b820313ea05e4540437188664162113c157044d0dbe41a889286cb1c5c96443238e2a4b22181c42b085212cc21985e90aaa395404f42f9885610bc07842698c0e0fc492d925f04d10bbe1f787170a8d09f61f78fb884f7149402cc60300b109d696482698e2e4cea132c40b05f1063e0c7952b1d61092e21684290c0a1494124c0dd09d108fe0018ade844f10a421787e8844b0fc40f841b988164b620dac605254506a6040908a83471e141f58346831f54bc23f848b210105e6294822482df0f648d54143a096411a093c00315be092454040f787be45748ef40f18c3e5372055c09903ad023e30680658a1a16e2031c6df0eb10186307808480bb47443194059885a10a4960403d95ee490c54f403b9076190429380030a56277c00181ff0c36042452a40378f2a1f72019c033146e169458640338b4216b4517402fa0c23f7415a8f2080170f1c16540038016000c01e8475007600cc017842908561f44841841520a500ce001803d08f600ec019846b003e005c2148037014601840b7805900b901863a6800a806f000c01e847b0076002c21480370e9a016620a9056806f00cc08d80f9000600f423d803b001610a401b805901e209c482b8f791e7e40a4055814280b3046c215842900ba3cbc7b7904104f609d43e58ead2042422435787e3226a21fa01bc00b000600dc3a6805c806f005c00f803308d6)))) (q (q (ReplayFast.packedGroup 6 0x2ada0edca39040e2c5a07ec0fd0d0d04160828203040e27c207ec7df042e082c10a83890736190c1038a97137a2b2c1fa83070e561cdc554841d051a23b44778379133e076c0ee8e471c7238d407e876f0eda087a321c7df042e082c10a8a19141626e451983f5060e17943958a0f05f60a348fa816f11da23bc3b7876d06f2267c0ed81dd1c7238d407e821f843e09121b6c30728f504164e082091465028601380a10f065242050c6870cbe19c43ca86010ed600e400a802307120e6c3e687c30f9e1d04050810501d6481c09a873b0c8627c2082c46b002a009c10a843d0eb6041483f90591fc641d4344836d0d991d6e21e86670a3a403c97681350e7627c41808a968e83085c10a82830e0e1d0408d80dd061a1d623a0c65f0ce21e543b59207026a1cec55b8acb060e0cb4395932b11822aa41d68b1c8e77081c51c8a131432179488943a98bca0ea239bca9705f62aa2395c2170432101c178470787a60f5454647018c1e204a082cf9d20e641d483f810520b10b86414882716450896303822485bf1c8c10982e105be3d9237fd4950df326bc4cc46f38f4e2122376c51d26b91bae29281248143085c00a801d042a1f3c1d280a0837f081c0fe8a60837706ec0d981bd037e3a1a0ddc1bb1d5e06c474541bb837606bc7cf41a7834e1bac0d281af1f291bae0d38e8b033e3a4a0d3c1b3037a069c74246e7837606947e1421b842e0074013821b2836066a01cc6c70071135617d80a2807300e426a8ff90dcd118641884608dcf07f44e3403989aa00e436ecff91381135601c80f91076186c36e85fb10ba00e400a80270ce21d9431f816d228211940f683c307da13542ee46dd84061b72230c01d004e186c23046dd83fe280a365c173027d00e636280390d931b1c0ff8a448d8f20ec0bd46c5874a1a1a01cc68f00721a9e7fc89f68b670e942d940399ff200e2051c5b523e900e601c8825201a27f201cc61b0d8a197c00a801d1076492c320876513b6028c93d86a700711b1630d868f0cbe19c41d2883b0dc21d9401b427f874a025c13f46c38bea495a357c68715051aa641882648d4f199c00e8527232d1a963cf86848143028414146a387361b943ec46a1906e3f52347c8370bf24cf2343c6e128dd164e2c885930f2e05cc8b74343840228ca0b4c015004e086c10a834506861e2c0b44685860e521a341c7b10f56123ca9c46818e0a1a0436e85c90ba645f41e0858c8d030ef41e3917d0b9a163233fc2f709a60bc233dc3211d6903a600c800f01d119d60bc817d279119ce18592028cdf1f7c2f588a28cd70a7c38546658f621cdca9e465d85f647d2329c5e90866133a328c8370c79192e08992428c8f044c8ef4645863e1fea00fc297003d18d614b9189003f0bc48af801f059518a61d181d08b8f1bd48ec45b5875a23b22d9c09703ad0b1e16182c7079d16c62c485c90de6458426b45af83f2162e1de81ee898319841cc830b0cc6195c26045878dd21aec181457b8ec6156c3ca456f912654e41df83bd23a6206c398848e8abb14c4305857e889f013c9b3844f0d2e118a2a7c6eb016212ea001c0032a2114fe00194f28a37000c9c144ff80064e5227ec0030ef113ee0019426800f000c00344f98006526a27bc003285113ce001891689cb000c9cc44dd8006458a26cc00312a1135e00191ca89a7000c90743af80060eba262c00323d513060019346897f000c94544b580064d02251c0030f71127e00192ee82b7000c0ad449580064bd2247c00325c9121600187068907000c97144818006462a23cc003239110ae00190a08853000c90c430980061df2181c0030ce500ae001802a85f3465c33084ba851f18743d987fe849714c4093c5eb240901963078064822b01242244113875a267202fc05f08fa3e5a082c6a10c8d03f614786f9291e0de206cc6a52371033633e86c88153011403681c50141021629e856480830f2c1e083428077000c06680d8804b000c06a8972803f000c34a920e802f1d243a68546800700ec0938479020a000c020824b085610a4806860d05f2005c31784a3104e0c249528b15160e2bdc57281350a6210cc2298e570605005e001900d05f201043068479020a092c57480250cca197400f8017010a2c54576850d015218cc4aa89ab13322a948a8840705ea172496e9189228e03f45fe40a98152000a042c00305f2010423c8105010a02a61849536810b11e4082804104962ba4806860d015218cc4ab8955010a2c1c57b8113022a2b92089c531085610a421984531caa1202042c085000601043068479020a092c574842b08521f84430811315922b14184853109662b04451843308a63952089d2dd000503f612092268153000c18480a8810b01044da8915022a000c17c80410c1a11e4082824b15d202a4a9b86328083082423c8105000640344f3804105f2178407e930b13de14c424189d5010a27ec1f892a5026a12144d789b5125224542ab86330ed64ed408944858006403417c89ef1402218496e89d8890708240018479201a0be44f78105261603f44f385e1140201048a384830b9218cc89c895527ea2762042c20908f204144f38003201a0be44f78531261603f42f08a010082477c902899d026a26ac04288610f2e2764201839d2272061c2e48383077e07b2241c479000646bc089447988f2) (ReplayFast.packedGroup 6 0x1f442ce85ab1ff220ec0bd87e303fe27b496d89c28fc7281496d8a5e8fa33fe492589dd1076492c0bd87cb83fe294a289c5131ff22792289c1ff0d8e296a19bc513066d1f0641289988e5745aca8e82ea8d931f8421384250c2623a4430419986160662362c9990c2a23a2353c513126a15fa343c9a511fe133a338c76b0ff21bd49a8466d926a24a42aa463f8c3617ec31f46678dea1d72321caeb255a297a31cc423084a143c2814635911a132230ec42708461e7c2c245d78972056a2c3ca6915ea4ccc4ff439591722382188c99f0751095e185839526fa095c01542cd852e0efc18882cd22be0134015456f8ade433423990e88adf122c23f90b6807f0a5c1c293af007d158638b882d24b5146e11593e68a27109421388a289ff1b7c28e84b089fb0fc4303949e89f7009489b80b280ef3d3403b44f9828e009227bc49503ed13ce37a882124b50d6e81d835b1fa51396015816702da033ca6244d9860e48e2133c26d04cd005600a861c89af00542b744c5802a18d2260c0150b0d12fe00a84c0804b0054012403b802a00ea001c015000512d600a851a8947005427f449f802a13f224ac01509f5001e00a8006891f005427c4485802a13da241c01509e5120600a84e488f3005426c4467802a135a230c01509890e1600a84be861b005425a4309802a128a181c015093d056e00a815a85c3005424a42c7802a123a13fc015090909d600a8482847b0054240421b802a11e210cc0150611085600a830280570054015420b858e08f20e9c4b30a25041634085d7286502860f481eb077a17240fb40398c065192013c57320c9008e30d8638803b0ffc8944015841600e400a8023003a009c36280a11042119c17040a18432085405081d30209082e01c820b0029085e28f81248417009c3668687074a0baa07ec61b25f21d3492440238c861a1a00ac0390046082c00a80fc8417008c13f80388047082c01186a6841709d410d4039842e186c01c8275139a17e4295924480730c343338a6d07aa085c54180150072082c1f48a0908c215841018a87016a273441283848ccf29b417d872b14e10e1639594d914e229dc14687bc861b085c1c2801521d61b244e642178f96403454387e114fe199c10b86710412081c3e083f90cda273450480db0e560c3496e92db14da29c453a87bf14f60bec3cf88611ed6392480e89b7048a44ba3e5ca7f04124c1c53f82070cda28242c587cb038a17240f547cb83f207d41de81c503d11f261f494d88417082c01c92b300291f161d193d08f8329fc4138a868f7b1bf492092428f730f8c92186fd1dd10b86170942e8f6317947c891de8f4f0c1c423421b802a086a011c2750046082c41a89f1040209a44e347a5880e197a3cdc82717b51df63ab86e90eb11de641d885c8eeb20dc89e47738dc20dde143804705010dce1bb8373079d1d9ea8e94908ec71ebc18983828c3b17fc3c188352a721c3c38285890fa60efc369881d0605132e37e84ca89c7187429e84e3264500b63eb802d0fb91d7e29092328ebb0fc4a8c458b83ea07cc2e4858a8eb7004c007819a84cf011c13346ed9fe213aa341c13503c518d6200829705e2096c3f383ef0c6a515423c463587de1f9c2008297238a18d22b7c82b0d061e0c2b7424d88020f2c189867e80ef01dc791406780ce093227bc39909ed1a062fe86ec8abb166c2ae42c7818e0b1a190c47d0641153e1c6946884df031c13744db905a1a02042c5f501090f361e383cc863f136c2a7431b87b60c7a171c3e10635091617382e2841f083c12244e581c213923a7c3fd11650b961fd82e489ef100427b47418c2621d2001c3e900051cee1f2928e8a271844289473787c64d12383c3ff22551b764c4914e89bb0e74a3543cd879a137226cc82f09b11b363c192cc8d5f20b492f46a7938e005410089f0870b0fbc1c2468981be4eea336ca45040229fa16fc2df1f260b7481f465f8fce52320e9c3ed03a50c3654d830d255e1c1a321c3a100710c361ea83d7148d09fe10580fd84fe03f213ac30d06460c341f8860701f2008c13a463b87160c1ca5343858e2e543a186c20b04370824a5d420b80aa00e20edc82310c1005600a820b03fa07fc36e41bf90664caa00ac015031226b200ac01502d3102c30c81f8802b00541c486af1076076c4128039002a0e240df816907ce0ef4105866d0cce07f40ff863b2496270410d8a1d0a4633fc295802d061a1ce43a741db802a0e243438a86837f082c0df8ff903fe27f20dfc6670ce206fc78487be837f082c00a838903b607fc41285f307ae3c247fc81bf13d621844d7899f0fee1dac41d87d683b73fe40ff89f6802b082c0ff86a7002a3c241058039002a0e8c0ff81db104a199c33887bf1ff227ac0df879f107642a20edcff913f9005601c820b0cce19c41c287bf073200e40b483e70cda199c00a802303fa07fc0ed8a3f1382148c67f8739144603bc507872901863cda1c2c03904160e141d081fd14110e16013801d00720e140cd8169077a18ee30d81f6870b085c1cc821b07090d0e30c92ba8417082c1a18ff901f917de22990b68a47186c29185f70c750d0e1058a030406271a10fc83b0c71082e3628a4483b7282c0fe8a46837f275c0ff8a4e81fb06fc1a18a02814302841d086868143028401c8707259a076c07e8a13040e)) (q (ReplayFast.packedGroup 6 0x23fc45887370772184446d489187da008c0f685c90c3a008c4128867111b44e4566487f8842109434394a083e3008c05a80bf03e20fb454c48678c26109c211879f276e218228cc87502aa055c011851915fa2ae4421884e8a33055c0aa8867026a16dc28c820913c914663058421084e1554494895710521f44319851913a5219e0118aef15ce219c559487593f2008c1048b188143067c0508873a23e4b14431c3bd0cdb035406483368b6f008c2f285ef15dd113e45d890f099d062e0c0818b00490cde00381f28143067c42280a1072a113c2db900d25ba2c1456387e10f3e209c19b45b7a54a04d4210842708461554493892d126623fca67916b016a108480692dd0b6e1e7c4918ac28b6f10844918af4889f4a9409a80230842109c2118afd0aaa403496e8927163e2b3449986130f3e15f21cac02310be2bf42f48aee8143008c05085df0b6e16ec6fe9147072a2c62050c0230842109c21180a1026a113c58c8b0125ba15548068acf124e2c94499879f299d113e05081350842109c3ef844f0aaa249c498893310ae19b4011887510c62bba336c155026a008c3368ab925ba1dc431d8acc8cdb108c2ae81730b15113e0118afd25ba4034563844f160a1e7c19b40a18046109c211866d15fa2c04573860b10ea07a405083ed02e620a4549857f22ee490a336c0230cda2c64577886300461084213928103d22ae41f687711532154c8fd925c90c7008c2108425016a035406480db000e2a643a386fd1556133c9a192c28cdb10844318af110f602d406a80c9000e1d1c9488aad164a19b4439487b83d607a443cc5c9077a07e2431c60b084e108c43a928103d20fb443189350afe05cc05048638842109c494899f0aa61dc45598863151d21d63ef80b501aa032406d80070e8e4a4443a8af510520cdc3cf92dd158521d6210886915162a744148873924621ae49c899890d3108421286fd099e23fc4d288639052490a42fc5e10bc62b9a1cac02315fa0e5455c4845833e181442280dd036a0edea51814703de0ef40f985af030a0edc0034845833e0c8c422885ba23e528c42d4845908a217c43189e5235e274c433c829109d218e104884490bf08244fc484580462c640118845235e528c55c884f15fa447c42dd2c510b303440038964909f17ac3e848458046210e412861c872b1f7c2108427084a17ac3b883948d4f001c948419f8046067c51a8a050d4e17842f28a290d9a28ea353c833004628d421184270d4e1e5ca67885113620182353c023146a109c21186a7299e21444d8900d00c22902353c6a71476210c4198023146a182c3f0883507e2181c2108427084a496c7f488930ed628a42a9892703de22ec9b38e5e90871a9c51d8023146a20840b8882714811a9e0118a3510521a9c419d00d14811a9e0118a350842109c211879f14361a9c51487d1142a0fa41cc919502e6157449a89290aaa154c09a876b238d1a9e0118a350412270c2ccc4ef080618040f981f90322174c01284fb0b310cde30584270846533c19b885107664ac2336c829104e2c92227cb0110462c120cfc207089e008c5318afd033e18768068b1e8b3308f4903419f8046067c3668b18892f184c1fe879f02ea18741c683072305067e0118989157218040cf88250a9e2b34201820313e606d40b0814f03e607e42778495076f174c27d419f80462bbc41e85ef0046262455c83df0c2610842138423084a512c54c86fd07f220941c89243133a268c4d289a9126620cc46288ff11e615fc1db84cf083a067c1578328889f008c421859914c619b441e80230d4e2bbc2278b190bd621142e48497157220943e844978a920bb4210842707d253d436e9221092e249c2aa8135279a0d2a24bc613084e108c49988330afe069424b48458bd6008c2108427084a1a3454c86fd25a62ae41f4933f03de04d405a8555085e133a353c023089e2c6410189f329b20fa441280351571113e1f886070a92008c8b58845089d19b6011859914c6210c33686a70bd217ac5778b1907e22116a6c883d840627ca336c4211cb516664218421107a396c421883d0a9215c421188451cc216643368e22908b210c41e8423092e19b62f08421084e108c0d281af0cda157224bce61092e388a41ec5e10d4f184c3f08421084e1a9a2ccc0712a461662353c8330d4e249c41e48438046403441fc207163d20f60cf8554903710842138425103520ce21384250fc2184c45d48318c2215fa19bc42708460cda40ec5f50fc5206e2f484c9085e155240cc9270aa9205e21084250bde45cc92146a7884e108c353480b82b600ac222856680473fe401147f18eaa1fa63bb8384837f14ac42140239076008c0df89e10fc617ec0ff8a568fc720ec99e46a9818e1772209d2592332195c0078446837f06fc35484128f97111c042461980ea465a0dfc7e30826186441992b5249606fc0bd8797137e44543f48427084610943e587f113ca27242f4859d0c2207642be8e63126d1fc621181ff14b6292c2ce82ff20b91f2e3e589dc8fd327b40ff8a5e8fc71b0c209c61b08261b162fa929c8ca31f8421384250d89104e30d84130a2717e432844138a2612f4925883b1ff205ec20987e3104a27fc0ff8a688fc727e40ff8a648827108421190c921c6112421c800f08251f46210842723be1dc48fe45138a26) (q (ReplayFast.packedGroup 6 0x2c4a21ac45b05c10f2692d8421084645ac9b3862f216d0f0e06880e300550eae04f80650d9a0eac58785a31476447c96283bd041219b44fc43ab81622b842d683c9147506e64d788f92952248a04fc09f0372081c41941b9813e01941d58209078610d4313859b0a320edc0dc89fe87870824032809f075606742a4911f258a161c42783c309c64ccc28c85a1102d161e10485868c4f0edc4f2443595ea2b9c0dc859b15d50eae316862f0c4e17943ef8421084e109421a83ab1176243c26480b510450eae1d586270c5e18b443385e5098e1bd421a84bd10c621a4446862f0fa2013c06786a690d32a4c54e859b03722a52431c20910c50eae313862f0c5a219c2f287df0842109c212887f016a132448788ff11760eac3fb876b12f221a4446cb050b36477c5898875157921fe317862d0bca10d4411d2c52502403441148678bca131c37a8435097a1f7c2108427084a26744d288bb11fe132405a92c52502208c3e8886690d31084433c82f1cbd1f4696282ed0fa1208e5828abd10ce2a723e8d28110461f42433c3ed24d21352411c59b08164b6455a882f08f21dc434b8e6e8fa34b1454983ed05a64a440f4829902a6001a2bdc6fd10fd135621084270ee2477c8fd8558813f019404f84d50af61f442d0859b104618b4104884f086a218c56b84411526036c04c85290249218e8c7911f258a218c4e7484f95ce21cc4f047d18b36168c4118a29144a18b421a8a0d28961f422bdc4d50b42166c2d1857b0412205e22089c313ba10f488f92b7077a190e2e881f88af753641de80dd076e28a450f851f288e47721dbc1b501ba18141db44d589aa2bac28cc57b01ba14622bdc6051612081c1048a2d076e27b226ac62d104610d454a857b09aa26722bdc8230c5a10d454a83ed0bca1084212857b099202d489081e90c022be42d491df145a055455a457b904618b421a8a95121e13564d584d50a3308244f644c78842109c21284c711fe26941d587f889ab1a342e4915113322a8a220c9ed0b3627921e4d11f077a4b6204fd2db040e027a058c61f131214f4300828f224e07b42b381eb0f0e0ef41e184410af607dc0588302851f0584050c61f0a7a18040fa81f90b5e0c0c1e4922e813f208c04f8a2501420a3c50684358dfa205a147c0650412270ca2580db1452169c50f85290241028604f850d1449027e10489c329b20ef41b540658142146414784d5086a190c1038065013e1f4610489c2813f208c96c83bd223e08244f2884f10ea274a032c09f25b6019450683b387da401a032c09f036a4b6c512882300c9027e411860f0fc204d44348053111a219c3e8809f124e0ecc4d5881325b646dc3948a10911b180431c4869826a21a4433860102c218e630f81f50c7216ba434c4211cb6027a433d2db1451190e411860f0c862bac4348ab5109e2be43008867145a08144f6850d0d1a16e454a48678bca463c43392c490d3208c3218aeb0bca081c1048a2d13da4a0499a8867816a21a454a46438c86081c5164643a35e2ad4427885b15f111b62368632889f45ac05a92a50842109c2128fe924b6158c37a8e5f089d10d621a84d50c86081c51d4643886a0a3c26a85190c860c8c413860f0fc210842138425111a219c2f1863312aa255c45d88f9098e1bd43ae85631cb522362868867840e2892321d2a50a3110d626a85190142082496d8b0f13da485c3218af90a1a10d226ac28f0a3202840118b0b09aa4b6c51a46af804602d406d86af10fd1356011888d16322094101886713e6187c8a88aab09aa2a64a2580db0d1a2bf42e6884f15724fe42c581f906060f1c05944d587b2209426a488d804645ac979820313e6032430f888b860607d2433c023071e4b84566483f80460e441c5888d1469027e21384250bd6027c3e8c421084e17ac2aa46af8dfa2a6231cc0c906050a3e80680a10a320a3c5928b130c722bd43e886af13fd1f460118b1f0bca20a44338b050fa22af441f8875831205543144867a5c22b4c8db8aaf07b2008c58f882924e2512c55e8a9d0716211692182fb111518e60508023163e14641478b25097a18e43578587107f081c52046af8046082458f4639960a18e43b88abd235e1abc520481b8a8a064c0a68f608d5f008c41f4639960a008c58f85e50842109c2a9892b13460ea2147c8350c72496c147871515e90a3e31c828f081a2baa147c3f111263fa492d828f0d5e4b7a21ac5e30842109421a94a9099110d62108427122624ac21a428f8eee1a442108423051e13048564639897a008c2108427084a4b2436692cd05c220d437a83950ed6206c2a9892d11fe131c2868b0b0c722c7a40dcaf9160a18e6398828e8a33028452f819f8046298c10392db14090286050819f201a29a40118a63104e219c1c9d2dd14a107c62f08a5b0bc6295c2f2954114c902860cf8023108a028428c881b13e607c490b839483e3008c5778427084607c448d89330c2218e42bf80f302e61d1c55541f18c0e1084212890f124e21d40f88393099d21d60118421084e04d40ab855515f9206e0cf88450142082428c89e10a1a4a9409a815713ca52a440d451990ea16dc28c88910c1608244f088290a1a108421286330b72255c4e788f907da4a5426448918a3221d42db87df00461084213842513e62bbc4488a990dfa02fc18084cf1232) (ReplayFast.packedGroup 6 0x2f02263c207167608045a98827231e2f242208647173911069fc914725021724067844086331ca428689a08373081c59d820116a62f5441383ff0fc24a948b592af026a2e740dc8b7b051a0bec1e980b5259220d496686f509c2392c7f1876b063106e61038b3b04022d4c90b8bc90bc24abc5ce92a5026a209c30780e51782266428681b9135e26d446189150c664b742a5863b175512de410827c892f1b8428d87da88bb20dc0bd41318262117222fd16b25e603463a380d1000d1176039819a88b70e1417b444f829e50ca0f8c82b03e110be1159226884f0fbc38f84390d261a5c2a340238d2e10e2002c0050402008a212d1cf252110163da84050ba21084928855f0e621cb4163945f04291086189930e87574e24968878507460b1c3db87d683e31f9c98992d107d61e142e585c90e1e1c142d88467078a1da43ff8731058d079e00a870f0e0a067e3db87ad0429019614e84948047008c002806503fa28d2032c00500460194577819f0bda17cc57e95411631067e011819f03ce00148068b1f07f21f840ec8427084a22944da881303e21ca455541f18046067c8068b1f000a076420392d916164b740f84065804600140f38425084e403458f87e103b217c445d8885133a067c487892700ca2c649218a9907f222944da88130e4619441248aaa80cb00142f880230842109441a8064833f079c011900d163e1f8400281d90842109c2128821104a2c640cf8aef0be222ec442890f124e01960328ab925a24efc37a8a990186133a032c0050be2008c1d58a9904fa0bbc2ff876b00ca2bf21d5c0050be2008c2108425018621242678afd072b1bd4a9c419f8046403458f8825163220840f387e1000a076421384252a82180c38a8afd124211a42f68ab90ed622ec0cf4273a96626ba0f8c6c91599079e011900d0c2a2c7a0cfc92700c9058e4158264813f1cb426d4065800a108421381410ab10016011800514c6058c43d8023000a298c0b1916b1632027c57e8065026a079c1de83c7081607bc58f85c90b9a067c55c815502be28d40fa859f161602cc18141e7826a008c002809f15fa298c0b1916b163217ac0f384d515720fa40f785c903f1079e011800514c6058c8b582731631058e0b18135016a008c002809f15fa298c03281e7146a16ac2cf8add161607c458c8395089d07c60028023013e2bf4032859f1616298c2f5820303e227cc06e86af15dd079e011800514c6058c0f38135013e2bf42108427228e2ae41d59139159a10bc58c85eb0ee215648d3863a885f008c0028a6302c6079c8a38ab9075644e45668307107e04d405a809f201a2c7c1ca802322722b340fa8173031204fc58543ab80460014531816303ce451c55c8135016a027c57e861f0c422c2c58f819f16320e5496e8acd10c226bc4618227844e18ea1cac023000a2bf45318421084e10944108fe924b61dac37a871515de0e54267842f0ab1067e2f5882509a9058e0118005013e2bf453192a5163217ac0b18aef0c0a07b499f83bd15720eac26a813d084628d20b1c0050046298c9528b19016a027c57e81630b92067c54c80db01c2033c4f98203146a110600381f4833f17ac0118421084a1bf4267891911fe22c44d29243258620940cf4163800a008c53192a5163217ac210842503da4cfc1f68ab915321dc437e868724b9027e011800514c6180404f8b1902c611044f981eb036a2bbc2db88430d5d1106011800514c618040b1809f1632080c0f581ed146a02d41de83ed07562a642118aef0b6e15ea211d4a301a20cda1d5c02304e720948058b1e833f2c7c9988aaa82c70014011861d00460014531819f03ca058c55c8157146a05840a7809f16320a3c5858497159a20942778599078613944f98aef27362a620cfc023000a067c1fc861c833f008c0028a6302ae28d40b08601033e09cc585419f804600140cf8aef14c6055c51a816315720e4403284210846169456e843d0882446425b84b9093e08f41d5845d21023f1c3e185772169110628e91dc8757008c0028a6302ae28d40b18ab9072205842108423047a125403a806d095a420437283a68727187c18181fa833f008c0028a63013e2c64300819f0dfa448454c419f800a008c0cf8b0b004600145318157146a058430082738c7220f20f8c023104220941328b1e833f0014011809f163217bc53181631572055c51a8611033e2c7c4128497098e2b34287859913e5067e308882f0046109c211932b27221e5c566817522ea1a1204fc023000a1b345314005813e07c4002407fa2b218ea002c0650c5e0012004c43d09fd001604f83ab033a0194316900d14d208244e4819f14be168452980990dbe14a400286c90725001600480050c9e19247108e6704e601fa21ac6df079314a425843ab813e081c502409f84120eac04f806507922c042d4859b14764b6c58743c989c60eac03283c9088210d2227c42108460c8c41a82e125be116c85b4441904e183c3f092ad10be081c5128835089d10d64f285a913850f2627183ab00ca0f24220845f13ca169c21a89dc88bf45ac95284f908be0b82220c441254a45ac27c8075255a4b7c42f916b016a209c30784210c5a1d1c28c88351cbd14663f08421084e109445d8651121e132455043c98756019441a83c889c70eac032900d160a16a42cd8a4125b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c4214041808a01049f643138dca1f5216fc3ff17090b360d094ee84270b7c109425da1ee43fc84b83972179096e12d83cf06260974166485f85da54ca427d21f0a31165614c80b2862b08ac18a45918b2216522b1c1d70ac612b241bc7db106e1f72425c0f30e0d16464328590908708ac9c5915a907f03a49f8483d8bca178c62c4037930e00da41bc699033d20ce015851901650e3614c838c8ff745a43fd48238f0a068ca1f91e0902f1e2436c87dc898f0e84263480d974a145c5d347fd8d7e1acc25747d78c1a12cc28685028fa314f497b47c38a222d323dec33b059d1e9614b87a48f6f4c6c5a88b3902722e6a3dac39f265913fe27f8b5e8f3b14345e2479b85a20b3c0288428850b0a1417684ac8f3308ac8914199873206623b4c50d177d1cb62868b368e572d042d48bce8e3f2cfc2d48bcc89e3172c278471d897208f219ec7d3067a1f6a199c0c706651c360cb8303085202ca2b7c56f188a0e2c61b41fb880e07ea2a1c5430b2915be1c783911b55126e2b7849a8dcb195c3ca46c98b9a02ca070c0e1045a0b3a28cc0cf0a311b062f285e31c0d1abe1e381f88c5314345e34133a7f204ca0c6c60d0a1a1ec2099c15502664a04067802b031a18a2356c3ff063112de96d8209096e2084103882704ca2d0225bc20925b612dc0728207166e178c9708b3307da187c0fc81f50d2e0f1c0c9819716720e3401592f301c24fe459f81e916621dc409a83070716265a147c28f03d90e3606780b30b9a44821b6c38d06d91a5e99c80a08cab20a43cd44ff87162d82236c46d25cd12de96d928688bf1e5ca3c82f4862b01043fe834882db006c007816c838f31a42d48e0c82d34b1c270875c81d703ac34780d082870fbc449413182620bc2075c0d1025613fc0b48697201a385c07580e5081a117c6b288210ca903ae06892af1b7a485c70492a5028e0fc4979916b0fce04ac96f84b71b3a101c33892dd0e8e35940758ddb038e0c04057838b079e0c540a144b79c02403470b8607292e124c25b8d64807f20d41f7871705de52e43bb803e8baf0a2ca2044fd879e0c547f4875d0e7a13f2082d4b908cd039e9c78681020a039c2eb46ab88ce54f2343c6cd0e5519569788d9c863b22a41e983f7051a0c74a4a451981c200aa227c541089d125e3fa849484a71c74386821482d3082428c40d181a205a4095865504a6125c343834310761b841d28423130e1f743ed8789061a0e143ab85210e424c0414f87bf0802498a343c30119f1108e37083a5130e1f7421187da892f0c043434253892e33fc32a408d84a60234a4546a78dc20e94a39449782560344353865502d220ec78492f9092d1a9e17f8d04892f0e9437087db092e1f744c3946d27cd195609586550d2f08240ff8ce48d0f0bfc699465581a204ac18081690caa19c409582091ac919c620382970b6e1d1c00393fd03f11956068812b05fe08246ce40d181a2195409586c703fe339a336c3631361195606884ff1c29193e183944e81a3034467f864f03fe04aa327c0d1025640343638ca319d2209430d821f09263352324c5eb0bde37e2264c4330991034627f864902d204ac8068e17104a0fe40ff8ce50caa35949cd8e01235e528c6de864f01ee382406892c48c9f46bc3278dbc8cab45148c78dbd1c1203dc327c38b25ba376a324c4ff0c9220948068e168c9304ac0ff8ce51b3a403470b864925e23592324c0e509263802271c3f909c516de1f694be8b5b16b42db42398b8a08e20b4c1690c92319a0b4c54b0c9204ac0b4875f18a905a6327882502d231a2327ccff184248dc205864e8ca31b843ea464f892631a2324c203025518be1fc83f51bbd189e3f591c4826f26646744005800a04da107c005041d187600288e28b6f001432a45b1800a25822d6c0051095161e14c84948af717ac3b887fa8aef0bf414687368abf101c1f384cb852e132a2a5c12b09fe14661018c648637267c3ef94a123e616ec18d44ff841204aa271c3f71b41136e393880d0d56140226ac29707da101c265d32126de116a263c6e12381124e282891f1331108ea2c86c104a21efa0dcc6710fed04ae0dc868f03721b1c5e9842303722d4c0b48f0917aa2eac412812b173a0e2c183944f103a2f22095cbd3084606e40b48bd5104a186c1d181b9249620ec10f8bb70cea53fc5e08bc9086604ac8454423967607f4195cb530d8e06e2110c403246d06e68068bd117aa06e45c68201040e2d4c59d840704422f4c3f392a525e60fc496e8747000e0a7497483cf066a3fa439e875c8443131c5bd860f104e08045a982071676132c5ce840709262eac195822117910cae96280b508462f0437e9243054b1ab49734221800a0e2c18383d907f21f844f491df0ee203dc4ce89a3135623145b391e910260cac15286e1074a1e743cc872504420de44b18e4d12d60332249c187073a124c5e4815727a5124e8ef899d135647a43cb849316cd132e4c49281235e2f2405a8bc10a1a12cc26585b90a961a6a263c407040e2cec1008b5307f2209c3078297231e45145e48b9d23be26744d588130e460bda166c461059906e65e88bd507fe209c100820716a62cec0dc8bd30bca0f642638b7b051a0bec26a8b9d25ba2eac8a4830707162f248fa816f258a055c47780b5115238cc19382b689ab4a048d780b50f7a) (ReplayFast.packedGroup 6 0x2302357c27d0b921c5c3578798929f09f42ff8c5f17de4efc619816b02823e72470c40303f110860c9887e882325e44b9841b082220846088c5711c2101ca228747236e45446368c650c2a17442e4895d0fc224845f78c330382317c449953907821c3c15a867f0e7e10849b2888c8383076442485310381238660883d518460a344a78bef03b217c406188e11882403463687e112f630cc1f5878525a21bd49618145115e0c1442a81e3026a0d1c1d08bfe92f7030c0ec83070de625ec0a248e19822030c202865125c231b46198c650c2a238444288a710924b0c4bdc39518bd2386259840518da1f842f881d9117614c44708c5e929f30448b592a524b63fa49eb82e1016a04d437a894f24764b0a4a7c6d318661dac31d8c4117fe0e6c4a7497392e625e6343810092e725cc16b8835288a31b44bb8c410e8e46dc8a8817318ca04ec2e4879f1362248446888f5186525de0328bfe92e730441ea8c5718460fdc14682fb106a25cc620900d18da18544cc8729136626dc00e88b711e60ba48fa8e4b048925ce60882fb051a0fdc1ea84050ca231b461987e1133226dc47991f511ee2fbc2f880c305c525c68b586f5016a51024b7cc190f3e30824b5cbe50f3e2fb24b4cb3f292e30921c0c40104a20e6c184838092cf1b64389875892cb0f0414e93748d771aec92c496387d24cfc0a68961804a07ba4aec8e503e5189e0af862692b7512c3238c5e8cbf04c432f495987162f9233dd50d020619ea35dc6bb12a349e417a47a78f4e02fc05e8bde8f4f2ca40618b2c8b5b02d405e919117e1115e1ef87a68277115c430813b1881115e6328cff184104ee67f8c18827304e409d8db088ab115422b85ac922721840ba8912929f0964a2c494b936221448a949458a22331a4a0c29d0055041604f8104927f05d43cf9152927b0de42e1857e925b234c8a9477d8dc20e6c3ab87590efa1c3c18487d50eee0ebca2c465187d61e14968839906161c3c382941106121942470c8e122f120b62198fa48c4f0fb406d86271259033e20183ed019d096e1f3840307320c2c8e3943f068a0a6c11b83330612096a3ffd50319091cc604f882d020b09f417785c9297204143bb87ff0e620852333c76b0cce4b9a44fc29d113d24e61ea83d31a8924b634681e9124717244854773a2a213bc3a385c90ba6064427d80028c4f036c1f693f9224207a427785cf029a10a49ac404187421b841d4876b0081161e1e583c1068d096e2c3919480cb0e6c12887730c4a019491a40cf852e033c313871308c20e149f540cf852e100c1f6915f018e033c12d82f0922f25544ab89ab133e21845b99243175d244e3cf91d488bf094422f8056921b479c430490b83ea4c7c08e48f7880607e40f985c911ed12769738529093924262868868920f1434480c79f005123f6a12874691f721844cc8c9a91ef13bc2cc8191004a450408e804503d523961f8883527ae224c471d2f3245a4a92470c01511bb1c3c382830891b30f541e98d3a8b1f163c3e948d7904e20a46b748cb84122cb245fc3d507a62dc2058c61f22a202c245ec52901360492419c8330c7522e64148cee91671ccca1648a5904e2e0244fc4012421227647588c884bf097c17a48959912490c6614891933e0442446c1210246010c07742a58dfa0a92419c833118d21ee04d8bf4909f490c37e80c3054920ce47f92e690572f6c9218b8090471c4c9b447af99e6490c687472b8a5a1d5a38fc4291065082e34a820a867f0fb44274333867e0cca0b4c04d02d1041641581048d4b0f9c8e64639874a44721d5c8350755164e41d9408806b167c01a42eb87fa0baa01fd3bf007d10863d78420880b20b420244bf880212fa240c3fd0b2509163f082448053166c014445985921202175c1750d49020e2fa808282c71b3417540b182c602c438f82070a22311a058c1630e3e18e431882010412081c5f48c1d18b22cdc0af8c2d01621164629864718b518e638f8201040e18e45f446298a2a18a238fc50d02c50dbe2f385e3193d0c6613682ce84cb178c2f08c5283cf079ca9c40638a52018a0b1c459040e058c31c826504121c7c30f81f903ea0ef40c98197004a1b2443d42659042209c414826518dd058e1038201250e2fa45f0861f0bc6058c5f8882908b22fcc4cc89af03f207d44cf83bd078e064c0cb924329421cac5ef4163840e08049708be507ee187c5f4816317e6209c18c8999136226dc0fc81f511a223cc1e283bd06de05cc1fb8823111a2f8c1e983071eb647d2446c8230cba4efc5ef465d87aa1972411c3890716208c5f1484587b22112445c045023d21fe10d81208143180430f80a101aa16ba43dc30303d21d9e022811c82bf187c0af80d50192222a0afc61f02be162c36483028e571bd410d82d08c73181c97987670c721caa3b3d16b07e2181c4318921112612dc3b346f387c2076418386f290d301744cc415f87d2057c0f448638c0e4bcc31c472ba50e082439582070e591cae41a8209105e208438fc61f096e07e41de88630e3e1804050801126e91c7e38f872b040e2cb45978b3710cf044c0884863840e2cfc5a08b2d29fa2cda364c1f9078e1b242d742418f9a5162112c24100a201341124843903e12b212dc29704b51b963948b5c85bf0ff416f43978e522e12020c22b0fca0104140806f0a7e)) (q (ReplayFast.packedGroup 6 0x1418b82271a9a0e2c41a8cfb012e489c37083a52916207c0d0818f1aaa158ca04422787a60c5c24c83f7000a403417d828d044e07642f880c3072a1f8418e82e3116a23bc32e88210986344c18386f3028a1bd4a9c8d2089870e9426143b18e521d021cac0c303b20a3417d83d307ee00146f1830707160ec43798145072a38421d8cd27074a38ea113c28d05f60f4c11383b1104214d46608307071610ec3a788a7118214e4a4082b90ed61bd42a3887908d114e610e9227190114de14682fb07ee22d446793e28a6b0f4c18b860707e207b48b592cd026a02d40b4876b059a489c279863b1a2514ce279863a87630bec1e983b119820e2c10792db19c90ec618b860707e207b48b592c9259a04d405a81690dea1dac16683b0844f0f4c6768de30c0e0fc40f6916b071604d405a822709e70a3417d88c7118622b447782bd09e61972283c8350ca1132641a845c8987025c91386e11e3a522c270824326961d4218ec2fb07ae0764443831d03c5126696e800488bf324c9578d4088bb0e74a9c88dd28c1062e30383f103da45ac27c80890315115629492748877090c13d8c80870f23d41c3884885a7489c68342cda44e5302148c3d907160c6ca9441e1852e07820f5c0db0b16061438f415382a607aa135c7e10a6223a4a15420f87f252aa0c5c39d031607520f0c74725ba101c0bf818511fa086c09441d38836074a0a4c14920f1074e20c904882931054851413b8cea0e8c04c913a8253025c08e41078292056401540c1a8ae370a05bc5fb0ef102ce25988db11fe194a02cc11313390016002840f00b22cdc0ff86c717d1016641d924b03a6450c80680b30d1e041c41281e101d6190428484b300b220ec42e85cb25c204ec925861b0eca04a4219900d016620941488b2919fe12cc41284330c82142413586f70df61bd40ec861525c2186c5978499133202d406080b7246e26bc1de83c70cde26b416985330a6a0b34176820f2055078641d924b0c361d940948433201a02cc41282910bd21674259850b03c201660ff805919fe2f820f0c5310fc22ca421d81d903c2044c40c443b965207642988613104a1f8445d866f110a249c4d788410aa62184598876b04b604ea148c0ed0f4e11747a186fd0d263d720e9d24b107617ec42e80eb08be186c806863f0eca142421d81d3104a184c148919119fe02d41108455093212cc02c896f1832307c8f486b110dd126659c8b2f10d601a2148c291096601649cd915118050a462f78b2d16722cd437e92430866088a0e9cb4118c631442988611093230548c88291016a03cc034923103a5126625985ef0fbe1bf418080bf26b6225c48c83b911621cda21dc61b18c2313c59f843b0932304c2d6822100d2310ca3e890e893345444b4445f90721a1a22ecbdf03fe2cb222acb350926306a21dcc6f08ba02ca208c28d05f64b52207cff900090d8e37e82db24850cd648888ae864b4fdc92142dba6aa2692148ccff184d04ee59981ff17c904a659c81ff17d5044e30892be820f2fc40ff8b3e819f23d459940b3968207fc5f940698bd212cc28584c8800b315c19a8c6b000a040459e806918820fd4208939b1822403463680b3082a0bfc0838c23080e135461991b713220c1c63287230f3e21848b389b104862344a6a40b3a736304462080b31866135435740b387ea0f641c580f7083a317c4768697135650ea034cb3d201a31b4412939b019e3042002cc57066a31ac08983250836105420780b318824034636800518460a5c2038747236e05cc632813b05e21e7c4d8824306c500160598c4107b217bc3ef8a3113322ffc4d789b11366221c4cf88d110a652849ec86f50ed6405c619830723be1db462f944b096618543948bef03b2228c42382db05b20a4435c850706ba130c03481290af2078c002853a81674b84277900d18da10ec61182970e8e454412481910ba6086c43f80b3023a1cfc24c8494887731942f789990e522ffc4d789b30dc2267c42993d90ed60eb4626852901361a8c3fe937a875b1844259850b08750c960898c57066a31ac2f7832518820fd48068c6d104a115461983ad07b226bc4db899f11e652849ec841d0dea1dac80b93dc88ab20941fa83d90716107447689ab075b218463291b71332308a192c33518d6315c08983ad17de4b84632939318da0c944bb8c22864b20941fc8611096607641ec85ef0fbe28c43948999135e26cc4db8887133e228c42988f329424f6429c8537083a1bec37b876b04b630cc19281e3018202dc26184550a010eb6a25868d0c4e317c2e48c3322a2308c1d68c4122921046412900d18d90eb63138c33272631b4412895a82270cd463583d918ae17bc60886fd0226106c17d87f918462ffc4ce91b722a240344d5860918da117c09d41138dfa0f642f78113184646dc8a8900d0c1231b41fc88250ff226744d289ab115a04ec40988f70e462fbc15a80c30bad044e37e83d90bde4034636882502261fe219acc5708221c5c1d68101167a1584952925b0eba31b441088e1066a1e9435748e18e2e496c410856118da033e06786af8926308a1d6c71720122fbc41a827d0bfe317c1d6841b277e018c619816b189a109c0a0823e875b40240828c6d04fa17248a88c230bfe317c177876b17de0f5c4708c41129e10545ff86af18660c1c0a0832d075a) (q (ReplayFast.packedGroup 6 0x27c23494030ed64b749b88d271a0e1f841ed828d1902076468983070776231431d81411a4106a60b483db033a02cc6fd83951b9a0e2c18383f50352335c0ec8141201a09cc3f08329047e03ec3a38e0102e61e7c47a88cf110e230c42394a510810ca63f083f5060e0e2c1ed828d06f22304194821d244e34721cad2dd02d106a60b482d30a6a06a204fc603106a1c54234877724be0ef438d809f08ce500410a427382d20674128c0b31c09056ea9a80ef02b64eca11fc2731b2505a6275849909d605a421d8c3282d313ac128851f060e0e2c41a853903fa05a40f384d71126339467683c1244a1c8c39484ec82d314e466f823f194a05a48db853b19c908fe29c947702d620d41c5830707ea0f6c14682fb201a33b43f08f99074e1b847198e311f3a14dc1bc824311820ca410e82830136024c1ca8ccd19be335c224823e8a77184c175879f02ea24b229cc835060e0fd41ed840f17de180c38a871b2a8212e40ec846908f2317c611876b18da0504146863b0fc2516a28fcc4103fa3302276c2b5194913ae1288323259a1b34207876b09d635046a68d591ac20f4c1c88307027a17a419688c9122252644318d6489d713ac203895c89d74b343b592c90dea0c8c20786cd04a2403443192a522d604d405a84eb1af236d46dc8dbd258617a419a92ce89d70f6c1c884eb09da18ec46084f3119a0bac6ce44ed9b0e37546e68ddb258617a419a949889d70f6c6d285331bc5130e66b850b199912e641a86030e2a149438d87f108d10e062928380849b20d4200953911261c14387824d07820c24a29867e8933304422fc1fd1925094647b825117fe07f46404395906a180c38a85252a8211a43ac816b28ee1f3c7cc438785f6341a128c395070d013612882f509de1d1c3128191053a00ac049811d0246013497d439584a220d41cd86e128b21f721c3c387072a20d43be8525081e0e4421dc1fd19690e561c3883507361df42928529081e13bc970919903fa32946498ce5199a0bec2299042857b00ec15e4381880613bc0f9838102410e1e112839b0dc24d5c1704381832200ea1b4c38104290c7628f9350859b39ac4d942bd89d613b422284b9005508961f8860724c20892131c0b307de1c5c00288350286018c082827d05de17242ef876b04c644e49b882cd057a37546cc8de90e520bcc96d8e0885e750ac48f83ac857b1f849b881d9028212cc15e8d870c76230408992db1b390af639492db0c2a12cc3f083d3057a0c1c31d826b1182231c6f6837911fe0a2c8928068857b12cc6e38ddb08660af2166c1d907a6378c7088df5060e0e2c0a08433065a230446388c911fe24440348559016a1704a2642bd8a62044c1b442638e2e20d413e85c90286018c21381052012329466f8ccd19da10cc394913919820e2c21d826301020e946404263a1a6422c81583a504c5068e46088c906f221541459125108102ce00280b3093220d4a2281a3059a07642f882bd1a9a35046b683a30f0a0eac49287e1281235946b089471aa90af6166883501860af491382e322a204a42e4804d09c24b1c23442bd857a0b342f881d905a620d418e83a30f0a4b443e2870f078a0f2c18782c7070a4ffc179431d8fc2101c07d88fd22a218546de83c1053a1724259889322fa22346dc86f50a12240a15ec835057a0b8e9d38920859b0b4ca228835063a33b465a87e107461e14968892107562494a0485df1006339466f8ccd0c2614c421986bb0966114c4378e55126d068e24c80b3288a50f400283d3059a07641718d4d1ada0c1c3f0874701f605cc6b2879f11ea233c468884713620a2c0d1942a85c70b340598499000a511441a82e31a4e344c07d8d230e8e101c47e879f02e60f041c388931a410b8ea228835244e1b841d282e3106e261c32c870506190b8e18b8422859b001405982d3059a3202169c60707e207b48b582e109f2097e399825e859b20d404b92270dc20e94a4582550fba261c34c82c706190af6a228dc283471c8c15a4169a88a33b2059c005201a05a46d28d350fc2068c41a81a9194a07642f880c304e635e41d1878525a20eac49294090dea36746cc80b31b1d09ce6c38d35035232941ea8307071609cc0f38d991092050444488c50652087416942739b0e0e2c18b8d350352329441a8da50fc2367430981c11b32005494280f11a0e363c4df8097244e1b841d2881f031d089e475943683534bcc95792c929860b4a0d1c0050346141c6bc41a38fc234d441a845d1b32062c652913925c218240e08d9c82d3001424c822702d235041f5883507461e1444994091ac23554a7f8433035233ec04b86e1291606840bb8417093505a60028499044e05a41eb85f103b2403417187e107ee0bec14680c3106a09cc1d192d10dea0af40a288af060a215434181a284e740341718169072a030c14682fb07ae077c96d8dbd08be0b3420c821d04e6218222fc79f1a1a025c1d2948b1e3a4134a9a9228872b030c2f881d90fc236a41f5883507461e1496883ab1126502437a8ddb1baa371c059c6130a6202ca0b4c45f05f605a465a83eb106a0e8c3c2889328123334a7f8c81012e1b84a4581a102ed05a68b592af02d2489c686431d99824abc6d442e39ada370c1f592af19da030c41a83a30f0a4b4444994090dea38446fa92c3115e23ac03442278932) (ReplayFast.packedGroup 6 0x303c6068c0b0623166c48442b78bca183c10383d505f60a3415b80b1062226244cc8729135e26c44da89b7003a267c428891511e6490c8fa8c5518a60e242cd85310c6613d42ae857d02e60d643cb919518750c4610082070c962fa215bc7c9051a0bec1ea85e50c1e080410389990e5226bc4d889b5136e00744cf8851122a23cc8fa852507120adc5f683110c66144427a8be703722fac298855d0afa05cc3cb919512d50c462f2859b0b422fac0dc8be6856f149430f81f50326065c01d8120836f183c5f8815f07d22624a6c8dfd29f6242462c4179874605e49e4913b012e46ca0cfd14725020354064819e81eb1b7c25793a5239e0752020c0410412080407a81b717064abc5a341b781ea08041048041036e2d24806921717462e6c4138729133226c44d989b710a222dc47982b706ca2dc215bc82707ee0bec14692db25ba0ba432e80eb172a0d541ab932483e31e7c43086b1264906de9df92af040208245a281b703e22d620dbc28d05f64abc1d183f70402082441392db01d61ca44cc89b1136626dc42888b711e64b74174865d16960d541ab932516a21e4499493cc81eb0804104804101ea2e445c18b47105246bc43a898908822e240688b8b16de05562cd808e81eb0804104804101ea12dc068815517422d2415b918f1736166c0728b9910521794305890882ab08041048441036e08241008b5710520df45a584b701a2076c4d7899f094a0ea437a876b202e539207ac20104120104a68815516e22d2407a82b7a01a2e8a07ac28d05f62e8441480f50c962e6207ac60f174220a41fb819d0e52266400e89b1136626dc07a8851116e23cc96d92dd05d210740688b9506aa237c992885b1735055610480410746055415b91af228e53a42e481f9250202d48d783c5081640f45ed8b8129f22f1c3b5923e856f082410081b7a01a2d620aac0410746082424c94e925b6034427481552502451c05a85c922720adc8a385c922720344413891707d2447c0aa860f074607e41e2903d036e2664286876b0c7226bc31983111bd50adea688bc5299a2ddc5d3828d03b626bc454899f056e4e8c1d444e9841208044138b57168a219c5a74499904e183c10494d107ee08040ce91af16ae2d1417d828d25b603443948999003a26bc4d889b3136e03d44cf8851116e23cc96e83a905d210745a5876b06aa237c12293250b862d442c093810b42539a22ccc9710c232221bec3e70746100c185837d046e0a6c18442a1979e21845d440418082081c104928709324f5c59f414d8c062482020c6230bca20a4020820704124a1c24c898925c22cbc59c854b2726166c3058b41029a1424434414d840e082459788290df2267c150814d07510a8631192e10a96081c104928713122ce4298859b06160e641f48b2f08060f6441485e5115224a44cf84a507521dac12d91c7068a232c09a8333043a0a3437e8555056e2cdc21880b50c0a0a84274414d8ed6096c26b40418082081c1048b328083403424c820704124a1c5978b4107d201041c4841516561b84276828b051a232c1158799059611640a686a489db0fd441489891672188c276854b10c21e7c4d889b310a222dc9928355279513b6058861f27be120a020d2870412081c414862309da12dc2a58861135e267c0208b2a89db081c41488cb09d716d432e44d785fe482224cc20704122cc2233c52501be1c64376868880974934025876688bf3104636879f18c903be091811d0a4a03ba21dc52501ba0482155c30707b623bc15588c32901109e41787350ead108e97587d8881f14a425743fd8bfa202a155c7df11da23bc1bc899f05550eee292924e83030604a3343b187be1f7c4cf864486c31bd49cf4337880613da139d4351ad5059e029844681671a443348720807f02cca9d80b3277e00fa031c00f02cd00fe0598365007e10ec059883507ba1c5c0318427007e06741b2816b28ee07f466b8cdf199a16ac416403f816654ec05993bf007d098e47c8068846b0b3c1688235020b0f1c14c8336807f09cc05988350e2e018c01f840f020a098c6da8d791b5236b439482f325b636f2131c0b3007e041413983f9106a0bbc3b583dd20121c5c3f083ef07a6098c66b8dcd1bf607641c583070282068c1964273816620d413e85c92272103a082c0b32a7604120cfc00702d317240fa4105816620d49df803f020a370c1318e04816705a49e780b3033e05a49eb845e833f02cc0fe819e84a3184c49f419f84a202cc139883502d224842e492d10e1e1c1437a83eb11264f5c3c28cdf22a20d846729389033e0b1c36987d5074232021b0cca505f60a341c783fd0c261e7c0ba9153126a24ec45488d528860d8410e8c81060a48aa139c19d02d24f5c283851e8167094441a8169124217241f588930a0e1e1420783ab0746502413983fd22a218540598dfb1c02379c4b68d92872b1ca4179427381663732128c16903e24f5c67681fd02d207c4128423f8a52048a0d4c2fb051a25c20b4c835035205a438a8525280633ea0b4c169035206740598d58835320d40d4823f0e2a1494a018d0c847f05a40ce80b31b6906a641a8169033a0f6c0d492171126079c26b954108ba0ef41e08273072a08fc146826319ae38046e681d907610e5621188fc86530f6c14683b0835320d40b481a90c060c8c38a85250972)))) (q (q (ReplayFast.packedGroup 6 0x1f3c1c287568a6f4594030451f8b46147a242c7a9090914d620388fc89eb50941e084f484f3101c13c819703260e4c01d84ec8a3f166c2d08c488a0f2504a1044f78a2a1cb20c5c3cb03160f32013d073004e41fa27ac75b283a04c61e5813084eb14941f58715276a1e3c3bf83850cd60bd43a986b704e9007e203829707ce092406f936f003d13b614e918c89d314f48c342bf880e0afc3fa83928947128c0f444a583e22cca24cc65b0cae1efa21fc5e50bce2fc2207c09d095d0f16307851110d10eae37087dc8753081c62a42178a4a037c0db8099042d0dfe64e80990dbe103c0d0827b18e50dde36f840e86e3209c5c942e9a77e141a02ec05d10c1097600c800f011203ba0a7c599029e07cc9f7811e84670a041bb94c283a31b6c21f418b84661e4a055c5110b4218ca020c5a30b36318a00bc0ab002e01048068d7c8083209c00b80ab04ba35cc0e880410402326496d81eb1aee34ac28682e91af61b340c58d75120235c2174c8270156005c020808f0222166c4ce8d75135616640ed8d7084bb005c055804103a20edc1008c9883a302ac00b8207182d02ae80680aa835300ec37540ab86e2010412e80170156209c4148db71b8a080465b92c903d645ac37a8d45016a4b0c9a192e681570dc412e80170082080405592db035232dc0f58225244e34420d4c60d13321ca44d789b3136a22a449488b7122a07442f1850d0c6606a4174900907ba32cc2cd8cb085d3321c69f92170b3634f20d4c3f705f60a34174824304f631d40d492c883a332bc6d99217254a4b346d881350ed617842cd915481574b6c0e892db0c1a32dc6db8dbf1b8a07ac2868d450b7221142cd85a1071236ec6d781570155074630689990e5226cc429837f03d632bc659850d09660eb428081d119590dfe4cc89b310a622dc4d7899f0e5218341bf8d3b1a7e143425983ad0a02074469c437f87ee0bec14682e9048609ec3d78d0883d70ecc34685b7028e17340f54371808209741db801704020d6463a436f8a4a037c965846684bb403412e435784022f8a12ec0170082080412e80b1040e30dc5f18c2d1862209c1ab8c350d9a23dc617890718510d5e41389990e5226bc4d9899f10a6490c1d68c05185614a41bd4355912226ba12ec201002e09744138829196e0c8c6e2425d8402005c020825d255a081c5f1425d840e30dc5f18c3501ba18144cc89af133e129437a8525237a16ba0dbc0df0e3254243444017802e01040db835504ba067c1b792dd027640341008ca3193e326c6508ca90c16166c413890c84bb0d54100900d040e2f8460e8c271312209c12e862727ae300c0478c2486ab4b6c05841b7802e01041aa92db040240341d187c9194632a441383571362214496e87c919361e7c30682b70a4a05e4650859b0a6221bc2be8c9d08a206da1aac0410f92005c100820717c1097612e85a30b52365a15cc8271052369a12ecc1f0b36308200bd00d002d05561008bdc81af1434623401d8a4a11e441786d90e221d6200bc041003a4efc06b92af07d6005c4108827124a497c1008cdb19c61e141d1940929fe33442198080802f035c9578017279e080464b8cdb05f620d43c283a302f2502467194ff06e2334200bd3cf04020fac957883507561e1449092d1074605e42ef86f5281253fc00b8c8f1922166c1bf4017906a0f5417d828d13320dfc4d7862d11521f7401682b9002e097206bc0d7104e055211ac20117e5035e06b81558402081c9eb8bf281af080428393cf106a4f5c3c2820701624b445ef8be517da1bd41ea82fb051a218410789af17ba0e2445486e1109a0ae200ec041003a035c4138627040222e206bc01d008208040aa80d7033e10bc64140d786aa0f9c1d18999135e267c25286f501ae08d21bfc60f133226d448a86330a1a25121aad2db056e183c0cf8cd919ce2664394850d09660df44d98cc310a60bcc2808ccf03a3114429481b781324f0a0aac201040e007402081550402081c00e8041036e189c4cc89af133e12941d486f50ed6405c5ee413791f604da06bc0cb01ae001c0e881d50112041a15bc0df07ce1c6411a41558c4e2fca00ec041040e080400e8827105222e40cf8c6e803b08040aa819f003a33bc64b92db02f233a4671859b056e023c66d42b7833e080407ac359190500760aa8201056e00740cf92db192205e4647859b074617943078357135e26d44cf8915075218cc3b585090a22322c04c80f4803b08040aa82b7033e538400e92db007a4b7414682fb07ee23ec4d789b1136626dc4cf8851116e23cc92191f5197605e43cf872906fe4c941aa82e8807b04dc01e8cd486ff334c1928cbc803b08040aa82b7033e538496d828d05f61794307819f04020fdc1d1817913321ca44d789b1136626d44db92dd003a267c42888b7122a23cc1d482e923ea1dac1bf83c50b3614c4319851109ea15742be83550f2e4e9465c43c58a4a49d463e437f98fe0d66292927486af01841bf88fa856f067c64a82b70c1e3364a7592db02f2339c1888ce0856f0a3417d83d50c1e0fdc1db92db02f2339c67094e30b36266439489b1136626d44db92dd003a214445b891511e6330c174863323ea0d5427a855c82ab080410382b7182a31bc5f9815f13121f246348c6302aa316a15bc201040e183c0db85e5056e2f7c0af89890f92) (ReplayFast.packedGroup 6 0x1434047832a86ab37443238dce866b0bec2cd85e107a60e2c0d091490cba381c8f188f0865721a46f2425d8bc24a948b58135016a4b34964876b0dea155c19a92c282a70a3417d83d3071613cc32e863b11de1dac45493c10eb9022696e8137002e18341db808902a505661aa886082a7166c0a98d81011e36220a9c59b0bc20e2c0a984d90f62063409a85111a0218e46c641539b4e241c6ca40898a62166c2f092dd026e005c1db92a522d64b7c96682e1026a13e43b586d30112155c1e489311252215c4ab863b0c6614446bf4137a2a21d1c2e485d3030a05fc01284fb02a600aa034c13711f6328a021d00d008601a42bc4043840201a401482090aba10fc5a288bf00862d1c17d92dd1696068496d812a808701a41048043169e53dc07d825d0656143496e805c80d34034100806919c64b6c66e804319a653dc0ac426385f606861c5820e82b300a428681590b42332436f80990792207c9138c7c82b3183c319895525ba26ac2a9406984024b7402194f700d2098c01485390c1a15840d0862d0b4e05641bf435ba5b632420acd4f7133226d448a92db18fe11540ac41a18c1a068465d890919350686306853b07f206841ad453b991a2424642435b8a760d6a0d0c60d11da23bc4d5899f10221c0439481a1193d0d6e1fc863312aa255c4af89ab133e23cc408834b10d206863cb87ff194606242cb883503420d6a2b0c2630a8b4b6c6744263805214e42cd860b04c623ec4da89b7122a23cc319853b0a1a323229dc50d06970f6c64f8cbb05f60e2c8fa426399b6325c6628ca9071614341a5865c80d3010ca7b80fb08b64b74306806919aa1434091811d0a5202d40ac8263199501a630694f70b36048c08e85090a5202d4319895512ae26ac47c853b10c232ec0348cb88a77336c0348cd08a7332bc00b8cb701f64b746598907195513d60b987468087080402144e7a5c203aa021d00d008509762cd80ea8087010c12e820916a10976021825d09a34b6c075425d8086157496e825c887f08245a4427584122d5a12ec56110c21e7c4d789b1133e214499281730e8e005c8ef825d09a2329a12ec43f03e5010e10080428497166c1254043a5ba09d40218017201a03d412e8999136e13444798c8f066632f2268c9af136e267c47991df0b52330c199c38b0cb909763068525002e329c65091df133a26ac199825d18e600ec96544a58b361ec213ac20104e910fe1de880e84eb027c13a434b89a218ca13ad2dd00864aac07a835904e90d0604b94b0866723ec8f48ca30f2e151492a427584ea31cc15fc2fb18e109d663b801707a60e2c20e88ed13561c043948c7282b318cc8ed859b199500a601485e70bc2178c0ac8275040e2fa44c48c5284eb0afc4c48159005209d4103843e84eb0c5c0ac801704ea059215fc15900520afc3e48164857f17842f3820717d5056601485df228e0564104951282b300a42ef914702b205e4a7b4159862e005c021c45b0e8e06140bf81a880534034104804302b2059405880eb062e005c103860d09ee232c943898916722cdc5a0859b0b7200a459f879f06822cca0b2d28713120c5c00b915100060afc31084ef01d61d1c0b9820704122ce42528b4082a30804199806117e5010e18b8159002e45442e48747008602c4103815107d21dcc0f68963263e097ca188075024614ec3a287430a521b7424d87dd07422fea0a8c1590086080418b801701620544032820717b905463a384070eb64d94077888d00da4c7c294858680870c5c0ac8017236e1d1c1c0852502464c7c036812100860d2c3c5934902ca0544052434b8f920c5c0ac8017236e45442e987470a4a0e04091931f0242101c09885c90b12026c47e84f5078214e41a5920b09cd162618b80170e8e048c03681210086101c2c3c0a504db0e84459853b0b0e09b2199c201040e25ac5f941598b120e8c18b80170e8e05fc0c292dd08b6101c0eb8159020e0ccc28345a9840232521e6c3cd0b1916262c491470b920c5c8a880168b130c5c00b844526620c5c00b840725b203ac2c4859b0af308242bc4589862e005c20392d925ba1574075805d0ac221843cf89b110a2162499285a382e607ca2c4c5150af308045a8405d8c1601742b0c20104122d2a2aec20904022d622acc66d10c10cbe4aa89571356267c430832e8aa7218465e426384c6255a152c2a50221152e118947089d31cd44178754897f4c043a84333853a0ccc913445b8e8e06140bf92dd080e024404b850684db4ef4178845b04da1dec1a444638c521454430880c888b101c99481f886d316243a58462869b225465d41c7904e31a2020c041038d06b641481ac86831e143ae83eb08020c2c1cc83450f521a5425f839906161e141f58369270d0cbe61d8c072486310a001c605248e000a190c829104e37da13cc827117106b64138e128317209c4148c6e82cb101c3c583a1073209e40b28525035a2624a12936529be4c7c077415191661b84032878b080e4d94098818b05e201cc0cd815113120d341a4826d01dd062e3c583c103160d1ca29931f12920a1a105c5e70bc62fa2081d50d0cf6040c1908340835b17f41978339041646cc0d6856c82cb17f422281650eb64fcc2b6427989d209e2273d1b309cd151e2868c5a85c720d4171453b8f121dec1e68385056914e63c4877b0f9a)) (q (ReplayFast.packedGroup 6 0x224021803d0a22539c004809d29c902560dc87c2811300f4a89860b0086080413a808929421bd407394e70b4201740c3874710d22d1a044c03d040201f64ce89ab10c24b745a5406991ea2d2a030c5a110d100f6806807d007a0184034804325b621cc96e8dcb1a96213c65f407d8402018416f803d00d2010c3f7887325ba33141a6899d135623ea01ec04325b601a4030807d01ea21cc1008c91007a328a03ec34f00c21fbc034804310e60f6407a8017060e0e2c03e879f10c206844d789b1136e08044cf88d111e6535412180890ffe09ec15f40898696323203ec38b0402325c66d8845195101861008061008601f496e8873197e079c661406180d201f404a820100864b744398c89008621cc1ea808925ba326c6618cbb05f61e0c2f18015106a1e5c03089b711e6091c8fa83892811025603e804310e64b741008cc480fb01f404a8201008621cc1ad4095840201a403e809504ba0d3c021838b015613ac43992db1945097602188730052005c8db820119650256021807d040221cc2a2407d808621cc04a82d7002e01f41008861136223443cf830707f60f4c0d0838b04ba0afa149c3db04c501f60218873012a080416b801710e633bc1c58835002a01f4a2e83a51905025614980f5063a010c014820110c226c4468879f194e23d40b9953918e60254a619226863b0d3c03480430156005a149c29305be4b746c542df808601a4044c40722a21d1c96e80888527010c07a8da7242e0cd207ac34f00d2010c055c40722a21d1c044c13708b617442e4818502fe048c08e815b00224ba428387330e5e1d143a183a5093e1f72034d2dd076e02ac96d8069040232fa034c0f5076e010c093801725ba0ccc3ef80ab25b608440348201192101a618383ff00d2076437f406980d202244db4211840233a207ac04325b602ac09383b70402328a055c04325ba0ccc2f28127002e0edc07a80ab0422091c04c8008848f080416f8cb8842314941ff83df0bca1f7c25e83070f3e21844d789b1133e23443fc87f703721dbc3b68263063a0764108884705261c0c4ba85b1048e0e2c1af431d85be322a055c0f50086049c00b92dd06660f7c1db82010c1615c42f28069135e26d44cf89150ff21fdc37a876b063a02ac64e40f584020edc07a4335840232a2199c3b70086049c00b832b0666538496d83350402339a19ac335040232541318cc2866b08046774333824e0edc1008ca68657550402142df8b420f12150c3d30341049e8a88747255217440c2817f07f9010e8068042811323cc19940438412010c00b812701122f3c5bc8b8b09a20f6c17d81a125ba2ea2021c2090112049c021843f0052071416f80fb01d62de45df8bcd022226744d5837f05410b7e5e78e131ac64e6c6ff41c5887e101c3f392a50c0e4b741f8814726ea0a7427e412781120f2422a81c505be134409385150b36005c30785e10c661ec44aa89ab10c24b746c4832b1a9d0b7e16f804301124b6c07592a5026a0f2428a85310b36183c2f0833485bf010c04492db01d64b749528135038a0f24298859b0bc20d5416f8861072e1c020e2c455079202240e280fb01d60824093c5310b3610b4231879d23be049c4ce8135135621842868ba709530e749e944638b3610b430785e10c661ec45e292dd122d10b60148b711732023c5d041c58086022407d80eb0a62166c22a83c90c1e178495292df25ba10b43a38927125205cc0e289ab1266255c2bf863308a21424254846288ab4b6c22a80430792022407582090052350c298859b087e005c27984f9026a049c5bf82fb03424b745d744f9a9461814584885903d913ce00b8b9123be26744d5886125ba2e1222ac323008510fea5187470fea001a19ac633066a255a20fd2e7178d0f2604484d1087e022402185310b36182c2f086290c66255c49483c90f6210b420f443f8112010c96d80eb0a62166c3068323083e0f243d881270a2a144409a8bbd0c722db220fc20917b50f26014820917450dfe0c3874686ab26bc19ac929083d022602192dd026e005c1db92db07a64aac04483351ac634c46af8d571a9226643cf86ad060e0e2c0d089b105ba532a19ad2dd026e005c1db92db066a374c6cb8df907160d544228e0a866b4b7409b8017076e0dfc19a83c91bb237243258dd687930bec1e9838b0342384c4228dfe866b0a3417d813725ba005c1e992a522d604d405a8153066a37621bfd2ab1b36360c430879f060e0e2c4d888d11a0609761af824304f502260218137002e4b6c014808904ba35a46998999135e267c8ef8d67044a489c67c425d8bc24b7409b80170c1a0edc2cd825d06fe17841e4899910d226bc286899f23be356a1e4cd6f031a35721bfc3b70c1a4b741e48137002e4a948b58135016a0dfa1e4cd511212351a1bfc029044a0dfc9138cf686ff14343198957118623e4333863a84bb34dc69789071a59022602192dd026e005c96d808904ba0d541bf8ddf0c8e37721bfc2fb0716452432e85b51c310d5614682fb026e4b7400b83d325b64a948b58135016a054c6ef8335933226bc45493c1259109762f0813725ba4aac00b83d3076e4b6c0148d911b0a12cc2868307071609746cf877101ee1bf434d82af0ff5097696d8137044a489c6824089a5ba04dc00b860d076e166c298808904ba0cd4195c5e106aa) (q (ReplayFast.packedGroup 6 0x10cc29885170b421b0403e82b90c1615c431188d705f612cc229815102ab02d41628e3d1c7e18d20a8c1510b161534856415182fa05420a9c62305da05469138d28829f16fc28040e7854e1e8a06bc0e7258901f609b900d0e8e081c472818a803f009c00f802880ef53641de81b501ba053a025c20700950186956802680a31c5441a878c8097012c0138525022e10ec090835701be00a2025d00d004e012c292802729b20f041de81b501ba15c48c681f3023e4c7c02284948097009c08b804b0e8e0e040b9820117e605645f2404b822e0f4c0c7804b017201441008bf304c62f92028c381004d012e01380418a4a037c09040278096045c0588027201a45443a385c90c1205cc02088f70d1a1d6c014922d254a01f40588207185e30c461b81f1185101068a88609201a045c1038265016201dc105863312aa26ac0a8804d02a9009e0258061201a045c1038017008202c40138c2118ce31743238c68804f045c10380170082183401388f700fa05cc2c581f503e602d42e483bd037207b409a805107be092c10b8c6280a30c746374027822e09bc05883b301b61a341f685c91216045c0b6840303ee48b40c88051008a014c3cd81250e261c24294873f0e961d24184851f0a9a443424d9105004e3d5434f9014808345ac9529009016a04d408b80b1040e23dc96486f502a6086402080d718410106103860d04ca01042364219840e14340a9cc1d1876054c60540418162081c2cd804107a6307c10bcc0d04c630f2030d00d022e081c030407780ee166c1008bea80c3082c03041b9983a309c61282a51805035e6078153187d02e61008bde80ef08045f6404ba01a035c08b80b1040e454420387470b92174c30481730096512c4c4859900ee04c410b807d186a30b461b8c31180a0c94614407d822e081c15f80b1043601f462a8c5b02b230ea03ec117040e02c410c9243135223cc4d288ff133a233448d89ab0dfa03e424e850d0b7201f46348c3f189618bc25992e722360e2c183808f037202e4237835d12a61f5a03ed243133a26ac03e8c3910c2314210dcc4318de05646334219982a303c0ac8c06842f0fc495287a9263e08f4091825f04320da2025d1510baa1d1c20381170162012c10b802907e6086c2948121111a02bc9b2837305e1086e10080b1040e2fa45f68bdf17e201f45f342178e8e05cc8a88609080e081c08b82970abe09241788723048601cc10b819106ae02c4103820117e62f944b583072445085e10d887f023a14a439f8267059d012e3a38407022e02c41038217009600a41ab404b822e02c42038747042e45442e485d1062e012c126875b26ca223407787832a7212842b64217852e131432f40d7a01a035a0c7c20117c1035e06b8117040e005c0c7820b0d9a045c10385990a8e045c10382b7042e0c7428683df0656302a0c7c0d700c2005c08b82070c1a09bc2cc86cd042e063c294829118b630546138c6f0ade2112148c117042e09bc1038291183a302c46c832b84c630ea148c117042e081c148831d022e26644d7899f0246490c43d431d98260a4c62142918162081c6128c0312de14dc92142178162081c6108c0f18ce0cac2718c3f051a1bf417d8290831f081c0c78c5b18a2305403e8c6e831f081c15f832f0c66168460d8c4f181230e41f1826280c30184294818e81af085c06b42b78a1a307210bd44b022e081c105c2010a1a2fa206bc0d70a52512c0c7c201022e082c058820717e62f84307811710d2048c04d94da81af081c08b818f0a22035a0c7d44b00c3080408b820b0162081c5f98bed17c22f9c3078060822f080408b41078042041a08bc03d03d6045a083c39f020e1a920c1c71901be0dbc9e281778d120adc18e4117a01a10dc01e81170d4e025c01e811d0682032c003415d831e10540bb411798f20d6c01e8117190631ec96e8c7318ee1ca417992db18fd045e38c8689063a085c06f85250306470c08b815d2a410d6e0f0803c86ab41dc4d7434d8f3e156215ec5fd05790d2e3098912866b17ac26c43338a2a1da203bc01900ed023e1e9808e80072624001432b81620ea20dbc525036d0c7623383ba862b4b7447b42df89ee0012132c2650009082e103820a857f20f40024275802e35e2137c317002d09761f79482848f0f9c18a41e783261c320dcc61509b501de01084fa800301dc000410b90860a2207fc26f084502ae0558fe1056603fa055d013021641ba03fc07f011f0fd4a9f408990c21dac4a1407d8b42023a02ec09d0011010e39a8427105e13a434586aa807b4034021803d09a1010e10480890086017488f83bd02ae00f4014807d16e212a40f981a116e501f6044807d015601720acc30701eb0e2c09f40ab8086485c01e94e902ae00a425480ab02b203d20d0c30707161b2a0acc1570c7212a427f911f07820f441de921703f207cc2e892530ed60564a128cf082b30fe40d0816f175d03d6962911f077a190c073c1570c02494c2b387872a6102ae5cc8ba102b22e52044c20900fa017402192c5016a485c01e8b81178e20ac5ed89a50dfa23fc20f407d8086216c02ec20100ba145401e808900ba14345a7405d8402017401e8209168901761008209007a02245a78b5900ba2d5c03e811080bb00f4a898043106a1e0c22e805d0b422d349d894e481130824195803d0aba) (ReplayFast.packedGroup 6 0x4b84599838b096e232c80684eb16810026104803d040e40345a0860f250e00542b8801700522cc402e8b3f0bca01c459c8057166e002459a95070a2218cc4aa8069135601940ed8b3280d300f410382091655015e01e8209040e01a446580291662017459f8017201a2d043078015248626744d591e903b61e5c5998057165501c6103803d041200a4598805d167e005c8068b410c1e4a1c00a91df049605444ce813505be26ac58480e323d2076c3cb8b3303a22caa034c03d040e08240148b3100ba2cfc00b8407201a2d04943801507da039414b82df02a22ce499c81f903e60e342ea8173092a0f3c599830501e900a601e8017250e005426a802880bb00f49438207041206e418b803d250e0fc430392a50fce005c2038549292204b444c87a50646259200bc571041200f4103900d16820fe400a8017165e0f4c02e8b3f0bca01a446584d704c60a345998403012a2ce44cc89af133e0c6c0fc807102221bd42e995070d022cda038c209007a081c8068b410c1e4a1c00a8909078a01c204ac03d040e0824597805d167e005c8068b41002a191a034c03d040e082402e8b3f0bca2cbc00b826f201a2d043079287002a0fb40728b3705be1ca44cc8909096605444d889b31672234442986012672487c28081ed09ca15d42b984ef019d0176103803d002e0f4c1048b2f04de40345a09287002a45ac1f880b500ba232c26b8263051a2ccc2018999135e22a40f994410b8e238a02ec03d06ca4a1a01ec0690412005408b8201007a017404a855f169102560348209002a045c100900d16b2017401e84b702560dfc5a58307071613d409f4069842201761048015022e00f425b812b0c16080400b83d304361794112818d168e26644d789b5133e24548ef8b5129ca01a45a780950c66168402e94e6812b17941048201002a142404a4069831a005408b82090402089401e84b70256086c00b8b47133226bc4cf85e527b21daca7286e1074a1f643cb89b310a626c446887290c16242428684b30a024b742ba8068831b086c00b8209002a045c01e84b70256463c072823517162e242cd818c846b005401e80e5231e089410d85e5002e082408b84b70256182c11a8bbf06661ca44cc84b3121226cc96e885317521404183838b0aea04fa11ac015044a086c3238016844b086c00b8209002a045c01e84b7025608048068b59231e03945e7862902a1086e1048015022e00f425b812b0c16080410d82252a262d5c5a383ef101e0f745a7831116a1089610d8209002a045c01e84b70256182c8c780e506ca54045c88bcd06222f1210dc209002a045c01e8201201a2f6c1b28b5884330ef40fb4211802a19c401e401f802a007c137420b8e464f52102c6e10fb107ee1c8895883e307ec3fa830282c720d40b141d18736125c95e41b98d9a2ce20c5c1870da101de050807682ab0efc0dc41518c1600542524061802a0182058c015016212dc01e4071966e002459a4015841207440aa801527ae08040a8401580e200544138ba282ab01c441093a9002d042e36b818e80e3403400a882100e2042c0b180150caa08140c5410b841201c40e8831706ca00540e2807103a20d948068015114a055496e80e7021507468068015041219520e3c3a5223e055c42d83bd223a190c06b41b9878607ba0b1c16304d101c68068015104e1572004c6df0a3a002421e844f094e01c41e191dd0e3a5142046c7290119058e0108162831f0e7418487da82ab00541b84151802a209c5ac410b802a209c5d840e7a59a1dac0b8408d81e60a3417e8239290901f692c89bf0cc60c4a021c6e1074a027431c87db03aa055c12791cf006e010c1424033874a1b8403e93ad081248f439a8665275e02343d5827f230a00cc296809d021501f63d987da8087195c28e81d0802b010c03e84b9104e4034410801501620b4c0738150802b4034021807d040e209c00a81c705a6084203ed00d00fa07c2073c27b074a489c3708255130e20dc1638659061903760be810280fb01f4021c0dd104e208402180e70162149480681550e2a500c0a84155831607f413c40dd8086039c05880dd0a4a0284584924729b20ef4445839282a3080464140e7a5b6010e00a900d104e081c0e3804303720842021c829104e3862019c043053e4eaa00ac20b002a0c5c1718016802b209c8068151040e08d410581552a721e0c1ee95410bfe4034264801504021bd4413893902a2182c2b88cb719b6325c66285e307ea0c1c01985090a52334432689bf09661684229852f1cc2417473180e7112d00ce0a88827104218c40194155904e40340a8860b0ae220843158631040e106c100841919c62fcc29880330a5214946688cdb0966114c219815519060e940c790428067320c1d28032842f15340f9420ba01a05440f8c20104f106b6212932a81e314a436f809906ee03c4258896728ea44b20c7c99b023905c61c5818e82a30544410840d02e2081c92d86f51fd21dac03e81f1002e209c62d88f7035a31120f8c17102a201f40dcc01725ba209c4108fe9081a181c13e925b0dea1dac9578225244e347c68a81ada54a04d48b580b5106505c60a8882102e1063e1e9916b254a02d409a853282a7227431d4151a01a081c0c583b7201a054429486df013212c4439815282a307ac439900d104e20a47038321035a))))) (q (q (q (ReplayFast.packedGroup 6 0x242f787df097a025c1d2922704f61b8417691f9086a05746f68dad1bea33346f4882503b212cc02c91de824f002464040ad801202b47fc803f024e0516701852524ea3492093c0ad1ff2051496e80091a4e00241ec882502a2348c00481470296049c683414b801205546c941478012007c1318d1d02ee33ea0a2c1450be616cc0a58341012e051c0c281a881bb002404b927506ee149406e8de6828b00241ac8cd6815b12f47fc80ad001200fc6928009007e49d429480dd1be502b60048ff9028a4b74a1e85f107ae076425e814702a2055469380090c2a348c96e8437104a054c0564155880e454422d81e111fa04742e885c9053a056a056c0090fbe2a9c6c38d8f09660c9418388610086114c179850b135e26cc3b6876f0e4e1c9442388530c3a140c056829482a7002468983951a3505460048d0c828f00241eb85b3012e0e9409a811d016a078c442888f135626a40a3843701ba37d20a3c8250c2a47a422587970ed6081206ec0970682489c370854d01b905160048ff919da00fc675882519ca32d496e8cc102b205cc1a08c80825b12cc08988c10e7504660048e031c36525c6d14117801209ca088c009173e2f5c5e583351759042e26f82c481eb00249bc40e381c600249bb40e78012346a071c00916fa0bec5c740cf87da10a428c82ca8183002469240b980122da2058c01509a102569a9821480ff1b945b6407d87a601fa030c00917ae2df45d68bc3064a2f6200ac061002a4e9c8a34071904a083a034c82510c10186363802680bb0c04030402987ea0182013c009002a00a402e93311b8620940138dc080bb00a400a8009173e19c421f81c51a8236d49cd8dc0806700241ef8d131a4200cc69340578012344c69383251a3900ce3b885eb008500a6004801500521f7c3f783df00ba00cc412806900ae4cc4a1e8de31ada10fc18383011c0a17bc37e80bf26b612cc287940b121e0ee40898d29038e3842034c009005200cc412801526622f62019c05d00520054019843f001219c499880691b9a38146ac8301054101a600483df0bde4e6c6a68d6d00861dc467d81c71ac100ce004805d005200545d6805716fa00cc21f8bc2806700241928bd9105e00cc5b4406187be10740b785bb0555017e1d283aa80bb0dfc00a40578ce20052014c009002a015c40483d300522f5c1bf8de107161e7c3388d6b0602083c4108d250ae20e9437081c7209a126401b40578012005401493311c3500a600a80278ce2071200ac6c7001200540138275255e46bc8a38da31b2617242ef9139088240346c38d351b4a1e7c9b883d90dfa184c41294c91021009e96e8027074646bc9408441228e02d42e485df201a00a401e80570ed64f3481e405787b20bfc02f882500ae010e9fb87f6807b00245ec8bc316fa20941b14029801246bc9578bd71c0635aca4b8e1a804f002400a8b9f201a370c0138dc1104a00a49788d408053002407284931b69009e004801525ba40346e18613173e0bfc90b8365064600f46da40158d8e002400a8027171e4b746c3900d1b4a20941508861060226bc69a899f231e477c6cc40278012005401482ff201a4b7402e8043004e216c7088dd5104a0a82013c2ff07ee018400483df1bc638147088d6d060e055c01340438012017496e802905fe00540218613104a0a8496b8d4c8087002400a8029201a4b742a482ff07ee1fbc18b8571018203dc0798d2910420e94370804300fa37d42298f7080c32094150805680bf0024702940d1ad9017600492dd201a00a417f8015033a03948c785b700ba20946f18e051c2203cc2f784b30a1e1dc402f85cd02d206140bf871e80bf14c430883ed03da017c09a863b1182232448d88cd1222140c47a85750aad017e00483ed224207b405a81350c76230446388c9123621c448885030232017c2ab405d80120bfc00b82a12292384200bc009002e378a02bc0091b9a25346a64029801200541ef900d17b2209496e8bad060e0e2c3cf826305ca2df44ce918f0051012e146884a8053477c5e540158d8e002401480151b464a9490b916b026a366405a8323259a4b246c9876b0dea17a496e921b02a6361a014c6c70012005417f900d0052386c0258d6b051a015c30280f30e0e1e5c3cf8de10806061c1ce8383030213bc0aa405780120054806802905fe386c0258d6b292e380a025c0090c261f84072918f1c06383c29885e90a0a505c259891d0772228a014c00905fe15c43f38607254a485c8b5814706464b3496483650eee0c7c96e84650bba1824014803d1b9a039c6ac403d80121ca4a4b9417096635846a683b90bd209aa014c00906ca35b40738de2802f124c6e64015801200545c8868f171d0056363800917ae002496692c9106a0b841b2876b0f021c145be80170029009e14687df0bde1bf405f94050aee05143b588af0b8a089c2b5401f8012344a00bc00902162da200ac1711759002600a8201040e00f400b802900962fb48db8be10b6a08040258207007a002400b8bed236e2f8400f8be325c207ec00a80270cba010405c404b802a002421d80268053005c00a8009004e00f41038201201a2fcc63480610f9206d405092e118de30dc09a8c63188a15bc19a4017802a012c004c03d040e082400480eb002e46dc5974017840e082401e8015001203ac05881651662) (ReplayFast.packedGroup 6 0xafc0e286dd283d11b623680c10927119c30f81f503260094364811d01260c0a233c61f27bd117622e882105fa067423382a502ea153c3cf83c504fa0afc4c483da88cf208417e838f07ea119c236815f236e09f41ab83070e52266406089b1136e23cc047865d049e010406d8333117a071428588d109660d7416e86b888db07f4197446782e6187c0fa4465804a0472231d13923ad06ee0dd800488bf1d940b541bb82d606ea22ec82f0371116607c83af81620eba22ac01510ea03aa05fc0bb0656030c10440bb817e02ec112443f854610fc98880bb198d113e37493010e71021604287ca889707f45a3444183fa2d42042c08500a6545a21ec43d1f463eac2438fa8887f1094988443d887a3ebc2378fa6887b11ec2388fa4886b264c31e442d871e0e4418d442787f20fdc0c64425817a02fc01644238fc21f7c0dc4421931204021bec37d01710ea61d4832e883f2e5c5da91df1775104641281808813187c21081f487e70fcc13343fd84860bc2187c3e7061e1dec1a243fb83fa049a0a4c1d302910fce3e4800487e307f40e8414f8f3e053a1f1c29703160dc415b854f04a5016602c818a87bb07f41b843db865e0f4e0fe826487930e843ed434ba2a2172434642358d261ef20ccc1fd005b00b45ef82351ff20f22016d2db201a325c11a861b005a208431e85f9104a3252016cc91046a3c24016900d08b226bc4cf868f192a477c40e8c8e805b08d441d900d192e08d46438055192a2094a70861b0eca323c0cc834b1922190401682350c82403464b852b168a266464280fb04062f7a016c5eb201a325c4128235135e267c9ec802d0a562f7c1e4c20316890d2e64485eb201a325c4128459008626c44288251005a2f7a0ccc2350c361d9464380551e1206641a543c58c26252c8f4402d846a1dac3b88c87074600b42c98c8a8697325411a861b1922323c5ef859f107614c4925875f1916323421983c5201a325c412834b19120e64201830b29fe07dc94485f6878b32546438035201a209464b43498be6218402189af0ed6221c341834887870d6c13492f106e10eee100836f0522153c0d443b981ca040211fc09b047d0ebe0ff8126875b0f648d043ab856a10cc19043a9904a08ba066c67d05f64d8c066439b8c2a1042004c00908bd0e5e00484c2870f00241c3403f801200fa002c00900090e5600494c0871b0024a1e437f80124f721bec00926c10dce0048dda86e30024608436f80122eb21b4c009171d0d960048d3486b7002461143578012368a199c0091c050cbe0048cea865700245e143218012382218fc0091b0d0c760048cc0863700246d4431380123732188c0091b8d0bf60048de085e700246f142ed801237a2172c00917950b8e0048dfa85bf002462f42d380123752165c0091b310afe0048e0e8573002470842b78012359215ac0091bd90aae0048ce4854f002470042a58012385214fc0091c2d0a5e0048d40852b00246da429180122e7a142c009186509fe0048dbc84fb00246e042798012370a139c00918c909be0048c4084d30024636426780122fba132c00918d5098e0048c4c84bf00245be425380123532127c0091ad509360048d58849700246b0424980122ffa123c0091a4508f60048d068473002467d42358012324a117c00919d9089e0048ccc844b002466b421b801232d2108c00919bd08260048b54840f0024693420580123472100c009167907ee0048bd683b700246c941d1801232920e3c0091b3907160048df28383002470241b98012386a0d4c00917b106360048da4831700246b64181801237d20bbc0091bcd05c60048bb882df00246d641698012363a0b2c0091aa9056e1d087e482af1c4c11740e981d221b20a7c611102a26c44d9885110a6053c2be41558fd61fb410a415380122eb41c58b9e82970c240c54147877a21da078c00903fe3292069c00903fe3302054c009296d005e07c92db01d6403496e801701ba05141d286e1001240340ff8cc1196a1e7c1c580a91042209420d8ceb209a1c5c1778761278e1d42054c00902b20a840b982ff03e6101c6524017a01a005a015c0092969005e115839f01f2005c9d087b50dc21a9c3f28fbd020e10a4015915b2246034c054877b075e1caa054d51f069202a40f9401786fa4b6c1f3822b073e005c3c28247131a547c9c5936f03e6094c98f86d70fc9005e41080dd028a08ac9e4837d01f24b6c075839f0f6a1b843538fbd020e10a4015915b2246034c37a93670e7a0ad428d80170fb21dac0784145801207fc67640178012005c6c340f180121e7c43089af133e03c47018e0f114237ca078d3850fe5037607c80b080b300246a6879f1ac900ce80680091ff200fc0198145006602b40048ff900b2037470283591a4d03767fc882501e2037409681410ee2477c4d189a7118a215431d8841016a051c2928120828f00247fc92dd1b9904b60048d2081bb09ec8fc80dc81e300247fc8cd706b2049a02cc0091ff236d41ac8d0c806700240568ff9007e00cc6e08ceb1c36002401f8e151c1e14c43f085f103b2184c25e84b30382236c4518d6b10a626bc0f08da30e5226641d6882101e237ca019c0090bde1f7c7fc80ad00b24b74a60803302a2378c6768e171c220c1c0ec812c806700244128151024e00cc704864f1bb500ce412803280b3)) (q (ReplayFast.packedGroup 6 0x17e02f8089a01a334202fc11f2286089c30d9139020e1fbc8a68c790fc620ec2ef808900bd047e7fc8226821b43ac058410786223fe45d2820303fe30e40588cb881ab111c0868448800700841f480032a3a128a05fc451018a11bc23d905681771f7c25991ad24b902e686781468073082401c8043020240340d483d7017e17cc41280d50712054c05c86e10d4e4e84115830f1f7a041c21487990dea11843fc82550176267206ac2090086040480681a9017e20942f987e106de0fd41eb81d901aa0a44183811f06d226644d789b1136e267c42388d111e64f64047876b06fa0b641d286e12771047e412811e81ab082401c8043201a06a405f836f07ce035420384ca81ab20942f983f507ae0da44cc89af136e267c47993d9262e10743b586f5202e0df205dc9ab13320da2021d2dd020100e6080900d0072010c030c0650171010e01c8407035202fc3f788250086018406a4043835200e405f882506de010c12180bb0522047e07d8747034204aa05dc0bb0171035696c80ea817702fc412836f0c2a03eca45812b013a1e7c43081711362114c428874710de05cc17285850bfa14bc88b4043835200e405f8825041217cc1b7861504be0f8405d838902a602e407d812b0f3e218402189af0ed622a48fb84150e8e05cc0038367076a13b405a9299069102ee0d48039017e0dbc412840701f604ac2d1834c8073082412f83e103b202ec19581a906d20ffc12f828d0c2a1f84071811f06de00e44128999135e26dc42388f3083a0d4c1a880d4823f06a41ff828d0fc2047c18283bf108e203c4d787c103f5047e1ce818708060a340d48615264e0e0c121879701ab1ca4064c3ff059a205205dc25f041212f40618369007a4b740154071a01a027c31383d903be0fcc4c487c902be01c4189825305a60bcc1b9838d0bde1bf42cf8531104a1fe48d089a306fe06c44958555086608fc1884071813e0f640ef83f3071e027c0af87c90c4e26240ef83f30176032403881c08193027c0af87c90c4e26240ef83f301760fa407880c903d2248c0f740c98c4e1fbc08b86fd104a02d406480d5023e233c454899f05765104961925d043a0a2c0c6876b096a101ca118746823f02d40ef83f302ea17bc1c688250c4e1fbc08b86fd13120ae42cf8531023e0fa43ef814d115622bc4568881125623ac4d2925d0ed605140c48305033e04d41a383a11a51067e4c482b90a62077c1f9859f02ea070c2aa8079086210cc0c085290dbe12ac2288830831314c42cf889b281617142de8509099e194c2bf84310aa2060422881c30dbe08320a2c28b076a0a340a2411f926a24ec45488d5023e02d40a6d44125860a2c1da8145831a0d7420383fc823f24ec44189351252262415c83e903d204d40e1855500f210cc08f8529030103c62f7838d2342083c37e818a81770a9c15b8649053e0f641c7838d0dfa4a6a04fc09f06de02ec069d00d035102ee1fa8201071e0f643f78825041e107406888ed135626648db8368813f040404f840707b2080c0fc800504de188430f800304d209cc00d88250e8e083c9f78073071252241bf409f813e02a61018004813f0ee4806820304d2023641283c280570bac05f802b007201f600293cf000a03e403e830107720dc203ec005050a09bc38a81ff04ce10343ae88210ed6505403e40398072116405f4039805602fc05d8835064605341d286e12a76203c04f818907a2109c01c850901a602a40a280f1060e1f840ff808d005900e641a80390eee203c1de809f0e2a1d5496c93c70fb5062638a88350dc21c6c01c8777061905e607c8332817700ac05d80be828707fc11240bb906a03e405d80b101521e1402f40bb802e0e9407c80b101a603e4076838b03fe00b418080bb1e3900ae05f82eb04ca03e4058802a81ff08c4115839f012e006403993fb01dd02fe00681fb05d609940a180bf244e08c421786e104f60e9404b8179031216cc0ea91cf01fd06261bb81c5067605720a1c00d018105061d18137833e078422d8535024604741e583c1053a1494a2440bf801a07ec17580bf04ca0a940c48341018102fe00681fb05d609942b8803304fa07ac127900d026e0bf40dc879f0ae20d5c17d83290e5239249428e44801b00fc1758201007e0dbc41a80b1001a0e240a993bf0f0a24940a6825f28120b94a7f832b01da02fc0b884331e86105c78f400d807e20d4058820907ae07641fa845d05220c1c00683ef0e2e0bbc39881430ed606a417287e10282068c31d400d807e20d400682e50f06125a006c03f04be20d4058845d05220c1c10483d703b20fd42f68141093a1dac3c087770c7611e446088c90352233448888550fc221041bc80bf055a0a2c14682a90e2a0da407d838501d64ebc38585310f3e518c11d82150aae00342ba86bf1ffd127601f8835092f017c05c445d906a00fc9df8785124a05341d1825f28120b9419580ed017e53fc0b884331e5d0bae0ce82eb007e1174080446d807e058a22ec03f033a058a199c425017e0932175c1ad040607ea0d6c19d08ba11b40d683da84a3094446993e0835b0bf4152817501820ccc13e8497047e07142d2861108a606b40dc879f0b060baa0d6c1ad20b9125e152900d0372106c2a74333854a26243e482bf0666167c11f81c50dba125c219849b8836432224bc3331312) (q (ReplayFast.packedGroup 6 0xc6c1898373006a490c169899d135603c6409872326fe0bdc0cd83c1243d039e06982a704fe490c183899d13562334409820b06b9034e2a783250529033e8068cff071a00ac01f84230e8e05cc8db80f904f20a7c17981c1060e03c437e9243133a2334342814506ba1e841bc824303ba0bd44a98e2f0e7a38b2057d00d19fe01bc02691b70e8e05cc05d80ad018e10ec002838d00560d2c1ec8389007e108c20381f90c1202bc4128117047e048c08e8279053e0bcc0e0805f0a1202d418386fd0bde12cc2d28453099a243c4668933028a24f2063c0bb236e1d1c67f806f009a02b40b9900d007e02fc05783a902461494062c1fd000902fe05f81fd050a09a4137815904e502fe10d822f063a056415540bb874201ba056c06f236e1d1c0bf8185073e04a4012803280df33fc03780ad062a0e0405d40ad99fe01bc20381f90b9246dc3a383a7015a1f2499f8963263e01d4a1881230e8614a402f86dd020502be67f803f080e07e42e48747236e403422d804d04e200ac98f82f1078207b41d4882503fa09a2036c40704da1d1c036845b19fe029429480ae81770fec00240b3861604c2057c40703f2048c2e4806d12c602b6037808787f60922037c40725ba4b6422d8747023a05fc0c28025028200ca030c10300bd00f63f7802b007a0184979810080c31f9c1f59359080600f40fc81f30b92125405781ef020100f696e87ef005500e6219805e801b00349c981a900c200e4006930d05ca0c2c1f4802703f617ac412803d0ed64f644ce89ab13320da42008484807b06a401381fb104a01bc12f8061001a0e64185803907d250641a2821d010e0da4071828d007a1ee405a8805065500f60068061007200f42778482810f0184006839900720fa4063889f0a7e0654339406f801a100c030800d06160e6411b803927f20fa414d8309237e1b3c039806f018e0f3c14c82c1094501be1f493db019d0036806800d03f606a4412806f035202b401c806113120b9400681fb06de080404f80e3236e504c095406f80c200e40378133010d02b601c845500c101be0d4800d03f60dbc03080390402027c1c784d506fa08ac21093f905ca0e8437093a10fca090c0378251019e206c075400d8fde0032030c061004e07ec41280d280c30a4401c80b104020184172813d072202b40fd8111006a139a056c061007202c43f788e3001a100c0f940618072018480680b1015a04ac1dd8601224213bc19f40ad80721a5c030c039016602c405680bb025601841dd40bba36e02b2059d331015b097c1b48291007202c410083910cba23b44d5899901a5021e01c8015025501ae2c887da80bf021c30d802710761d7c3b280ad000a3c243f18ff90212041c2ef805f03b207fc5dd8bb517661f7c25992db01d6184429881130cde26744d780b3083e21841d1806b102e11e2059c0871076186c3af80ad000a042402f81ff1ff24b6c0138bbb104a403403540ad810e20ec0fe817b00bd021e056817103fe021c058805e815b02b405983a3007e071496e92db020e0ad48068181082221844d7899f0176078409b816506b2490c0bb40bb816602b496e810725b60ad480681810f3e05a4073842f04f6489c07f8165232648a417d86bd0e5241ea059c0ad25b605bc056803f038a0ad40198873076e07ac176817702ca17ac29887710c221bf405d80b31c8e105472883a501cd02ce0598e430836105473687cd1c9d02b6056900d030102b6131803f038a209405680bf020e0e3c0fe805f236e057c0b4816f13320db44db82ed11e6512c32e8164817f4b84056c2b504c607f402f80ad062a041a056c03f038a20943cf81750a9e0f140b7898905d9022696d88730159021e131820302e101ae0358c51030207f4101805f037e2ef2035cdf103023fe400a808680cf069c00240278fde009c347802a80b71fbc01390fb0055009e347803f106a009c17086d308da005426e80ea804f009c01f8101073a1c143878403030e052c3b182c704b20142013d2c9106a009c3a886e100b600fc028405b804e20d43a886d30db217e43ba917d0eee0f0410a858d0097174c31e4027809600fc01386d30dc20b84028c03908b20402018c39102a1009e41a802700621d62013c0510fde012c015870f0e0a0c2438b871505d200fc018883509ba0e7407587d5004e1ddc044803901da05e426084d301c63c847958f271e263c8c78e806b08ee47fa028c04b007e058c080404ba54e00c639f92c90fde012c01585210a5620e4293803100b620d42fc9179023e1e0421c808925a21d0c028885d10f901460818051233a33c4a2c83a5000a05ac21e87b7084a04e4a82404b8d1e012a02dc43f25fd014605f805b0189012e202811f01121cfc964883522f21d0c01f80672a7601440a680e300721f6c3cb87bb137e03ac025815301e6114c165859d20b9054e07580e308a63d9a025c16902ca012c0c0414d873a0402033c03f0e7e4b24080803f023e1e04296846b0e7e4b24044883525a21d0c1ce84dd031e1f6c378814d030e019a0a6c8350fce09741f7809d06ea522a033c0eb0072038c0bc80ed1e4e3ca478e8f011e4a19dc03385751e2647e4790411f8e7e4b2441a87ef0eea11a401f80390056172423140898f021fa202fc22700be1a3c667405f823e017c96d914280bf332c02f88250111) (ReplayFast.packedGroup 6 0xb4806822f133226bc4cf8041002e086c12d876b0f16040a00bc041003a01340e8900d045e26644d98853135e267c3948615007e0cbc8ef812704221f44277838105561b8400e803f065e0f649c287f90dea010c00b809b00de12ba021c225096602b41cb850080834034117801d009a0744394803f065e0c744cc8127011e010c4d98853135e267c30a8007005a032410d91df060e084404482670a9e0aac30f8467008214f4112848109661144280850908110326370831704560e849d0940f0512467434e909f019a3faa047c01d000e00b41c7838b04ce10bc10d4043803a01340e8900d045e26644db88f3024e0fdc01f832f07b2001c016808f083a086c1c7822b244e099a00ec00d0202049c0aa8007800e0c74021801d043600f406483a9045e0cbc003831d009a07444cc8381135e535c11240c9800e4e4c18e401d800e0c749c9801d007e0ea4197822f07f20c5c003831d009a4b840e8803305f6099c4cc839102e1007600380430639001e1a7802b000e003402681d1051a0bec00e838f04ce049c806827b25b608bc12180c905550076003800d009a074417d83f507aa03ec422841d044a23b400e816e81f71fbc057d00d0751001e09380f902020c043f7818501f60aac003821b26620ea4150822e800f03e408080fb05560e7c99886e1075208bc430879f136221442a586e101f60aac30884070e8e05cc003829d03f202bc99482110a6216040a28017081d06160e887ef201a0ea40c2410382064f620bcc675006505960a9811f21c9058e0138264828709a4291800482333a94097905481db04e408f8ea0813b05940b1812902a64172028c5290a4e003428e81a1002f005c294852700a1005e2948527001a005c28e809d034605e4076819f023206943a58f29028607fc37e802c834b149c28e8529001a005c0d1817901da067c796409d8a52149c28e86e303462084080809d27620e943ed81d5239e158a0d1c51d0a4e14a40d14119804e00ac12780652726046204ac4610129005e2948527002e14740d1c00d0343037405440178a4e14a400691d70a4e14a400b800c833f149c294800d0a3a038c00281318406003207ac0e30152038c07c875f077203d200dc19f00363e1c0988f808037006c09b8f7c833f3e147bf81331f1506767728ee7026e3b520ccc1991ea23d1c08f8f3e8333066479e81291e89066609b81531e7504fe00a80ea81c7038c30d932f027e1b8409f92db01c6186c10f85131e1206641d2883b130e4be43ed947f278e12649f38751006e4c0416182c922b5066e1d2814c81c7066407c80e3002e0df20ccccff01f603e40758015060207fc09f8155802e00b209fc0f906020bfc0ff841b082a0374093802d18e6186c784840701f60d0c63b81f701d6320c0b9834d027e0564121830518ea459c8a593210e6605520cac0ad1d91063e0d280048313266c091414f828a02b40a741818dfa17bc0c09343005d061e0cc8370830b4bc4117418187c24a3202bc057048d05fe16d87f882df26ac0b741778736083c12280c98c221ca43cf80c882eb2664103417187b244c20b7c999045d05a64cc82ca815700fc1ed81fd09de17cc1ad8269000a26642928355057900be06186fd0999000600080ab026200ba025c5cd0095059682b905f023e41b20b1d055026e41420a6c1c9135a026205cc3c7077a02e204cc099075e003204cc3a30132035e96d8032813307240e580990b96174410c81ec813310ac11c803f0182072c0da82050dfa17bc04c83a302a2035c09680390af6269447f814d2235017e244805e82bb122c02f4153890e017a0a6c50b00bd052e2d2805e828b167402f414188fe017a09cc47d00bd04de23d805e826711dc02f413188ea017a097c47300bd04a6238805e823f11bc02f41138922017a00dc48d00bd000e00d8002822300fc0d6410b858a08d203bd33300ed015602a803c82130f7c3fd41078c2609aa031c01b00c501b6216806c820717ac2f9821081ff0e1c11c40f38b56017a078c7ad0a8503be30b843480f701ec02f40e7882a106483a40cf867204ba063c1cf00cd02fe0d781b31dbd02ee009801b014902ce2a0856c807b00fc01e400b877a002a057d1f905e102b6229805e80eb17442a0939680df466489686d5230900be017806f1e0e0ac47a4406f855e0acc7ff406d84de0e2c142404d8e8e46dc02684370a9a017c22d811d02464b74056806f026e01b408586e102b901b6026844501590136056855f236e1d1c02693650eb601b402684070e8e46dc05680b300de07e42ea85c90f920fa499f898912c60f3c98f885f00ea50c409187430a52057402f406d81de4c7c036404d99fe0132056c0af19fe02b4026c381000a013418a83fa815b02bc3a38173236e403467f802b015a0a14134826f04e620940ac40afa36e1d1c22d817f030a119401940ada36e33fc015806f201a00fc20380ad104a07f41d4843b0696070408b882105461bf40e981ab0e421264a6340ad99fe10b401583d9033a1d1c0b991b7201a02fc21d834b07c6033c8068cff236e06741a583e3087610b4015838d080e07e4304874702e6039c18d831306e600d492182d3133a26ac078801e80df101c0fc86090e8e05cc8db900d19fe0e24037804d005602b405d80c708760d2c00283d9071a02bc1f180cf01ce)))) (q (q (ReplayFast.packedGroup 6 0xdc4398005201a018a01bc013108a0d8c0618007131221cc036402f802614240ed831f096617bc37e9243134a23fc266802f016a001c9628989014200140e3900d01a60632016c525005a016c002402d809a14ac009852b001603e480680470a4a0144284805700c600dc0c5825304960d940fe838f06da00b4037815f008900de01b9243007200f2031c1c103b6093418982fb071e01ba02bc0f9001614ac8068047084e1494028850900ae018c01b81c1054e0b8ca09831280b714ac8068525001603e40288509009a109c02392db00ae016c0318037038201940ed40378bde00da031c18b04a6092c1b28063056d016e295801280af03e4005852b201a011c213852500a21424054805b0026015c032c2a705c60c4c031c729029d015e1d5803904960c94169403da2ca00f2023c057005500de92186fd044500ce0ce8ee5100202ba005c037001614ac01f852500260134018900d005609849af8007270a0f94233811d016a00cc1fd80050746073409a81e3110a26ac11e8d2902e900ce01980b0806f018c03280d700ca002c292800500c600dc08d804d0a5600fc028900d010e011c93280b903e5021e167873f0e9634a40554065806e002c028852b0026021c05d806527da0f1c0fc81f30c3e4fba032c0870a56004c01b800b00a202942338064810f14ac01b900d0236208c1f3804d001600fc29280510132024496d8105088e266c16887490e9604ec043809788321054073906502524162043cd291ee6408c845904f05ba016a031c00b006100de026800b0a5600fc29280510a12081411e84b3006e40341038d290e5218544cc89b310a6140496d806280cf00c404340378a56002c01b4063815a091a01bc11d01b6021a005c00b0e8614940288037012e489c13d817d24f2018201bc00b0e861d1439f852500a214ac031927900ce056c01b80b1818a001a033c11b0631018e005873f0e861d1403180b10236024c167814704ee019c3778595072502c6031800b0e861494028828302fa1d0c028846711ce0182031d3a10a4a001400587430e8a1cfc028852b10fa017401bc03f01b6512c0708157059e02c413b8036801714ac0058063012e046c049801300ca187c0fc81f5028e079c247920080cb1494002852b00ba046c1f6868d12460192067c5eb0ee215ec08489a3043a2314913832d027a0012031c6e100161494028852b00c60014030805d0216036c99c8157088d018e370922702fa0182005c00b00c6014493c86e127420a0c3a884e10239032e41282788157084c1f8400b80c6014408d844d0cc2266c482927900ce09dc30f800b03f1019e41b828080c701443a580630236266c0a3836a80c7047402892790e9a4dcc1438283045a14940be80db0196018ca4587c70f9a001418184f1034e05ac067856480c715348cc803300c6019a054c2b900720702046c039057e1bf41254065823607a202dc1db00720b2a009d39325ba0194003810100b60f6c00981fd004320940a1401380ca001c080805b07b617cc1f2804d015207f40558143000a0d6c4cc8021002615040c88525135e0cdc6008887133e174c09a81e306c24c5a032c0a90b3200c4006806502220014134816301ca0232088c0a90b3204c2058d27b00c102a605492dd0006001c1c080c48077001c01d80c481530c54001405d83fa001a02bc00d062a016c00392dd07a500f60b482b88007003400180b1007a080c142403d807a02c4006900d0202080c018800504d2058c1dc882500ca0f0a01ec0b100064034015838d00da00340808203015209a416f826f06e220943b8805c8007000c02b800c8007003401880dd007a080c00280e504ca491c1b8800304ae0c0404f410da4b221f435a84be81ef03cc0a58320819b410c20c90648163003406e805783fe001a022c27505f60a5a018c6c7008a02c401f804d00ae0f441f4900d021a03dc0158207104a00c4066852500ed03de026803f0b3204444108031884e03fc103811904920304096803101ed0466142827504fa00c40374111884e081c30a8d2901fe04441c4841d11da26ac4098729047904461248031209d04361db92dd019b013401f83950199015e80680b1008a015ca6c8005007e013408680ff02220c540154111862a01c2086c0310199040e300921f12c103361028239018208f4694884480af536401f92db0472030469492dd00ad02c60068203001a037412440a9801a03940544045819a011400680e5040602c4002404581ca0fb4a2583b3007e1a3406d81eb026a17240028627006205b4a4980450222054400f812d066a4034694404588064b8419b8013008a014c3cd81250e92014410b806081f7209417940cd819a0434072800504060394086800521d608845b0838f246e102c5b68cff16ba01bc41c8b6a819b48dc20580e5021a001411090eb01ea2d845b6841b016e153ca098b5f13122d9205bc0b70255010e0668165008604dc85840cda182440409490dc81934164832811f20e502be057813900be42da057ced5023e3b12051c12f21c5023e8209043023e411a041c11920b9010631b86a88033059c8dd8657008200648cb406f87b22094051406b8d861f4c041849902cd010e0b290ca8083196422184ba803b17242e5806a802f00fc0064007803a00fc057801d009a074401f832f000e) (ReplayFast.packedGroup 6 0x11c73d80691da101ae7d58ffd1e8e439c034c3271a122d7c05e8c7480b300f401140498336001c02b801f0fba0164024910680b34b6c4cd8007012e016202dc0070dc21f6c8e7800902fa0a22026cb6516d61dc45af40479d163a3409b8e88803307f45a14011882600ac00c804d0022003c8cb82f90cae10e42ad80468033006440340298052016a033c0670836000a014c069027200a2034cea3026e3a9a033c0af2192028c772405f8406005202dd06d1d4a050482e405980b2016a009c01320ae41b402f8ea680cb080c2254063817e3edc7d881131d1d018649781d680b3016484c811f210d0166228812900b1016e02d909080bb08541c283cc80b742040a9908e80b3421409b908080af001c00d402d8836105495c8f38800300b4000404b8096000202ac0ef0001013606a8000808f0214000404588be0002021c5130001010607e8000807f05ec000403da5f2000201dc85d000100de3b28000806b26b40004031a4960002015c617000100962fa80008043186c000401f8a42000200dc6410001005e31e80008027004c82a815d1d49004e08981531d41003600085d50b9e18f42ed85d9008100262568060800f20ec00040038106000c07690508007020c076805f1d450006018900d003e000c006800b002601343708035006e026c0108001002e001c01d872300360d6c137814304e6001416f80092856184c0db8531028a26c41b8885105f615f4836813320cd006e02e80178036000c006801f006e026c018803500420004370900d0016004c015804d002e4a1421d837b000a0454031844f01ee010c04686fd00b2431a00dc003001a002c010801f0dc21d5c4108753006e026c01880350002022c80680130056013400b843b00360dec0028063260203dc8c9901b063e071c1b2832503190086001800d003e00dc04d803500160622000c03f006e000c006801f006200941c48277008a001c00086f500420f7434480c48043001c01e805d00624034001800d00260084015403d80060034009802b0be640340268427006207f41ad82fb075900060038037003e09dc1d08003001a026c018800b2806208401e82cf0002061a022c037003e00fc01282770742000c00680930136022c01a86e1006240340058013009a005c300810300ee512c1de8045089e500c41087cd07c600040f280750ad101163ab87530f9a26143218564807f000c006801f006e022c370800b0026013400b9193233a1d4c01d800700ee512c980403b803e000c00686e100161d4c37a8757104200d4018900d002600ac98b899d135607f4137814300d209ca012c01f000600343708031201a002c009802b009a009437a803b000e0f942f9803f2742048405a805d06b6050c1b8882502fd00fe003801f0dc200c41198719018900ee4c4944b0465009600f8003001a1b8414080370136022c00594031042048401d803d000e180421d837b020600940be824103ca02ca01ec03500060034018900d002601340fe835b04de050c1398285000a0a4c06f83dc8077000c006800b003e1b843a98035201a004c0269285098d00de0018037001900d6001800d08ce187c00f8031001604840fa8493032600ea018c01f000600340059274803f019c001800d009a005c11e900d040e34a401e8183040a1ca44cc84b3135e267c00f8151011200d200fc013003e000c006802b0062001c2f981d925b604ec1238107025900f600180170062019c8068d29040e0034026823d0026007c015800707ca076407f8239051a4b6c0bb8246806f002c09140298226417a001c20303fe000c06e80068007004c03e900d04d200ac137800501f2000c41285fd006e0dc4180809f050a01b401482a103fe1dac0688007224e187c0b081f1078500de07c83b9000900d609691df018100be0de86e6802b003400a868f1789005601780eb006e2e648068bc7001a186c4128015000a00d43628bbe802b40345e38825005e03ac01b8b9907f21f84006861b1e1200545d38b4f07160c1c3cf806902b20a840ec89af136205cc22b88d103ee0d7c20382d9171100be01b8b9925c22e9c01e8bc5005e4b6c002403d8d42003201bc00d0d1e003401b80051e122e9c8068bc7178a20943f1883b249617d496d8bbf01a205143cf80ad222226fc8714037a01a2f1c00681fd169e08844c48ba7177e01545e28825282602da017d00d178e00340fe882506da2d3c2a78bbf0bf604ac91b83bd051d00b60359544801714ac01b8007005e00b401f8525001614248068117104a106c0e0804d096606341468180806f403401b802f005a2094295804d031900de017802d104a14ac2928051083600dc4c486dd201a02a404083a3073201c201bc02d083200bc412852b201a032c01b802f001614ac01f802d022e14940e086fd07b2004c01880a101f60ae418380ce806f00bc005852b007e00b480681170a4a20940e086fd096617bc14680cb08360fdc16b882100a2142414f810d0c2202b472080cd20c20ec439f9301123a418c28182e72032004c018919304e201cc1d28ea3031e3f02017c52b005d00b6295802d005f004c015402d805a14ac005802f002600dc806808907c60f740508006806f14ac0288525005a26240038675018900be026802d0a5614940058051005e00dc00381fd000a4b6c0bc40378026)) (q (ReplayFast.packedGroup 4 0x52c0ca8005029620fc08a8199013a017c0878441007202b4856400980060084000801f000a01440058007006e0024006883f022a066404e805f021e11040798039093500360018009000e008401b801f00a200a420d80328013001c010803700760004005900d001a010c00f800500a2003c00980350022163c3a8819705aa52b48cb801d07920cf49808331014e002407a8063229601fa009c02100a2549c47340038042007c028874d002e012c0128801002a009c02a86b30e920144005874300421b6437080130005009e02888650069000e00080a7293a000c04a8cf0802b014400f8001000a002c07586b502961b840538194802700ac028874312a21b64369949d00b9003e331861901e100263a48012800300c402b8001003e00240208800801300043708009001e4b6c02b80010e921d34005813f003e03a40a680e3002a00b40a4400fa5b6015c00086b50e9a000c06486e1029a10640474009a5b6015c00086b50e9a019a000d2db000e012400087db0fba26fc03080088003012496d8027000e0e8c0008009137e49643e986630cae00f43ca4001873a012496d80570016009c0688007027e007c2098059001e0004224400f8fa605f41d283a3001e013c0299005015a01ac023811321c23fec7d4902d0cf2036411440479d2e) (q (ReplayFast.packedGroup 2 0x7c002800300f601e40058007006e01140dd87b7018e06f400687cf00463ebc0ae8fa4801b001c7d9804d0dc23ebc3e9814105aa3ea2001c0030013001c01f40038002007c002805100160024075814b000649e435d80131ec60192001c0510002007c005800901d6000c010800d004a001c00b400d800a) (ReplayFast.packedGroup 1 0x70036002c028801f000600240068001000a01ec03c800f005e016c00c400f80f60e8400c400d8042010c00480510002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34580 : (runProg 6 (evenMask 217) (s34580,get4 s34580 0) p34580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h39 h71 h79 h80 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3206,Z7538,(R u1 Z3 1)⟩,⟨(R u32 (R u16 Z793 16) 32),Z4048,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u93 Z1590 93),(R Z4951 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),Z5802,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3434,Z7688,(R Z164 u20 20)⟩,⟨(R Z1037 u88 88),(R Z4296 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,(R Z5083 u20 20),Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z6730,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3641,(R Z7818 u108 108),(R u16 Z358 16)⟩,⟨(R u32 Z1215 32),Z4667,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u39 Z1998 39),(R Z5331 u20 20),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R Z2756 u56 56),(R Z6920 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z541,Z3818,Z541,Z541⟩,⟨Z1408,Z4812,Z1408,Z1408⟩,⟨Z2212,Z5523,Z2212,Z2212⟩,⟨(R u124 Z2983 124),(R Z7139 u71 71),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3264,Z7578,(R u65 Z28 65)⟩,⟨Z901,Z4084,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4973,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5997,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z189,Z3505,Z7725,Z189⟩,⟨Z1091,Z4387,Z1091,Z1091⟩,⟨Z1857,Z5108,Z1857,Z1857⟩,⟨(R u49 Z2577 49),(R Z6819 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),Z3688,(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨Z1321,Z4708,Z1321,Z1321⟩,⟨(R u120 Z2070 120),(R Z5398 u20 20),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2785,(R Z6973 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z568,Z3875,Z568,Z568⟩,⟨(R u124 Z1454 124),Z4836,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2247,Z5576,Z2247,Z2247⟩,⟨Z3019,Z7247,Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R Z7633 u88 88),(R u1 Z45 1)⟩,⟨Z934,Z4119,Z934,Z934⟩,⟨Z1753,Z4997,Z1753,Z1753⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6457 u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z265,Z3563,(R Z7749 u108 108),Z265⟩,⟨Z1127,Z4476,Z1127,Z1127⟩,⟨Z1937,Z5133,Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6845,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,Z3727,Z478,Z478⟩,⟨Z1353,Z4750,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z5438,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2871 120),Z6996,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z585,Z3974,Z585,Z585⟩,⟨(R u93 Z1486 93),Z4870,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2307 45),Z5645,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3080 124),(R Z7334 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3357,(R Z7655 u88 88),(R u1 Z99 1)⟩,⟨Z983,Z4170,Z983,Z983⟩,⟨(R Z1812 u103 103),Z5040,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),(R Z6573 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z290,Z3591,(R Z7779 u108 108),Z290⟩,⟨Z1158,Z4583,Z1158,Z1158⟩,⟨Z1967,Z5176,Z1967,Z1967⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6866 u108 108),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z503,Z3765,Z503,Z503⟩,⟨Z1383,(R Z4787 u20 20),Z1383,Z1383⟩,⟨Z2180,Z5489,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7087 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4015,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),Z4907,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z5700,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7505 u88 88) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3211,Z7542,(R u1 Z11 1)⟩,⟨(R u32 (R u16 Z797 16) 32),(R Z4058 u20 20),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u93 Z1594 93),Z4956,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z5838,Z2382,Z2382⟩⟩,⟨⟨Z172,Z3454,Z7694,Z172⟩,⟨(R Z1041 u88 88),(R Z4312 u20 20),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5090,Z1833,Z1833⟩,⟨(R u49 Z2532 49),Z6755,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,Z3647,(R Z7826 u108 108),Z363⟩,⟨(R u29 Z1267 29),Z4674,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,(R Z5343 u20 20),Z2030,Z2030⟩,⟨(R u120 Z2764 120),Z6951,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u79 Z545 79),Z3843,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,Z4817,Z1413,Z1413⟩,⟨Z2230,Z5530,Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R Z7151 u71 71),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z3280 32),Z7591,(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4095,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4979,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2446,Z6080,Z2446,Z2446⟩⟩,⟨⟨Z193,Z3528,Z7732,Z193⟩,⟨Z1101,Z4402,Z1101,Z1101⟩,⟨(R Z1866 u108 108),Z5114,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2588 49),(R Z6828 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3708,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1328,Z4733,Z1328,Z1328⟩,⟨(R u120 Z2075 120),(R Z5417 u20 20),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u39 Z2807 39),(R Z6977 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z573,Z3879,Z573,Z573⟩,⟨(R u29 Z1470 29),Z4842,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,Z5593,Z2255,Z2255⟩,⟨(R Z3024 u60 60),(R Z7258 u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R Z7638 u88 88),(R u65 Z65 65)⟩,⟨(R Z957 u20 20),Z4132,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,Z5014,Z1760,Z1760⟩,⟨(R u49 Z2493 49),(R Z6485 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z275,Z3569,(R Z7753 u108 108),Z275⟩,⟨Z1140,Z4488,Z1140,Z1140⟩,⟨Z1946,Z5150,Z1946,Z1946⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6849 u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z488,Z3735,Z488,Z488⟩,⟨Z1357,Z4755,Z1357,Z1357⟩,⟨Z2136,Z5447,Z2136,Z2136⟩,⟨(R u120 Z2878 120),Z7004,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,⟨(R u93 Z1492 93),Z4883,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z5673,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3087 124),Z7356,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3375,(R Z7662 u88 88),(R u1 Z103 1)⟩,⟨Z988,Z4187,Z988,Z988⟩,⟨(R Z1817 u103 103),Z5046,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),Z6628,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3596,Z7786,Z295⟩,⟨Z1170,Z4596,Z1170,Z1170⟩,⟨Z1972,Z5182,Z1972,Z1972⟩,⟨(R u113 Z2708 113),Z6876,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z3793,Z507,Z507⟩,⟨Z1388,(R Z4794 u20 20),Z1388,Z1388⟩,⟨(R Z2185 u108 108),Z5498,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2942,(R (R (R Z7111 u71 71) u88 88) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4025,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1532 93),Z4912,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z5769,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7514,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3234,(R Z7546 u108 108),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4067,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 (R u16 Z1616 16) 32),Z4961,(R u32 (R u16 Z1616 16) 32),(R u32 (R u16 Z1616 16) 32)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5846,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z178,Z3488,Z7699,Z178⟩,⟨(R u29 Z1056 29),Z4336,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1838,Z5096,Z1838,Z1838⟩,⟨(R u113 Z2553 113),Z6763,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z369,Z3672,(R Z7832 u108 108),Z369⟩,⟨(R u93 Z1292 93),Z4688,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2035 39),(R Z5351 u20 20),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2772 120),Z6958,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3855,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1425 32),Z4824,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2236 u108 108),Z5553,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2991,(R Z7165 u71 71),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3296 124),Z7604,(R u1 Z37 1)⟩,⟨Z923,Z4101,Z923,Z923⟩,⟨Z1712,Z4985,Z1712,Z1712⟩,⟨(R u16 Z2455 16),(R Z6185 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3534,Z7736,(R u65 Z227 65)⟩,⟨Z1108,Z4432,Z1108,Z1108⟩,⟨(R Z1870 u108 108),Z5120,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3715,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1337,Z4738,Z1337,Z1337⟩,⟨(R u45 Z2084 45),Z5424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2818 120),Z6983,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z577 16),Z3883,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1474 29),Z4848,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2266 u60 60),Z5618,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3030 124),(R Z7274 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3333,(R Z7643 u88 88),(R u65 Z69 65)⟩,⟨Z967,Z4143,Z967,Z967⟩,⟨Z1765,Z5020,Z1765,Z1765⟩,⟨(R u49 Z2498 49),Z6521,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z282,Z3575,Z7762,Z282⟩,⟨(R Z1145 u88 88),Z4508,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1950,Z5156,Z1950,Z1950⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6853,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z495,Z3741,Z495,Z495⟩,⟨Z1362,Z4761,Z1362,Z1362⟩,⟨Z2156,Z5453,Z2156,Z2156⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7016 u108 108),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z3992,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z4889,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z5679,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3096 124),Z7376,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R (R Z7669 u88 88) u108 108),(R u65 Z118 65)⟩,⟨Z1023,(R Z4258 u20 20),Z1023,Z1023⟩,⟨Z1821,(R Z5073 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R Z6713 u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z299,Z3618,Z7795,Z299⟩,⟨(R (R Z1195 u71 71) u88 88),Z4615,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z1976,(R Z5313 u20 20),Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R (R Z6889 u71 71) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,Z3799,Z511,Z511⟩,⟨Z1396,Z4800,Z1396,Z1396⟩,⟨Z2189,Z5509,Z2189,Z2189⟩,⟨Z2965,(R Z7119 u71 71),Z2965,Z2965⟩⟩,⟨⟨(R Z722 u77 77),Z4030,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1536 93),Z4919,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z5778,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3169,Z7523,Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,(R Z7569 u88 88),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4074,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 (R u16 Z1625 16) 32),Z4967,(R u32 (R u16 Z1625 16) 32),(R u32 (R u16 Z1625 16) 32)⟩,⟨(R u109 Z2411 109),Z5862,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z185,Z3496,(R Z7712 u108 108),Z185⟩,⟨(R u93 Z1076 93),Z4351,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5102,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z6798,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z376,Z3679,Z7847,Z376⟩,⟨Z1309,Z4703,Z1309,Z1309⟩,⟨Z2045,(R Z5376 u20 20),Z2045,Z2045⟩,⟨(R u120 Z2776 120),Z6966,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u124 Z1443 124),Z4829,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),Z5567,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,(R Z7227 u88 88),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u120 Z3304 120),(R Z7614 u108 108),(R u1 Z41 1)⟩,⟨Z930,Z4114,Z930,Z930⟩,⟨Z1736,Z4992,Z1736,Z1736⟩,⟨(R Z2482 u108 108),(R Z6401 u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z257,Z3543,(R Z7741 u108 108),Z257⟩,⟨Z1117,Z4451,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5128,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),(R Z6841 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨Z1347,Z4744,Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z5433,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2839 u103 103),Z6991,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z581,Z3899,Z581,Z581⟩,⟨(R u29 Z1480 29),Z4863,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),Z5633,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3034 124),Z7285,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z7651 u88 88),(R u1 Z89 1)⟩,⟨Z971,Z4156,Z971,Z971⟩,⟨Z1789,Z5027,Z1789,Z1789⟩,⟨(R u113 Z2507 113),Z6536,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z286,Z3582,Z7775,Z286⟩,⟨Z1149,Z4564,Z1149,Z1149⟩,⟨Z1957,Z5163,Z1957,Z1957⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6862,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z499,Z3761,Z499,Z499⟩,⟨Z1370,Z4767,Z1370,Z1370⟩,⟨Z2161,Z5476,Z2161,Z2161⟩,⟨(R u120 (R Z2892 u88 88) 120),Z7026,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4004,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z4897,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u109 Z2323 109),Z5692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7396,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z141,Z3422,(R Z7681 u88 88),Z141⟩,⟨Z1030,(R Z4288 u20 20),Z1030,Z1030⟩,⟨Z1825,(R Z5078 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z353,Z3633,Z7807,Z353⟩,⟨(R (R Z1199 u71 71) u88 88),Z4651,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u39 Z1989 39),(R Z5321 u20 20),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2743,(R Z6896 u71 71),Z2743,Z2743⟩⟩,⟨⟨(R Z534 u15 15),Z3813,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1404,Z4806,Z1404,Z1404⟩,⟨Z2204,Z5516,Z2204,Z2204⟩,⟨(R u124 Z2975 124),(R Z7131 u71 71),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80),Z4043,(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80)⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z4940 u20 20),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u109 Z2358 109),Z5796,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3182,Z7531,Z3182,Z3182⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3207,(R Z7539 u108 108),(R u1 Z5 1)⟩,⟨(R u32 (R u16 Z794 16) 32),Z4050,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z4952,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u109 Z2363 109),Z5809,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3439,Z7689,(R Z165 u20 20)⟩,⟨(R Z1038 u88 88),(R Z4306 u20 20),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,(R Z5087 u20 20),Z1830,Z1830⟩,⟨(R u49 Z2529 49),(R Z6747 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3642,(R Z7819 u108 108),Z359⟩,⟨(R (R Z1224 u20 20) u56 56),Z4668,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z1999 39),(R Z5333 u20 20),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R Z2757 u56 56),(R Z6947 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z542,Z3823,Z542,Z542⟩,⟨Z1409,Z4813,Z1409,Z1409⟩,⟨Z2214,Z5525,Z2214,Z2214⟩,⟨(R u124 Z2984 124),(R Z7144 u71 71),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3267,Z7587,(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4086,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4974,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z6001 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z190,Z3506,Z7726,Z190⟩,⟨Z1095,Z4399,Z1095,Z1095⟩,⟨Z1860,Z5109,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R Z6820 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),Z3691,(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨Z1322,Z4730,Z1322,Z1322⟩,⟨Z2071,(R Z5403 u20 20),Z2071,Z2071⟩,⟨Z2787,(R Z6974 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z569,Z3876,Z569,Z569⟩,⟨(R u124 Z1455 124),Z4837,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2249,Z5579,Z2249,Z2249⟩,⟨(R Z3020 u60 60),Z7248,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,(R Z7634 u88 88),(R u65 Z62 65)⟩,⟨Z936,Z4120,Z936,Z936⟩,⟨Z1755,Z5000,Z1755,Z1755⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6473 u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z267,Z3564,(R Z7750 u108 108),Z267⟩,⟨Z1128,Z4479,Z1128,Z1128⟩,⟨Z1940,Z5136,Z1940,Z1940⟩,⟨(R u113 Z2617 113),Z6846,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z481,Z3729,Z481,Z481⟩,⟨Z1354,(R Z4752 u20 20),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5441,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2872 120),Z7000,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z589,Z3975,Z589,Z589⟩,⟨(R u93 Z1488 93),Z4871,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z5646,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3082 124),(R Z7346 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R Z7656 u88 88),(R u1 Z100 1)⟩,⟨Z984,Z4171,Z984,Z984⟩,⟨(R Z1813 u103 103),Z5041,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),(R Z6575 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z291,Z3593,(R Z7781 u108 108),Z291⟩,⟨Z1160,Z4584,Z1160,Z1160⟩,⟨Z1968,Z5177,Z1968,Z1968⟩,⟨(R u120 Z2673 120),(R Z6867 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z504,Z3767,Z504,Z504⟩,⟨Z1384,(R Z4789 u20 20),Z1384,Z1384⟩,⟨Z2182,Z5493,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R (R Z7100 u71 71) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z696,Z4016,Z696,Z696⟩,⟨(R u29 Z1509 29),Z4908,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),Z5701,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7511 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3216,Z7543,(R u1 Z12 1)⟩,⟨Z830,Z4062,Z830,Z830⟩,⟨(R u93 (R u79 Z1595 79) 93),Z4957,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2383 45),Z5841,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z173,Z3455,Z7696,Z173⟩,⟨Z1042,Z4315,Z1042,Z1042⟩,⟨Z1834,Z5092,Z1834,Z1834⟩,⟨(R u113 Z2549 113),(R Z6757 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3649,(R Z7828 u108 108),(R u16 Z364 16)⟩,⟨(R u93 Z1281 93),Z4675,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2031 39),(R Z5345 u20 20),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2768,(R Z6952 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z546,Z3847,Z546,Z546⟩,⟨(R u32 Z1414 32),Z4819,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z5531,Z2232,Z2232⟩,⟨(R u124 Z2988 124),(R (R Z7152 u71 71) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3291 124),Z7596,(R u65 Z34 65)⟩,⟨Z920,Z4096,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4981,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2451 16),Z6081,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3530,Z7733,(R u1 Z195 1)⟩,⟨Z1102,Z4403,Z1102,Z1102⟩,⟨Z1867,Z5115,Z1867,Z1867⟩,⟨(R u49 Z2589 49),Z6829,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3710,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1329,(R Z4735 u20 20),Z1329,Z1329⟩,⟨(R u120 Z2076 120),Z5418,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2809 u56 56),(R Z6980 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z574,Z3880,Z574,Z574⟩,⟨(R u29 Z1471 29),Z4843,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2257,Z5597,Z2257,Z2257⟩,⟨(R u124 Z3026 124),Z7259,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R Z7640 u88 88),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z4135,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1761,Z5015,Z1761,Z1761⟩,⟨(R u49 Z2494 49),(R Z6489 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z276,Z3570,Z7754,Z276⟩,⟨(R Z1142 u88 88),Z4494,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1947,Z5151,Z1947,Z1947⟩,⟨(R (R Z2651 u20 20) u56 56),Z6850,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z489,Z3737,Z489,Z489⟩,⟨Z1358,Z4756,Z1358,Z1358⟩,⟨Z2150,Z5448,Z2150,Z2150⟩,⟨(R u120 Z2880 120),Z7008,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z605,Z3980,Z605,Z605⟩,⟨(R u93 Z1493 93),Z4884,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z5674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),Z7361,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3378,(R Z7666 u88 88),(R u1 Z104 1)⟩,⟨Z1017,Z4188,Z1017,Z1017⟩,⟨Z1818,Z5049,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z6684,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3613,Z7789,Z296⟩,⟨Z1172,Z4599,Z1172,Z1172⟩,⟨Z1973,Z5185,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6877,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z3794,Z508,Z508⟩,⟨Z1391,(R Z4797 u20 20),Z1391,Z1391⟩,⟨(R Z2186 u108 108),Z5501,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2946,(R (R Z7116 u71 71) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4026,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z4914,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z5772,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7518,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3235,(R Z7547 u108 108),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4070,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1617 32),Z4964,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u45 Z2394 45),Z5852,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z179,Z3489,Z7704,Z179⟩,⟨(R u29 Z1057 29),Z4343,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,Z5097,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R Z6772 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3674,Z7835,(R u16 Z370 16)⟩,⟨(R u93 Z1293 93),Z4691,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2037 39),(R Z5358 u20 20),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2773 120),(R Z6959 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u79 Z551 79),Z3856,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4825,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z5554,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2992,(R Z7169 u71 71),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z3298 120),(R Z7605 u108 108),(R u1 Z38 1)⟩,⟨Z924,Z4102,Z924,Z924⟩,⟨Z1723,Z4986,Z1723,Z1723⟩,⟨Z2456,(R Z6187 u88 88),Z2456,Z2456⟩⟩,⟨⟨(R (R Z244 u71 71) u77 77),Z3536,Z7738,(R (R Z244 u71 71) u77 77)⟩,⟨Z1111,Z4435,Z1111,Z1111⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5121,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z6838,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3716,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1341,Z4739,Z1341,Z1341⟩,⟨(R u45 Z2089 45),Z5425,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2820 120),Z6986,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z578 16),Z3884,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1475 29),Z4859,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2267 u60 60),Z5619,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3031 124),(R Z7275 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3335,(R Z7644 u88 88),(R u65 Z70 65)⟩,⟨Z968,Z4151,Z968,Z968⟩,⟨(R u39 Z1770 39),Z5022,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2499 49),Z6532,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z283,Z3578,Z7765,Z283⟩,⟨Z1146,Z4511,Z1146,Z1146⟩,⟨Z1951,Z5158,Z1951,Z1951⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6854,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z496,Z3756,Z496,Z496⟩,⟨Z1364,Z4762,Z1364,Z1364⟩,⟨Z2157,Z5464,Z2157,Z2157⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7017 u108 108),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z3999,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z4892,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u109 Z2319 109),Z5687,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7382 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R Z7672 u88 88) u108 108),(R u65 Z128 65)⟩,⟨Z1024,(R Z4260 u20 20),Z1024,Z1024⟩,⟨Z1822,(R Z5074 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2521 113),Z6717,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3619,(R Z7797 u108 108),(R u39 Z310 39)⟩,⟨(R Z1196 u88 88),Z4616,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1983 39),(R Z5314 u20 20),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2731,(R Z6892 u71 71),Z2731,Z2731⟩⟩,⟨⟨Z512,Z3800,Z512,Z512⟩,⟨Z1400,Z4801,Z1400,Z1400⟩,⟨Z2197,Z5512,Z2197,Z2197⟩,⟨(R Z2967 u60 60),(R Z7127 u71 71),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80),Z4031,(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z771 u71 71) u77 77) 79) u80 80)⟩,⟨(R Z1552 u96 96),Z4920,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2339 45),Z5781,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3179,(R Z7524 u108 108),Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,(R (R Z7571 u88 88) u108 108),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4075,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 (R u16 Z1626 16) 32),Z4969,(R u32 (R u16 Z1626 16) 32),(R u32 (R u16 Z1626 16) 32)⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5868,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z186,Z3498,(R Z7714 u108 108),Z186⟩,⟨(R u93 Z1077 93),Z4362,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,Z5103,Z1851,Z1851⟩,⟨(R u113 Z2558 113),(R Z6799 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,Z3680,Z7848,Z392⟩,⟨Z1310,Z4704,Z1310,Z1310⟩,⟨(R Z2056 u56 56),(R Z5377 u20 20),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2777,Z6970,Z2777,Z2777⟩⟩,⟨⟨Z562,Z3868,Z562,Z562⟩,⟨(R u124 Z1448 124),Z4831,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2243,Z5571,Z2243,Z2243⟩,⟨Z3015,(R Z7228 u88 88),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R u120 Z3307 120) 124),(R Z7617 u108 108),(R u1 Z42 1)⟩,⟨Z931,Z4115,Z931,Z931⟩,⟨Z1737,Z4993,Z1737,Z1737⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6451 u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z261,Z3545,Z7742,Z261⟩,⟨Z1118,Z4464,Z1118,Z1118⟩,⟨(R Z1920 u103 103),Z5129,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2613 113),Z6842,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,Z3724,Z472,Z472⟩,⟨Z1348,Z4745,Z1348,Z1348⟩,⟨Z2107,Z5434,Z2107,Z2107⟩,⟨(R u120 Z2867 120),Z6992,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u16 Z582 16),Z3902,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1483 29),Z4866,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2301 45),Z5637,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3035 124),Z7291,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R Z7652 u88 88),(R u1 Z90 1)⟩,⟨Z979,Z4163,Z979,Z979⟩,⟨Z1799,Z5028,Z1799,Z1799⟩,⟨(R u113 Z2508 113),(R Z6541 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3585,(R Z7776 u108 108),Z287⟩,⟨Z1151,Z4568,Z1151,Z1151⟩,⟨Z1960,Z5164,Z1960,Z1960⟩,⟨(R u120 Z2666 120),(R Z6863 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z500,Z3762,Z500,Z500⟩,⟨Z1380,(R Z4784 u20 20),Z1380,Z1380⟩,⟨Z2170,Z5479,Z2170,Z2170⟩,⟨Z2893,Z7029,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4010,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),Z4903,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2325 109),Z5693,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7493,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨Z159,Z3424,(R Z7683 u88 88),Z159⟩,⟨Z1031,(R Z4290 u20 20),Z1031,Z1031⟩,⟨Z1826,(R Z5079 u20 20),Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z6722,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3635,Z7810,Z354⟩,⟨(R u32 Z1203 32),Z4652,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u39 Z1990 39),(R Z5322 u20 20),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2751,(R Z6900 u71 71),Z2751,Z2751⟩⟩,⟨⟨Z536,Z3814,Z536,Z536⟩,⟨Z1405,Z4807,Z1405,Z1405⟩,⟨Z2209,Z5519,Z2209,Z2209⟩,⟨(R u124 Z2976 124),(R Z7136 u71 71),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u79 (R (R Z776 u71 71) u77 77) 79),Z4044,(R u79 (R (R Z776 u71 71) u77 77) 79),(R u79 (R (R Z776 u71 71) u77 77) 79)⟩,⟨(R u29 Z1564 29),(R Z4942 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),Z5797,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,(R Z7532 u108 108),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3208,Z7540,(R u1 Z7 1)⟩,⟨(R u16 Z795 16),Z4051,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1592 93),Z4953,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2364 109),Z5810,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3451,(R Z7690 u108 108),(R Z166 u20 20)⟩,⟨Z1039,(R Z4308 u20 20),Z1039,Z1039⟩,⟨Z1831,Z5088,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z6748,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3644,(R Z7822 u108 108),Z360⟩,⟨Z1254,Z4671,Z1254,Z1254⟩,⟨(R u39 Z2001 39),(R Z5334 u20 20),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2762 120),Z6949,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u79 Z543 79),Z3830,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1410,Z4814,Z1410,Z1410⟩,⟨Z2215,Z5526,Z2215,Z2215⟩,⟨(R u124 Z2985 124),(R (R Z7145 u71 71) u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u32 Z3268 32),Z7588,(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z4087,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4977,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2440,(R Z6004 u108 108),Z2440,Z2440⟩⟩,⟨⟨Z191,Z3521,Z7729,Z191⟩,⟨Z1096,Z4400,Z1096,Z1096⟩,⟨Z1863,Z5110,Z1863,Z1863⟩,⟨(R u49 Z2579 49),(R (R Z6822 u88 88) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3706,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1323,Z4731,Z1323,Z1323⟩,⟨(R u120 Z2072 120),(R Z5410 u20 20),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u39 Z2801 39),(R (R Z6975 u88 88) u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u16 Z570 16),Z3877,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1459 124),Z4839,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2251,Z5580,Z2251,Z2251⟩,⟨(R Z3022 u60 60),(R Z7250 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R Z7635 u88 88),(R u65 Z63 65)⟩,⟨Z953,(R Z4126 u20 20),Z953,Z953⟩,⟨Z1756,Z5001,Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R Z6477 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z268,Z3566,(R Z7751 u108 108),Z268⟩,⟨Z1138,Z4480,Z1138,Z1138⟩,⟨Z1943,Z5137,Z1943,Z1943⟩,⟨Z2628,Z6847,Z2628,Z2628⟩⟩,⟨⟨Z483,Z3732,Z483,Z483⟩,⟨Z1355,Z4753,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5442,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2874 120),(R Z7002 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,⟨(R u93 Z1489 93),Z4874,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),Z5652,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3083 124),Z7352,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3372,(R Z7659 u88 88),(R u1 Z101 1)⟩,⟨Z985,Z4183,Z985,Z985⟩,⟨(R Z1814 u103 103),Z5042,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),(R Z6576 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3594,Z7782,Z293⟩,⟨Z1161,Z4588,Z1161,Z1161⟩,⟨Z1969,Z5178,Z1969,Z1969⟩,⟨(R u124 Z2674 124),(R Z6868 u108 108),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z505,Z3769,Z505,Z505⟩,⟨Z1385,(R Z4792 u20 20),Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z5494,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2928 113),(R Z7106 u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z714,Z4023,Z714,Z714⟩,⟨(R u29 Z1510 29),Z4909,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),Z5707,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7512,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3232,Z7544,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4063,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1611 32),Z4959,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5842,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z175,Z3456,Z7697,Z175⟩,⟨(R u29 Z1044 29),Z4318,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z5093,Z1835,Z1835⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,Z3651,(R Z7829 u108 108),Z365⟩,⟨(R u93 Z1286 93),Z4676,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2032 39),(R Z5347 u20 20),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2769,Z6953,Z2769,Z2769⟩⟩,⟨⟨Z547,Z3850,Z547,Z547⟩,⟨Z1416,Z4820,Z1416,Z1416⟩,⟨Z2233,Z5542,Z2233,Z2233⟩,⟨Z2989,(R (R Z7154 u71 71) u108 108),Z2989,Z2989⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z3292 120),(R Z7598 u108 108),Z35⟩,⟨Z921,Z4099,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4982,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2453 16),(R Z6149 u71 71),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u1 Z206 1),Z3531,(R Z7734 u108 108),(R u1 Z206 1)⟩,⟨Z1105,Z4415,Z1105,Z1105⟩,⟨(R Z1868 u108 108),Z5117,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3712,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1330,Z4736,Z1330,Z1330⟩,⟨(R Z2078 u103 103),Z5419,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2815 120),(R Z6981 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z575,Z3881,Z575,Z575⟩,⟨(R u29 Z1472 29),Z4844,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2260,Z5612,Z2260,Z2260⟩,⟨(R u124 Z3028 124),Z7271,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,(R Z7641 u88 88),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z4138,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1762,Z5016,Z1762,Z1762⟩,⟨(R u49 Z2496 49),Z6509,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z277,Z3572,Z7758,Z277⟩,⟨(R Z1143 u88 88),Z4495,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1948,Z5152,Z1948,Z1948⟩,⟨(R (R Z2652 u20 20) u60 60),Z6851,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z491,Z3738,Z491,Z491⟩,⟨Z1359,Z4758,Z1359,Z1359⟩,⟨Z2151,Z5449,Z2151,Z2151⟩,⟨(R u120 Z2883 120),Z7011,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z612 u80 80),(R Z3986 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1497 93),Z4887,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z5675,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3091 124),(R Z7363 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,(R (R Z7667 u88 88) u108 108),(R u65 Z116 65)⟩,⟨Z1018,(R Z4254 u20 20),Z1018,Z1018⟩,⟨Z1819,Z5050,Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z6685,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z297,Z3614,Z7790,Z297⟩,⟨Z1187,Z4600,Z1187,Z1187⟩,⟨Z1974,Z5186,Z1974,Z1974⟩,⟨(R u113 Z2714 113),Z6880,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z3795,Z509,Z509⟩,⟨Z1394,(R Z4798 u20 20),Z1394,Z1394⟩,⟨Z2187,Z5502,Z2187,Z2187⟩,⟨Z2953,(R (R Z7117 u71 71) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4027,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z4915,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z5774,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7521,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R Z7551 u108 108),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4071,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 (R u16 Z1623 16) 32),Z4965,(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5855,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z181,Z3491,(R Z7705 u108 108),Z181⟩,⟨Z1065,Z4347,Z1065,Z1065⟩,⟨Z1847,Z5100,Z1847,Z1847⟩,⟨(R u113 Z2555 113),Z6778,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3675,Z7844,(R u16 Z371 16)⟩,⟨Z1304,Z4692,Z1304,Z1304⟩,⟨(R u39 Z2039 39),(R Z5362 u20 20),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2774 120),Z6962,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3857,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1441,Z4826,Z1441,Z1441⟩,⟨(R Z2238 u108 108),Z5557,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,(R Z7181 u108 108),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 (R u120 Z3301 120) 124),Z7611,(R u1 Z39 1)⟩,⟨Z926,Z4103,Z926,Z926⟩,⟨Z1733,Z4989,Z1733,Z1733⟩,⟨Z2469,(R Z6353 u88 88),Z2469,Z2469⟩⟩,⟨⟨Z247,Z3538,Z7739,Z247⟩,⟨Z1114,Z4447,Z1114,Z1114⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5122,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2604 113),Z6839,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,⟨Z1343,Z4741,Z1343,Z1343⟩,⟨(R u45 Z2090 45),Z5426,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2822 120),Z6987,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z579,Z3885,Z579,Z579⟩,⟨(R u29 Z1477 29),Z4861,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2268 u60 60),Z5620,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3032 124),(R Z7277 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3337,(R (R Z7645 u88 88) u108 108),(R u65 Z71 65)⟩,⟨Z969,Z4152,Z969,Z969⟩,⟨(R u39 Z1782 39),Z5023,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2505 49),Z6533,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z284,Z3579,(R Z7769 u108 108),Z284⟩,⟨(R Z1147 u88 88),Z4556,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1954,Z5159,Z1954,Z1954⟩,⟨(R u120 Z2660 120),Z6855,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z497,Z3758,Z497,Z497⟩,⟨Z1368,Z4763,Z1368,Z1368⟩,⟨Z2158,Z5468,Z2158,Z2158⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7021 u108 108),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4000,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z4893,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u109 Z2320 109),Z5688,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3100 124),Z7390,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R Z7677 u88 88),(R u65 Z129 65)⟩,⟨Z1025,(R Z4266 u20 20),Z1025,Z1025⟩,⟨Z1823,(R Z5075 u20 20),Z1823,Z1823⟩,⟨Z2522,Z6718,Z2522,Z2522⟩⟩,⟨⟨(R u39 Z319 39),Z3620,(R Z7801 u108 108),(R u39 Z319 39)⟩,⟨(R (R Z1197 u71 71) u88 88),Z4619,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u39 Z1984 39),(R Z5317 u20 20),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,(R (R Z6894 u71 71) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z522,Z3810,Z522,Z522⟩,⟨Z1401,Z4803,Z1401,Z1401⟩,⟨Z2198,Z5514,Z2198,Z2198⟩,⟨(R Z2970 u60 60),(R Z7128 u71 71),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80),Z4032,(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80),(R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80)⟩,⟨(R u32 (R u29 Z1554 29) 32),(R Z4937 u20 20),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u109 Z2356 109),Z5782,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3180,Z7525,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3260,(R Z7576 u88 88),(R u65 Z26 65)⟩,⟨Z883,Z4082,Z883,Z883⟩,⟨(R u32 Z1628 32),Z4970,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z187,Z3501,(R Z7717 u108 108),Z187⟩,⟨(R u93 Z1082 93),Z4367,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5105,Z1854,Z1854⟩,⟨Z2575,Z6805,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3682,(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1315,Z4706,Z1315,Z1315⟩,⟨(R u120 Z2068 120),(R Z5385 u20 20),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2778,(R Z6971 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨(R u124 Z1449 124),Z4832,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2244,Z5572,Z2244,Z2244⟩,⟨Z3017,(R Z7237 u88 88),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z7625,(R u1 Z43 1)⟩,⟨Z932,Z4116,Z932,Z932⟩,⟨Z1749,Z4995,Z1749,Z1749⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6453 u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z262,Z3547,Z7747,Z262⟩,⟨Z1119,Z4467,Z1119,Z1119⟩,⟨Z1924,Z5131,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z6843,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z3725,Z475,Z475⟩,⟨Z1349,Z4746,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z5436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2868 120),(R Z6994 u108 108),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u16 Z583 16),Z3955,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1484 93),Z4867,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z5638,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3044,Z7312,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R (R Z7653 u88 88) u108 108),(R u1 Z91 1)⟩,⟨Z980,Z4164,Z980,Z980⟩,⟨Z1801,Z5036,Z1801,Z1801⟩,⟨(R u113 Z2509 113),(R Z6544 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z288,Z3586,(R Z7777 u108 108),Z288⟩,⟨Z1154,Z4571,Z1154,Z1154⟩,⟨Z1962,Z5172,Z1962,Z1962⟩,⟨(R u124 Z2669 124),(R Z6864 u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z501,Z3763,Z501,Z501⟩,⟨Z1381,(R Z4785 u20 20),Z1381,Z1381⟩,⟨Z2171,Z5480,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z7030,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4011,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1506 29),(R Z4905 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5696,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7503 u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3427,(R Z7684 u88 88),(R Z162 u20 20)⟩,⟨Z1035,(R Z4292 u20 20),Z1035,Z1035⟩,⟨Z1827,(R Z5081 u20 20),Z1827,Z1827⟩,⟨(R u49 Z2526 49),(R Z6724 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3637,Z7814,(R u16 Z355 16)⟩,⟨Z1204,Z4655,Z1204,Z1204⟩,⟨(R u39 Z1995 39),(R Z5328 u20 20),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2754,Z6903,Z2754,Z2754⟩⟩,⟨⟨(R Z537 u15 15),Z3816,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1406,Z4808,Z1406,Z1406⟩,⟨Z2210,Z5520,Z2210,Z2210⟩,⟨Z2978,(R Z7137 u71 71),Z2978,Z2978⟩⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4046,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,⟨(R u29 Z1566 29),(R Z4946 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,Z7533,Z3195,Z3195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3209,Z7541,(R u1 Z9 1)⟩,⟨(R u32 (R u16 Z796 16) 32),Z4052,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z4954,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u109 Z2365 109),Z5816,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3452,Z7691,(R Z167 u20 20)⟩,⟨(R Z1040 u88 88),(R Z4310 u20 20),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z5089,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z6753,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3645,(R Z7825 u108 108),(R u16 Z361 16)⟩,⟨(R u29 Z1255 29),Z4672,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2003 39),(R Z5335 u20 20),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2763 120),Z6950,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u79 Z544 79),Z3839,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1411,Z4816,Z1411,Z1411⟩,⟨Z2229,Z5527,Z2229,Z2229⟩,⟨(R u124 Z2986 124),(R Z7146 u71 71),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z3274 32),(R Z7590 u108 108),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),Z4088,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2442 16),(R Z6076 u108 108),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z192,Z3527,Z7731,Z192⟩,⟨Z1098,Z4401,Z1098,Z1098⟩,⟨(R Z1865 u108 108),Z5113,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2587 49),(R Z6823 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3707,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z4732,Z1327,Z1327⟩,⟨(R u120 Z2073 120),(R Z5411 u20 20),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u39 Z2804 39),(R Z6976 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u16 Z572 16),Z3878,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R Z1460 u96 96),Z4840,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2253,Z5586,Z2253,Z2253⟩,⟨(R Z3023 u60 60),Z7251,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3323,(R (R Z7636 u88 88) u108 108),(R u65 Z64 65)⟩,⟨Z954,Z4130,Z954,Z954⟩,⟨Z1759,Z5012,Z1759,Z1759⟩,⟨(R u49 Z2492 49),(R Z6481 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z270,Z3568,(R Z7752 u108 108),Z270⟩,⟨Z1139,Z4487,Z1139,Z1139⟩,⟨Z1945,Z5148,Z1945,Z1945⟩,⟨(R (R Z2649 u56 56) u60 60),Z6848,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z486,Z3733,Z486,Z486⟩,⟨Z1356,Z4754,Z1356,Z1356⟩,⟨Z2133,Z5445,Z2133,Z2133⟩,⟨(R u120 Z2877 120),Z7003,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z594,Z3978,Z594,Z594⟩,⟨(R u93 Z1490 93),Z4875,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5667,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3085 124),Z7353,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3373,(R (R Z7660 u88 88) u108 108),(R u1 Z102 1)⟩,⟨Z986,Z4184,Z986,Z986⟩,⟨Z1815,Z5045,Z1815,Z1815⟩,⟨(R u113 Z2514 113),Z6605,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z294,Z3595,Z7784,Z294⟩,⟨Z1167,Z4595,Z1167,Z1167⟩,⟨Z1971,Z5181,Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6873,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z3773,Z506,Z506⟩,⟨Z1386,(R Z4793 u20 20),Z1386,Z1386⟩,⟨(R Z2184 u108 108),Z5497,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7109 u71 71) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z715,Z4024,Z715,Z715⟩,⟨(R u93 Z1531 93),Z4911,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z5756,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7513,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3233,Z7545,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4066,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z4960,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u45 Z2385 45),Z5845,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z176,Z3458,(R Z7698 u108 108),Z176⟩,⟨(R u29 Z1051 29),Z4319,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1836,Z5095,Z1836,Z1836⟩,⟨(R u113 Z2552 113),Z6760,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3671,(R Z7831 u108 108),(R u16 Z367 16)⟩,⟨(R u93 Z1287 93),Z4687,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2034 39),(R Z5350 u20 20),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2771 120),Z6954,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z548,Z3854,Z548,Z548⟩,⟨(R u32 Z1419 32),Z4821,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z5546,Z2235,Z2235⟩,⟨Z2990,(R (R Z7157 u71 71) u108 108),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 (R u120 Z3295 120) 124),Z7599,(R u1 Z36 1)⟩,⟨Z922,Z4100,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4984,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u16 Z2454 16),(R Z6165 u71 71),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u65 Z226 65),Z3533,Z7735,(R u65 Z226 65)⟩,⟨Z1107,Z4419,Z1107,Z1107⟩,⟨(R Z1869 u108 108),Z5118,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2591 49),(R Z6832 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3713,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1335,Z4737,Z1335,Z1335⟩,⟨Z2083,Z5422,Z2083,Z2083⟩,⟨(R u120 Z2817 120),Z6982,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u16 Z576 16),Z3882,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1473 29),Z4847,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2263 u60 60),Z5616,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3029 124),(R Z7272 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R Z7642 u88 88),(R u65 Z68 65)⟩,⟨Z962,Z4142,Z962,Z962⟩,⟨Z1763,Z5019,Z1763,Z1763⟩,⟨(R u49 Z2497 49),Z6513,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z281,Z3574,Z7761,Z281⟩,⟨(R Z1144 u88 88),Z4507,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1949,Z5155,Z1949,Z1949⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6852,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z492,Z3739,Z492,Z492⟩,⟨Z1360,Z4759,Z1360,Z1360⟩,⟨Z2152,Z5452,Z2152,Z2152⟩,⟨(R u120 Z2887 120),Z7015,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z3991,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z4888,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2316 109),Z5678,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3093 124),Z7364,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3385,(R (R Z7668 u88 88) u108 108),(R u65 Z117 65)⟩,⟨Z1019,(R Z4256 u20 20),Z1019,Z1019⟩,⟨Z1820,Z5056,Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z6705,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3615,Z7793,Z298⟩,⟨Z1192,Z4603,Z1192,Z1192⟩,⟨Z1975,Z5192,Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6882,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,Z3797,Z510,Z510⟩,⟨Z1395,Z4799,Z1395,Z1395⟩,⟨(R Z2188 u108 108),Z5508,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2964,(R Z7118 u71 71),Z2964,Z2964⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4028,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z4916,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z5777,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z7522,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3242,Z7559,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4072,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1624 32),Z4966,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u109 Z2409 109),Z5856,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z184,Z3495,Z7711,Z184⟩,⟨(R u93 Z1070 93),Z4350,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5101,Z1848,Z1848⟩,⟨(R u113 Z2556 113),Z6797,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z372,Z3677,Z7846,Z372⟩,⟨Z1307,Z4702,Z1307,Z1307⟩,⟨Z2041,(R Z5375 u20 20),Z2041,Z2041⟩,⟨(R u120 Z2775 120),(R Z6964 u108 108),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1442,Z4828,Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z5566,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,Z7207,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3302 124),(R Z7612 u108 108),(R u1 Z40 1)⟩,⟨Z927,Z4104,Z927,Z927⟩,⟨Z1735,Z4990,Z1735,Z1735⟩,⟨Z2475,Z6372,Z2475,Z2475⟩⟩,⟨⟨Z256,Z3540,Z7740,Z256⟩,⟨Z1116,Z4450,Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5126,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6840,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z465,Z3719,Z465,Z465⟩,⟨Z1344,Z4742,Z1344,Z1344⟩,⟨(R u45 Z2095 45),Z5430,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2831,Z6988,Z2831,Z2831⟩⟩,⟨⟨Z580,Z3886,Z580,Z580⟩,⟨(R u29 Z1478 29),Z4862,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2297 45),Z5624,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z7279,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨Z88,Z3339,(R Z7646 u88 88),Z88⟩,⟨Z970,Z4155,Z970,Z970⟩,⟨(R u39 Z1783 39),Z5024,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2506 113),Z6535,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3581,Z7770,Z285⟩,⟨Z1148,Z4563,Z1148,Z1148⟩,⟨Z1956,Z5160,Z1956,Z1956⟩,⟨(R u124 Z2663 124),(R Z6856 u108 108),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z498,Z3759,Z498,Z498⟩,⟨Z1369,Z4766,Z1369,Z1369⟩,⟨Z2159,Z5474,Z2159,Z2159⟩,⟨(R u120 (R Z2891 u88 88) 120),Z7022,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4002,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z4896,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u109 Z2322 109),Z5691,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7394,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R Z7680 u88 88),(R u65 Z130 65)⟩,⟨Z1029,(R Z4278 u20 20),Z1029,Z1029⟩,⟨Z1824,(R Z5076 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2523 49),(R Z6719 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3632,(R Z7802 u108 108),(R Z321 u15 15)⟩,⟨(R (R Z1198 u71 71) u88 88),Z4620,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u39 Z1987 39),(R Z5318 u20 20),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2742,(R Z6895 u71 71),Z2742,Z2742⟩⟩,⟨⟨(R Z533 u15 15),Z3811,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1403,Z4804,Z1403,Z1403⟩,⟨Z2199,Z5515,Z2199,Z2199⟩,⟨(R u124 Z2973 124),(R (R Z7130 u71 71) u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4042,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u32 (R u29 Z1555 29) 32),(R Z4939 u20 20),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u109 Z2357 109),Z5788,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3181,Z7530,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,(R Z7577 u88 88),(R u65 Z27 65)⟩,⟨Z900,Z4083,Z900,Z900⟩,⟨Z1659,Z4972,Z1659,Z1659⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5996,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z188,Z3503,Z7719,Z188⟩,⟨(R u93 Z1083 93),Z4368,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1856,Z5106,Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z6817,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3684,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨Z1316,Z4707,Z1316,Z1316⟩,⟨Z2069,(R Z5389 u20 20),Z2069,Z2069⟩,⟨Z2780,(R Z6972 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z566 16),Z3874,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1453,Z4833,Z1453,Z1453⟩,⟨Z2246,Z5575,Z2246,Z2246⟩,⟨Z3018,(R Z7241 u108 108),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z7629,(R u1 Z44 1)⟩,⟨Z933,Z4118,Z933,Z933⟩,⟨Z1750,Z4996,Z1750,Z1750⟩,⟨(R Z2485 u80 80),(R Z6455 u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z263,Z3550,(R Z7748 u108 108),Z263⟩,⟨Z1121,Z4468,Z1121,Z1121⟩,⟨Z1936,Z5132,Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6844,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,Z3726,Z476,Z476⟩,⟨Z1350,Z4749,Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z5437,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2869 120),Z6995,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u16 Z584 16),Z3973,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1485 93),Z4869,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),Z5642,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3051,Z7319,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z7654 u88 88),(R u1 Z92 1)⟩,⟨Z981,Z4167,Z981,Z981⟩,⟨Z1811,Z5037,Z1811,Z1811⟩,⟨(R u113 Z2510 113),Z6565,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z289,Z3589,(R Z7778 u108 108),Z289⟩,⟨Z1155,Z4572,Z1155,Z1155⟩,⟨Z1963,Z5173,Z1963,Z1963⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6865 u108 108),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z502,Z3764,Z502,Z502⟩,⟨Z1382,(R Z4786 u20 20),Z1382,Z1382⟩,⟨Z2179,Z5488,Z2179,Z2179⟩,⟨Z2916,(R Z7067 u71 71),Z2916,Z2916⟩⟩,⟨⟨Z671,Z4012,Z671,Z671⟩,⟨(R u29 Z1507 29),Z4906,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,Z5697,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7504 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z163,Z3430,(R Z7687 u88 88),Z163⟩,⟨(R Z1036 u88 88),(R Z4294 u20 20),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,(R Z5082 u20 20),Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z6726,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3639,Z7816,Z356⟩,⟨(R u32 Z1209 32),Z4656,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u39 Z1996 39),(R Z5330 u20 20),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2755 u56 56),(R Z6905 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u79 Z539 79),Z3817,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1407,Z4811,Z1407,Z1407⟩,⟨Z2211,Z5522,Z2211,Z2211⟩,⟨Z2979,(R (R Z7138 u71 71) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4047,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u29 Z1568 29),(R Z4947 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2361 109),Z5801,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3205,Z7534,Z3205,Z3205⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34580 ok34580)
