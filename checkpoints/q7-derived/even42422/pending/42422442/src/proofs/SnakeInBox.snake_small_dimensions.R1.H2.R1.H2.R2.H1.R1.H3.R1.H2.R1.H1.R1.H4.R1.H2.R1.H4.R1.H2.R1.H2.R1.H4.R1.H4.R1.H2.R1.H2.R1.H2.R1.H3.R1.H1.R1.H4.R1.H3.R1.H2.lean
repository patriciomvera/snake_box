import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s16799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885491776) (lf 57349) (lf 57349)) (node (lf 105015240155303) (lf 8560181064089500958776) (lf 105015240155303) (lf 105015240155303)) (lf 6510338079) (lf 3260743)) (node (node (lf 42333143965709) (lf 1130531059349127182) (lf 42333143965709) (lf 42333143965709)) (lf 65424633159703) (lf 7584161865) (lf 13086916624)) (node (node (lf 10671546503) (lf 1130517868967493702) (lf 10671546503) (lf 10671546503)) (lf 8523358271) (lf 141303419363505) (lf 864785690750451728)) (node (node (lf 3691372583) (lf 9445777875628221857800) (lf 3691372583) (lf 3691372583)) (lf 44535388872717) (lf 9445881521099197104318) (lf 819742000042917918))) (node (node (node (lf 7158066364012550996100) (lf 139646433230920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362477615) (lf 9076861061328427384936) (lf 4362477615) (lf 4362477615)) (lf 1925349) (lf 3514795)) (node (node (lf 9961376916589078724614) (lf 828752499644497956) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 9076653869361651925142) (lf 132507057823949) (lf 13087522846)) (node (node (lf 253979) (lf 1130538761970434152) (lf 253979) (lf 253979)) (lf 1581121) (lf 7986913395) (lf 12214255632)) (node (node (lf 3825524745) (lf 7674593222366639472676) (lf 3825524745) (lf 3825524745)) (lf 16040730767) (lf 3260675) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 1130480481410842632) (lf 13221666949) (lf 13221666949)) (lf 106114751783085) (lf 7852630117) (lf 3309935)) (node (node (lf 1140973577) (lf 1130534359494672422) (lf 1140973577) (lf 1140973577)) (lf 12953526453) (lf 140203907735727) (lf 139651063988296)) (node (node (lf 999886538786652302) (lf 6493992579054663139336) (lf 999886538786652302) (lf 999886538786652302)) (lf 1614019) (lf 16577880247) (lf 17046683664)) (node (node (lf 3154485291) (lf 9076861023945032040484) (lf 3154485291) (lf 3154485291)) (lf 62127843385361) (lf 3408159) (lf 95663149350958))) (node (node (node (lf 10134610055) (lf 1130481581190922252) (lf 10134610055) (lf 10134610055)) (lf 31339638464533) (lf 7047274535) (lf 3219847)) (node (node (lf 14161207443) (lf 1130517868027969592) (lf 14161207443) (lf 14161207443)) (lf 2056363) (lf 62129722695761) (lf 17047249022)) (node (node (lf 319523) (lf 7231952413996934955016) (lf 319523) (lf 319523)) (lf 126457193447558) (lf 17248886969) (lf 10469670940)) (node (node (lf 103915728511117) (lf 8707691961886615994416) (lf 103915728511117) (lf 103915728511117)) (lf 2056413) (lf 3391803) (lf 1080962874132398132)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885606464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403519221903) (lf 8560226106682844512324) (lf 131403519221903) (lf 131403519221903)) (lf 2089183) (lf 3490125)) (node (node (lf 95118293049483) (lf 1130500273425743892) (lf 95118293049483) (lf 95118293049483)) (lf 93696104703966975552176150) (lf 131957033582820) (lf 139651063988240)) (node (node (lf 819742003734659206) (lf 1130537660177088582) (lf 819742003734659206) (lf 819742003734659206)) (lf 8523341871) (lf 132507057856689) (lf 864786790262095888)) (node (node (lf 819750800901554310) (lf 8707800028486463782924) (lf 819750800901554310) (lf 819750800901554310)) (lf 114912724033677) (lf 70927023743041) (lf 10603790366))) (node (node (node (lf 2483101701) (lf 13690896460) (lf 2483101701) (lf 2483101701)) (lf 62126769446959) (lf 1990887) (lf 3342691)) (node (node (lf 96217938911371) (lf 1153059504323035172) (lf 96217938911371) (lf 96217938911371)) (lf 1515577) (lf 1080994218402152620) (lf 878301994572759086)) (node (node (lf 1269899) (lf 1108015261108060268) (lf 1269899) (lf 1269899)) (lf 96718788228421268288241712) (lf 2007157) (lf 1080969471201902608)) (node (node (lf 3288637449) (lf 8560081973902582349860) (lf 3288637449) (lf 3288637449)) (lf 1071971074081079438) (lf 3178761) (lf 131952938975276))) (node (node (node (lf 1543577607) (lf 1130494775062216712) (lf 1543577607) (lf 1543577607)) (lf 1080969475564880044) (lf 15906709733) (lf 3457393)) (node (node (lf 44531361882121) (lf 1130504673351368752) (lf 44531361882121) (lf 44531361882121)) (lf 516147) (lf 17114718383) (lf 13691805772)) (node (node (lf 2080612369) (lf 6494001586253917896712) (lf 2080612369) (lf 2080612369)) (lf 46734412161093) (lf 1144050111280365750) (lf 94568469331996)) (node (node (lf 11745452171) (lf 9445525690541763067942) (lf 11745452171) (lf 11745452171)) (lf 16107839692) (lf 3260711) (lf 11677728814))) (node (node (node (lf 13355901063) (lf 1130511268005314572) (lf 13355901063) (lf 13355901063)) (lf 101716973625493) (lf 16040927463) (lf 3408255)) (node (node (lf 12147925139) (lf 1130534360702631992) (lf 12147925139) (lf 12147925139)) (lf 4362575925) (lf 70926084153393) (lf 918820090991050768)) (node (node (lf 1466531) (lf 9445561702846107680776) (lf 1466531) (lf 1466531)) (lf 44535120453641) (lf 1040507) (lf 131951865233436)) (node (node (lf 8707709976289488486540) (lf 7674737344151785357360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1728715) (lf 3350935) (lf 139650057355316)))) (node (node (node (node (lf 1597573) (lf 1144019866924875840) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651750) (lf 8560226107782356140102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12987084341976450695248) (lf 3391829)) (node (node (lf 112711552966797) (lf 1130533258775068692) (lf 112711552966797) (lf 112711552966797)) (lf 105015777091751) (lf 9224444023324234301610) (lf 107212853477404)) (node (node (lf 1237129) (lf 1130533262801600592) (lf 1237129) (lf 1237129)) (lf 12953575583) (lf 141303419314385) (lf 819754091852234768)) (node (node (lf 8486322024707295297670) (lf 8560081961807954444302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898132620) (lf 17249067249) (lf 10603986974))) (node (node (node (lf 4630814725) (lf 139651667968076) (lf 4630814725) (lf 4630814725)) (lf 7583703085) (lf 1925315) (lf 3309929)) (node (node (lf 10671480967) (lf 828753599156125734) (lf 10671480967) (lf 10671480967)) (lf 4362543157) (lf 1957999) (lf 107215269199936)) (node (node (lf 990878240020267148) (lf 1130538762775740532) (lf 990878240020267148) (lf 990878240020267148)) (lf 869299194305118384) (lf 16443547829) (lf 589840)) (node (node (lf 7046733833) (lf 7674728330355460833316) (lf 7046733833) (lf 7046733833)) (lf 1712209) (lf 3244301) (lf 7084369475098456277038))) (node (node (node (lf 2617368583) (lf 1130512367248523272) (lf 2617368583) (lf 2617368583)) (lf 131954281685164) (lf 16443547845) (lf 3277173)) (node (node (lf 5435957257) (lf 1130531061630828592) (lf 5435957257) (lf 5435957257)) (lf 1564861) (lf 70926084202605) (lf 139651063988310)) (node (node (lf 6509813777) (lf 9445480638052814864392) (lf 6509813777) (lf 6509813777)) (lf 112163408068740) (lf 17249001657) (lf 98966515908636)) (node (node (lf 59926672416805) (lf 9445561719338782097446) (lf 59926672416805) (lf 59926672416805)) (lf 12544308438262509879364) (lf 3506477) (lf 819754094670823476))) (node (node (node (lf 9740205138888510980100) (lf 1130533258238197772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9002857885867424759972) (lf 16577847527) (lf 3539327)) (node (node (lf 99516339626117) (lf 1130512371275055172) (lf 99516339626117) (lf 99516339626117)) (lf 12953559213) (lf 132507192107241) (lf 783713199668314128)) (node (node (lf 125906229502117) (lf 8560181037701221892104) (lf 125906229502117) (lf 125906229502117)) (lf 57729259970569) (lf 2089087) (lf 7084333437505344225310)) (node (node (lf 61026049777679) (lf 9445669811227397324848) (lf 61026049777679) (lf 61026049777679)) (lf 6510321749) (lf 3547567) (lf 100061330079798)))) (node (node (node (node (lf 1597575) (lf 13690830920) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 8707908152260916215888) (lf 3288719405) (lf 3288719405)) (lf 843811) (lf 3318163)) (node (node (lf 918828892453707914) (lf 1130531059885998102) (lf 918828892453707914) (lf 918828892453707914)) (lf 135801968418967) (lf 13429734148749317144620) (lf 878297595452440606)) (node (node (lf 1515669) (lf 1153059507275825232) (lf 1515669) (lf 1515669)) (lf 17114325175) (lf 9445818464107210014896) (lf 12080021520)) (node (node (lf 7046750245) (lf 7674584207470803320854) (lf 7046750245) (lf 7046750245)) (lf 16040730823) (lf 141304291786944) (lf 7084333445201925619756))) (node (node (node (lf 10000375941) (lf 17046683734) (lf 10000375941) (lf 10000375941)) (lf 4362477585) (lf 1876069) (lf 3162479)) (node (node (lf 9346855575561) (lf 1130517866820010022) (lf 9346855575561) (lf 9346855575561)) (lf 12416639157) (lf 140203907735787) (lf 13087801408)) (node (node (lf 1302559) (lf 7674476113383164837896) (lf 1302559) (lf 1302559)) (lf 1153027620231119024) (lf 69826975031351) (lf 688144)) (node (node (lf 7046897673) (lf 8781587017975575740452) (lf 7046897673) (lf 7046897673)) (lf 53331750395921) (lf 3457297) (lf 8855301942174068244526))) (node (node (node (lf 9597689991) (lf 1130534357481406472) (lf 9597689991) (lf 9597689991)) (lf 16308936883) (lf 1892455) (lf 3277175)) (node (node (lf 1543675923) (lf 1130538758212337712) (lf 1543675923) (lf 1543675923)) (lf 1564843) (lf 62129856913489) (lf 16107462768)) (node (node (lf 6510092317) (lf 7674638242969750470664) (lf 6510092317) (lf 6510092317)) (lf 12027664485213765386246) (lf 2105589) (lf 864776896805077020)) (node (node (lf 97318390292621) (lf 9076861025044543668262) (lf 97318390292621) (lf 97318390292621)) (lf 104576584825608356753915930) (lf 3359031) (lf 8855301945472603127860))) (node (node (node (lf 11476787339) (lf 1130504671069667342) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 16577781927) (lf 107212987154448)) (node (node (lf 10256632915856606773254) (lf 1130534361507938372) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12684992669) (lf 141303419363561) (lf 918821190502694928)) (node (node (lf 1026915284114751620) (lf 8707908112678497615880) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1663115) (lf 115457101795695841518534718) (lf 98966650126366)) (node (node (lf 91277957943850287122169870) (lf 9445795912016963928112) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14832738461) (lf 3293509) (lf 12214599734))))) (node (node (node (node (node (lf 90117) (lf 112163071557696) (lf 90117) (lf 90117)) (node (lf 97318524477583) (lf 9445777902016500924472) (lf 97318524477583) (lf 97318524477583)) (lf 8523604055) (lf 3293511)) (node (node (lf 42334217707533) (lf 1130533258372415502) (lf 42334217707533) (lf 42334217707533)) (lf 93694038668630720082395158) (lf 13282160193960349040712) (lf 131954482479120)) (node (node (lf 12282224791) (lf 1130531063107223622) (lf 12282224791) (lf 12282224791)) (lf 4228309039) (lf 132507191877809) (lf 1080958476085461008)) (node (node (lf 88859811120685952352403462) (lf 9076861008551869251592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 59928820162573) (lf 9408965512754617893054) (lf 100066161770526))) (node (node (node (lf 1089541) (lf 16107044936) (lf 1089541) (lf 1089541)) (node (lf 3288719377) (lf 9076870070726705397868) (lf 3288719377) (lf 3288719377)) (lf 1876163) (lf 3162467)) (node (node (lf 9961448974183116652550) (lf 1130517866685792292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9076626847213796245654) (lf 132507057823917) (lf 1144021518340046878)) (node (node (lf 1286299) (lf 1153059508886437992) (lf 1286299) (lf 1286299)) (lf 70922862534705) (lf 16577880275) (lf 105557948629008)) (node (node (lf 7046897703) (lf 8560036937906308562980) (lf 7046897703) (lf 7046897703)) (lf 16040648847) (lf 3318163) (lf 918828888426643500))) (node (node (node (lf 13221798021) (lf 1130481580922486792) (lf 13221798021) (lf 13221798021)) (lf 132504104607919) (lf 7315693637) (lf 3342703)) (node (node (lf 44531361898505) (lf 1130537658029604902) (lf 44531361898505) (lf 44531361898505)) (lf 1515701) (lf 16175194287) (lf 112163272949836)) (node (node (lf 999903581552459926) (lf 6789140484234552836104) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630403) (lf 17114783975) (lf 7084261378811794538524)) (node (node (lf 11745468587) (lf 6789194543922755797030) (lf 11745468587) (lf 11745468587)) (lf 62128917192721) (lf 3473695) (lf 1080959575597318190))) (node (node (node (lf 11208351879) (lf 1130494775330652172) (lf 11208351879) (lf 11208351879)) (lf 64325255864341) (lf 7449927751) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 1130531062167699512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2056347) (lf 62129722695729) (lf 711654505045000208)) (node (node (lf 1351843) (lf 7305739390291907379208) (lf 1351843) (lf 1351843)) (lf 44535120453701) (lf 2105529) (lf 10469687324)) (node (node (lf 103915460010125) (lf 8781478938181588418608) (lf 103915460010125) (lf 103915460010125)) (lf 1827027) (lf 3440955) (lf 12080382004)))) (node (node (node (node (lf 1106053) (lf 1144019866924793920) (lf 1106053) (lf 1106053)) (node (lf 131403384971407) (lf 8707800059272789360708) (lf 131403384971407) (lf 131403384971407)) (lf 1826975) (lf 3178833)) (node (node (lf 112710479093899) (lf 1130512368053829652) (lf 112710479093899) (lf 112710479093899)) (lf 93696104730989123407757334) (lf 1925227) (lf 878288799225069596)) (node (node (lf 12416376981) (lf 1130538759688732742) (lf 12416376981) (lf 12416376981)) (lf 8523341855) (lf 141303419347153) (lf 95662343831568)) (node (node (lf 1035927981531652258) (lf 9076861010750892507148) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707854109071898132676) (lf 70927023611969) (lf 10603888670))) (node (node (node (lf 4630585349) (lf 13690912844) (lf 4630585349) (lf 4630585349)) (lf 62125695688721) (lf 1892547) (lf 3178857)) (node (node (lf 10671480971) (lf 792724797103849499) (lf 10671480971) (lf 10671480971)) (lf 35737953558581) (lf 1080994218401956012) (lf 878307492130979886)) (node (node (lf 1286173) (lf 1130538762238869612) (lf 1286173) (lf 1286173)) (lf 106115691389105) (lf 1675403390463279156) (lf 12885426192)) (node (node (lf 7046832165) (lf 7674674287159932289060) (lf 7046832165) (lf 7046832165)) (lf 1071978771065159822) (lf 3211529) (lf 139649520484396))) (node (node (node (lf 2617319431) (lf 1130500272620437512) (lf 2617319431) (lf 2617319431)) (lf 131953275027628) (lf 15638241477) (lf 3482023)) (node (node (lf 3288473613) (lf 1130511270421233712) (lf 3288473613) (lf 3288473613)) (lf 516139) (lf 9372026984762366017710) (lf 1597524)) (node (node (lf 4362330141) (lf 6789149491433807593480) (lf 4362330141) (lf 4362330141)) (lf 97926681079912863791333380) (lf 17249001717) (lf 783712103512260636)) (node (node (lf 15772016811) (lf 7231952430489609371686) (lf 15772016811) (lf 15772016811)) (lf 5839167571) (lf 3326247) (lf 1144009971320225838))) (node (node (node (lf 13356032135) (lf 1130512367516958732) (lf 13356032135) (lf 13356032135)) (lf 134702591025317) (lf 16577798375) (lf 3441023)) (node (node (lf 10537312389) (lf 1130537659237564472) (lf 10537312389) (lf 10537312389)) (lf 4362575917) (lf 62129454063665) (lf 85768349646864)) (node (node (lf 1351717) (lf 7674728314962298044424) (lf 1351717) (lf 1351717)) (lf 57729259986953) (lf 2089211) (lf 139648446742556)) (node (node (lf 1433647) (lf 8560181059691454447664) (lf 1433647) (lf 1433647)) (lf 2056403) (lf 3375425) (lf 864791190456238134)))) (node (node (node (node (lf 1138823) (lf 131954281152576) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 8707800060372300988486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 843877) (lf 3408215)) (node (node (lf 774704907278172292) (lf 1130538756333289492) (lf 774704907278172292) (lf 774704907278172292)) (lf 101717107859607) (lf 1941613) (lf 10940022812)) (node (node (lf 1515671) (lf 1130534362313244752) (lf 1515671) (lf 1515671)) (lf 17114341567) (lf 132506789224625) (lf 864790088797028368)) (node (node (lf 3288653861) (lf 9076861011850404134926) (lf 3288653861) (lf 3288653861)) (lf 8707854107422429315212) (lf 17249067201) (lf 1144001175227203614))) (node (node (node (lf 9463472261) (lf 786516) (lf 9463472261) (lf 9463472261)) (lf 35737416605713) (lf 1925283) (lf 3195245)) (node (node (lf 11745222791) (lf 1130504672680280102) (lf 11745222791) (lf 11745222791)) (lf 1405158271937331252) (lf 69826572574767) (lf 105564055797824)) (node (node (lf 990895282651873428) (lf 1153059509691744372) (lf 990895282651873428) (lf 990895282651873428)) (lf 9445602264933595545776) (lf 134706416615604) (lf 139646433034256)) (node (node (lf 3825606665) (lf 7674737337554715590692) (lf 3825606665) (lf 3825606665)) (lf 53331750395977) (lf 3162383) (lf 819750795464851502))) (node (node (node (lf 4764852231) (lf 1130517864806744072) (lf 4764852231) (lf 4764852231)) (lf 3691421747) (lf 16443547813) (lf 3309941)) (node (node (lf 44533509398537) (lf 1130533260654116912) (lf 44533509398537) (lf 44533509398537)) (lf 1548467) (lf 62129856946257) (lf 1335392)) (node (node (lf 6510092319) (lf 6789194527430081380360) (lf 6510092319) (lf 6510092319)) (lf 1026932878448541828) (lf 2023657) (lf 819740900531290140)) (node (node (lf 59926672416781) (lf 8560226090190170095654) (lf 59926672416781) (lf 59926672416781)) (lf 65426780905495) (lf 3440943) (lf 7527136372163099492404))) (node (node (node (lf 9195012228) (lf 1130534357749841932) (lf 9195012228) (lf 9195012228)) (lf 9002857885867424759956) (lf 16040911047) (lf 3342721)) (node (node (lf 1237015) (lf 1130517868833275972) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 141303419363565) (lf 810734797835190288)) (node (node (lf 125905692565637) (lf 8560226073697495678984) (lf 125905692565637) (lf 125905692565637)) (lf 1679563) (lf 70927023792239) (lf 783713203023888414)) (node (node (lf 91276186993368266130636814) (lf 8707908134668730171440) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 6510321741) (lf 3178821) (lf 100062001168438)))) (node (node (node (node (lf 1204363) (lf 1144026463994478664) (lf 1204363) (lf 1204363)) (node (lf 35737416622125) (lf 9445777915210640457808) (lf 35737416622125) (lf 35737416622125)) (lf 942187) (lf 3375457)) (node (node (lf 918828892453707908) (lf 1130533258909286422) (lf 918828892453707908) (lf 918828892453707908)) (lf 135801968320663) (lf 110016382146554406048989228) (lf 878307491057238046)) (node (node (lf 1515657) (lf 1130533264412213352) (lf 1515657) (lf 1515657)) (lf 12819226783) (lf 8892402629997261095088) (lf 1144013269854748688)) (node (node (lf 3825606695) (lf 9076861016248450646038) (lf 3825606695) (lf 3825606695)) (lf 14027382927) (lf 3187075) (lf 8855220876281263800364))) (node (node (node (lf 11074117765) (lf 16107044960) (lf 11074117765) (lf 11074117765)) (lf 7583703057) (lf 7315726437) (lf 3211631)) (node (node (lf 1140973581) (lf 1130531060959739942) (lf 1140973581) (lf 1140973581)) (lf 12953526455) (lf 16175194347) (lf 112163272884296)) (node (node (lf 2080563215) (lf 6493893499862860808200) (lf 2080563215) (lf 2080563215)) (lf 1153027620096901296) (lf 13798732086116386390070) (lf 704528)) (node (node (lf 10920724719606016802824) (lf 9002947946860493013028) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 62127843418129) (lf 3277077) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 1130537656016338952) (lf 10134560903) (lf 10134560903)) (lf 12282388627) (lf 7449944167) (lf 3309943)) (node (node (lf 10134659219) (lf 1153059505128341552) (lf 10134659219) (lf 10134659219)) (lf 2056383) (lf 62129856913457) (lf 16107724912)) (node (node (lf 6510092305) (lf 8560081958509419560968) (lf 6510092305) (lf 6510092305)) (lf 12027736542807803314182) (lf 2007273) (lf 105563585773596)) (node (node (lf 103915728511141) (lf 7231952435987167510576) (lf 103915728511141) (lf 103915728511141)) (lf 1827037) (lf 3424567) (lf 105565196386356))) (node (node (node (lf 7453250302387237781643) (lf 1130511268139532302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 31339772698647) (lf 15503777959) (lf 107215269134352)) (node (node (lf 10256777044238822162438) (lf 1130537660042870852) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 864795044384964764) (lf 132507192074449) (lf 86867861291024)) (node (node (lf 1026919682161262724) (lf 8781695088973470040072) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1679437) (lf 9445881521099734106334) (lf 7084369466302363254814)) (node (node (lf 91277957943850287122137102) (lf 9445804919216218685488) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14832730268) (lf 3162439) (lf 1144014369366736950))))) (node (node (node (node (node (lf 286727) (lf 9371864829330008408128) (lf 286727) (lf 286727)) (node (lf 131403519221927) (lf 9076861034940148318264) (lf 131403519221927) (lf 131403519221927)) (lf 6376054815) (lf 3342663)) (node (node (lf 42334217805837) (lf 1153059502846640142) (lf 42334217805837) (lf 42334217805837)) (lf 93696104730989123407855654) (lf 16175145191) (lf 1335312)) (node (node (lf 12282159239) (lf 1130533262130511942) (lf 12282159239) (lf 12282159239)) (lf 4228309023) (lf 141303419347177) (lf 11543085072)) (node (node (lf 100617059360903) (lf 6789149493632830849036) (lf 100617059360903) (lf 100617059360903)) (lf 59928551661581) (lf 2105473) (lf 864777996316704798))) (node (node (node (lf 872488965) (lf 1144046255204073544) (lf 872488965) (lf 872488965)) (node (lf 7583703087) (lf 9076897092324469669996) (lf 7583703087) (lf 7583703087)) (lf 1876131) (lf 3195235)) (node (node (lf 9961448981879765196806) (lf 1071946881670430756) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 9076653869361651826838) (lf 132507057627309) (lf 107213927022636)) (node (node (lf 1302683) (lf 1130534364192292972) (lf 1302683) (lf 1302683)) (lf 8657575993) (lf 16577880243) (lf 918839882200645648)) (node (node (lf 7046750217) (lf 6789194542823244169252) (lf 7046750217) (lf 7046750217)) (lf 1071978771065159878) (lf 3482023) (lf 11543429164))) (node (node (node (lf 1105927) (lf 1130484879457419272) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 7852564549) (lf 3375473)) (node (node (lf 44533509398543) (lf 1130538757541249062) (lf 44533509398543) (lf 44533509398543)) (lf 1581241) (lf 17114718443) (lf 112163273048140)) (node (node (lf 999903581552459918) (lf 7674584199774221926408) (lf 999903581552459918) (lf 999903581552459918)) (lf 1663171) (lf 17114783927) (lf 711654509474201628)) (node (node (lf 11611234443) (lf 8560081975002093977638) (lf 11611234443) (lf 11611234443)) (lf 12396716465226405969936) (lf 3490079) (lf 11677532206))) (node (node (node (lf 13355835527) (lf 1130500272888872972) (lf 13355835527) (lf 13355835527)) (lf 101716973740197) (lf 7986798663) (lf 3359103)) (node (node (lf 10182836931262867980292) (lf 1130533261190987832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 9224227824150015983770) (lf 70926084186193) (lf 864776894657298448)) (node (node (lf 1368227) (lf 7674674271766769500168) (lf 1368227) (lf 1368227)) (lf 57729259987013) (lf 1908921) (lf 10469769244)) (node (node (lf 130303739076749) (lf 7674728336952530599984) (lf 130303739076749) (lf 130303739076749)) (lf 1827019) (lf 3473723) (lf 1144013269855109172)))) (node (node (node (node (lf 1138821) (lf 1080969471202164800) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 9445669822222513602628) (lf 131403384938639) (lf 131403384938639)) (lf 17114587295) (lf 3211601)) (node (node (lf 95118293049477) (lf 1130517865612050452) (lf 95118293049477) (lf 95118293049477)) (lf 93696104730988573316399126) (lf 7449976939) (lf 878307490923020316)) (node (node (lf 1237141) (lf 1153059506604736582) (lf 1237141) (lf 1237141)) (lf 12953575607) (lf 141303419347121) (lf 1080959575597105168)) (node (node (lf 1035923583015338118) (lf 7674584203072756809742) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8117504253868195217548) (lf 70926084087873) (lf 10603905054))) (node (node (node (lf 4630618117) (lf 13690994764) (lf 4630618117) (lf 4630618117)) (lf 4362477613) (lf 1892515) (lf 3211625)) (node (node (lf 11745222795) (lf 1130500274633703462) (lf 11745222795) (lf 11745222795)) (lf 3825655861) (lf 1067481769849749676) (lf 11678277678)) (node (node (lf 1946329101) (lf 1153059509154873452) (lf 1946329101) (lf 1946329101)) (lf 106115557171377) (lf 13724904574675183108148) (lf 1144019866924613648)) (node (node (lf 3825508361) (lf 8560118002699601379364) (lf 3825508361) (lf 3825508361)) (lf 1071978771065127054) (lf 3326217) (lf 810743596881182766))) (node (node (node (lf 4764803079) (lf 1130504670667014152) (lf 4764803079) (lf 4764803079)) (lf 1080969475564880044) (lf 15638241445) (lf 3178869)) (node (node (lf 5435957261) (lf 1130512369932877872) (lf 5435957261) (lf 5435957261)) (lf 417835) (lf 1974385) (lf 131954482479190)) (node (node (lf 6509813789) (lf 7674593206973476683784) (lf 6509813789) (lf 6509813789)) (lf 97926681115941660810297348) (lf 2023669) (lf 95667980976156)) (node (node (lf 8633859947400709554314) (lf 7674674288259443916838) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 133055068520594) (lf 3457321) (lf 139649654702126))) (node (node (node (lf 1122313) (lf 1130517865075179532) (lf 1122313) (lf 1122313)) (lf 134702322458773) (lf 15638257863) (lf 3473791)) (node (node (lf 12147990677) (lf 1130538758749208632) (lf 12147990677) (lf 12147990677)) (lf 4094074925) (lf 111225898279995991998988336) (lf 10469212176)) (node (node (lf 3557138469) (lf 8560172030501967134728) (lf 3557138469) (lf 3557138469)) (lf 57729796874309) (lf 2056435) (lf 94568603549726)) (node (node (lf 61026184060967) (lf 8560226095687728234544) (lf 61026184060967) (lf 61026184060967)) (lf 2056395) (lf 3473729) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 139650862661696) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 9445669823322025230406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 876647) (lf 3490135)) (node (node (lf 918820095354028164) (lf 1153059503249293332) (lf 918820095354028164) (lf 918820095354028164)) (lf 135802102669479) (lf 62129722466349) (lf 13087506460)) (node (node (lf 12416360585) (lf 1130537660848177232) (lf 12416360585) (lf 12416360585)) (lf 12819292335) (lf 141303419117745) (lf 98962489376784)) (node (node (lf 3825524773) (lf 7674584206371291693076) (lf 3825524773) (lf 3825524773)) (lf 8707854109071898083468) (lf 141304358904001) (lf 131951999451166))) (node (node (node (lf 11074084997) (lf 786518) (lf 11074084997) (lf 11074084997)) (lf 62126769446957) (lf 1990851) (lf 3244397)) (node (node (lf 11745353871) (lf 1130511269750145062) (lf 11745353871) (lf 11745353871)) (lf 106115288719541) (lf 110621361578709332567834670) (lf 107215269396544)) (node (node (lf 990895282651873420) (lf 1153059509825962102) (lf 990895282651873420) (lf 990895282651873420)) (lf 1153027620231151800) (lf 2023543) (lf 112156629106704)) (node (node (lf 7046897713) (lf 8560226089090658467876) (lf 7046897713) (lf 7046897713)) (lf 44535388905489) (lf 3244303) (lf 100067235512366))) (node (node (node (lf 4764917767) (lf 1130531058946473992) (lf 4764917767) (lf 4764917767)) (lf 12282405043) (lf 15369543845) (lf 3162487)) (node (node (lf 5436219409) (lf 1130534360165761072) (lf 5436219409) (lf 5436219409)) (lf 2056381) (lf 62129856946225) (lf 1597536)) (node (node (lf 4362313745) (lf 7231916385199915925512) (lf 4362313745) (lf 4362313745)) (lf 125357547602052) (lf 2023609) (lf 100066027552796)) (node (node (lf 90673421238059478307651596) (lf 9445669805729839185958) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12618104422856248672278) (lf 3457327) (lf 864790090273521716))) (node (node (node (lf 1006739467) (lf 1153059502712422412) (lf 1006739467) (lf 1006739467)) (lf 9002839869819446395028) (lf 16040911015) (lf 131954482479139)) (node (node (lf 47830836371475) (lf 1130531062973005892) (lf 47830836371475) (lf 47830836371475)) (lf 12685058221) (lf 132507192107217) (lf 864777994168942608)) (node (node (lf 810742502000967812) (lf 8707800026287440527368) (lf 810742502000967812) (lf 810742502000967812)) (lf 13758980235) (lf 115457138711704186634616894) (lf 95668115193886)) (node (node (lf 91277957943850287122169894) (lf 8781695110963702595632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6510321693) (lf 3195205) (lf 1144014369366540342)))) (node (node (node (node (lf 1597579) (lf 131948912230472) (lf 1597579) (lf 1597579)) (node (lf 26941189365777) (lf 9076861048134287851600) (lf 26941189365777) (lf 26941189365777)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 1171471) (lf 1153059503383511062) (lf 1171471) (lf 1171471)) (lf 7010591510958326464662) (lf 132507057873101) (lf 107212987695134)) (node (node (lf 101165137297544) (lf 1130534363923857512) (lf 101165137297544) (lf 101165137297544)) (lf 17114325167) (lf 9445818464107209818288) (lf 864791188308672528)) (node (node (lf 3288653833) (lf 6494001601647080685604) (lf 3288653833) (lf 3288653833)) (lf 16040845521) (lf 3195139) (lf 810742497369554988))) (node (node (node (lf 13221601413) (lf 17046683744) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 7852597349) (lf 3244399)) (node (node (lf 26939175854093) (lf 1130533259983028262) (lf 26939175854093) (lf 26939175854093)) (lf 1515703) (lf 16175194343) (lf 131954482479176)) (node (node (lf 86441664369572064459407374) (lf 8559928836122088685576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 565315) (lf 13798700558169410289718) (lf 786448)) (node (node (lf 10920940892388130586632) (lf 9076734923155465437220) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 62128917192777) (lf 3211543) (lf 9371810776238875213870))) (node (node (node (lf 11208302727) (lf 1130538755527983112) (lf 11208302727) (lf 11208302727)) (lf 8929043885775664726162) (lf 7986815079) (lf 3449251)) (node (node (lf 14161191059) (lf 1130511270958104632) (lf 14161191059) (lf 14161191059)) (lf 1466539) (lf 70926084202545) (lf 1144046259834699888)) (node (node (lf 1297089473536049180) (lf 8707655911099364409352) (lf 1297089473536049180) (lf 1297089473536049180)) (lf 98531217821732469624815622) (lf 2007225) (lf 9371810766343270563868)) (node (node (lf 97318390243469) (lf 7305739412282139934768) (lf 97318390243469) (lf 97318390243469)) (lf 1810643) (lf 3473719) (lf 9371810779537410097204))) (node (node (node (lf 1155085) (lf 1130512367651176462) (lf 1155085) (lf 1155085)) (lf 65424767508519) (lf 9076870068535266164902) (lf 13086818320)) (node (node (lf 10671546515) (lf 1130538759554515012) (lf 10671546515) (lf 10671546515)) (lf 4362592311) (lf 132507192074417) (lf 10603446288)) (node (node (lf 8412526040113556504708) (lf 9003056017858387312648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 59928551710733) (lf 9445881521099734106302) (lf 819741998432305182)) (node (node (lf 97318524510375) (lf 8560172056890246201400) (lf 97318524510375) (lf 97318524510375)) (lf 6510338135) (lf 3211591) (lf 131953610063926))))) (node (node (node (node (node (lf 286731) (lf 12885590080) (lf 286731) (lf 286731)) (node (lf 105015240155279) (lf 7674737355146901635140) (lf 105015240155279) (lf 105015240155279)) (lf 8523603999) (lf 3391821)) (node (node (lf 81000834017446539126980612) (lf 1130494775867523092) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 93696104730989123407855638) (lf 16175145189) (lf 1597456)) (node (node (lf 100615985488007) (lf 1130534361642156102) (lf 100615985488007) (lf 100615985488007)) (lf 8523341879) (lf 132507057856721) (lf 819750793317302288)) (node (node (lf 127005875364007) (lf 7674638245168773726220) (lf 127005875364007) (lf 127005875364007)) (lf 100344827939109294114947084) (lf 70927023743073) (lf 105563719991326))) (node (node (node (lf 1409359877) (lf 17046683720) (lf 1409359877) (lf 1409359877)) (lf 35737416622097) (lf 1925351) (lf 3260771)) (node (node (lf 9961448981879698046982) (lf 1130534359360454692) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 9076653868811560468630) (lf 1080994218402152652) (lf 13087637548)) (node (node (lf 1269907) (lf 1130537662727225452) (lf 1269907) (lf 1269907)) (lf 8657575985) (lf 9224480056519836713138) (lf 105559559241744)) (node (node (lf 3825606693) (lf 7674638258362913259556) (lf 3825606693) (lf 3825606693)) (lf 999913480043151502) (lf 3547567) (lf 11543511084))) (node (node (node (lf 1006706695) (lf 1130485978969063432) (lf 1006706695) (lf 1006706695)) (lf 105564995961004) (lf 6778560549) (lf 3408241)) (node (node (lf 1140957193) (lf 1153059504457252902) (lf 1140957193) (lf 1140957193)) (lf 516157) (lf 17114718439) (lf 1080976073842098252)) (node (node (lf 8191210140077751713934) (lf 8560027915313891016712) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1728707) (lf 16577781943) (lf 86871887822876)) (node (node (lf 15772000427) (lf 8707655927592038826022) (lf 15772000427) (lf 15772000427)) (lf 16174948557) (lf 3326241) (lf 11677646894))) (node (node (node (lf 11208417415) (lf 1130504670935449612) (lf 11208417415) (lf 11208417415)) (lf 103916265447589) (lf 6912794663) (lf 3383707)) (node (node (lf 10537312403) (lf 1071957876786708536) (lf 10537312403) (lf 10537312403)) (lf 1548349) (lf 62129722499121) (lf 85766739034128)) (node (node (lf 1400995) (lf 8560117987306438590472) (lf 1400995) (lf 1400995)) (lf 40136939708425) (lf 1153056760913526968) (lf 1144000075715575836)) (node (node (lf 8707709976289488486564) (lf 8560172052492199690288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 2056415) (lf 3522875) (lf 131953475846196)))) (node (node (node (node (lf 1204357) (lf 12885688384) (lf 1204357) (lf 1204357)) (node (lf 7010555477762724118670) (lf 9076861041537218084932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 8657838161) (lf 3244369)) (node (node (lf 112710479093893) (lf 1130531059751780372) (lf 112710479093893) (lf 112710479093893)) (lf 101717107957927) (lf 16040943787) (lf 89620667432988)) (node (node (lf 12416376969) (lf 1130531063778312272) (lf 12416376969) (lf 12416376969)) (lf 12953575599) (lf 132507057660081) (lf 11677319184)) (node (node (lf 1035927981061849222) (lf 6789194530728616263694) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707800064226900869260) (lf 1729453182927241280) (lf 1144001175227121694))) (node (node (node (lf 4630683653) (lf 131955086458956) (lf 4630683653) (lf 4630683653)) (lf 3288702993) (lf 1990891) (lf 3228009)) (node (node (lf 96217938911367) (lf 828753594659684379) (lf 96217938911367) (lf 96217938911367)) (lf 4362543159) (lf 1080994217999302828) (lf 13087719478)) (node (node (lf 846763051944411276) (lf 1153059509289091182) (lf 846763051944411276) (lf 846763051944411276)) (lf 141300197695665) (lf 16443662517) (lf 131948912115728)) (node (node (lf 7046897701) (lf 9445561718239270469668) (lf 7046897701) (lf 7046897701)) (lf 1071978770662473870) (lf 3195149) (lf 98967723868206))) (node (node (node (lf 1543626759) (lf 1130511267736879112) (lf 1543626759) (lf 1543626759)) (lf 131954281685166) (lf 15906676901) (lf 3195253)) (node (node (lf 3288473609) (lf 1130517867491098672) (lf 3288473609) (lf 3288473609)) (lf 94905178124558540946620442) (lf 62129856946281) (lf 1597526)) (node (node (lf 4362330129) (lf 8560036922513145774088) (lf 4362330129) (lf 4362330129)) (lf 125358017388738) (lf 2105591) (lf 7084360458003596869660)) (node (node (lf 1417261) (lf 8560118003799113007142) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 3391789) (lf 7084369478396991160372))) (node (node (node (lf 4899086345) (lf 1130531059214909452) (lf 4899086345) (lf 4899086345)) (lf 6936804533563976614036) (lf 15638257831) (lf 3506559)) (node (node (lf 12147925125) (lf 1153059505665212472) (lf 12147925125) (lf 12147925125)) (lf 12953559221) (lf 111225898279995991730552880) (lf 774706000279355408)) (node (node (lf 99517413499013) (lf 7674737322161552801800) (lf 99517413499013) (lf 99517413499013)) (lf 44535120437257) (lf 2056427) (lf 6715398556030482104350)) (node (node (lf 61026184060943) (lf 8707800048277673082928) (lf 61026184060943) (lf 61026184060943)) (lf 9224371956932425629850) (lf 3522881) (lf 9371810780636921724982)))) (node (node (node (node (lf 1335431) (lf 1080976068271767624) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 9076861042636729712710) (lf 1450033) (lf 1450033)) (lf 942183) (lf 3391835)) (node (node (lf 918828891447050372) (lf 1130504671606538262) (lf 918828891447050372) (lf 918828891447050372)) (lf 135802102669463) (lf 13429734148749317144652) (lf 878296495940796446)) (node (node (lf 1220745) (lf 1130538760359821392) (lf 1220745) (lf 1220745)) (lf 12819292319) (lf 9445818464107210014928) (lf 1080962874132037648)) (node (node (lf 2617548809) (lf 9076861015148939018260) (lf 2617548809) (lf 2617548809)) (lf 14027415751) (lf 17248952513) (lf 139648580960286))) (node (node (node (lf 13221568645) (lf 16107044950) (lf 13221568645) (lf 13221568645)) (lf 62125695672337) (lf 8929278100447367282850) (lf 3309933)) (node (node (lf 783713206178758790) (lf 1130512369261789222) (lf 783713206178758790) (lf 783713206178758790)) (lf 12416639157) (lf 13503521126143666995246) (lf 12886237248)) (node (node (lf 8117414155484147122316) (lf 6493884492663606050824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620231151792) (lf 69826975260759) (lf 13690830864)) (node (node (lf 7046832137) (lf 8707800041680603316260) (lf 7046832137) (lf 7046832137)) (lf 62128917192781) (lf 3326223) (lf 864786790799114286))) (node (node (node (lf 4765048839) (lf 1130533257969762312) (lf 4765048839) (lf 4765048839)) (lf 12148170899) (lf 9003074085041038983332) (lf 3252619)) (node (node (lf 82209907429028706310520840) (lf 1130537658700693552) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1564851) (lf 70926084202601) (lf 16107044899)) (node (node (lf 6509797393) (lf 7305703361494888349704) (lf 6509797393) (lf 6509797393)) (lf 1630279) (lf 17248985321) (lf 864776895194464284)) (node (node (lf 97318390292645) (lf 9445777892120896274470) (lf 97318390292645) (lf 97318390292645)) (lf 778315) (lf 3244337) (lf 864790090944610356))) (node (node (node (lf 9597722763) (lf 1130494775464869902) (lf 9597722763) (lf 9597722763)) (lf 9002857885867424645268) (lf 16577781959) (lf 107212852920336)) (node (node (lf 47832447049751) (lf 1130533261996294212) (lf 47832447049751) (lf 47832447049751)) (lf 12685058205) (lf 132507192107185) (lf 86866250678288)) (node (node (lf 1026919682631049378) (lf 9445669789237164769288) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1925323) (lf 115457138711704186097745982) (lf 810734800788160542)) (node (node (lf 91277957880799342247591950) (lf 9076861030542101807152) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 6241820749) (lf 3227973) (lf 1144014369366655030)))) (node (node (node (node (lf 1597587) (lf 786504) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 9445795929609149972560) (lf 62125695688749) (lf 62125695688749)) (lf 1892581) (lf 3490145)) (node (node (lf 25840603766799) (lf 792723697592205339) (lf 25840603766799) (lf 25840603766799)) (lf 9076653869361651925158) (lf 132507057873069) (lf 10940039198)) (node (node (lf 237595) (lf 1130537662458789992) (lf 237595) (lf 237595)) (lf 17114325151) (lf 9445818463007429755056) (lf 100061329932304)) (node (node (lf 7046832167) (lf 6789149506826970382372) (lf 7046832167) (lf 7046832167)) (lf 14966988943) (lf 3219847) (lf 8855301941074556616748))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 91882494649641645491191824) (lf 7047258181) (lf 3285391)) (node (node (lf 44531361898509) (lf 1071947981182058534) (lf 44531361898509) (lf 44531361898509)) (lf 12953526453) (lf 17114734831) (lf 1597512)) (node (node (lf 855771350710796430) (lf 6125057697579801018376) (lf 855771350710796430) (lf 855771350710796430)) (lf 581699) (lf 17114783987) (lf 16107044880)) (node (node (lf 10920940896786848202760) (lf 9445669804630327558180) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 53331750363153) (lf 3277079) (lf 918829986596061230))) (node (node (node (lf 13355786375) (lf 1153059502443986952) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 7047274567) (lf 3187075)) (node (node (lf 12013723795) (lf 1130512370469748792) (lf 12013723795) (lf 12013723795)) (lf 2056371) (lf 70926084186217) (lf 17046986878)) (node (node (lf 303139) (lf 8781442887394336833544) (lf 303139) (lf 303139)) (lf 12027736550504384708614) (lf 2105577) (lf 918820092333621276)) (node (node (lf 130304007577765) (lf 8560118009296671146032) (lf 130304007577765) (lf 130304007577765)) (lf 1810635) (lf 3211577) (lf 98961818452020))) (node (node (node (lf 24740957921293) (lf 1130517865209397262) (lf 24740957921293) (lf 24740957921293)) (lf 65424767508503) (lf 1908841) (lf 112163272884240)) (node (node (lf 12282159251) (lf 1153059506470518852) (lf 12282159251) (lf 12282159251)) (lf 4362592303) (lf 141303419363537) (lf 783720896249823248)) (node (node (lf 1368103) (lf 9076842994153359736840) (lf 1368103) (lf 1368103)) (lf 59928820162629) (lf 9445881521099733975230) (lf 819741999371829278)) (node (node (lf 131403519221931) (lf 9076680890955053170744) (lf 131403519221931) (lf 131403519221931)) (lf 8523620447) (lf 3227975) (lf 139650191573046))))))
set_option maxRecDepth 524288 in
private def p16799 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11d410183a88917081432043ad956a015a1afc45f152102b60568020809725140db80568093012c0248165134101260258049134226641498a4c86b711e45614057936a159402b42a5827607c43b7405780ae26d42368343054a25141ad8acf13410d6e02b89b508da0d0c035836080af26d402b8ac086ab13f4244405780ae0d544a2805d1342016c4cc827b1366119c022833f136a154c2ad89bd13760f4c290853d06be19621aac057001600644d9835b136a0d9c4d8844b06a90ace330863280af26d42b289ab136626d42a9855f0ab626f44dd84650a4215f44a282b3134e045c4ca82630bbe26c4296864d0cbe195402b846f08d226844dc827d1589015e2ad89bb04c626cc2a989bd08ca0cfc1d689a100ae09f40b08553137a156c4dd8521088a14b4328864d0c7e197c31385c90caa10740c18ac50a76122c0f589b90ae213f426543ad8cb62ae41d4c3a907ca0eb2159c9b50abe26fc191819b134211bc4da8553137a156c4dd852102ca063c08b8279132a098c159852d1362177e2258a888a5b11141e7852c856726d42ad89bb022e2654131864f0cc2177c159457d937626ac1ad89b506ce26c42fc899504ea098c0d989a7034226844df89bd06b626d44518ab914da26e410085730afa01bc38d435f8c7e18041af4ad1814616ce32f85b28c7b195c31e4abf83a6110c1c28a2a8bf3112c55f40a5827602921adc9b506b617e42b2805f00d626844a28acf834226aa2fcc9b506b615942fc47df818201c2302ca930a1116b601385ad00e117e64d985f900b61f7c4cc45f9936625144d585f900ce06844d045f993560cfc02289990aa6156c4de89bb08ca0f4c13f835d0a4217e2209c413152116b62d685e90c0a0d6619f8358955f0f4c13f8aae86b726d4535835a959b0594526435b86b625144da8565022226644d987df9356154c2ad8117137a26ec13a899507a6098c3ef4acb86820d52549c0a30b6a17fa2fac5f50cc2015c54945f98c0617e429e4ac983d612da563c37307552b162af85530ab626fc4de89bb0ae6148429d4a2b891a126a4dbc48d1455050e0a18a988cb7080c5364641937214262318a90889314fc21b435b936a0d6c5608449034206cc4d089a708de142424446258cc2189420e45f98c32196a2d1c5a30bf10d6e53589b713660d6c23789a103422b021adc04d067e157c2a98565137e26f44d58465034206cc4d089a702ca063455c81eb13720d6c24684d10c0612dc30c8640952717f45494ac3852a063a55fc341157d072e0e582e4958315944d54abf80820d5255ec46f14dd2aee0b2818e957308145364ab5956a251402e89a10346046c4d54ab7863e10345404ab58182263403181a5134107660f081d905c92ace30184830c3218c2558ca870c552abe1ae8aab01f52ab62288a888bdf0d042f74aab84ee18021aec46507a60d72554c477054b017c1b042a385460b5c1524aa7806619c22dac6570b6909de31f85be84eb09dc1698274949b01ac5264aa5881212fc2bd4a57863a295a551c163007605d2257c373074d12ae257842109552a8603b8092953f02ac0104a9d8106262254dc315053928d61f383a683f307e42b48a34953301dc05b467180ee025a070c12501c20fba2f8c3db07be0e920a1c40b0285179e33882cf0be2179a143c2870cbb19ac2edc65d0bb5051618d8144826b048c09a409580ee025254bc6610c9d07160b381c500412a561878330802f005c21b4a9388ce2a4619f835a951f11d402e818c8baf195c2eb4a8d8bf6197c2d44a8b899202dc1d34a89868200dc1aa4523886e15b429183ee86970cf41a54a878cbe17ea068c0c701a2033c4c34a85867a10fc1b6834a95070dcc1c6409b881a0c7c2c040998132003404d4623862e188a540c125028529fe1f884108b13203c41d8589107929f61bb856f081213142c082d909210cee0b1803508a609ac0bd433986760b4419c459f80820d422cec0090b3e167253dca2f0c3529061208a4094f311342444a7782ca0632537c16514dd29d61a1836094e7080c538c16508f60632537c293031d29b60b2846f031929ae1a1846d06c129a612a829e8b0715ac2c14a6782ca0622329c34102c6010c01046398cbe18e22d1c5a30ca5299622a804306a5298e30c85f894c3144c127407b825201ea0fec20103fa0b9252fc39b0732084a52ec3e105c906462b5819108ea11e42c14a5b82ca064252cc0b5042505162058125016a0512524c1231491295e2b584090992160252ac16508f60642529c2f1066929462c9880e8b63195c2d84a478246291a2ddc63f0b7518d632b8634949f19842fa4a4d88f6063a525c6350cae17da2e7c6630b9d1856310861494930fe4523c2f3026928a61fc8a289457107451585f2948b17d4330862c94871914276466583860842324c4ef0c8b199433386448b4b16943244a4185e20cc2516c2bf145928fe16e8214946f059c0b482e485fb0bf451b40e181c2050a51ec345068e0fba1eac3cb07a928ee12a81c305ea0b9251cc2f701da04ca51bc253050d188e0928103028517be22883548b4f19c419485a70bdd166e2cd8623083928d62bb866d0bab192c2ea4a3381b60082518c1250289171633786210b8928be3338664945b0bbc1984a2b8cbe188a514c12301220be409a4133824604ca513c3770749) (q (ReplayFast.packedGroup 6 0x5ec0bc81db03ae0994172820706562982052c009130624ac494819d035227644e08063006d014601280b902bd013e231804d004a03242fc8a908053288c0048983125624a402889c10362065c0d481ad005228844ec89f7140a0e242378993014a07841d6806b142e013c060815e809f00244c1836906ce013a0afc04713490296004898300a227040cb89d9035227dc0d88a210712264c0d68a050b7e266c05280c10276057c100813f0012260c0d88a210896283c0d68a05032e2764377816d0de60adc5668a1706ce1bda052c46f02be029415e8aba82bf11bc0c582bb048d02965118389132601ac50b8009130616fc4cd846f03d61df450e80c306d214242ff85b501490146004898303fa281402889d9034a06740af41fd8012260c0d981b902bf27dc51081dd025901460048983125624a402889f7036e057a028c05103ba05e4551841f084209941d681fd0026062c0e6829105c9269628485f9951a01c2004c00913490146133805082bf15945104009801227dc0af819b13b109862ad8a2482bf00244fb815f036a28820c6c45302f5057e00489f7125624a40af81a71381057e01a805d006d04b6226817880a3078c0ba404f943a283c225818c806f11bc2268abb14ee05ec2fc8178806711540bd4009934e264c02889d900ba01cc019898b00ea00d44e0815f006e283c19e8023022e265c08d8111140a266c130812d009e036400446f982761be23bec513091116f602e86568b3b07740bc405180a205fc4d3899302362814088899b054604ec13d864b0ef9014602889ab1381014608b89971362283c017833d023628144d3899300a2058401a80730222017c4cd8a1701b209ec09d836501f228842de844d0b3a05e403a81dd131526c64d589c108aa2a224d3c05900e600d44e089a714420e244ec89ab832a26924d3c1af134b046c5024037806e01ca4d0c0ed05ee0fe4099439582222a021c7c38f07be0e524ccca8306e60f6c1d2420d841a11d452d45bb841a16ea07cc0d901f1265615d8330931b07ac3264945805a0e04209c3c50c1a182c5278a870825228e029850903de2a4a3f8c25504dd1f7e07180208edf18b424140a5809e0292333ca450905198e18883368cc30dfc54246518ca20f1232fc1eb0495196e21d84e1090503d607a859c8c4300b43104445888a0d3232cc311027d195e01980728c3318644d6899f033e269232ac2050c9919462f185f68c9f18ac241437586ea01ea325c40b0281104e209834a8c5311cc53a462187022a1230fc3e307d20e9a24bc2b3092d186630c81a3036a267230cc9a90336268a30bc2050b7711d453b40e588160c7c518400981ca16ec004460f881628c20c8c165032106361a0818c86ab11a41aa460989aa2afa1aec33f06b90bf615582fc827b048409e418382c2060a2bcc5690af115d62b485748aef15a42bb46078c42187a2f4c6210c11171e2f485c68b6f17a42db46038c32180a2e6c64b0b9916e632585b887b3198c1ec45a18cc616822f2c6630c0d176633385d88bc7195c30745af8cc216ba20ec62908390f6630b83d8859f178c16745e18bca0b3a2d0c5e1059d00262d080088a13014c284464d82ca2a3a320c56b1549167e1a0859e8c7f0c3c520463380ce29ba2c0c46f14f1038e09380e28a4f15b429341cd82ce07322bdc56b0af515fe2b5857e892315ac2c0418b82ca062a097c123025d04c60918130826f048c09b417d82c605f20bdc16302f505de0b1817682f3058c0bc435186820d421e6c56f092109760b4825c868f0d1c1e6417582c605d20a0c1250281051e0928146827f049409f435386820d4a1a7c341069d16fe0338abc8713018c32d409b8ad6026a1b0c06b14a9063e1a08a64831b0e241a94057804210ac0c64027804e044402b418981fa008202bc3611356009c2df899900ae063c02a804f1366263423d818900ba0594101818c8c4f0f7c1d546118986146a2dfc3610b7d180626784828b7f16fc4d0418f831e0d8608d8026831f015c013818f00be0d0c4d581a306c226822fdc343155117e618a8a3a8b7f16fc4d545df80ba0d6a2e5c5e90b95063e0c78117004d0e461b98390891704e45488aab01f1063e013811b1356015c4d9818f06ca26c42458027006e14ee02e80728917068c4d0418f804e063c0888998831f26ac4ca89b3004e036424589bd0b7e268402e818f0a7516fe0d18056831f26cc23c818e89170cfc557418f82ca063c0c682790406122c4c68601027618fc2df80f88a7726ac02b8189836a269a024c27f07a61fc2013c057128a06e44d58027009a01244d9402780ae25140d289a1004e03ee035847b14e9012e0f580a2804f015c4a289b306d606944d08165037226ac02589a701f60a4c033810b03122654101848b004e14ec4c640fb81f626622d6c40b06e60e921d6c165031e063414781fc81f7251402b81b9135603ec08c899481f7015c4a289b3034a268401380fb00c626341d685df13790eb602b894506d60f4c1d685ac8bbf015c4a2836b034a26840b281b91356012c4d3829508f2062c245853b8bf6197c2d487de81f7251406c805713660dac19f81a5134205940dc89ab0096269c1ad89bd06ba0f4c300863f0b7e03ec13c853b031d0d6e0b2835a86c311ec1b0457d8cc6184229ec3cf069b0cf41a6453b8312) (ReplayFast.packedGroup 6 0x262e206831f0afd260e0818317053924ae25f809a8a8728c4196426185ea09841384449898e150c2bd4391898a10da164c3c707210a2e2a1844885130a2c1648288896b123425a460188761802494c06102111a7628384a6802f006400b469b866e158419845a3887e0d2a0f2c03b03c914b62d1852c83cb113c0f281788d1b1a340a581530d211a36346814d0d6904a634d868b02b21a72093c127025210c421980208efb11343be435586aa0eba451c3671521228604e83a68feb120c52286208f670664013477f80d629c2394c1810fe91c363bf809f0f651c0e1a183a4846b10cc256422989e2129a05ec0bd04361c0410f87288437086c1148702817b1bfc38682350e1101d603a80bd1145206e2b9881a884f109c256408780ea02f404346378c6e298c1a5405782ca015a405c343075d1bde0ad86f6894309ac0bb449d893a128421b478986820d141c5474387fa0ffc4054137862e040c09f4107862e041c09f404186e60e2c22880411596023c09b4731878e2b1a372c6e5029a1bd237bc15702a21d0a377ca0912e60d9c50846538ab227e230ac4090afd181607682748b7f0bdc2df406580ca29d218ec4c1063a124220cc8a1083117e623c818a8bdf0c3c12545ab858a16aa2ddc407061614e42dd45e785de16d22f2c06314cd178625985c58616101c2bb45bf81da04ba147c21f051d16ee07b85790b8a04f22dac2c1066916be0c08419860a048416785e10bb6175420c43d7830207ca1c3c38707ae10422d5c2f3066916a61878243066d14f60e0821f03a9128e0c28a9a893f128c24f8436891f0c344ca432d865a1e22136c27909da0f5c1368646891712cc2bb44558cba15d2225c475031511160cb89c488430b141984419850604ec0f943ad8626164c1c4c2f106b30b1419a432d865a1cc21a6c0ed04e50cb60a8881e84930bc41208248850b0604142432b848a0a4e2cb8291858a0ce2147c4b304f3290c2bb426d8bca0e1a0fac253030217842ea81f484a315a429c825304a1098616e81e684a3179c2bc4249861e0cda106c5390ae9081e30a866e840300fc0ba41fd889a05da0f0c17702ea107c0058a7682bf0c3415d833481eb00d40bc40d980c228ca012c063041900361e7844480130094006804f00122762027c0630b75002600489830342069402740b989f61222012c02513b200244c180b903422812060c03b02f102e62b28a21004a276400481a51305029622a80d880e300fc052402580e228841038009130600940d989f68143002c0bd40718012260c01281b713ed011e01f845304da05ea012c00d08ea264c0048983125624a41028a770316004c005802509fa28840dc81b1140a2704148828f0b6a0b940eb8029891e0732012c00d040a11d40c580091306009421084cb08120c642bf8029144211340604029801a081423a8a770016062c0048983125624a40dc81b1140a2704147832f0b6a057c1244025801a081423a8a7700ce01ac005818b0012260c4958929004a28840dc81b1140a2704148828f0401009650b833f133600244c180470052159450281ad138207f44c5802500ea02e403885ab0b522a1c2d98a9106b2028420c80f4805300244c183670052122206cc0431595010602085ee814b1134028c26902f5012e223834a806f095415040298896283a006ca230012260c49589290052002c011803714420034025898b007a00ec01c8a0f1382265c0cb81a9035a111c4ec89f7140a11bc1c483ad13260cb40f0804700a2287406180710b56293c1a683cf04c101462898250801b002c007800d0012260c02889f701b2283c1b780a50a26287206cc0091306194c060c565138206b450240a58012260c1b38a1708da15942448a05089a06b44e04051801201444c1404b806e28840048983009627dc028c1b3040d012e01b8a210046002c0048983065600244c1838914da264c0f5804700ea02e40388ad10b5100de011800b001a00244c181a508b606e40db81b113b228144fb89c1008600fc01d8a0f132e262c1b88037142e0134025899b0526299c0f58203132601d405c8604809700244c1804d01b201444c9820314ce02dc13c848a806f10fc004898306e206c44e081b713ee06e450281a513b224ac49480c108f6264c1d680470172076c133807102ee16ac2298a4f0a7a2892014ca230012260c49589290052262c02580a5138200dc51081a5037206dc1b589d9140a27dc2df8a16806f02944e08009130624ac4948565140a06cc0d089f713b200dc2c0806b0a26285c1b48a1c814b00244c181b1035a013e1038a20809700244c18025125624a40278a17014a264c02380b900e216ac2d485af0b66012c51081a5037206dc0d889d9140a27dc4e085bf80d611ec1d685b583b6099c0ba404b8012260c05c8075008e16d44e0819713b201ac0258a6c8b6b11b40048983004a24ac494844d02f2073c043837b06a6283c1c08a1d0912144c4fb819d13b201ac01b40a58012260c0608a21014a27dc1c4832b93b20684103c565140903060328009130606940db89d914e627da027c009130624ac494804f143a01444c980c1144206940dc81b70362276450289f71382018c1018a6714ee0a3c148841f040305ec0bc826702bf075c17240c18012260c4958929014a27dc1c489d9032e06844e08a05089a))) (q (q (ReplayFast.packedGroup 6 0x11160d281a113bd10be4c3838513c90ac637b86e502b2054c371422d845a0ac2202c3f310050ac61588799045e1c22116c2390459073620282390399101637882210de90736111877080f30bdc091842f039a01e2142c30305090e261f983f1105108b6110822d0dfd0ac611182190e0104f620280f7027907660ec86628547009439e407784a61682012c02500ee0a244074185820a06141514131954608040974025858a04c4012829785e628ea144c14f0f21037e06f82e480ef04c42b58025081a1b5418f8a8101ca262c091828905ee16fc1618a3700ee06242a6803885130094098898b01360c7c072840d09620a5c3318a810a8a03cc04e853514ae1fe44068a170f92010c2e985db05620a2214bc2970d1d0a6604680eb025d037e14c80de852f04c401282f314da0b040ecc98b05e629b418f840d15020a5c072809b024615ac06f82e500520764085812e804b04c42c4838904a2169c32e8691101a262c29f840d0c46026c0728025063e2a0450e839102e604442a984448197034449c80cb12b11a461c482510d1f04c4552824e8cbb1a3c0aa86b28b4f1a440aa86b48713162409883130711037e06f85248b1316242cec76502aa203a292c52504b9162609882c50672295c1254131826220f22bcc3070a7215e432e8284826304c42ce883b101e08f40a78791028a20ec2c487c909660af41278a1713911676098880f029e1e440a28131107616243e484b3101e053c3c8823d0816188c3fc8a17049e167415789d0811f0fe4075808e84a309440aa814f0e8909463ac81490f0909262d3820c82630b14098824905e220ec19a8311061a1e443fc87c9013e12cc2dd883482630b1412883390f2205243b282f302610b9e3b981490e9509461628a6f0622179c41d833505ce0bcc3d387e30eca1fe441a811f04a207ee0e081fa957b03dc0fb45ef86220d62098c5ef0669023e0478130957305143c8494193822504010452388ee148a1e8c34907a116860e082ed0b41198e1798662956b20b43d384951075185622784a686330c6430a462787b6189a557c5330acd15e62018578955712cc2dd4a538622294a210c31108412aa612d82a0954b026c10480e488db11b421b428785a228c2105c209049900a6105802884a305143e441fb860612cc201825083ef0c1c29c82870419010e0fd82cb03ed00ce02180328faf090c187833285631f5c3e882b10fd51f5e15682af0fad063601d818c9543004c005809692a30bdc4a84a9f8ce2156401c426f953e00d4137495181da03042df4375834625420e4c1c901160dd24cec48513392a7e1378a8f02f12a6622784a88af314e42bc418784aa14c42978186839715bc0e5499780722a8203cc56d132d00e601c803b04e900a603c802884db020c24a83f704d92a4e0b1816904e1030654780c104dd2a3e137845304e528862058a20951b0bdc0788275007604ba544c585125502ce18980b29507164c2f34a79862228c2307c3110c1d29ce298852f097529c618183090ff529be20586228c1f027430749fb862228b20d7c1af138924fe4a5893f035e253a2cac597049502ce2ca80b29353042408e499d88f2159a136c3bb04560c24259826c901b08e411d880c928304043254445928226a4222895a928325040d281b1133927264fd844b139125064a08199129129b6188833488eb11d4265459d8316112c2ce846f12be278c0dc89f487cb0f94044807a94cb06cc0db819d139d298e4e0864a94c3127c1e6c3cd086d29661f0894492df0d944b74061950201845184a5585ea03c4046812e949b28bc1064143824a050c09f4991949621340da8854931f0f6c1ef83ae927724ec4c8898e9497212c46481b911a126460dc8990948b232445681a11095260e47789230372217a248c66904190d1e1a383ee8723102402583910921040e0818a45130528762058a81143a28c2522c2a108f229dc031813e94870f043244a418bb60a2251dc313066928ce03386168a8b15144c54a258806122a511c1c30636288a327c59b0c9d285e50b87f89447130c52c44498a6a1122510c2d704ae27045184a1d81fa270224cc2b3093102ce25f80b2942f06043e44a0f82262a024d2c16913491306260809a940b0bd40b8853104e105060a08189820206224fbc05900e518562c285450c2927660b8853104e927060588a9e8167102424840ad816602b2057c1f3059a0a32054c0af015105be0b780ef04e926fe0b78094937b2a6400586709377148429649b980ce29da4dac40d0c4526ce525849a815302a4010480b868a202a293c2590a4d14b6296800c936309c4139803f02f10f361bb83cc934b095c01042138422269410949ab807604b24d3c03b154126960318aba93371644495499784b20b924cac2e5146e071c21b4703868a1c0a0c8c067032114263158a870a11167602e8a66839b01e40e6426584ca0b922c1c40d063e160a14fc03b0b39061e21b8993030e0a7a4c9c5410a8e10da25dc4bb097a10da4a2c2f702650a3e184828e91470d8c4a2448b8612122a1eac3fd07a9180622d86008437089c10d4575809a228a1a6c2f7069911262038574841b0c1c106404b88121122018c0310095128622984a0801b00bc006435d889a05ea02ac05506b9118e26a846303de123425b4575861615d2106c4030419) (ReplayFast.packedGroup 6 0xdc40348853023603ec080c8e1034622e2034c453089e10fc19e82db05be0e6c080804500d201ac02f88471092215c42d884308c20e6442c848d03e20a0442e8555053a11da140c1610a420a0420e85cb030502ee1c280bb0df10856152821508ab168442a42a582c6113422a421586de243c25e81130a1222642aa8921159a22ec14082e107ce0b6c1cc839b123a08544408147054914262aa82db05be03ec15344bd91c603ec257c1a1117511de2b6856b08ee152223cc91f11ea2484447852104c511b60158660802b15bc2b6834300290a6e2b6856b08f20a6c2a4446386ca003222ac56f0ada0d0c236444580760774338442f8a1e10ba220c385069510be2b7842e887b15bc26684cf10ae10be0ef8a98884f0e6442c441386d60dc4478440191fe0d9c42f43fb90ba242c1b388fc87d3212445b83671169094615882510df61c9c0a586ea879b240c47a836710a90eae21f843d11f50ea602e82668583165c16087d6872f1cfc24a873686f30bcc097400186c60dfc2218a9100020d2a131c2630a590dde1348aa2869f0bc41228336868f2a041964305863e2a0a17ac03b03ba05e420f89b8831b09ac0c642dd83ba26aa143c385005a18dc30442718b1620fa130c94d032a259212cca6d06720bc4125425793ee0eba11cc145056107d653a83a88143062c533841f014105de0ba81770016107c55d413d860a04f20f7c2f314d906c618181f482830d8c2094107824609a452c81b081970c1c3d840a786121a62020c423086212b200dc3ff08020ff43c740078036140402085150b2e189c00380a68037041c27c801b05ee03b42ac856304e6095426184bd0316032a083c5630ab2165c0038041020e09541a682b0820f0ac451c80ed069a263c08e825700d20422053ca39056101961f383ed0755006e00385970561005623d8436800f001c280801505ea13cc03284ff09f2102c0208563003612bc30f83a7069e0d142ac854f04e2149c25d401b8a020bd42798065068629cc05382f500ca098413981710035029e086864a800f00542058041101615642b180070a2a029a003c0150ab2158c20580411016001c28580a787560de417a8a93081605bc0a040078082102c39880150ab2158c130818f02e2157c28d8a2305ea2a4c2a785971016073c09c84cd04b20ebc1f48527038e116411c8287000e029c0da8106814f25841b28962800f256c4bf897d12f624f44b6897912e207bc2908441091a0cf402984630c76190c31285b7000e029a143c287036e06e41b889da850f0a1c0d989e706ce27aa143c9fd06ce280211cc239050e24ec16e895b12be25744ab85090c010b760dc89f313ce27d44f58443091a15d424c85fc84b30bd42058731024a0e5c12c83fb068e192c0868272850f277c4f0895313c6276c4ee8601156215d2138c53102e2115a0e3c437038e2982083c95506ca255a080c41f14e900562058041002a142c27983ab0e620ddc2b18559095a113c13840158082102c00a8a79028a091a00ac1070ac6144427f8041019605140b2840b101604dc5338015001604045314259869a0b5c51841078ac60104083840b050e121c2ab84f91362202c12c82dc820f146c30884bd020e032a138ca3105ae0b4413841078896041c53b401b84b212ea007c01b001e025a032c16300c9079e17a81e7137e07a2020c5630082140427c804f01950b260d288ac846b08d4525427587ce0fb41d240b185de2a52020c5970ac60f342b1804104ea145417a840b015602c438182c884eb165c1618275079b156415880ed069a047412a8257125109d6161840b016a188c2af8274859315640b789a504e209cc0b1845484eb17940654235932206cc0db88e281971a3c222406582ce079a020c2c30196143428a823506e610bc020855904ea265c077838f05922b2c2f8841f00c9010617b83f90082181211ac59701960f3411a40cb8b2e032c1e3839f0a22109c11ac2350561109e16180b50c461794213423585862a7c2df40cb8b2e032c1b982350a0a16242e9c9a10561167e1f886ca8b130dcc161840b016a0e943118361084f08b422242358586146c21784870aae181413a899701de1622065c2c30b2e032c11a8559007216fc1584235846a109c161840b016211542ac8a7504ea289c068c44f0959032e161834f0b2e146c2ab80390b7e032c068822c885f029421289a7071d0f3605a8246807300e433842dd890a121c2ab8505136205a416e83cc8197026406585d30b3e0ecc21789ee8b3f1ba40ac872488ab102c38180e8869f063c1a7859f08a209d2146c30708aa0a32078c75d100a020439640d587e60fc436140d1816a0ac201ec2f701e200f409740cb8196034406680d5126d1a3e532868f033e06d44a5468f94ca253c0cd8966868f095c16f8259068d10961fc838a846b109411a40f5889e03d2213c41f084d19761f987368ba7174c39181570ead174e0ad81590dcd08e62e9823904461eda2e9c72304421c2a2d3c2f513290fd61fa83f10ec1168602f8267806a01ca132c03513ed06c61338264835b06b42d385a1033206c449f45a7835a06e40d1893e8b43250c0d2899e835b16842d38195035a24fa2d3c9cf032e259a2d0c9ad134606844a340e981de03a44e0458995960e3a222c445138627140dc8948888b11144ad81a312a5)) (q (ReplayFast.packedGroup 6 0x119429a80330ad600bc1d58567090618b4527803f018e24cc47f8463112900fe01f8050805f0d5c0268005083e005c02c8535096211f423280330ade011c2ae80db11fe225421f802f090618b43158a4f150e0d2c02a837b113a129c033892d070a21d432b898281b715ac063c573107d016600b80330ad615642cc856300b2031c41140cf91ca06e442b40c7899e051a00bc535009a00142158033002e15642b188e308f200fc01983e705b6058c06d405985aa0b6c02c4017806615ac4918573002e246c21788d109ba209200bc57309a204ea002c04d006615bc2b6856b02c6001421b8017018e033c2ac89230ae61b02067c465067e00cc2b581710876033a0b8c55d009a045c11a818302e1045e0088072818f058c2b6856f086e00440bd801708ca013419f803305aa15ac16f80c70756033c0c781cd04e6045c0b8c17110ad07362b58033067e11941d580cf04be09a435e803303e1063e2b58033067e11941d580cf04be063c13481cd03e3051c26d842f1112232c4dd88d6839b15ac36e81a50ae6158c15c8abb118d063e026806d046a060e21781b911c9031e008817b04be05e401988f5123e1484296888f04d2045c42a80c7123605c62178234818f00cc35e84d511a2077443780c70d0d001629a804d00660f9c16d844f08a600140a384cf09a2248c2b188e308f204341a340db868e0cb42a180db1381051e0268033123623dc49384db09ae1484469892d0ac6239413188910372045c21e4005809a114c227843908ca00cc002891b11ee249c241862d0c56293c543846300aa2244086889a800b1234229843908ca14d4026833f0066001448f8521027615cc491856311c611e40a385fd0dae18920a3c055021a226209dc56b107d00162468465067e15ac241862b000a166c40e85371049001623284830c562a1c002835e819f133c24686750dba1b3429b864e809b051c02680cf0a2604ec1e440cf889a02e401982e105b6033c2a9858104221f14036856b02e22094399823b148a22b415e872882e301b4259872f0446291446c85610ae605c2067c485019d05c6463819d11b5033e22680330ade15b40b186bf086d01360a3844d017223e4015804d0066058c19680cf11aa10bc289877d124a116422181451522092c2fe81dd149e110443940cf8ade15b4067867d033a10dc23788c0828f051c226835707da0f9c05c8265075d051e0a3855310b9051e22680330abe15ac42f8827017201762b98858806707c4019805d089a05c40c7855307f6060c0e680b90abe051c200824f10b20944107885684a315bc34e420f8ae6083a127c03302e2063c0c1805d03e207342af8401028e113405c855307f615bc1b388f90ae6093c25388f7041f1344107424f899a083e2b58485107d07360e6836906ce23ca0e6c85306c6213a0a3c03302e2063c0c1805d089a157c200856502c615b42b7843705aa0b6c3be8333028e212c42683230d71060e0198171031e07c402e844d0aa60fec2b7856d0ad6058c42888f106de240405c855f120e24342b9818308de1b8421b4183806605c40c781f100ba21441f485650342237a0b8c0a500ba113401981f105aa0b6c07c855307f604ec05c817110a2241c46680cf0d3615ac0c1855f1219060e2b983270e5905c6019805d03e203e42af840105b60b5409d8337089a02e42a983fb07c205c45148a39026105c61f382db0ad60944507814710b2212c42685730646204439681570eb9051e1b388cb0366237205cc469017104ee07c83ed07c210bc16e839281f30fb41f0838d03ca0e2a02ec05d006607c405283cc80bb00cc0f880a500b7104c4288365109d01662178330808b06940d1884c806707c401a8267008a0d7401980f9120500ce0228033006a0d74133805d00b2016c05dc13b11e9016e1b288d102360a7202cc045006600d41ae817b089e05d416d826700b20f9c02d814700ba0fb41f081dd072605c41b2891b1102226405d886e82e323d445a811b03462372022c26700b20f9c0f883ed008a0e9a09dc8b5033e232a022c26700b20f9c00c81f10ade0fb42b68163008a04ec481844d041e10da09dc26703e203e602e88b70346046c46f404584ce0174022836502760aa40d182d505be22d408b80f882770b5416f811b022e237407ccaad04e50116133805900b6017402281f102e2073444088bb1132093c0f580f90586238a07cc46704f6060c2e48277027603e408b888e849f226445d888105b60f9c0a3856f0ad60b7c1aa85030996093c23882bf054e248447183d304fa1c3438f435587ce0fb41d741cd84ce01640f883ed07ce11341aa417184ce01641f3805b00ba07c41f68171039a083e23483ae839b0b6c170820f07ce051c44088d111320a7415f813b03990a7645d819b11c505c616d82e104ce016402e820f003215bc2b68163086e11340b888d1145a08b210ac2e105aa05d40bd844f03d107c60f885a1042907c60f882a5053a029447a439b802a0db645d819d11a10a760f881a5014a03ec45a4281891a133c24d421583e2029442741f182c615b42b78343050210dc239845907ce0f841f682e30a46005410a836d06e210fc19e85a110a6212442e88590736210c0f8829d02c210f42178857091a12dc31d86250a42216c0d1855d10991076424829d833e212a140c21506da) (ReplayFast.packedGroup 6 0x142268357006615bc170856d05aa0b6c0b18469086e0044096817b008e13f427c88cf03d22464028805391c20ccc19186b080a30004022800500e206344468915079e1b2a023c56f08d20fb41f3856b09960e9c02782091172233c0cd82c311c10006022800501f20d5c2b783ed0ada0f9c2b58163039a00042268469086e0044096817b0006011c26583a7009e082402888d3117a066c16188e480a30dfc363867f07861b12023c2e105aa13f40f4801107c205c451c8094800715bc1144001808a00041bf83810006246c0f2886e8007000c0e6804500020dfc1c08047099a001407c80330306246c438829f088a114c441805901b5011e00280f906ae0fb41f3818f123621c40f3826480030734022800501f200040c780471236014446884e7105d01460c7891b088600cc02888bb02e21114102886e808f000400280f90066205c0e680010006014400280f9031e138445e81a50346011c42b4003800a098c0e64001839a001407c80bf000207940c1886f049e09444304001899a07340228033020e1404133891b11a20004440804f117606740cd88550236238a000c44300a603141e281410c1a182c00182b3149e2a1c2d980010146105410c849a84cf0734083850104cb0014131c35707da0f9c1d38251809e094445681b7036a212408d88b284a306940cf81a31096046c464420f90ca067c4314107817e073400280f906ae0fb41f3851f018e083c1278107088a218c0d281a31082046c433410785c20b6c43b88610346077443c8aa3020e0262127c35707da0f9c450420f86ae0fb41f3886f03cf00ec0ee8671074d02fe26681cd008a00141ab803307da0f9c05f80c703ce246c45d8443040b17d402641e7808a00cc0f340bf808a133405f81cd000a03e4019844f0306079c46882051102013c45d4205808a001407c819d03362154471833b007e247c44781f1879e20a20f3c45f087e1fd205fc053017e228a0efc3ed07ce031a0bac1dd02ea28e404c418f8ade18520a3c25f1375011600280f906ae15bc0a388f5089a063c02288f6831f051c47a800511e60d5c2b783ed07ce15ac0c784cd09a6139c47c88cb08d2132c10483a6831f063c0e6c357000a09d20c7c18f0926051c47a844d000a23cc07c856f05c215b416a816308d210dc0088179039a21a40f4838309fa1b1a0e6c14711ea11340b1856d0ade11a421b801102f605e400280f905c20f8414f8a3903cd063e002817186ae0fb451a4147800a23cc07c803308be051c43d80db0c0618c40b888cb0306196c47b41838ade113c0ef84ac82e300cc0da81b709d62374427833b0756120a0a3c00506ae05c446e81a3028d05c600283570236213c0d28147916a013c13a40db80a60d7a063c04f074d01760768098809b00b42204045894e13c413a4005808a0174002804d0a9e23b40dc813b10b9013606d80450a520174002804d018e159c01983e705b606e40d183470536044442440c785b600cc1f388ed068e0a6c08880c6808b0174002804d11c6248409d8855008a0a6c25740f18a06014206dc005009a036c48f854d1241036e02e80db00ba0014078854d11d903c60dc813b0a9a217206dc8eb0372068c42d83a911850176002855d00ba1554498405d8aba001402680330aaa248447e845f0756158c49a805d090618b452784630232224a02ec4df09d2002421788d880b30eac22f8ab2800b001402ac113008901260198482808b00cc00bc3e705b60d1a002c045000a005c266804d00aa145428180491239015601983e705b6016411a4049809a248c47184650ae601540888855046a068402488ba80ab238c29a82db0ad60b7c44c82a107a609fc3fb4049809a10bc48d8443005600cc2ba85fd0bfe293c31e834b096a0e140f582f510dd011600b8005099a11940268033087e011402484830c5a18ac5278a870c72015444b8111109a08d401581a5085e140c2d188b311ca23a41c284b510ce07ac17a4049899a1194026803307da0b5416d83e10ad6068c0dc81b5090618ac543863900aa04ec11a88471092008c21785150a06217c42c84b503d60bd41c9813510820cd419280f0808b01140dc813b046a1454281805d10bd011621f84cd08ca00cc02288ef0ae6120c474862b0a062a1c11a80550222225a022c515119208d40cf83a91165005e02688f511ba06e40d1884f075222d2002c0170ac6012400b800505aa0b6c2b5813b01b6166419880510089031e06388b2827700cc1f382db00b304441a34049802e001429a804d00660b6c16f891d0ac6238c02c811111320a84024405990aa238c02c84ae81b721640dc88e8808b011442481b91165031e0d2884c80b3014411a4017802e00cc2b58059104e161c40f40598066208a028c56f0ad6081423a404782362392011c857085e212a00bc00508ca01340198923125e23fc21f8017125a008c46d84e3090618ac54383a106be014c4424023802e24b42b7856b0046107c2658205118e068c0d288ef0236217a011c03300460a7c43a83850b4617cc5438055113a011c51988c6808f068c0d288ef005f043c42f4023804600b40bc81dd10e9005e21f80330ade0794227842f094e2a6443a88db06f6073c016834b0bee16c404383a11109001600b8059000a136c26784d711b610bc4964005809a001420f801700b2)))) (q (q (q (ReplayFast.packedGroup 6 0xb842b682db02c6246c47a81e5089e060c4378015086e23441c088bb08e6247410881ed0f7d0036019800d004600fc01d891c807f0b6c16f803f00922b32029c61700a3080c03240498bf6044408d82a0807f00fc46081a3023623a201fc03300770f9c16d83a30a85008e0068343000a00cc2b7856d02c6215442c884f08761384239837f086e114c42d8023108200ec32d862d0c5e2a5c2f18497083600fc424819f10960774551825f0a5500fe0358617009e212c42180c5078900ee42a846108ba212442e806b0c2e0d6c11a402386fe138421d86210bee293c31a862d09061054230849b1092074c03586171095003600280330b422154427845b0046212c01d8841001a188201dc00509620ec407c844500c9008e00285a1109e0dfc26984b109260ec407c82170a3620ba00bc0cd07890036527862d0cb50016000803b002e001400684551205003622682a510a202e40118906800b005c01d8005000200cc2b7856d02c600fc4788903067a110c226804900e215744458909001a0f3c2f9804d0d9610da026c45908d211ac2378907121622dc246852102c2166a024c00111be01243be81b31199012646f846f034222da01fc017054a015425e4017802e00ec01f8001009204ec42840498b42109a01fc0170076000401f8907036e069446680f1116d00fe00b803b073203ec0d288c0802f00ec23f8017007e012411a803b000a005c0298049099e116c01f805100ba293c0dc8005087600cc1f382db11ba00ac02685a310ce0dec222854280bb116c267848d0c7606940dc806311650146002843b00661dbc4278005087600cc527804d108201a414f404980a600fc22d8005099e123421d8033009218b43158a4f0c7201442ae806300be213c42d804d001a210402e884480c72b243bf405f8aba293c002843b0066069445a88c3009a0034431888700bb07741bb4051909601441644049800a10ec0244053807e116c00284cf0876000401988f1119a214402986670066013443581dd031a2a8c4848269001a222a029c1b911bd00fe2d08023806a12c41f683e704ad005e01d80170b42008c0db884e804700ec00b845b000a133c21d8033050e008c0db8841031a216c3338033001a2114034803e8047085c23f8234802f00040028033087623c4143886b033e06dc45b85bd10a100160008033002e23c4482844f085e2334011890300a6214401a817b04be017448384db036a237c19d826912120014445405d80a6214407a81cf03ca21ac0168023120610bc466803309ea063c1bd85a30bee16c4043887d009e01660cf88b680a7008c481842f008f06dc4664023885e23342278507004621440ce8581116d008e466803305c20b6c01a853b017222dc483821103da1f0c26e819b121a158446f401782c60a9400b891b089e10bc00a88d11176067422a4017804610bc2d088570066033c0d288bd08f618cc00b402385c20b6c0238053115a06942d0802280a7067c0db85a11091014617082db008f297c3bf403b8002058c07c8901054a243c01d8911089e060c00a88cf033e22e201dc03b039e23cc0008901054a243c21f803300be0144470800112020a94023890e80a3000448082a5121e00ec0e788f30066014445c806b00a618a44894053887e0172028c0011202014448a803b11e60164029405f9226017624684cf0c0212643164059854a243c0d2811510a5014e0298173054a243c230843f068600cc17083ed05be0fac0b1888d001a293c31684830c02138c48981a5119e214c1d181dd00be01ec08787de80a70a94487846102c210fc19e8343006615bc1f6856d05c60f9c1f081630a4600fc21b8917111a11cc290800d136e244a028c00112020a94487816308a600542ae8100807703e4019803b10da011448888f3070a2062023c1b50372068c46788530caa22e2022c56f01a100ee0008901054a243c479803303ca00ec551891102f2097c2298915008a09a4446852d000a148426f89170aa22462022c0f900b9001621f800d0a5a293c20b876e800300cc1ab800501f201140008047121e117c21f8051122a0164488805300c621b4551805d04d222342318a4f0c5a01d446784e3090501d61ab83ed07ce079a02ec03b02f22a8c16a82df00ba2a3a031c00501f201140008047121e0d5c028891500b2014c488843f00660fb41f3804d149e18b4031820104d223840d188b90c02031c4894063870a24540f8888c80b300cc0f2844f0306233c0db81b5033e214c47088b9006a177c01f8215122e051c4464053839e01140028001008e243c21f80331222014c489848d099e016443683851366013202cc001000a011c487803b03ba233c0db819f10a614ec45c405380020014023890f06ae0fb41f380c7117206940d1885302362382028c43f00660fb41f3845300a6233c0c1829f122221b41c2804d0bee18d402c81cf0502244c06388b9034a068c028405988a605e4250803511c206e44294053836e06d4028c85306762382023c55b000a000401980f9089a011c00189130306233c0f2886d00ea21fc2b784a70a0a15b40b1805108de018c55d8437002205ec15c8919119e0b5416d805280a30004002891501f2113402380031226060c467804500660b8416d88b9042207b40cd88e100e222341e787c0808f00141ab82750002) (ReplayFast.packedGroup 6 0x10941c684f309ee27c450d81ab03ca009a00bc0030d2a00c427f85030522005a018c00300a20064008805b09f200c4006c073001900c6001805b0a0213e4028869500d605640ab805106f6108c0088031004e05ec02f89fb002d00c61a08031141206ac4f24031800613341a18447006217dc52785d70c5a01b40d5848308be27a2036ca1913da07440d48193047e25cc4c689d280b7000c028806b0f120f6c1a0838f08460d0c1a2805b09fa286c063829f0f66275202dc0510686285434a8341141a01b41b3805b12ed01b602889f10006055c0ac806b143e0d04506838f06f61334211801100da009c0bc817b03c6017c022801680db07440d48031032625dc2fb89d50bae19340f5823e80d7000c2118011094a13cc27a84f709e227c450d81ab02f2009a034c3c7000501461a2834107620144212804d809a1a52032c00300921b82028c05100c50156370858b0d710146001804d0d2a13cc27b866300a1011e2bb83010612130c355403b8db61a9c24a86c8802f055c0ac867a80071b540018016806712a41c540178db600cc00b842b0862132c01d806509621b5437083c30b0e0ffc02f815106820d141fc838d00fa10942498069008e1a5c32382370b9e09e416582c703a9011e1a28341084a01a42498697046e13b2019c4b1086210ac265803b00ca1a2433c84070daa161c019866f0c0e015453f8680802f00ec21584310996005c032832c802f1b5402380170076003402dc019022d011e1de83b30d8d00ee36a839d085610c4265801f086a051401d830f00be048c1798047066a0cdc2f3815f023207fc12e8a5d0265011e36a805f06860064008834100e6157c1e4832d008e016c1e6403b885610c4265814500761b52034c34506820fe4048838c80cb0d0c1a2840b016a0e9a031c6a102a21a1a02fc05f0cee0544345405f829a017a02ec2f30661014e00186d480a31ae401fc15b0d0d00ee35081530d7100ae1898050800701242b5840900a601741e480470ae200ac0018593058a00fc01d805f82ae19e202ec409068600641a2801d15160e92029c0e500b20e84029804900aa102418f8395001a1afa02cc09b0a9e160a02ac0550d060efc35e405587860ef433e400d86860d0400686ef06ca0dac4b540538abe154c4c540518b2616aa01fc151029a19ec162803e80931644024400d86860d04503800d1421013e1a2834109f613c4212404988120c741a18019068a0074024404d82ae1a1a024c4bf075e24ac05b404782460fe451e4045862216d201fc677052e1a2201dc68b052e1a8a01aca7b082100ce33c85c50d1100b615f80b0805700ac0aa814b0cf100ae33b814f0d15008e1ed8132802f108c2158488802b1b6c2c386e0801b0dc44b7400985de0b02002c2f30b51000e34681288003029400283b1000200243bf806b00a6058c0008009002a10e400182a5001a0014019801711ea2344015837f0696034c2738650802f058c0008009002a10e45668003054a003403680050066138400b846d149e18b40db8235052a236422e8482802f00340db88ca8013003400082a500120db40d281b7115900260018001054a00340028033001223d445d802b08860dfc1a585f70bc6005c0d088e30ad60f1426684e512460cbc2cc401780020a940068005076203e406180c9110211144374009801a00240d288b480130014001800d006611b4527862d034a06e4459865b08ba1554462400380020a9400680091236000c0d288bc800700240008017124a01ac30b8002802f000c00480050002005c45e877f09620ec4028401780120004152891b034a0032004c00900020a9400283b101f2058c0f2844f0306005400b8381041e21ba00bc1630002113c00a8005076203e40c182a50175002600283b101f2002447b81830005002600082a5001a00141d880f902c6002448d844f03060e6a004c00d0056001421f8a85149e18b4000800d000a0ec407c8033000606e40d2818311ca22f42aa806b0c2e0024492845d09b2120a001c00300020a94006816311a2234c0d2844f002a22b2001c001054a0d0c0068005076203e42b68163036e067448d88bb031e011423d849e8003003400283b101f200040018903002e24140c18046802f00044788003120600141d8800d00660fb41f3846d149e069431688b7018e18044834003801a0004478802b000a0ec407c803302c61134001890508860dfc1a585f70c6a008c0e7802d002e241a016c4d31455008e00088f1000a000c482837f001a00ac0198443069617cc226833d0ade15b40b181fd025a004421b846f009a22dc48481a104d6237a006c005076203e4000803302c6003422682a511e2000c482837f04ea005e2b7856d08d21aec21b400380020a94478844d000a0ec407c80330ade15b42b5816303ca063c001886b0a0a241c1c0890d0d7610dc235881b1215003600280010066003447888511206008c482837f09c200b443586210bee178c00b402d805a00d400283b101f20f840ba402d8002240c4668059000a0ec413a80050762077a011c00111e210fc00283b101f200cc0f28183031e011443588cd099a073c01683810c4217dc52785b10c5a021c43e8059009e241c22d8482801b00141d880f902c60034011813b10ae113c0c180150839008e0068343000a0ec407c80330ade)) (q (ReplayFast.packedGroup 6 0x1cfa06dc0db0b1a09c206dc8150b0e204a065c0db015902361808309019501ee1ef807a81130224046411582ae1d1a089c7970b0e1e52019c03305c9043e0ad878682031d042c3873e815302a439540fb803a0edc01a40f987fe00741de8a7b14fd03d60ad875a811b023400a40c78e76031c07a80f90f4a08743e3823701ba20da020c5910096190425f853f00821462024c31b03860be407880230176012403183e51461008e07e80e70045031e39d883501f603d406388350e760404086c3110217165c2d540c78e7603e43d28835106e043441c80c7021e042c3e3410f87fe0f0c25981c1051e00bc24a809f10561e340ab80030ec5043641a873b01f600ac07a410b82a205143c64107948219aa07ac83501ea1cea067c001019d03e641a873b01f204060a8878c81f31cec07c883501a603ee0ab876281f320d407ac15b101103c617c829881d30b1431f40e188420b142ca8a6c80cb02241ee806500c6038a06ec243052500ee162803a805b090401640c3831610a420f85331339000e205808f07f2000c32580c300e5036e0dc837481b30b142c9825881ab075c0ed82e481a70c4402980eb011a0de202dc52f0a62016a068c0490391033e2a585828157164405540cd8b9a06fa064c3130b2616d2063c587106d024e2ea80928143274405089ae816b164c05a40678bca299c0338658814b295451c85bf01da0f740448063014a0b5c071806480d714fc0354057881215fc29f8056818b0b0c4ec40c38116018a055c641097e14fc025804100d6121c28b403d88a20d4c01e8532800702ac00140bf8622014a05dc31b009204fa05cc599004902de2cb8044816b01140ec40b1863e014a057c0e700c902b650189810342275a049c3030302088c0f9407589de19142e240118ef61c740a887ea8007102c1b983f9009a004416d82d51502000c0994011824600441f7406d85ae28fa000c00100e9000e000800280d700040364069800201aa032c00100d1018e000806480bf0004031405b8002017a02bc00100b5014e000805680a30004029404d80020142024c0010099011e000804880830004023403f80020102010c001007d007e0008020802b007c000c0930ac600040b28163002a157c04940a587b62a02017c30903f10006000802f0b2e024e34280930d3e05443694093805e0c44342840b15021b4c0ab86930622049417981ef146e0f84085813280031b64000802f8d0a1adc0ad86d280031a143698001049605440a2869e80031b4c04986df0b0e1a1417882410d5a02b40008151005e1a7a049c6850da60294092809305e6055c34940ad862202960a8869e805f0cbc0b28125146e0f9c46380a51502065c0174001886610b40b281630ae2132c2598001146e239c45f81951149000600088e9032a2302054c58b0e81029e22585f90af5008e0118a8080c70ae4031404585de011200ec5870039000600088a6814b000445440a3860602ba04bc2ed03f5018e18a806280db017c036405582d2015204ac25b01fe2a6a049c16702d215ac18982e4812315544c54087872e1c1203ec255056e09ca03ac4c7098a0082039ca3105a204d2001c00301b101c600185a680db000c0e3406b800603a2034c00312810196001818880c7000c0c3405f800612ea02dc0030721015e0018a1c80ab000c5104053800602b2028c0031381013600180a88093000c14540478006127a020c003132500fe001849c8067000c0e24021800610da00fc0030041006615c8a688023037407082d10265000e36a803f000500361de80350915000e35c86870daa000c0ab869480070104019800d1452000c1a18011079217c2008c00d0622000c008804705e200640998a47021a050a00bc30d002d00761ff848a80230034001842b00220c3c12081c3009e084a008c01f0032004400e8056808f0c3c1208664806f0c441a740338656003200bc2b5006d005630c8015034e06ac0c989ce802b005c0ca81ae801b01040068015026e0e7c311401580820b14029842b086a1524188800d0daa108c0198585002a0a442f38513155d00ce36a859f001a0ec402980330822186c51786e10d5e0834367404180c61b52019c3ff07fa1b42006c041001a10c42118345068200cc00183430be10106020800d00060d0c0088341003a024c4cc4041801a0bcc1fc800308560d0c00c801d026616b40fa80b7023200ee1878243066100c6179848e801b1b540238343003200441a0800d0082284c505807300620d9c4ba40318d761a94008801d012e2a7433e400d80620064008800d0d7d00c62498003006200ec2cb851c806300ec008842302f2009c00c801f003a090c02b80730d0e1afc037856504c1000e00186d4802f270c0cc89de80070144001804900aa005c06a8051009a01941ff80310821014600184c300a2161402d82c503de018a02dc05f00a210ac00c83110816188c5408a5b0b0a000c1a780110846179c0be811302220ce427e81ac80a312c400b804d00ca0ffc06a805114de016a028c01701aa014202dc4110c3628bc2bb8309060e1aa2028c04d00ca0ffc25880350b8a029c2bb404f857618fa026c017008f1a1c1dc86c88063000c258861b145e011a00bc003078e01340018049002e01542c283450682109427b8290802f014400183450682005c02783f900d2) (ReplayFast.packedGroup 6 0xac00d80c707e21d0439f80f702da0ef40068721004e104438783c90c36023c524808b145e1124048401580be00a406a80b50056006c19682c507e21bf41df8411019e1e5430e807d0b9a16943ca82f30262037c118848100de009c0de84ef079205fc258808f1492022c04a801500a2041403684a281fb1de40a8871881ab00a4060c0d5018100361ff800d0659021e3c180df010e1dd203ec01b077a01f2071c1710f0d03860e082190195037e0b68778816b037c0b880b501bf00a4068c1530159033e06787748197094c15685ae817700a43b640b580521e1a058c4810659024615e8185062a038c00a4087855a0604050407b855a15e202dc2e9024500a60a280070052016c00180b500f6266c043815b0f42200c40982ed010604a2043c15b0f7501ee014805b016a2adc4da840d063e05140c88003133601ec12684ab010e271c088809112ba06844f0405b828a00a402d82f301c1016e058805b02b6201a058c73900b700a409f8147028a031c537805b02b602c41e183b9105e043440140b182b60ffc1f884110c3602c45178311041a042c3da80350ff9016e53780cb0e1e1c14390805b041a03cc336864b0baa02740514063811e02ec07e80d100c502ee18d80bb1502039c01183e301bd04fe09f8147005205143a08007102a1f343d588310622042c1768083025220fa0a3c003005104fe0ad874082470aac0a340298052055c0918159027e02cc395413f81b21caa091c02902ae047c39d8145000e05cc3a0870f14de048c390410f82b2040a014c10f027e02cc02f82fb0b2200a209fc0f501b3051406c410f81ea29bc188876b028a102c54080f3000e031c087875481eb03d4376412380ee1242087c253055a07da02fc179024605ec08786fc801f26842df8aa1001e03b4161805f027d05ee12f817480fb01f42084107820e08320bcc25f02ea050c12f8175024603020bac145000d05ce3a481570e09048e091815302e30544395412381aa04e40a140f781ee016a03ec61b145e1e0c3cb820d0f19017e07682f70246095418a805f00f9050e16180ed06f22684550800f028604fe32b89a8821316fc4d0800f15420422088c111156d03fe3b5858b0eb502462b1809080bf072c02f403587fa0f0c01a8a2481f31e542c6878681ab05440a686ec819f044c3ca879701f21e2a060c1150df902b60ad86fc8147070410c83d680bb001c3ba81510e1d016617782c301da042c1bc82d70181015e51c83e101da048c15f82ef061a095401880d50fe100de3ba81530f75007605687ba800f001c00e87af0f7600dc0ab870e806f03bc3a6401d80ae001c02c801d0e260bc40678057003a001c389873b0e3605cc38b805d044a19ac33685db0baa0c442058a6f150228c438880f3013a14e4051401d80b2015c003801d006e05c407f40378b0a00dc09f82c514a500de2c280370fb5007602c8057000e00743ed817185e2033e2c985ee803b015c3f4805702e6031c06787e707860074337860707fa0fd420840cf80b2001c02b80d30fba1f543a18171019d05ce02c8057000e0cac3ed41719452101451487d307721044537861b149a1f3a02cc05700b21c6209fc7d90b0e1f72067c1570e9d016609f805702e2033c162824b00b105c609f831100ae042c067413f80ae03fe00387da819f055c3a840798fce161c3f4405d8e36007438b40598622017202bc05900ae033a02cc0cf060a033c003805902061d6a02cc2c300030c7c072805500f214c40008058819f03fc00380cf000e040e0ab872a819f033c07fc3110bce0afc07f80bf0ab205ba07fc0b70622092c51640ef8622179c15f8a39014a0f6c0b48a78819f1d6c05280c7102a03b44a283db0c46201c1e589a11006101416187ed0a72015429480cf05ae2a0407983d50c2620042be83d0819f0b0c4a840b18c3628bc10687ec815b162c3e64069862e095415b810280b714e4106820707a9001e0ad80070e320294077405781ca0c7c161805700a601a40b780c50a5e033a01cc221055e051a003c15b0e32056c19082c3000e03bc4d08a3907b6016c518803901fe045c126807b0956021c329405b863e1d02003c15b064215c41ff858b0162031c0778a3907b6188c09f8007049a01ec2cc84ab010e27e2003ca3907b6188c2df865d0586015402d841115420b0c1d886270be22a9c5358361000e02b202ac34d151a0152077c15b02b21bb2058c15b02b226843764057863e015c06280ef016105a62ac8039934200e42df40ff93361d02014c1250ad60c7c04d898b01ca00a455b40e381fe2aa206fc2d301c500a601480de82cf15543204165857a040a0b1c7cb03021fea0b0c2530ad206c416785730bb60a120a5c2b70285051e1808248828709544a841418b8204f2017c22b005d01d6259822b00e90466243801e817b0464401407b80f602f209fc61b145e08343904137826e1eaa09dc495102504de2c587a0826b1e1c2c58796825b1dac2c38768825312541db81290ba214f2094c3f30c0e17a41c34077861215a403b41198b1a20ba057c0eb015d01ee08c807a81930bbc064411b892a087c276407b80f61ee411b879880f708ac10e879e80e728c416c807b00e5046611e821b04661e6a065c30706121c1a019c525006502b605680cb12d206944e840a38302028a08bc72b0b1a))) (q (q (ReplayFast.packedGroup 6 0x23c045854f0121004600287a702da20ec41683bb0792009a001c0050002002439e814f1571000600287c9000a000c00e8001002203bc3f140118056004401b80050f221fe439e883d1076027c5554011800a1c543e887770fca027c09e85bb0b8612cc2ea87e1065600a43ce4001803a004401080a5000200144d082c300121fe441687a7106620f4175853900aa14bc01e8039064a207c1a4854d13fd000616180a50001008600280030fc50076001801d0026015c0a5401d94de0046002879100220022009c0050fc500460a7873c800700143e480050036004400e8003044e20f400987a705fe0c8453787f90082016a001c0050036004400e8003105a266c00289b50ff20aac55b80f3044e0bfc1748025107616141dd83290bd617b42ec85a505fa14d42c184b10236004c3d3401d800a0074407883d0622043441985ab1076161400987a704da000c416401d800a00ac407401b800a1cf2008c011000a0a2439e4011800a1f24008800900360014179873d0f22027c090832b0f4e165c0af87f900ee050200dc005003628a400884030e7a20ec3c887c90f4e009404f84b303821614017401b800a00442018569105a1cf441d87910f9220cc1fb8025096608ac1dd81210616027c1e585850b8a01d413c86690cda0f642dc85d506fa035c0d2804280230014004802b1079003600282a2801300144074007800a00943934005800a056c0ac86ed003a0344002c011000a0034004801b0256001c0604009800a0034004801b81d20044095823880130044002800d00360cac01081570e76002439f87410e1e12cc0288a6f0e41008609580c08037040c008c0050022006c011875a80370014006832b003a038a008c0110042001400d875b001a03a406080c70ed21d3400384b300a229bc3aa401b800a00345148389018e006c019801d02a200143ca80350ee9006e002800d018e28a41c4881301c6011401a87ba80230044376872b00360014069800c80370024002800d048a1ce406380310035011600280490019004601086ed0e561cfc1ff8005002200cc32e873701f61c3a010c02102a200243b5801d0f2d00ce00280e90019008e195800c80431d04004c0090042043c07a4021803a034400e800901c500760028013001900460028a29001900261d68008801f0c4c2c9835880130034002c0090022036c008800f001200142c2802301f10046008800f001200140ba81348023003c00e801101590076008800f00121e1a007c151001e002408b400f82a2003c00480a8801f0544004800f003a04e42c282b101da0314320804b00d5003e00e81390012161415880210b7e003c51c8aa1137a12fc0258a75131d00862e98009804200242c28033008e01140894047801200cc0a8810080670324010c021001200142c280790ef2008e04d84c9000d00261958005004601340038585006600240028023009a001c0238114809b0bbc2c285a8808f0544004403786560162019c2bf05de03b42f3815f0212047416b826e8013002419587048013008c00481cf00b21bb40028007029a1bf2011c0050b0a0084011800704860a42011c0050ef100860a8801d800a1c62008c0050b0a130400340058022001406d80050022161408082c5003a07bc0a88112803b0014008812d000a00440ab8100800b001400880a902a204d40a28005002202a40a8813500460074009c02101ce02bc023801301110086078805305ae0be40978065026500760088005003a02a40ad8137043a00cc02e8021008200da023c40b01d6039c057804d00e501060e082ed04be091c0c082ad02da058444f81e1115500de00880050152056c40a403380220014054815114de04d2002c25f00460bcc2c2832b02620434162815f00660544002877501861e0c0c082ad133e05b43b6403380460bcc2c2800502be0b14195810d04be1614387872101861bf40c082ad116201ec38240238022008c054815701fd008e195817305da16140088293058a085c121802302a2055c3a6874703820c4453682d302ca019c3aa830303020ab445781610ed5008e00882c505da161438786ed0382047c0a686fd062229b416981650e420c0c15681610e8100863f6858b0ffd004601080110ad6097c2c28117081e056c0a8815701f2017c206898b01360c7c2a280e50006008c10580bd095601b409d822f079227ba011c12505f20184078802300650086010801101b1008601580c0802302cc008858514ae1614320804b078e14fc0558247004100462c28319002224ac1584011951200dc0688010806f161452b82ad04a6103c12f8585006e060403e80470812190405389c30aa6010411640478302085c12380f10186273428785130c8229f44e7832d06a214d42a6804713960a1422b83710bba05ac2e681ba80fb16140b3407b85da0382036c7a10b1a1ea202fc75b0b1a1da2010c0210a3a147c25c81188077060401d405d811a1ef418187ee80a3094c03d403b8a72041a014c3030145005602e87ac801b003400a81510e09005605d800d802a054400680290f15005639c800d816a0b14014805f01aa0bcc006810b0b2e00ec1868051002a054404340518056031c00dc6fd0e8203dc390401580560054379871b0e2203dc063401582a21de2006c029016a0354179805f065a03f400a81510262) (ReplayFast.packedGroup 5 0x24a002c0170622102c54080f3028a29bc01280c7003616141788597001e10840158217009e0014156804b008e120400f4005800a1204025803b00650016030801f008e00140198253050601bc06685dc803f12cc0288a251486012a00bc0250b2e00ac008801b058a18fc01382f1001e00a42c280c7144a19b42d280168033052402d40178056009c05884b3047613bc1e0832c8017004400d80250032002c05f832b005600dc01680110036006400580bf004e005c0208223004a1614063832d0782120402b401780320094082854f002d00661d68025003e031c4fd804f00321614122802b144a008200fc0110036009400f80378b2600a200fc0250b0a006401680110036009c2cb802b0bc2008a00cc011003600b4012866d0baa165c064802b003200dc18880270446007a01bc66d0baa0064516804f042e00942cb802b0022006c064801f0c1e00dc2598020806f013c10b802d00be010a00fc041005206042598036803300942cb802b0022006c064866d0baa00b415f82f1061a123c0348217009e00a4259801f003205fc01bc043013e008a00fc255140a151c2a0854b007e007c038816f024d009600d832b0049000600d802b006e031c00080dd006100de024802b0036015400982ad04a600bc02f8223006e0c842cb82c506560074176816d0382028402986730b8e011401180cb083205dc4584045864204e40338045133e01fc551898480ab00dc1958059007302dc036403580ba00d401c4037802200c201ac03700aa021401a4037810601fc01b4065876a0f04417405d8102020c3a44057841a12cc324400780ae133402e800680af015c2668064809f00bc00d801100e501060208149009d01ce02d8149028a008a036c05b00d70524011400d8b260032002c00502c5019600280b8804b00140124063800a2ad2030c00514e1017e0028a1680bb0014528405b800a1d9202bc0050e4d0156002873480a700142c7404f800a1d4a026c0050fa1012e00287f2809300143fc4047800a1fea022c00502b901060028780807b00143f24039800a1e8a01bc0050ebd00d600286ea80670014410401f8ada15bc00f4031800a1672017c0050f9100ae002883a805300143c981490ecd009e00282e6804700143c84021800a20f200ec0050f4d004600080c68007001440f400180020044001830f147200b415f85e707b600740b48a30803b00040088003005a050a008c0050fc60004001830f02160014001800105e60084098801d061e00ac2d5873d0ff220f42c28253055a004455e80630f21008600080e900050076001800105e6013c0af80310486006c09880111492)) (q (ReplayFast.packedGroup 3 0x4003801100b60034001800f00d5000e02d8007000a006401180c7023e000c0158139002a008404b801c800f005c00340038016016c009801700060022005c12b002601b400b8009000a002c4fd40178022055402d4015804629bc0244007800e00aa001c9a1000a000a005c04f0016197a000c001002200c400d400f828a00ba005c01b00031334000830d02161334005400d81660032001c0110005002e02d8001029229bc0114003806200e40018035013212ac03183c900ca2622002c025002e031c188801b001616140028a6f009a05142058015150228c40c080f3013a164c01e8403041a14e4146866d059a) (ReplayFast.packedGroup 0 0x36)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16799 : (runProg 6 (evenMask 217) (s16799,get4 s16799 0) p16799).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h62 h72 h76 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s16799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1179,Z7699,Z1179,Z1179⟩,(R u45 Z2386 45),Z3647⟩,⟨⟨Z262,Z6148,Z262,Z262⟩,Z1380,(R u20 Z2647 20),(R (R Z4024 u72 72) u106 106)⟩,⟨⟨(R u76 Z543 76),Z6572,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u29 Z1557 29),Z2875,(R Z4802 u72 72)⟩,⟨⟨(R u20 Z941 20),Z6873,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1937,Z3261,(R Z5253 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5782 u100 100) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1206 20),Z7835,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R Z322 u39 39),Z6359,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1409,Z2772,(R (R Z4248 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6668,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1606,(R u49 Z2895 49),(R (R (R Z4847 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z997 20),Z7493,(R u20 Z997 20),(R u20 Z997 20)⟩,(R u103 Z2013 103),Z3323,(R (R Z5462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5956,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1229,(R u49 Z2527 49),Z3824⟩,⟨⟨(R u16 Z358 16),Z6436,(R u16 Z358 16),(R u16 Z358 16)⟩,(R u124 Z1452 124),Z2822,(R Z4588 u100 100)⟩,⟨⟨(R Z772 u80 80),Z6794,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 Z3029 124),(R (R (R Z4903 u62 62) u72 72) u126 126)⟩,⟨⟨(R u29 Z1044 29),Z7559,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2049,Z3462,(R (R Z5544 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6032,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1321,(R u49 Z2579 49),Z3868⟩,⟨⟨(R u65 Z447 65),Z6504,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1497 93),Z2852,(R (R Z4732 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1815 u100 100) u107 107),(R u124 Z3096 124),(R (R (R Z5176 u62 62) u106 106) u126 126)⟩,⟨⟨Z1135,Z7638,Z1135,Z1135⟩,(R u109 Z2316 109),Z3591,(R Z5643 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5741 u62 62) u107 107) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1184,Z7742,Z1184,Z1184⟩,(R u109 (R u103 Z2422 103) 109),Z3677⟩,⟨⟨Z281,Z6188,Z281,Z281⟩,Z1384,(R (R Z2677 u84 84) u100 100),(R Z4048 u72 72)⟩,⟨⟨(R Z564 u107 107),Z6592,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u29 Z1568 29),Z2879,(R Z4815 u72 72)⟩,⟨⟨(R Z983 u84 84),Z7011,(R Z983 u84 84),(R Z983 u84 84)⟩,Z1963,Z3273,(R (R (R Z5275 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5800 u62 62) u106 106) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1210,(R u113 Z2512 113),Z3774⟩,⟨⟨Z340,Z6400,Z340,Z340⟩,Z1413,(R Z2782 u126 126),Z4376⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6682,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1628,Z2946,(R Z4855 u72 72)⟩,⟨⟨(R u20 Z1001 20),Z7506,(R u20 Z1001 20),(R u20 Z1001 20)⟩,(R u103 Z2026 103),Z3351,(R (R Z5504 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5980,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1249 u84 84),(R u113 Z2549 113),Z3829⟩,⟨⟨Z366,Z6452,Z366,Z366⟩,(R u29 Z1473 29),(R u103 Z2833 103),(R (R Z4616 u62 62) u126 126)⟩,⟨⟨(R u16 Z779 16),Z6806,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1723,(R Z3051 u107 107),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨(R u93 Z1082 93),Z7577,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R (R Z2082 u72 72) u100 100) u112 112),Z3503,(R (R (R Z5579 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6064,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1347,(R u113 Z2602 113),Z3882⟩,⟨⟨(R u76 Z488 76),Z6520,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u29 Z1501 29),Z2858,(R Z4759 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1825,(R u45 (R u29 Z3121 29) 45),(R (R Z5188 u62 62) u126 126)⟩,⟨⟨Z1145,Z7652,Z1145,Z1145⟩,(R u109 Z2322 109),Z3613,(R (R Z5652 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5746 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1196,Z7770,Z1196,Z1196⟩,(R Z2456 u44 44),Z3708⟩,⟨⟨Z293,Z6216,Z293,Z293⟩,Z1391,Z2731,(R Z4172 u112 112)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6612,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u93 Z1582 93),Z2883,(R Z4826 u72 72)⟩,⟨⟨Z988,Z7112,Z988,Z988⟩,Z1974,(R u124 Z3295 124),(R (R (R Z5305 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5816 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1214 20),(R u113 Z2516 113),Z3799⟩,⟨⟨(R u103 Z344 103),Z6407,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u20 Z1424 20),Z2787,(R Z4516 u100 100)⟩,⟨⟨(R Z719 u80 80),Z6704,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1653 u80 80),(R u124 Z2987 124),(R (R (R (R Z4866 u62 62) u72 72) u100 100) u126 126)⟩,⟨⟨(R u20 Z1005 20),Z7523,(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2030,Z3375,Z5521⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5996,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1253 u72 72) u84 84),(R u113 Z2556 113),Z3847⟩,⟨⟨(R u16 Z371 16),Z6472,(R u16 Z371 16),(R u16 Z371 16)⟩,(R u93 Z1484 93),Z2842,(R Z4692 u107 107)⟩,⟨⟨(R u16 Z786 16),Z6817,(R u16 Z786 16),(R u16 Z786 16)⟩,(R (R Z1760 u100 100) u106 106),(R u124 Z3085 124),(R (R Z5125 u62 62) u126 126)⟩,⟨⟨Z1108,Z7587,Z1108,Z1108⟩,(R Z2157 u44 44),Z3533,(R Z5593 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6084,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1355,(R u113 Z2612 113),Z3886⟩,⟨⟨Z502,Z6536,Z502,Z502⟩,(R u93 Z1528 93),Z2867,(R Z4770 u72 72)⟩,⟨⟨Z927,Z6850,Z927,Z927⟩,Z1834,Z3211,Z5224⟩,⟨⟨Z1167,Z7666,Z1167,Z1167⟩,(R u45 Z2330 45),Z3620,(R (R Z5666 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1202 20),Z7803,(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u49 Z2498 49),Z3756⟩,⟨⟨(R Z297 u72 72),Z6272,(R Z297 u72 72),(R Z297 u72 72)⟩,Z1402,(R Z2756 u62 62),Z4200⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6628,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,(R u93 Z1592 93),Z2888,(R (R (R Z4836 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z993 20),Z7312,(R u20 Z993 20),(R u20 Z993 20)⟩,(R u103 Z2009 103),(R (R Z3314 u112 112) u126 126),Z5420⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5862 u62 62) u107 107) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1218 20),Z2522,Z3818⟩,⟨⟨Z354,Z6420,Z354,Z354⟩,(R u124 Z1443 124),Z2815,(R (R Z4548 u62 62) u126 126)⟩,⟨⟨Z724,Z6723,Z724,Z724⟩,(R Z1657 u80 80),Z3018,(R (R (R (R Z4887 u62 62) u72 72) u106 106) u126 126)⟩,⟨⟨(R u20 Z1009 20),Z7542,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2045,Z3395,Z5538⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6016,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u93 Z1287 93),Z2575,Z3855⟩,⟨⟨(R u1 Z408 1),Z6488,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1490 93),Z2846,(R (R Z4714 u62 62) u126 126)⟩,⟨⟨(R u16 Z793 16),Z6821,(R u16 Z793 16),(R u16 Z793 16)⟩,(R Z1787 u39 39),(R u124 (R u108 Z3090 108) 124),(R Z5143 u112 112)⟩,⟨⟨Z1124,Z7625,Z1124,Z1124⟩,(R u45 Z2312 45),Z3572,Z5604⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6128,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1360,(R u113 Z2616 113),(R Z3984 u72 72)⟩,⟨⟨(R Z533 u12 12),Z6556,(R Z533 u12 12),(R Z533 u12 12)⟩,(R u93 Z1534 93),Z2871,(R Z4775 u72 72)⟩,⟨⟨(R Z932 u84 84),Z6869,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 (R u103 Z1912 103) 109),Z3237,(R (R Z5245 u62 62) u126 126)⟩,⟨⟨Z1172,Z7681,Z1172,Z1172⟩,(R u109 Z2364 109),Z3639,(R (R (R Z5700 u62 62) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5723 u62 62) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1180,Z7722,Z1180,Z1180⟩,(R u45 Z2394 45),Z3649⟩,⟨⟨Z263,Z6152,Z263,Z263⟩,Z1381,(R Z2649 u60 60),(R Z4036 u72 72)⟩,⟨⟨(R u76 Z544 76),Z6580,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u29 Z1564 29),Z2876,(R Z4809 u72 72)⟩,⟨⟨Z962,Z6876,Z962,Z962⟩,Z1940,Z3263,(R (R Z5256 u62 62) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5784 u62 62) u100 100) u126 126),Z35,Z35⟩,⟨(R u20 Z1207 20),Z7844,(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u113 Z2509 113),Z3765⟩,⟨⟨(R Z323 u39 39),Z6372,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1410,Z2773,Z4252⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6672,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1624,(R u113 Z2933 113),(R (R Z4849 u72 72) u100 100)⟩,⟨⟨(R u20 Z998 20),Z7495,(R u20 Z998 20),(R u20 Z998 20)⟩,(R u103 Z2022 103),Z3326,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5960,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1236,(R u49 Z2528 49),Z3825⟩,⟨⟨Z360,Z6440,Z360,Z360⟩,(R u124 (R u76 Z1455 76) 124),(R u103 Z2823 103),(R Z4596 u106 106)⟩,⟨⟨(R Z773 u80 80),Z6795,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3030 124),Z5062⟩,⟨⟨(R u93 Z1070 93),Z7567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2050,Z3464,(R Z5547 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6052,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1323,(R u49 Z2587 49),Z3875⟩,⟨⟨Z455,Z6512,Z455,Z455⟩,(R u93 Z1498 93),Z2853,(R Z4751 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6830,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1819,(R u124 (R u108 Z3097 108) 124),(R (R (R Z5181 u62 62) u107 107) u126 126)⟩,⟨⟨Z1138,Z7639,Z1138,Z1138⟩,(R u109 Z2318 109),Z3593,(R (R (R Z5645 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5742 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1190,Z7743,Z1190,Z1190⟩,(R u109 (R u103 Z2423 103) 109),Z3689⟩,⟨⟨Z282,Z6200,Z282,Z282⟩,Z1385,Z2681,Z4124⟩,⟨⟨(R u76 Z594 76),Z6596,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u29 Z1569 29),Z2880,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R Z984 u84 84),Z7029,(R Z984 u84 84),(R Z984 u84 84)⟩,Z1971,Z3274,(R (R (R Z5296 u62 62) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5805 u62 62) u107 107) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1211,(R u113 Z2513 113),Z3793⟩,⟨⟨(R u103 Z341 103),Z6401,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1414,(R Z2784 u126 126),Z4380⟩,⟨⟨Z671,Z6684,Z671,Z671⟩,Z1637,(R (R Z2968 u60 60) u62 62),(R (R (R Z4857 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z1002 20),Z7514,(R u20 Z1002 20),(R u20 Z1002 20)⟩,(R u103 Z2027 103),Z3352,(R (R Z5508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1250 u72 72) u84 84),(R u113 Z2551 113),Z3830⟩,⟨⟨(R u16 Z367 16),Z6456,(R u16 Z367 16),(R u16 Z367 16)⟩,(R u29 Z1474 29),Z2835,(R (R (R Z4668 u62 62) u106 106) u126 126)⟩,⟨⟨(R u16 Z780 16),Z6807,(R u16 Z780 16),(R u16 Z780 16)⟩,Z1735,(R u124 Z3079 124),(R Z5110 u112 112)⟩,⟨⟨(R u93 Z1083 93),Z7578,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u45 Z2084 45),Z3506,(R Z5580 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6068,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1348,(R u113 Z2603 113),Z3883⟩,⟨⟨(R u76 Z496 76),Z6524,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u29 Z1502 29),Z2859,(R (R Z4763 u72 72) u112 112)⟩,⟨⟨Z883,Z6840,Z883,Z883⟩,Z1828,(R u109 (R u93 Z3147 93) 109),(R (R Z5192 u62 62) u126 126)⟩,⟨⟨Z1148,Z7654,Z1148,Z1148⟩,(R u109 Z2323 109),Z3614,(R Z5658 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5748 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,Z7771,Z1198,Z1198⟩,(R u49 Z2490 49),Z3718⟩,⟨⟨(R Z294 u72 72),Z6228,(R Z294 u72 72),(R Z294 u72 72)⟩,Z1394,Z2734,(R (R Z4182 u62 62) u126 126)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6616,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u93 Z1583 93),Z2885,(R Z4827 u72 72)⟩,⟨⟨(R u20 Z990 20),Z7165,(R u20 Z990 20),(R u20 Z990 20)⟩,Z1975,(R u124 Z3297 124),(R Z5306 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5845 u62 62) u106 106) u112 112) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1215,(R u113 Z2517 113),Z3811⟩,⟨⟨(R u103 Z345 103),Z6408,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1436 u12 12) u60 60),Z2796,(R Z4534 u112 112)⟩,⟨⟨(R Z720 u80 80),Z6708,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1654,(R (R Z2997 u106 106) u126 126),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u20 Z1006 20),Z7531,(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2041,Z3382,(R Z5526 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6000,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u29 Z1255 29),(R u113 Z2557 113),Z3848⟩,⟨⟨Z372,Z6476,Z372,Z372⟩,(R u93 Z1485 93),Z2843,(R (R (R Z4702 u62 62) u112 112) u126 126)⟩,⟨⟨(R u16 Z787 16),Z6818,(R u16 Z787 16),(R u16 Z787 16)⟩,(R Z1761 u100 100),(R u124 (R u108 Z3086 108) 124),(R Z5133 u112 112)⟩,⟨⟨Z1111,Z7606,Z1111,Z1111⟩,Z2209,Z3539,Z5599⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z6088,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,Z1356,(R u113 Z2613 113),Z3892⟩,⟨⟨Z512,Z6540,Z512,Z512⟩,(R u93 Z1529 93),Z2868,(R Z4771 u72 72)⟩,⟨⟨Z928,Z6857,Z928,Z928⟩,(R u109 (R u103 Z1899 103) 109),Z3216,(R Z5230 u112 112)⟩,⟨⟨Z1169,Z7673,Z1169,Z1169⟩,(R u45 Z2331 45),Z3632,(R (R Z5667 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5760 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1203,Z7807,Z1203,Z1203⟩,(R u49 Z2499 49),Z3758⟩,⟨⟨(R Z299 u72 72),Z6276,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1406,Z2757,Z4212⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z6656,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,(R u93 Z1593 93),Z2889,(R Z4837 u72 72)⟩,⟨⟨(R u20 Z994 20),Z7390,(R u20 Z994 20),(R u20 Z994 20)⟩,(R u103 Z2010 103),Z3318,Z5427⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5864 u62 62) u112 112) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1220 20),(R u49 Z2523 49),Z3820⟩,⟨⟨(R u16 Z355 16),Z6428,(R u16 Z355 16),(R u16 Z355 16)⟩,(R u76 Z1445 76),(R u103 Z2816 103),(R Z4556 u100 100)⟩,⟨⟨(R u16 Z729 16),Z6736,(R u16 Z729 16),(R u16 Z729 16)⟩,(R Z1658 u80 80),(R Z3021 u60 60),(R (R (R (R Z4892 u62 62) u72 72) u107 107) u126 126)⟩,⟨⟨(R u20 Z1010 20),Z7543,(R u20 Z1010 20),(R u20 Z1010 20)⟩,Z2046,Z3417,(R (R Z5540 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6020,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u93 Z1292 93),(R u49 Z2576 49),Z3856⟩,⟨⟨(R u65 Z434 65),Z6492,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1492 93),Z2847,(R (R Z4716 u62 62) u126 126)⟩,⟨⟨(R u16 Z797 16),Z6823,(R u16 Z797 16),(R u16 Z797 16)⟩,(R Z1788 u39 39),(R u124 (R u108 Z3092 108) 124),(R (R Z5146 u62 62) u126 126)⟩,⟨⟨Z1132,Z7633,Z1132,Z1132⟩,(R u109 Z2313 109),Z3575,(R (R Z5606 u62 62) u126 126)⟩⟩,⟨⟨⟨Z244,Z6132,Z244,Z244⟩,Z1368,(R u113 Z2617 113),(R Z4008 u72 72)⟩,⟨⟨(R Z536 u12 12),Z6560,(R Z536 u12 12),(R Z536 u12 12)⟩,(R Z1552 u126 126),Z2872,(R (R Z4779 u72 72) u112 112)⟩,⟨⟨(R Z933 u84 84),Z6870,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1924,Z3258,Z5247⟩,⟨⟨Z1173,Z7684,Z1173,Z1173⟩,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3642,(R Z5701 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5724,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1181,Z7725,Z1181,Z1181⟩,(R u45 Z2395 45),Z3651⟩,⟨⟨Z267,Z6168,Z267,Z267⟩,Z1382,(R u124 Z2659 124),(R (R (R Z4042 u62 62) u72 72) u126 126)⟩,⟨⟨(R u76 Z546 76),Z6584,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u29 Z1565 29),Z2877,(R (R (R Z4811 u62 62) u72 72) u126 126)⟩,⟨⟨Z979,Z6960,Z979,Z979⟩,Z1943,Z3264,(R Z5263 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5785 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1208 20),Z7846,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u113 Z2510 113),Z3767⟩,⟨⟨(R Z325 u39 39),Z6386,(R Z325 u39 39),(R Z325 u39 39)⟩,Z1411,Z2776,(R Z4332 u100 100)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6676,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u16 Z1625 16),(R u113 Z2934 113),(R Z4850 u72 72)⟩,⟨⟨(R u20 Z999 20),Z7501,(R u20 Z999 20),(R u20 Z999 20)⟩,(R u103 Z2024 103),Z3335,(R (R (R Z5497 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨Z88,Z5964,Z88,Z88⟩,Z1242,(R u49 Z2530 49),Z3826⟩,⟨⟨Z363,Z6444,Z363,Z363⟩,(R u124 (R u76 Z1458 76) 124),(R u103 Z2827 103),(R Z4604 u112 112)⟩,⟨⟨(R Z774 u80 80),Z6798,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3032 124),(R Z5068 u112 112)⟩,⟨⟨(R u93 Z1076 93),Z7572,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R Z2053 u39 39),Z3465,(R (R (R Z5549 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6056,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1335,(R u49 Z2589 49),Z3880⟩,⟨⟨(R Z480 u12 12),Z6516,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u93 Z1499 93),Z2854,(R Z4757 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6831,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1821,(R u124 (R u108 Z3098 108) 124),(R (R (R Z5185 u62 62) u112 112) u126 126)⟩,⟨⟨Z1140,Z7644,Z1140,Z1140⟩,(R u109 Z2319 109),Z3594,(R Z5646 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5743 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1193,Z7747,Z1193,Z1193⟩,(R u109 Z2424 109),Z3690⟩,⟨⟨Z290,Z6204,Z290,Z290⟩,Z1386,(R u49 Z2682 49),Z4148⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6600,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u93 Z1580 93),Z2881,(R Z4822 u72 72)⟩,⟨⟨(R Z985 u84 84),Z7087,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1972,Z3284,(R (R (R Z5301 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5809 u62 62) u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1212 20),(R u113 Z2514 113),Z3794⟩,⟨⟨(R u103 Z342 103),Z6404,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u20 Z1415 20),(R Z2785 u126 126),(R (R Z4414 u62 62) u126 126)⟩,⟨⟨(R u16 Z682 16),Z6688,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1643,(R Z2970 u60 60),(R Z4858 u72 72)⟩,⟨⟨(R u20 Z1003 20),Z7516,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R u103 Z2028 103),Z3359,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5988,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1251 u72 72),(R u113 Z2552 113),Z3842⟩,⟨⟨(R u16 Z368 16),Z6460,(R u16 Z368 16),(R u16 Z368 16)⟩,(R u29 Z1477 29),Z2840,(R Z4680 u107 107)⟩,⟨⟨(R u16 Z781 16),Z6810,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1736,(R u124 (R u108 Z3081 108) 124),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨Z1091,Z7580,Z1091,Z1091⟩,(R (R Z2133 u106 106) u107 107),Z3512,(R (R Z5586 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,Z6072,Z141,Z141⟩,Z1353,(R u113 Z2604 113),Z3884⟩,⟨⟨(R u76 Z497 76),Z6528,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u29 Z1505 29),Z2864,(R (R (R Z4766 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z894 20),Z6842,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1830,(R u109 (R u93 Z3150 93) 109),(R (R Z5220 u62 62) u126 126)⟩,⟨⟨Z1155,Z7661,Z1155,Z1155⟩,(R u109 Z2325 109),Z3617,(R (R Z5661 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5752 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,Z7775,Z1200,Z1200⟩,(R u49 Z2495 49),Z3722⟩,⟨⟨(R Z295 u72 72),Z6232,(R Z295 u72 72),(R Z295 u72 72)⟩,Z1395,Z2750,(R (R Z4184 u62 62) u126 126)⟩,⟨⟨(R u76 Z605 76),Z6620,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u93 Z1590 93),Z2886,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨(R u20 Z991 20),Z7207,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1976,Z3299,(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5855 u62 62) u107 107) u112 112) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,(R u113 Z2518 113),Z3813⟩,⟨⟨(R u103 Z346 103),Z6412,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1440,Z2809,(R Z4536 u112 112)⟩,⟨⟨(R Z721 u80 80),Z6712,(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1655 u80 80),Z2999,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨(R u20 Z1007 20),Z7540,(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2043,Z3385,(R (R Z5530 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6008,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u93 Z1281 93),(R u113 Z2558 113),Z3850⟩,⟨⟨(R u16 Z373 16),Z6480,(R u16 Z373 16),(R u16 Z373 16)⟩,(R u93 Z1488 93),Z2844,(R (R (R Z4704 u62 62) u112 112) u126 126)⟩,⟨⟨(R u16 Z791 16),Z6819,(R u16 Z791 16),(R u16 Z791 16)⟩,(R (R Z1762 u100 100) u106 106),(R u124 (R u108 Z3088 108) 124),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨Z1119,Z7611,Z1119,Z1119⟩,(R Z2212 u44 44),Z3540,(R Z5602 u107 107)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6100,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1357,(R u113 Z2614 113),Z3958⟩,⟨⟨Z525,Z6548,Z525,Z525⟩,(R u93 Z1531 93),Z2869,(R Z4773 u72 72)⟩,⟨⟨(R Z930 u84 84),Z6858,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u109 Z1906 109),Z3234,(R (R Z5233 u62 62) u126 126)⟩,⟨⟨Z1170,Z7674,Z1170,Z1170⟩,(R u45 Z2333 45),Z3633,(R Z5671 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5775 u100 100) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1204,Z7810,Z1204,Z1204⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨Z300,Z6292,Z300,Z300⟩,Z1407,Z2763,(R Z4236 u112 112)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6660,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,(R u93 Z1594 93),Z2890,(R Z4838 u72 72)⟩,⟨⟨(R u20 Z995 20),Z7489,(R u20 Z995 20),(R u20 Z995 20)⟩,(R u103 Z2011 103),Z3319,(R Z5438 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5868 u62 62) u112 112) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,(R u49 Z2524 49),Z3821⟩,⟨⟨Z356,Z6432,Z356,Z356⟩,(R u124 (R u76 Z1449 76) 124),(R u103 Z2819 103),(R Z4576 u100 100)⟩,⟨⟨Z750,Z6742,Z750,Z750⟩,(R u49 (R u1 Z1669 1) 49),(R Z3023 u60 60),(R (R (R (R Z4896 u62 62) u72 72) u112 112) u126 126)⟩,⟨⟨(R u20 Z1012 20),Z7544,(R u20 Z1012 20),(R u20 Z1012 20)⟩,Z2047,Z3424,Z5541⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6024,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1304,(R u49 Z2577 49),Z3861⟩,⟨⟨(R u65 Z441 65),Z6496,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1493 93),Z2849,Z4720⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z6824,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,Z1789,(R u124 (R u108 Z3094 108) 124),Z5147⟩,⟨⟨Z1133,Z7634,Z1133,Z1133⟩,(R u109 Z2314 109),Z3577,Z5607⟩⟩,⟨⟨⟨Z247,Z6136,Z247,Z247⟩,Z1369,Z2626,(R (R Z4012 u72 72) u100 100)⟩,⟨⟨(R u76 Z539 76),Z6564,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u29 Z1554 29),Z2873,(R (R (R Z4782 u62 62) u72 72) u126 126)⟩,⟨⟨Z934,Z6871,Z934,Z934⟩,Z1934,Z3259,(R Z5248 u100 100)⟩,⟨⟨Z1175,Z7691,Z1175,Z1175⟩,(R u45 Z2383 45),Z3644,(R (R Z5703 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5736 u62 62) u106 106) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1182,Z7733,Z1182,Z1182⟩,(R u45 Z2398 45),Z3672⟩,⟨⟨Z270,Z6184,Z270,Z270⟩,Z1383,(R u124 Z2665 124),(R (R (R Z4044 u62 62) u72 72) u126 126)⟩,⟨⟨Z555,Z6588,Z555,Z555⟩,(R u29 Z1566 29),Z2878,(R Z4814 u72 72)⟩,⟨⟨Z980,Z6974,Z980,Z980⟩,Z1948,Z3272,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1209,(R u113 Z2511 113),Z3771⟩,⟨⟨(R Z326 u39 39),Z6388,(R Z326 u39 39),(R Z326 u39 39)⟩,Z1412,(R Z2781 u126 126),(R (R Z4364 u62 62) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6680,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u16 Z1626 16),Z2942,(R (R Z4854 u72 72) u112 112)⟩,⟨⟨(R u20 Z1000 20),Z7504,(R u20 Z1000 20),(R u20 Z1000 20)⟩,(R u103 Z2025 103),Z3339,(R (R (R Z5501 u62 62) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5968,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1248 u72 72) u84 84),(R u49 Z2532 49),Z3827⟩,⟨⟨(R u16 Z364 16),Z6448,(R u16 Z364 16),(R u16 Z364 16)⟩,(R u29 Z1468 29),(R u103 Z2830 103),Z4608⟩,⟨⟨Z776,Z6800,Z776,Z776⟩,(R u113 (R u65 Z1705 65) 113),(R u124 Z3034 124),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨(R u93 Z1077 93),Z7573,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u103 Z2059 103),Z3475,(R (R (R Z5575 u62 62) u107 107) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1344,(R u49 Z2591 49),Z3881⟩,⟨⟨(R u76 Z486 76),Z6518,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1500,Z2856,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1822,(R u124 Z3100 124),(R Z5186 u112 112)⟩,⟨⟨Z1143,Z7646,Z1143,Z1143⟩,(R u109 Z2320 109),Z3596,(R (R Z5648 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5745 u62 62) u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1195,Z7761,Z1195,Z1195⟩,(R u16 Z2455 16),Z3691⟩,⟨⟨Z291,Z6212,Z291,Z291⟩,Z1388,(R u113 Z2720 113),(R Z4170 u112 112)⟩,⟨⟨(R u76 Z599 76),Z6608,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u93 Z1581 93),Z2882,(R (R (R Z4824 u62 62) u72 72) u126 126)⟩,⟨⟨(R Z986 u84 84),Z7107,(R Z986 u84 84),(R Z986 u84 84)⟩,Z1973,(R (R Z3290 u60 60) u62 62),(R Z5302 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5812 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z1213 20),(R u113 Z2515 113),Z3795⟩,⟨⟨Z343,Z6405,Z343,Z343⟩,(R u20 Z1418 20),(R Z2786 u126 126),(R (R Z4508 u62 62) u126 126)⟩,⟨⟨(R Z718 u80 80),Z6700,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1650,(R u124 Z2976 124),(R (R Z4864 u72 72) u100 100)⟩,⟨⟨(R u20 Z1004 20),Z7521,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R u103 Z2029 103),Z3373,(R (R Z5519 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5992,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1252 u72 72) u84 84),(R u113 Z2555 113),Z3843⟩,⟨⟨(R u16 Z370 16),Z6464,(R u16 Z370 16),(R u16 Z370 16)⟩,(R u29 Z1483 29),Z2841,(R (R (R Z4688 u62 62) u107 107) u126 126)⟩,⟨⟨(R u16 Z785 16),Z6812,(R u16 Z785 16),(R u16 Z785 16)⟩,(R (R Z1759 u100 100) u106 106),(R u124 (R u108 Z3084 108) 124),Z5116⟩,⟨⟨Z1095,Z7582,Z1095,Z1095⟩,Z2156,Z3528,Z5587⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6080,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1354,(R u113 Z2605 113),Z3885⟩,⟨⟨(R u76 Z499 76),Z6532,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u93 Z1527 93),Z2865,(R Z4769 u72 72)⟩,⟨⟨Z926,Z6848,Z926,Z926⟩,Z1831,(R u109 (R u93 Z3151 93) 109),Z5223⟩,⟨⟨Z1158,Z7662,Z1158,Z1158⟩,(R u109 Z2328 109),Z3619,Z5662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5757 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,Z7789,Z1201,Z1201⟩,(R u49 Z2496 49),Z3735⟩,⟨⟨(R Z296 u72 72),Z6252,(R Z296 u72 72),(R Z296 u72 72)⟩,Z1396,(R Z2755 u62 62),Z4196⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6624,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u93 Z1591 93),Z2887,(R Z4834 u72 72)⟩,⟨⟨(R u20 Z992 20),Z7285,(R u20 Z992 20),(R u20 Z992 20)⟩,(R u103 Z2004 103),(R u124 Z3308 124),(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5858 u62 62) u107 107) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u113 Z2521 113),Z3816⟩,⟨⟨(R Z347 u72 72),Z6416,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u76 Z1442 76),(R Z2810 u39 39),(R (R Z4546 u62 62) u126 126)⟩,⟨⟨Z722,Z6719,Z722,Z722⟩,(R Z1656 u80 80),Z3011,(R (R (R Z4874 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z1008 20),Z7541,(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2044,Z3390,(R Z5532 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6012,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u93 Z1286 93),Z2574,Z3854⟩,⟨⟨Z376,Z6484,Z376,Z376⟩,(R u93 Z1489 93),Z2845,(R (R Z4713 u62 62) u126 126)⟩,⟨⟨(R u16 Z792 16),Z6820,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1765,(R u124 Z3089 124),(R Z5138 u100 100)⟩,⟨⟨Z1122,Z7622,Z1122,Z1122⟩,(R u45 Z2303 45),Z3547,(R Z5603 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6120,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1359,(R u113 Z2615 113),(R Z3980 u72 72)⟩,⟨⟨Z531,Z6552,Z531,Z531⟩,(R u93 Z1532 93),Z2870,(R (R Z4774 u72 72) u100 100)⟩,⟨⟨(R Z931 u84 84),Z6862,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 (R u103 Z1911 103) 109),Z3235,(R Z5242 u112 112)⟩,⟨⟨Z1171,Z7680,Z1171,Z1171⟩,(R u45 Z2334 45),Z3635,(R Z5697 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5781 u62 62) u100 100) u112 112) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1205,Z7811,Z1205,Z1205⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨Z308,Z6353,Z308,Z308⟩,Z1408,Z2764,(R (R Z4246 u62 62) u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6664,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1595 93),Z2892,(R (R Z4843 u72 72) u107 107)⟩,⟨⟨(R u20 Z996 20),Z7490,(R u20 Z996 20),(R u20 Z996 20)⟩,(R u103 Z2012 103),Z3320,Z5460⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5871 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1225,(R u49 Z2525 49),Z3823⟩,⟨⟨Z357,Z6434,Z357,Z357⟩,(R u76 Z1451 76),(R u103 Z2821 103),(R (R (R Z4584 u62 62) u100 100) u126 126)⟩,⟨⟨(R Z771 u80 80),Z6793,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3026 124),(R (R (R Z4899 u62 62) u72 72) u126 126)⟩,⟨⟨(R u20 Z1014 20),Z7545,(R u20 Z1014 20),(R u20 Z1014 20)⟩,Z2048,Z3427,(R Z5542 u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1307,(R u49 Z2578 49),Z3866⟩,⟨⟨(R u65 Z446 65),Z6500,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1495 93),Z2851,(R (R Z4730 u62 62) u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6825,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1791 u39 39),(R u124 (R u108 Z3095 108) 124),(R Z5160 u112 112)⟩,⟨⟨Z1134,Z7637,Z1134,Z1134⟩,(R u109 Z2315 109),Z3582,(R (R Z5611 u100 100) u107 107)⟩⟩,⟨⟨⟨Z261,Z6140,Z261,Z261⟩,Z1370,Z2628,(R Z4016 u72 72)⟩,⟨⟨(R u76 Z541 76),Z6568,(R u76 Z541 76),(R u76 Z541 76)⟩,(R u29 Z1555 29),Z2874,(R Z4799 u72 72)⟩,⟨⟨Z936,Z6872,Z936,Z936⟩,Z1936,Z3260,(R Z5252 u107 107)⟩,⟨⟨Z1178,Z7695,Z1178,Z1178⟩,(R u45 Z2385 45),Z3645,(R (R Z5707 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16799 ok16799)
