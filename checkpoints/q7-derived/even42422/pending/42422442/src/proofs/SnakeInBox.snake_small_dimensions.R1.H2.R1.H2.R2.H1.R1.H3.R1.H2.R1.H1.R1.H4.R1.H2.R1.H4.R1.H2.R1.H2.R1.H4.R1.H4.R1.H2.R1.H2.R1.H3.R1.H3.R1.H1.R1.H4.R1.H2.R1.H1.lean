import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30119 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359023) (lf 57349) (lf 57349)) (node (lf 25841409253391) (lf 136355549306992) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906611405) (lf 7822338327135587500096) (lf 15906611405) (lf 15906611405)) (node (lf 16175145191) (lf 8707836055084459556872) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 131953073193006) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 1071941932593037320) (lf 14832803989) (lf 14832803989)) (node (lf 1080995317913796782) (lf 8559955861018387841038) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519248530) (lf 2031683) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1400987) (lf 139652204838996) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 1130512368053829652) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 972859988790083606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10847144912193109418018) (lf 918833285130903604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 9297969755648862617644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 1130537659237564472) (lf 827459) (lf 827459)) (node (lf 8523849841) (lf 9002947965552190685254) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 109961632350236) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 136353132691532) (lf 1712209) (lf 1712209)) (node (lf 15906726091) (lf 7305577262904345001996) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 3211639) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105015777091751) (lf 105565330604086) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 828747552983023628) (lf 135804653084887) (lf 135804653084887)) (node (lf 7584194609) (lf 8560027918612425900046) (lf 7584194609) (lf 7584194609))) (node (node (lf 963870385950048390) (lf 963856087936163868) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559213) (lf 963856087935860764) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1130538756467507222) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323383) (lf 7305658340891777351716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15637733513) (lf 136351656206390) (lf 15637733513) (lf 15637733513)) (node (lf 57730333810761) (lf 9371909854331165917228) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 1130537660848177232) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 8781713156148537688168) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 7717969971) (lf 13690830878) (lf 7717969971) (lf 7717969971)) (node (lf 7583965257) (lf 138555109113934) (lf 7583965257) (lf 7583965257)) (node (lf 130307900154029) (lf 8707601870102859120652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739465) (lf 3178881) (lf 1006739465) (lf 1006739465)) (node (lf 171528109367350) (lf 123158187999296) (lf 171528109367350) (lf 171528109367350)) (node (lf 9076798001593970114710) (lf 698139315632504846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1990771) (lf 7969822180245194080270) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 116553870237726) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 1144050655263965212) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1062940781927301158) (lf 14832738461) (lf 14832738461)) (node (lf 136904835801273) (lf 8707755005684329529380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745452171) (lf 1144024264971190339) (lf 11745452171) (lf 11745452171)) (node (lf 14027399305) (lf 1116998272381616174) (lf 14027399305) (lf 14027399305)) (node (lf 1876133) (lf 5239505895649074839560) (lf 1876133) (lf 1876133)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3277145) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 116559775957036) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1130485978969063432) (lf 16309215443) (lf 16309215443)) (node (lf 9298240007367613317292) (lf 7674737324360576057356) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 123158993305676) (lf 516139) (lf 516139)) (node (lf 123709622493385) (lf 936826793187565582) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905641320661) (lf 6125057704176870785044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1400995) (lf 963864889196724268) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 123151745400862) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 127553751547952) (lf 1843297) (lf 1843297)) (node (lf 8389566525) (lf 936857579513495600) (lf 8389566525) (lf 8389566525))) (node (node (lf 90673421238059478307602444) (lf 139646433083459) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504266) (lf 1144050656471924782) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577847527) (lf 7674584199774221926408) (lf 16577847527) (lf 16577847527)) (lf 3490079)))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 1144046255204073539) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 8855401031261475225664) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789388489) (lf 5460875833932270125068) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167489029) (lf 3260777) (lf 5167489029) (lf 5167489029)) (node (lf 65424767508503) (lf 100067638165556) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 698136016963354636) (lf 48934106587207) (lf 48934106587207)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130494776001740822) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 7969885235038023893014) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12282355879) (lf 1008905279020490804) (lf 12282355879) (lf 12282355879)) (node (lf 126458200129735) (lf 9298023798844391161900) (lf 126458200129735) (lf 126458200129735)) (node (lf 106994141370981130044981282) (lf 1130522267014070342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8523751489) (lf 8707908146763358076998) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 3288719405) (lf 117658213859356) (lf 3288719405) (lf 3288719405)) (node (lf 5436465229) (lf 1117010369022967884) (lf 5436465229) (lf 5436465229)) (node (lf 9224444023324234301610) (lf 6124994649384040972300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 3342711) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669463) (lf 116560447045686) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 936833944040112140) (lf 135804116164807) (lf 135804116164807)) (node (lf 7583965233) (lf 747675606690611214) (lf 7583965233) (lf 7583965233))) (node (node (lf 1269907) (lf 136349911375900) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 7895990175650529263644) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 936838892849070116) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968232630) (lf 828752495148138532) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637880969) (lf 954868679756505152) (lf 15637880969) (lf 15637880969)) (node (lf 14027399367) (lf 1135043457082949676) (lf 14027399367) (lf 14027399367)) (node (lf 7852630117) (lf 1130534362850115672) (lf 7852630117) (lf 7852630117)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 15033171998) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 8855446079352376918102) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104396091597) (lf 7969741114352389636108) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435940873) (lf 10469531676) (lf 5435940873) (lf 5435940873)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348809) (lf 1130485979371716622) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 9076689875064563744782) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075613) (lf 16643547166) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 1080959575597105182) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1130537658029604902) (lf 6510338127) (lf 6510338127)) (node (lf 9187586568371679461560) (lf 8781587017975575740452) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 26941055131685) (lf 1008918473160097859) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 963865983540903982) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274567) (lf 7305541231908302716936) (lf 7047274567) (lf 7047274567)) (lf 3277079))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 16644407340) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 85221278351368) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856700463) (lf 9002902897670079692812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161207443) (lf 13690830915) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 139651667968076) (lf 1564861) (lf 1564861)) (node (lf 1008925627905638600) (lf 1130522263255973902) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104933028069) (lf 972858889278455828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10773348923200854310916) (lf 810743594935025710) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369609417) (lf 139646433083422) (lf 15369609417) (lf 15369609417)) (node (lf 12986944728738600517712) (lf 130852286480432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 1107994367903711280) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 846771849111306380) (lf 136353669611587) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 1116998272918487094) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781927) (lf 1044909887320358920) (lf 16577781927) (lf 16577781927)) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 131403384971431) (lf 139654620758083) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028331806735) (lf 1144050657679884352) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905372803273) (lf 7305550241306580729868) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217805837) (lf 3244397) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 12080234548) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856913489) (lf 8781325797102559870990) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256632915856606773254) (lf 783712101566103580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8389140541) (lf 138553498501216) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 137998776008726) (lf 2056403) (lf 2056403)) (node (lf 140204444672215) (lf 8781587010278994346006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15503515783) (lf 864791188510081078) (lf 15503515783) (lf 15503515783)) (node (lf 126458200121478) (lf 1117004869317263404) (lf 126458200121478) (lf 126458200121478)) (node (lf 1876131) (lf 1130534361642156102) (lf 1876131) (lf 1876131)) (node (lf 8389402689) (lf 8707836094666878156880) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 138548935098396) (lf 7583703087) (lf 7583703087)) (node (lf 6510223439) (lf 1135023662652096590) (lf 6510223439) (lf 6510223439)) (node (lf 62129722466349) (lf 7969669056758351577100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 16644489270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1130522263121756172) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192074449) (lf 936826793187737614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10478164998020038606868) (lf 94562496643102) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980091037) (lf 7896071240443822080028) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1071946881670430756) (lf 15101305045) (lf 15101305045)) (node (lf 136905775554793) (lf 1044925280483147812) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044936279761125512) (lf 1080969471201927232) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013063) (lf 7379517380278345973806) (lf 119311039013063) (lf 119311039013063)) (node (lf 16443580645) (lf 1130534363923857512) (lf 16443580645) (lf 16443580645)) (lf 3260681))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 17046683678) (lf 1482805) (lf 1482805)) (node (lf 131956429430988) (lf 9372081019704308629600) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127590573) (lf 891789696731316236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5436219405) (lf 11543273516) (lf 5436219405) (lf 5436219405)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 1549291054346977352) (lf 1130493675953225742) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9224480056519836713138) (lf 9076734911060837531662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 783720904101576748) (lf 15033958556) (lf 15033958556)) (node (lf 17114325175) (lf 963869282075574302) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 101163324604464) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 9076861023945032040484) (lf 1040507) (lf 1040507))) (node (node (lf 59926672416805) (lf 1135019264605519939) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 1135002771931119662) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 8707493781512778776584) (lf 7449927719) (lf 7449927719)) (lf 3440925))) (node (node (node (lf 109960357789828) (lf 3539291) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879316) (lf 936833943771676680) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203907735787) (lf 8707800028486463782924) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 16107044942) (lf 2056381) (lf 2056381)) (node (lf 1117015867454554312) (lf 1071941932995690510) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641205941) (lf 9076861015148939018260) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611185285) (lf 954858784151855150) (lf 11611185285) (lf 11611185285)) (node (lf 116561924391044) (lf 1144031961552699422) (lf 116561924391044) (lf 116561924391044)) (node (lf 123709890961617) (lf 135250333057072) (lf 123709890961617) (lf 123709890961617)) (node (lf 8523800687) (lf 1062977062656868400) (lf 8523800687) (lf 8523800687))) (node (node (lf 8707709974640019669132) (lf 1080981565829988419) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 136351656296502) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960349040712) (lf 8707754990291166740488) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211559)))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364581849158054887438) (lf 1117024662405906504) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052579048063176) (lf 8707502790911056789516) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407757334) (lf 131953475846196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511405016791359471638) (lf 747682759690207244) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584194665) (lf 6789140487533087719438) (lf 7584194665) (lf 7584194665))) (node (node (lf 117657878806662) (lf 900805692213452828) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094009373) (lf 139654083887216) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1130522263792844822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 9076843001849941131286) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11208532105) (lf 954863182198366262) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1144008871808450604) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 1130531063778312272) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9076861048134287851600) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1220741) (lf 1220741)) (node (lf 7583834161) (lf 12080021534) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 1144031961552699470) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 738667307924226060) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 3359103) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587536) (lf 1071934784022118414) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684861581) (lf 105557613084702) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 1117010365801742364) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 1130512369261789222) (lf 14832804045) (lf 14832804045)) (node (lf 136905775325369) (lf 1107975676205858852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154485291) (lf 1144019869408149568) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125705) (lf 1116992774823395374) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941733) (lf 1108015258624950299) (lf 1941733) (lf 1941733)) (lf 3375377))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 698134917183275016) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 1062926485121531916) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1225023082331226120) (lf 12080930868) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1116998273120780468) (lf 139651399532616) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043093) (lf 137998239137806) (lf 136903762043093) (lf 136903762043093)) (node (lf 13724936101522781798452) (lf 8781695092272004923406) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 319523) (lf 918828892922937388) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 963875879145439262) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523603999) (lf 114359611818032) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 7674737338654227218470) (lf 2056427) (lf 2056427))) (node (node (lf 90673421238059478307651620) (lf 123151745400899) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9371909855430677545006) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 7969633025762309292040) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 11677581358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449557) (lf 1044920334828765192) (lf 16443449557) (lf 16443449557)) (node (lf 140203907735727) (lf 8707908114877520871436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 16107462768) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 123159530176596) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130494775867523092) (lf 778315) (lf 778315)) (node (lf 139104664330421) (lf 7674584207470803320854) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125906229502117) (lf 1135002771931029550) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 1130522266074546232) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678910) (lf 9076861034940148318264) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 34637904994343) (lf 136354475565152) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832771277) (lf 9371954895824997842998) (lf 14832771277) (lf 14832771277)) (node (lf 1621357445551800392) (lf 8707800026287440527368) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3408175) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 136355548889155) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 7896125303430559924288) (lf 14832738445) (lf 14832738445)) (node (lf 16712016103) (lf 8707908112678497615880) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3178857) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 16644423726) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416725) (lf 1130534357481406472) (lf 16443416725) (lf 16443416725)) (node (lf 1144046262788374702) (lf 6051207674188580175886) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087049461892) (lf 16912769148) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 1130531059751780372) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 1098960780235505686) (lf 2023543) (lf 2023543))) (node (node (lf 10847144907794593103878) (lf 98961281540148) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 7896026213243641315372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876647) (lf 1130538758749208632) (lf 876647) (lf 876647)) (node (lf 8523849825) (lf 9076734941847163109446) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 112160655638556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 1117009269511323724) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726059) (lf 8559955859918876213260) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505339063) (lf 109963377180726) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 891797947766325260) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584161873) (lf 8781388847497343172622) (lf 7584161873) (lf 7584161873))) (node (node (lf 237595) (lf 1008892084880957468) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7379472334386467536924) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 747687708499165220) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 7674593222366639472676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12416491657) (lf 1135007169977540662) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852041) (lf 1117024660526858284) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726437) (lf 1130538760359821392) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 9076861061328427384936) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3539277) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 639006) (lf 12282405043) (lf 12282405043)) (node (lf 7584096337) (lf 139654620758094) (lf 7584096337) (lf 7584096337)) (node (lf 139104396091621) (lf 9002749775282748817420) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288457229) (lf 3211649) (lf 3288457229) (lf 3288457229)) (node (lf 171528109367348) (lf 131954281152576) (lf 171528109367348) (lf 171528109367348)) (node (lf 1777753) (lf 1130484879860072462) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 7674737325460087685134) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 117653516083230) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 963864884028997662) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1130533259983028262) (lf 16980353181) (lf 16980353181)) (node (lf 1121531563521933528) (lf 7969930278730879074340) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15772016811) (lf 112155421147203) (lf 15772016811) (lf 15772016811)) (node (lf 15638143177) (lf 1117002670428192814) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 5534653800828964536328) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 13355901063) (lf 3293529) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 117659287601196) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 738675560167014408) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 7969885229540465754124) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 1007679) (lf 131955086458956) (lf 1007679) (lf 1007679)) (node (lf 136904298930389) (lf 936833944174329870) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641320629) (lf 738671705970737172) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1466531) (lf 963864884029186092) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 131948912164894) (lf 614467) (lf 614467)) (node (lf 6510338137) (lf 138004279394352) (lf 6510338137) (lf 6510338137)) (node (lf 114852565098911132447113276) (lf 972886377069330480) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95119232770189) (lf 963886874261880899) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249052440094493458444) (lf 7896026217641687826484) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16040911047) (lf 891787497708060680) (lf 16040911047) (lf 16040911047)) (lf 3522847)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 91277957943850287122137102) (lf 138555109433468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 9371909865326282195008) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175145189) (lf 5534662810227242549260) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020136461) (lf 3309929) (lf 3020136461) (lf 3020136461)) (node (lf 30239992635415) (lf 105565196386356) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 1130481581190922252) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 7674521152677973508110) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47830836371475) (lf 85766403506204) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 139652339056726) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 82466593529878) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 8560181045397803286550) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745419399) (lf 1080962874132160564) (lf 11745419399) (lf 11745419399)) (node (lf 117661167575174) (lf 7527172396562072010796) (lf 117661167575174) (lf 117661167575174)) (node (lf 1892581) (lf 1130531063107223622) (lf 1892581) (lf 1892581)) (node (lf 8523620417) (lf 9076843028238220197958) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688749) (lf 123155772080156) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 1117024662674341964) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 675616913140924428) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 117659958689846) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1130517865075179532) (lf 118211661586583) (lf 118211661586583)) (node (lf 111225344864161882050265136) (lf 7969741115451901263886) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1269899) (lf 1134992876326379548) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 1116988375568859164) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 1130517866685792292) (lf 8389369933) (lf 8389369933)) (node (lf 9150697582724241866934) (lf 891802890870849572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101166211170440) (lf 963875879145463872) (lf 101166211170440) (lf 101166211170440)) (node (lf 14564270279) (lf 1144050656337707052) (lf 14564270279) (lf 14564270279)) (node (lf 7315693605) (lf 1130537661385048152) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3539279) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 16107044894) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353737) (lf 1117024663345430614) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104396091565) (lf 8560036924712169029644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5436219407) (lf 1335326) (lf 5436219407) (lf 5436219407)) (node (lf 12953526455) (lf 13422411848) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 738668406630473742) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880275) (lf 7969930266636251168782) (lf 16577880275) (lf 16577880275))) (node (node (lf 1573020) (lf 138546787147806) (lf 1573020) (lf 1573020)) (node (lf 12953575599) (lf 136351119163422) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 1130538757541249062) (lf 8523620447) (lf 8523620447)) (node (lf 1121531562716496056) (lf 9002947946860493013028) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 24741897609229) (lf 1080976071694614604) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013001) (lf 1008901980485697582) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047274535) (lf 7674476113383164837896) (lf 7047274535) (lf 7047274535)) (lf 3326231))) (node (node (node (lf 1188989884648439812) (lf 3440987) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 138550008840236) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262711230546) (lf 137997836484616) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 69826438094895) (lf 9076689873965052117004) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161436819) (lf 1335374) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 14227767374) (lf 1548467) (lf 1548467)) (node (lf 1117015867454570708) (lf 1044920335231418382) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104933028053) (lf 1071938082557001748) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10773348927598900822020) (lf 864786790463569966) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758963845) (lf 963886874261880862) (lf 13758963845) (lf 13758963845)) (node (lf 123710025179345) (lf 138004682096688) (lf 123710025179345) (lf 123710025179345)) (node (lf 1139548160517701820) (lf 972891874627551280) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1062952877763674276) (lf 1135023662652096579) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285802504204) (lf 900819986267308086) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 15503777959) (lf 7674737322161552801800) (lf 15503777959) (lf 15503777959)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 131403384971407) (lf 1144052852273938499) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 963880277192065096) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712081641) (lf 7674485122781442850828) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049483) (lf 3162479) (lf 95118293049483) (lf 95118293049483)) (node (lf 93694038668630720082395158) (lf 116560312827956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1130485979237498892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856913457) (lf 9076473702282449567758) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777044238822162438) (lf 810737553593761820) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074925) (lf 139653010145376) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130504671606538262) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 9002947939163911618582) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005875364007) (lf 900819985864613942) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 963864884029276204) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 7584096321) (lf 8781623070961850581072) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 4362477613) (lf 139648446742556) (lf 4362477613) (lf 4362477613)) (node (lf 7583965263) (lf 1008923970718318670) (lf 7583965263) (lf 7583965263)) (node (lf 68726792233005) (lf 9002686724887965515788) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863667727) (lf 3391869) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925142) (lf 138550679928886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068439) (lf 1044920335097200652) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507057856721) (lf 972855590743572494) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478164998020038606860) (lf 95662008287262) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 91269867372582) (lf 15101305037) (lf 15101305037)) (node (lf 136905775554745) (lf 1062939679261065252) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127555698213000) (lf 136352328081472) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908965) (lf 1130538761970434152) (lf 1908965) (lf 1908965)) (lf 3293449))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (node (lf 31339638579237) (lf 95669054717996) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430984) (lf 1135043461646352496) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307497500845) (lf 936825693676109836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5436219401) (lf 11677319203) (lf 5436219401) (lf 5436219401)) (node (lf 136902151184565) (lf 131954818023496) (lf 136902151184565) (lf 136902151184565)) (node (lf 1549291054346960968) (lf 747682759824424974) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2007157) (lf 8560262105793049591822) (lf 2007157) (lf 2007157))) (node (node (lf 1835200) (lf 810742501865848876) (lf 1835200) (lf 1835200)) (node (lf 17114325167) (lf 963870381587218462) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 138001057775664) (lf 6376054815) (lf 6376054815)) (node (lf 2072827) (lf 891803990382477350) (lf 2072827) (lf 2072827))) (node (node (lf 59926672416781) (lf 1144026463994478659) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1144009971320078382) (lf 5302231115) (lf 5302231115)) (node (lf 7986798663) (lf 9076428662987640897544) (lf 7986798663) (lf 7986798663)) (lf 3473693))) (node (node (node (lf 1138699) (lf 3318163) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 105564793733166) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368595) (lf 1130517864806744072) (lf 14564368595) (lf 14564368595)) (node (lf 132507192090799) (lf 9076734909961325903884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10182981046450943836164) (lf 14362001475) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564851) (lf 2031694) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 136905641074869) (lf 6125057705276382412822) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15369347237) (lf 1008901980485607470) (lf 15369347237) (lf 15369347237)) (node (lf 125358017413252) (lf 138555109113886) (lf 125358017413252) (lf 125358017413252)) (node (lf 15101305049) (lf 138005219033136) (lf 15101305049) (lf 15101305049)) (node (lf 115457101795695841518534718) (lf 1071984262045827120) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1062952877763625100) (lf 136353803845699) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15906480331) (lf 1144014369366589494) (lf 15906480331) (lf 15906480331)) (node (lf 1621357445551800420) (lf 9076689871766028861448) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260711)))) (node (node (node (node (lf 729663413244969092) (lf 3277113) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 855780147877691534) (lf 98966515908636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929465358) (lf 1135043458961997896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 9002650696090946486284) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 3195253) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730988573316399126) (lf 16644472884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215052822) (lf 1130494775330652172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129722695761) (lf 7305649321597894688782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117659959222418) (lf 918820090991370268) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389107757) (lf 16913465468) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 9076861016248450646038) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637733541) (lf 963870381587324982) (lf 15637733541) (lf 15637733541)) (node (lf 57730333745223) (lf 9298113870836938735660) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 1062963871671484496) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8707908156658962727000) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1351813) (lf 3391821) (lf 1351813) (lf 1351813)) (node (lf 11216124835161333678124) (lf 12214255646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510223437) (lf 136355548889166) (lf 6510223437) (lf 6510223437)) (node (lf 132507057873069) (lf 7305649320498383061004) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11678113930) (lf 3383707) (lf 11678113930) (lf 11678113930)) (node (lf 1515577) (lf 12885540928) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 1130534357749841932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507124990160) (lf 1098956382188994574) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14832345229) (lf 109955995164702) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 9371909845535072895004) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 1130517866820010022) (lf 16980353237) (lf 16980353237)) (node (lf 136905641238745) (lf 7674674287159932289060) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745468587) (lf 1144019866924638272) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 7379562416274619760686) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676901) (lf 1108015258960576620) (lf 15906676901) (lf 15906676901)) (lf 3408145))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 33538930286629) (lf 109962706092076) (lf 33538930286629) (lf 33538930286629)) (node (lf 5839151123) (lf 698136016694919176) (lf 5839151123) (lf 5839151123)) (node (lf 8855504637150434525356) (lf 1098955282677366796) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1225023082331209736) (lf 12080144436) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 499763) (lf 13690847308) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 1130504671069667342) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 9076861011850404134926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 352291) (lf 918828887084392492) (lf 352291) (lf 352291)) (node (lf 12953575609) (lf 963882476215304222) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 138002668585008) (lf 15101321431) (lf 15101321431)) (node (lf 2072701) (lf 7969930279830390702118) (lf 2072701) (lf 2072701))) (node (node (lf 90673421184014633310388236) (lf 131948912164931) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128656552321162) (lf 9371954891426951331886) (lf 128656552321162) (lf 128656552321162)) (node (lf 16577798375) (lf 8781289765007005958152) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 116559910174766) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564368533) (lf 1130531058946473992) (lf 14564368533) (lf 14564368533)) (node (lf 140203773485231) (lf 9003056020057410568204) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136348821) (lf 16107044931) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 131955623329876) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 85222083657748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9298276040563618513108) (lf 747680004737122326) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8412526040113556504708) (lf 1144009973803499566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 8855220876281263800364) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877)) (node (lf 1148555360443547838) (lf 7969930297422576746566) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 26941189316623) (lf 136354475016259) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906513101) (lf 1135043457754038326) (lf 15906513101) (lf 15906513101)) (node (lf 1621357445551784008) (lf 8781587002582412951560) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3391789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91276186993368266130636814) (lf 1135039055815114819) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480269) (lf 1117004870659440704) (lf 15906480269) (lf 15906480269)) (node (lf 15638257865) (lf 9076842994153359736840) (lf 15638257865) (lf 15638257865))) (node (node (lf 1946263563) (lf 3211625) (lf 1946263563) (lf 1946263563)) (node (lf 31339772698647) (lf 138550143057966) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 1130537656016338952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1144046262788341934) (lf 675618012652552206) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7822230220957683957892) (lf 16912449603) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 131955757547606) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 1130537656821645332) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 1107967979624464406) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10847144912192639614982) (lf 954862082686738484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 876611) (lf 936857584546742342) (lf 876611) (lf 876611)) (node (lf 8523849793) (lf 8560262136579375169606) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 10469621788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 9298113888429124780108) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943819) (lf 8781316788803793485836) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 3277175) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 101717107859607) (lf 112162400469046) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 1130512367516958732) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584161841) (lf 9002749776382260445198) (lf 7584161841) (lf 7584161841))) (node (node (lf 253979) (lf 1080949679992627228) (lf 253979) (lf 253979)) (node (lf 16980123837) (lf 7895981168451274506268) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 90170355744804) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968363734) (lf 8560036937906308562980) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 15637880997) (lf 918839882200670272) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874249) (lf 9298239971626505338924) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1130531064315183192) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 9076870070726705397868) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 14227767326) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556937) (lf 1144052852273938510) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057823949) (lf 747674507178983436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435940877) (lf 3244417) (lf 5435940877) (lf 5435940877)) (node (lf 106115288719541) (lf 16644571200) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348821) (lf 698140415144149006) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577896691) (lf 7969885230639977381902) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399822) (lf 123151745310750) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341871) (lf 963865983540641822) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1071947981182058534) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 8560226089090658467876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8633859947400709554314) (lf 954875276826345539) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 7822338317239982850094) (lf 14564270217) (lf 14564270217)) (node (lf 7449944167) (lf 6124949611188743929864) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 13356032135) (lf 3342681) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 123156845821996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771796639890) (lf 747682759421771784) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69826572574799) (lf 8560181039900245147660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 16644669516) (lf 417835) (lf 417835)) (node (lf 136903762026697) (lf 1130517865209397262) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104664576213) (lf 7674584206371291693076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1351717) (lf 136350985904172) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 16643637278) (lf 680003) (lf 680003)) (node (lf 6510321745) (lf 129752774836272) (lf 6510321745) (lf 6510321745)) (node (lf 1139548161054703836) (lf 1044943972181000240) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 130303739125901) (lf 1008922871206674499) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124497688531386380) (lf 1116998272784269364) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015)) (lf 3178789)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 91277957943849737030778894) (lf 138555109113923) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806791) (lf 1117024661869035584) (lf 61028331806791) (lf 61028331806791)) (node (lf 16712016101) (lf 6051171644292049518604) (lf 16712016101) (lf 16712016101))) (node (node (lf 5167620109) (lf 3342697) (lf 5167620109) (lf 5167620109)) (node (lf 65424633258007) (lf 109963242962996) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 698139315498287116) (lf 48934106488855) (lf 48934106488855)) (node (lf 7584211053) (lf 7969669057857863204878) (lf 7584211053) (lf 7584211053))) (node (node (lf 47832446984211) (lf 774708756574732316) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 131956428636256) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 85222217875478) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 7969930271034297679894) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15503581351) (lf 136351522775092) (lf 15503581351) (lf 15503581351)) (node (lf 126457260597382) (lf 900814488709169196) (lf 126457260597382) (lf 126457260597382)) (node (lf 1925349) (lf 1062958374113345606) (lf 1925349) (lf 1925349)) (node (lf 8389533793) (lf 9076861042636729712710) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 4362477615) (lf 131951865233436) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 1144050658485190732) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930637) (lf 7305586270103599759372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3154370575) (lf 3187075) (lf 3154370575) (lf 3154370575)) (node (lf 135801968320663) (lf 123157516910646) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 972854491231772684) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 828740400520232974) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 1144000075715338268) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 7896017197248293535772) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1062939682415673380) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957162926262) (lf 936838887815643172) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 127555698213028) (lf 1008911876090257472) (lf 127555698213028) (lf 127555698213028)) (node (lf 15638012103) (lf 9372080991117006307372) (lf 15638012103) (lf 15638012103)) (node (lf 7852564517) (lf 1130538760896692312) (lf 7852564517) (lf 7852564517)) (lf 3178761))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 2031646) (lf 16308920467) (lf 16308920467)) (node (lf 123159329734856) (lf 9372026971011221946454) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057627309) (lf 8707610877302113878028) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288440841) (lf 548894) (lf 3288440841) (lf 3288440841)) (node (lf 136902151184567) (lf 116561655005256) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346977364) (lf 738675560569667598) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880243) (lf 8560226076996030562318) (lf 16577880243) (lf 16577880243))) (node (node (lf 1835164) (lf 139648916504606) (lf 1835164) (lf 1835164)) (node (lf 17114341567) (lf 1135002771930857502) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 101158828245019) (lf 6510338079) (lf 6510338079)) (node (lf 1121530463204868280) (lf 9076734923155465437220) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33538393350181) (lf 1080976068271767619) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906121) (lf 1080959575597367342) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986864231) (lf 7969624018563054534664) (lf 7986864231) (lf 7986864231)) (lf 3375389))) (node (node (node (lf 13490004103) (lf 3473755) (lf 13490004103) (lf 13490004103)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200349672429731860) (lf 891797947497889800) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 110621361578709332567834670) (lf 7969930265536739541004) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 14362001486) (lf 1548459) (lf 1548459)) (node (lf 1117012018962530504) (lf 1130531059349127182) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104933028021) (lf 7674737328758622568468) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414894044026257412) (lf 900815587818102830) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369674957) (lf 1080981565829988382) (lf 15369674957) (lf 15369674957)) (node (lf 15101321433) (lf 134150821412912) (lf 15101321433) (lf 15101321433)) (node (lf 9335178535360133824700) (lf 1044953867785797680) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1062944631225090188) (lf 1144030862041055299) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432139) (lf 9371846809433940754486) (lf 14027432139) (lf 14027432139)) (node (lf 9076870068535266164902) (lf 7969885227341442498568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309861)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 105015105872015) (lf 10469228572) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465414) (lf 1135017065582280776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145161) (lf 7969633027961332547596) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 117659824472116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 738675560435449868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584210993) (lf 6125057700878335901710) (lf 7584210993) (lf 7584210993))) (node (node (lf 10256777044239291965446) (lf 819740898585133084) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094074909) (lf 16644964464) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 1130512368188047382) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 9076734915458884042774) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322024707295297670) (lf 918834384642531382) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 136350985207852) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 1130538759688732742) (lf 1990887) (lf 1990887)) (node (lf 1729451534465237088) (lf 9076770976141740277840) (lf 1729451534465237088) (lf 1729451534465237088)))) (node (node (node (lf 1155205) (lf 3293511) (lf 1155205) (lf 1155205)) (node (lf 62126769446957) (lf 11543085086) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 1080981565829988430) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 9076473701182937939980) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95667109314694) (lf 3416479) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 139650191573046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1130531059214909452) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085498367919587536) (lf 1044913185855242254) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85837127663780156267462668) (lf 98960543219742) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 963856087936253980) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 137999849750566) (lf 16980386013) (lf 16980386013)) (node (lf 136905775456473) (lf 1071946878650023972) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 127555698196616) (lf 136352327295040) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912455614601) (lf 8264961095818015064110) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445)) (lf 3326217))) (node (node (node (lf 10134560903) (lf 3539285) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 98967589650476) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 1144050660901109872) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 139104127393965) (lf 972854491231944716) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225023080049508360) (lf 11678277678) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 16711622837) (lf 16644636744) (lf 16711622837) (lf 16711622837)) (node (lf 123709622509781) (lf 1130494775464869902) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329415221) (lf 8781623034677966864398) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15033958556) (lf 810742495423397932) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 136351656099870) (lf 1581121) (lf 1581121)) (node (lf 8523604047) (lf 108862053597232) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 936839987327270950) (lf 2089211) (lf 2089211))) (node (node (lf 59926403915789) (lf 116553870327875) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 8855401021365870575662) (lf 5302214667) (lf 5302214667)) (node (lf 7986798631) (lf 639585917098639368) (lf 7986798631) (lf 7986798631)) (lf 3490077))) (node (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6936804533563976614036) (lf 109962840309806) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443416787) (lf 972862740790706184) (lf 16443416787) (lf 16443416787)) (node (lf 140203907735783) (lf 8560262104693537964044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564843) (lf 16912449614) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 738672805482364950) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12148056197) (lf 1080959579020197934) (lf 12148056197) (lf 12148056197)) (node (lf 125358554284164) (lf 139654620758046) (lf 125358554284164) (lf 125358554284164)) (node (lf 15101305041) (lf 1130512370469748792) (lf 15101305041) (lf 15101305041)) (node (lf 140204310388959) (lf 1071986461069115440) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1117010367546572854) (lf 13758980237) (lf 13758980237)) (node (lf 13282160193960349040712) (lf 7969930263337716285448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 100066027552796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929432590) (lf 1144050658216755272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 109412288176133265261412394) (lf 5534689831825006821388) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552966797) (lf 3277173) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 138550545711156) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038389123694614) (lf 85221546786828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129722695729) (lf 7674584203072756809742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963870385950048390) (lf 85767142006812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 17047683198) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1130534358420930582) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 747687701318516772) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416508041) (lf 1008906378532118582) (lf 12416508041) (lf 12416508041)) (node (lf 48933166964745) (lf 8855401020266358947884) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 1130533262801600592) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9076843038133824847960) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 12885426206) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 1135039055815114830) (lf 7583965261) (lf 7583965261)) (node (lf 139104127639757) (lf 7674584201973245181964) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11678113926) (lf 3473791) (lf 11678113926) (lf 11678113926)) (node (lf 35737953558581) (lf 116561118134336) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 1130537656284774412) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507124957392) (lf 1107963581577953294) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 8117414155484147122316) (lf 112155286855710) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228309039) (lf 1117024659453116444) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1130522264866586662) (lf 14832803997) (lf 14832803997)) (node (lf 136905641238713) (lf 7674737337554715590692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611234443) (lf 109956397858883) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 7896071250339426730030) (lf 14564335817) (lf 14564335817)) (node (lf 2007269) (lf 1130537662861443182) (lf 2007269) (lf 2007269)) (lf 3457297))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 112161729380396) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 1130481580922486792) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368015970476) (lf 7305739392490930634764) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 499755) (lf 116561923440716) (lf 499755) (lf 499755)) (node (lf 136904298930391) (lf 891797947900542990) (lf 136904298930391) (lf 136904298930391)) (node (lf 13724936101521842143284) (lf 675621311187435540) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1351843) (lf 94568939372588) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 136353132675102) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 118757658394672) (lf 17114603743) (lf 17114603743)) (node (lf 8389566573) (lf 9076861025044543668262) (lf 8389566573) (lf 8389566573))) (node (node (lf 90673421238059478307651596) (lf 16643637315) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 1117024660661076014) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 7674521149379438624776) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 117659421818926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 1062934733338279944) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 9076861010750892507148) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733704834072708) (lf 2031651) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466523) (lf 16644735060) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 137998641790996) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513076) (lf 891795194289455126) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1368103) (lf 819754099167117364) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 7527082324569524437036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876645) (lf 1130533261190987832) (lf 876645) (lf 876645)) (node (lf 1148555359906676926) (lf 8560226107782356140102) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 61026184060967) (lf 1135030259721961539) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432077) (lf 1144050657008795702) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803303) (lf 9076734907762302648328) (lf 136905372803303) (lf 136905372803303)) (lf 3457325))))) (node (node (node (node (node (lf 1106053) (lf 3506479) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1144046257687216240) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 963875879145553984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803301) (lf 9076861008551869251592) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167489035) (lf 3228009) (lf 5167489035) (lf 5167489035)) (node (lf 65424767508519) (lf 139649654702126) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130538755527983112) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 6789077437138304417806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519248516) (lf 17046986878) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227824150015983770) (lf 16644751446) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 1130538756333289492) (lf 1827027) (lf 1827027)) (node (lf 13798700558169410289718) (lf 7674737329858134196246) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88859811120685952352403462) (lf 963869282075697204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044231) (lf 8855301941074556616748) (lf 127008023044231) (lf 127008023044231)) (node (lf 942147) (lf 1130517868967493702) (lf 942147) (lf 942147)) (node (lf 8523751521) (lf 8707836089169320017990) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 35737416622125) (lf 116558702215196) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434573) (lf 9371900864724097204300) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040943787) (lf 6051207673089068548108) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 3309943) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 135802102669479) (lf 12214452278) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 936825693675937804) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129454063665) (lf 9076536752677232869390) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1286299) (lf 136350381867036) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 1116987276057215004) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 137999715532836) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363702) (lf 9002758795676143108132) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637717129) (lf 105558351306816) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745161) (lf 9372026947921477763116) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 1130533263338471512) (lf 7047258149) (lf 7047258149)) (node (lf 3482023) (lf 9076897092324469669996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543626759) (lf 3408207) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 14362001438) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579145) (lf 9372081013107238862932) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823917) (lf 7305658327697637818380) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3288457225) (lf 10940022812) (lf 3288457225) (lf 3288457225)) (node (lf 12416639157) (lf 138551351017536) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 675618017685717006) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662547) (lf 8707754993589701623822) (lf 16443662547) (lf 16443662547))) (node (node (lf 86441664369572064459407374) (lf 131948912074782) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341855) (lf 1008901980485435422) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 1130534359494672422) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 8707800041680603316260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1417261) (lf 963882476215304259) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 9371864819434403758126) (lf 15638012041) (lf 15638012041)) (node (lf 7986815079) (lf 630578717843881992) (lf 7986815079) (lf 7986815079)) (lf 3162391))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130494775062216712) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 8707754992490189996044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 138552156323916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136904298930377) (lf 972862741193359374) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576181) (lf 891794094777827348) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10773348927599370608674) (lf 1144008871808360492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14295867593) (lf 138546787237918) (lf 14295867593) (lf 14295867593)) (node (lf 6510288977) (lf 138004547862576) (lf 6510288977) (lf 6510288977)) (node (lf 1139548161054703804) (lf 1098987168514752560) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 130303739076749) (lf 1080980466318344259) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 963869282075787316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 972852292208689160) (lf 16577781959) (lf 16577781959)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 139654621061246) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1135043458425126976) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241481) (lf 639588116121894924) (lf 15638241481) (lf 15638241481))) (node (node (lf 5167751181) (lf 3506539) (lf 5167751181) (lf 5167751181)) (node (lf 34638307581975) (lf 112162266251316) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426915254295) (lf 1130484879725854732) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584211049) (lf 8707538820807587446798) (lf 7584211049) (lf 7584211049))) (node (node (lf 47832447049751) (lf 774704902311346204) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 16644833376) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 82471626866710) (lf 1728715) (lf 1728715)) (node (lf 140204444672231) (lf 8560226081394077073430) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15503646887) (lf 1144013269854871604) (lf 15503646887) (lf 15503646887)) (node (lf 1035945575462789254) (lf 1117002670293975084) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885)) (node (lf 8389533761) (lf 8560262142076933308496) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 62126769446959) (lf 16644276252) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 963886874261880910) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 7674521151578461880332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301854223) (lf 3219847) (lf 5301854223) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 131953610063926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 972862741059141644) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192107217) (lf 891790796242944014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10478164980977407000588) (lf 94568939094046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091053) (lf 7896026204447548293148) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1130533259848810532) (lf 8389369885) (lf 8389369885)) (node (lf 9372058511608756486326) (lf 972867685371478052) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 127554490237064) (lf 1080969474624847936) (lf 127554490237064) (lf 127554490237064)) (node (lf 13490512009) (lf 7084369475098456277038) (lf 13490512009) (lf 13490512009)) (node (lf 15906709733) (lf 1062977065811017832) (lf 15906709733) (lf 15906709733)) (lf 3211529))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 16912449566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422757064) (lf 1144050659156279382) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127590605) (lf 828739301008605196) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435924489) (lf 11544059948) (lf 5435924489) (lf 5435924489)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (node (lf 1549287205854937160) (lf 738668412469018638) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16309182643) (lf 8781587005880947834894) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033958556) (lf 139646432993310) (lf 15033958556) (lf 15033958556)) (node (lf 12819292335) (lf 1144009971319816222) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 101165472088112) (lf 6376054863) (lf 6376054863)) (node (lf 1024123) (lf 8781695104366632828964) (lf 1024123) (lf 1024123))) (node (node (lf 26941055082509) (lf 136353132675139) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 136351119425582) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 8559919828922833928200) (lf 7449927751) (lf 7449927751)) (lf 3391773))) (node (node (node (lf 13490004101) (lf 3490139) (lf 13490004101) (lf 13490004101)) (node (lf 134702591025317) (lf 98967723868206) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 110620845065368920025317422) (lf 8560226075896518934540) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 14228414548) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 15033172046) (lf 1548443) (lf 1548443)) (node (lf 1117015867454570696) (lf 1062934733740933134) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641205973) (lf 7969930269934786052116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12148121765) (lf 95662746656814) (lf 12148121765) (lf 12148121765)) (node (lf 125358554317000) (lf 136353803845662) (lf 125358554317000) (lf 125358554317000)) (node (lf 15101321425) (lf 138005084799024) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 1108004263508508720) (lf 2089087) (lf 2089087))) (node (node (lf 1062952877763674252) (lf 1008923970718318659) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323595) (lf 963870381587415094) (lf 130306155323595) (lf 130306155323595)) (node (lf 1908841) (lf 8560181037701221892104) (lf 1908841) (lf 1908841)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3506487) (lf 1335435) (lf 1335435)) (node (lf 131404458746023) (lf 94568469331996) (lf 131404458746023) (lf 131404458746023)) (node (lf 100948774286038799349235726) (lf 1144024264971239496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712016073) (lf 8559928838321111941132) (lf 16712016073) (lf 16712016073))) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104703966975552176150) (lf 123157382692916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151126) (lf 1130493675819008012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856716849) (lf 738668407435853838) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100065692762246) (lf 864776894858919964) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389107765) (lf 138554572243056) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 1130517865746268182) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 8560262110191096102934) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416508069) (lf 100060793167926) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 1135001672419491884) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892515) (lf 1130522267685158992) (lf 1892515) (lf 1892515)) (node (lf 1729451534465237056) (lf 9076843033735778336848) (lf 1729451534465237056) (lf 1729451534465237056)))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 7583703085) (lf 11677319198) (lf 7583703085) (lf 7583703085)) (node (lf 5436448841) (lf 136353803845710) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091627) (lf 6125057699778824273932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597698182) (lf 3539325) (lf 9597698182) (lf 9597698182)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 1062934733606715404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124990184) (lf 1062927584633159694) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312397) (lf 100060054863902) (lf 10537312397) (lf 10537312397)) (node (lf 4362592303) (lf 136349911466012) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130504672680280102) (lf 15101304989) (lf 15101304989)) (node (lf 136905775456441) (lf 1098968476816900132) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400875) (lf 1135012667535679552) (lf 1400875) (lf 1400875)) (node (lf 128107668906183) (lf 8855256906177794457646) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443613413) (lf 1130537662727225452) (lf 16443613413) (lf 16443613413)) (lf 3457291))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1144052860461236348) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 1044912086343614476) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225023082331226124) (lf 11677491246) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711688377) (lf 138551887888456) (lf 16711688377) (lf 16711688377)) (node (lf 119311441764553) (lf 85221681004558) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329169461) (lf 9076770939857856561166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 303139) (lf 900814494413422636) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 1135007169977434142) (lf 4362543153) (lf 4362543153)) (node (lf 6375989279) (lf 138001997414448) (lf 6375989279) (lf 6375989279)) (node (lf 2056435) (lf 972868784883105830) (lf 2056435) (lf 2056435))) (node (node (lf 90671650296583557193433100) (lf 117653516173379) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 1117010367009701934) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 7674485120582419595272) (lf 6912794663) (lf 6912794663)) (lf 3522845))) (node (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 112161863598126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916693) (lf 1130522262853320712) (lf 14295916693) (lf 14295916693)) (node (lf 132507192058031) (lf 9076770938758344933388) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 16107044899) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 17046683726) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 1130485979774369812) (lf 778323) (lf 778323)) (node (lf 139104664461493) (lf 7305649325995941199894) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15369412773) (lf 1080959575597277230) (lf 15369412773) (lf 15369412773)) (node (lf 125358554316932) (lf 7084333445201925619756) (lf 125358554316932) (lf 125358554316932)) (node (lf 15101272273) (lf 1130517868027969592) (lf 15101272273) (lf 15101272273)) (node (lf 1148555360443678942) (lf 1108015258624950320) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 26941189349415) (lf 1144031961552699459) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 9298122883533751631926) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621353597059760200) (lf 8560226073697495678984) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3326247)))) (node (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 1071952929991475342) (lf 105563585773596) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644899552838074382) (lf 9372081006510169096264) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960235) (lf 666609713886167052) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3342709) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135802102669491) (lf 139650057355316) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415315) (lf 137998104920076) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584194641) (lf 7969732108252646506510) (lf 7584194641) (lf 7584194641))) (node (node (lf 117659959222406) (lf 954848888547205148) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559221) (lf 139654889193596) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 1130537656955863062) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 6789149506826970382372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637880999) (lf 1080963973643788342) (lf 15637880999) (lf 15637880999)) (node (lf 57729259986953) (lf 1117010366875484204) (lf 57729259986953) (lf 57729259986953)) (node (lf 1089999768121016482) (lf 1130534362313244752) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3219847) (lf 9076861052532334362712) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 13422362654) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1144046255204073550) (lf 6510223433) (lf 6510223433)) (node (lf 139104127639725) (lf 8560027917512914272268) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 3506559) (lf 95667109314694) (lf 95667109314694)) (node (lf 171527639580724) (lf 117660629778496) (lf 171527639580724) (lf 171527639580724)) (node (lf 9076798002144061472918) (lf 1130538755796418572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132506990739664) (lf 7674674275065304383502) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10551816850382935736334) (lf 5235040286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 1135043456009207836) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1130531060959739942) (lf 16980353229) (lf 16980353229)) (node (lf 136905641107641) (lf 8560181053094384680996) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15772000427) (lf 1135017065582231619) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 8855301942174068244526) (lf 15638077641) (lf 15638077641)) (node (lf 16443547813) (lf 1130538762775740532) (lf 16443547813) (lf 16443547813)) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3178841) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 11543363628) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 698140414741495816) (lf 16309199059) (lf 16309199059)) (node (lf 9298226494919463764140) (lf 8560117989505461846028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 12214362166) (lf 1543675923) (lf 1543675923)) (node (lf 516147) (lf 117661435084876) (lf 516147) (lf 516147)) (node (lf 136903762043081) (lf 1130512367651176462) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 7674521155976508391444) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1368227) (lf 954857684640227372) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 117653516173342) (lf 106115624304824) (lf 106115624304824)) (node (lf 17114587351) (lf 138003205521456) (lf 17114587351) (lf 17114587351)) (node (lf 8389566557) (lf 936849882931986480) (lf 8389566557) (lf 8389566557))) (node (node (lf 90673421238057828838834188) (lf 138546787237955) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 9372026949020989390894) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 738665108900970504) (lf 15638257831) (lf 15638257831)) (lf 3473695))) (node (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 123156980039726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482325) (lf 1130533257969762312) (lf 16443482325) (lf 16443482325)) (node (lf 1144046262788374758) (lf 6051198666989325418510) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848892909928580) (lf 2031779) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056371) (lf 138552693194836) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643)) (node (lf 9150688575524852891828) (lf 936831191234248726) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10846928735012479320070) (lf 819754092724666420) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 7896017206044386557996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 1130534360702631992) (lf 942181) (lf 942181)) (node (lf 9408965512754617893054) (lf 8781587036667273412678) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 61026184060943) (lf 1144037459110920259) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 1117002671636152384) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404873) (lf 8560262102494514708488) (lf 132506789404873) (lf 132506789404873)) (lf 3506477))))))
set_option maxRecDepth 524288 in
private def p30119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43d62468acea1e7174c2488380a1e34334022888b00d61ece43987b2856f179c02c838e856b0ad417982b6a1df00a485b507f82ae41fa876c15921c143ae0ac8287030a42642fc50e9894a0e3a873c00b000e045a872c0070231438e0ac8183214201aa870c5cb009a061286fc6c50e661caa86ec15901be0a140c290db82261fcc86cc8950f9109fe02f838c84f709fc175827aa1af128c1c450d5877e434e2d98618823f140c27e83510ef5046e08f801102354346389902c8cc3038407e465d8cc2163432e477d85e20ba43be47fd91321ff2867d0cf15e210a457150cf887a10cc56d50cd8b9217da865c7ef1062060c05890a6a19306e410450c78b8205ea23bc4770a310a8e151829f060d43161a782aea18720ec45a8846a1831e1c5284f919f263e3c3458f90a17f40f416150bd904a22327acc5c90b963d620b4c157004a07540b450bb81c2040a85cc0fb04f142de03b80a28e5b1b1437f47298e52165439650b582be06562f481949fe70d2c7f948ab8a6214cc1bb481591562052859c5950e0142c603b80a0a15f04ac09380a088bf117c36850ad915e226a855c077016d06f60b081bd003542a61438184a14f175c1bfc36106fd42961b08051070122763f58895113903fe01c80fea147057c2f2859ea1431a0c3d64f5b9c9203447ad509f834607a284ec5f52137060c84cc6831105202e456880aa12f20c445687aca12b0e941cb8c6ea12706ec10d485191562142848c3c5211f00bc1ba508d8b3e1d5c365851882db055c01285a702d9422e624843118690df61b0837ca11322b4418508782ae05a2842c05500e142063ab9080a1071a040dd8306a1031b1c28c507f84ba169c013816a857f0afc3f788ad10311be637c8768a0fb038407f40a987a6147c1f140a5814a0024054507b8876035a83cc7550abe1c8c3bd5077824a0d0c0598144a0eb184422386bea0e70d343aa87090ef541c637a86e50b3d1dae3aa834d0aba1dec2f083250a6a1dac837c61f020d0fae2ae906c87cb0f9427a83eaa0db1d541a6877c892f125c835c7a50fb941a65868b110f022c4a833cb0d16221e3c56050658a7e1daa083c7530ed21dac36285b70b3d0406080800b020d418e01c8370a0c3005400880b6a0bf1ebc3cfc0050f3e1e7282ec62507b53fb60318feca0b71d54384877b0a0e1b427f6c4b51fd91dfe1a9877ea0b316cc1b750558d2617142fc4efb8b4e05a223fc47f00823bec02280cd1df940b61a887789df711fc06680cf00823bec77f502588fa13aa7aac5e320493bee021902d08fe01040668efa9ea71dc4336447f9eaa0334021804520aa3d4a23ac47508fe14620a8c56102a141567aa80cd008a00fc82a8eaea0af17a43a55055807a4142829c5c50d1e17e2107c07d041e02d2828c0bb03124012817c3230299404e383857f0bed3d5606680cf008640bc8098f54a09f046400a80b6a09b054c29b814aa02700f481780cd008600fc809504b84960c1a824c539080d411e2ee838ea08b0eac1c75041a08202d2821c0390205410600a811890c322b444147a18f422184267502f819e00fc066902d1d6202ec0c4902ea023049c808503f81c204723bfc7550efd40f6444903b912a206a81cc15d0076006a81bc45d0a3140d62ba83f9089940ce1d6901ca06316e42008376a02734cc7548d35075202dc809838d071600242c584b109560dcc1ba85390a3140be06680cf007e00f481690051d6140b601e85eb204940ae45787c2912722b4449502999e633c428c50278fce2212812c3a90719408e2e0803b06e5408608b901f802a02d23f3c8af0fcd0ec625283b1071540762ee838ca03712941d8838ea033038c1835017806e09cc08140818256020280ac89510c1404e03f80b6a0231464178813ca01f178c806c5eb04392e963c387831749402e1768220824300540904ff186960d7a3eccff10fb1402620b90078f4e1f7a802c0b7002a045a801c7550ef9400630f867e9fff1d540ca85e50bd21dfa7fec5eb07193fee0af81949ff3039c08b4ff78d9a167a7fac0e1022d3fce0dd82209fe322ec43a40f781f203dc00d4fef96321e3458f4fed8bce0e427f5c14914293fa62f583909fcf057c2f5819491470b5c58e4845917621123e2c8950f8922464518890918b228c4624fe58ea61daa7f1c87510af22ec42b48498f7e21da3d3c7a71091216e43b87fb916a1fea3d2c7a510b53f861908fce901f203c45587d09fbf0b5c30b874a8ef31d543bc4fdd825602da7edc61f0cb13f660dd821c9faf06ec329817303d53f562ca85990cfd3f4e2c5858d0cfd3f462f08726912f1e9c44b47c182c2058c18347ab89ea1f0420d87ab10953f3e0dd81ee9f9b016c05b4fcb8f4e1ef406b47cf90521efe45a87ce8f531ea43df4fc982de0c9c0f4480d916a20327e3c31b0a5e3eba7e2c5e300c60e327e1c1bb064e0c1a43fc1230a5e04c2342c5bd06e91a0e45687ee817b1a0c2c98684817702ec00780bc90131eac404479b8f3621fc2c448bd841222f4402c8991009200645d88009f83038400d4fbf88ba1212459c8b511653ef602980b69f77209c7dcc8bb0fb13ede45f87e190fa1f8245cc8bb11713ed617582b09f670c9c0f54fb18b12220c456887e8fab1ea43ea4faf8246022c0998fad81ae3eae3e788b50f753ea631483010a31) (ReplayFast.packedGroup 6 0x43c2885c47b09d900c6042839f0b9220d44188873115a222c3d6806b00623d1c7a2c5a30d3a17d208ac1150f93441c79e4115810a0e7c55182cb03122adc1168a74810b3d1404285dd022a0e4c3e487751bc112a625784a8a1d3018c87447c99e5a021488c805f22151f0e02690dc8eeb01641c642bf87260e32042cf45057e378404281a91e75021615f8de1010a1f0c7a14085a2320afc6f080571e46015477c82851e7a175c042803d1e8a1cd439d8f4d1e9612443618707114a22543f99190857f021488c803d000e3cf408a83931e8a0e747a187410e6a1cec2d9912f06ea3cec7a68f4b1dca09ec26c8261057e2a54791849100c23be2042cf45010a37840d487748f87446402b8f2300aa3be40038f3d022a0e4c7a285b322d20dd23bac7751e591e761aa814a8eeb3cec88c80851bc200f479e80551df2015c79191910fde22b440c8285224d0afe13082be810b3cf408a839d1e8644647a2912f1dca455c0cf8f2d1e4602147a690db0ee9021688c803d022a3cf41ce8f431e8a0e4c2d991571e5a067c791800706ea11cc23383730a7202143bad1731df102162eb815906c234ac6948085226a060c14081fd1e92033471e83f50a3212843ba4085a25e3b9406f91311a5634a43f888af0f3a1f0c00280f3010a1f228abd1192326455a15fc287057e42a288cd1191e8a06a48ad50db808a037c86d515ba2b6378286dc2910922436c89a47758eea1ca28b5c39300e145a62338051050a12348c887f70fde2094456886510321334160856122bf0d540a9512f8b6644ba44fc7f70db6209444f515580a2455288cc115072644648ab918f1bc1446688c8f4522d6457a897c47b225d207645d881d05cd457e0d08de0a2333cb47a281a11bc203348af4115a232045402f8e9d00b245a46f051778c2e061e2ee8388822b44647a281150352061a8a4c2912291428623d9090830f3d1488c81151e7a37840c38f230bae42843a087370e7a3d0c7a68f4b229a122c361883510e6229c383829122ee3be2850cf45223242846f091779e5a45ce02d910aa25b056489650a1830e3be479e8f230bae378408a803d000e00448508f43091a0d841c08831115a1eb4035802121ee3b9409b917701f9428677c8f3d030e3c8c6f0803d214143f63628724a14334ac69491631e5a3d3406687c9a1fa38f20c3c19f022b3cf485080571e46175c0ac8f3b00aa3be414280531d3a0d8401e91731e8612341c08835106621cc44a87f50f92061c0568114a2e7015c0298055079a3c8c79d8ef9050a3a745518f2d03f6460c53a50a19e763cf401e80071bc242847a1919b1e46175c8ca8ef900b63a7406090cb1c7a22b43d6881900d60084772813722e619841aa8251058546562469194a33b0d9c050519ba3263782850c03d2142018402d8f231d3a44c42eb90e303f63cb2850d1311e7600f477c90a123263c8a8ccc5cf08260dfa8cbc5990d0146561b09194a14301ac8509190a32b175c8c39190a32701748b55191850a44d288ccf4522b637841dd915b1bc23d140d48f3d1e76464477c81a11e463cb488c9165878e01c288cc5d700a20564004800b005238f40618e9d016a045c8b281f50502446441a5191809e0d840d08f230bae0a1489a87f7104a20dc1c0848d1e860f348c7c02f00e10eee2ee83bb0719463638388810fed462e0158070a2eb01448ba5189864207a2887c4870916443c08e5187a2c20e028aad13521520a048aa8f4ca23344640c351858b1a1a028c1d0c5069e0bec10d480b90161fba8c0c2ed043545fe01480708f8f22b43e3517d824202d28bdc2850309456601a9158a2f316042bf857b092243cc1449149906a4524383517785a2052a253c4a70552046a8bac5d322c242a28b9c137029542a60ac90a8a2e304dc050516f890e1ca28b6c0df022543a62ee83b721d145ae74e9169818e3cb28b3c597003545961b08381090e413a8b1c361052243cc89a9161a23220d28afd0ab1c794576022806aa2b744247965159880a0dca018c0cd1c7a008477284050061442606691091c79100e20183f50a3112a62548518a2af01a40d55155894e047287ec5b3078600d41b9837508060fd42398519094215b427740318062031c87e8e9ca2a704dc01880a0a2a30fcc28c514f8e12167a8a6c0450ba5452e3648306910320944544589915e22042c4514990e6229a44dc89b0db1451e03b80b8a153175485451458c3e196a8a1c61f0d01450635685d90d0144fe243913d8502047289dc7bf0fb544e60e18306a26f05642ea8291030944be01c912ea26b05642eb8184a26722d443b8568a26300740108ee508f616cc897c3c306e944b60fd8182a25707d405f5129906a44640c1512786ae0b0283ec137006241f22e9c3610ba6122c1c0512589221b0c383512381be0442865c1592195448634c90f9a1f21fda88fc28504c20afc876511d906222b43d6806aa2371ca439585e107d5446643987f4a22720d488985f0a22f168c2fb51158bc21cbc2cc8686a22721cc4455111a112220a887c2a91e9944360fe8182a217031c74e5109818e42ac74e44bf875e423a25ec4bd0a0e12fa883c0651ff9441622e84baa2071b142de859ea20316f423c909080070104089800300d543fe01890fd826e42c287dc29121d943e6412888d0be543de011801f1c79)) (q (ReplayFast.packedGroup 6 0xac2e4836100aa03848878381106222b442f84cf08ce0b5408148199136021479e84ad1e860e6c2e483611e76206477c848d230e404a40ccf3b1e7a12b47a180850736226c8ba8f4d0062083c2e4805501c22284456881910be220c87b91170bf23d2c7a386890906410c12891a30586121c3c984d0914305641b087ef1062061489f8380913712b40428f3d1e860e6c4508f2302be17241b0889b1df212341c08b07106a12f443985e9111645ea44dc4ad1e7a3d0c791820f1e5a038444d883510e6222c042839b0b924462450c0311e46067479e84ad1e86083c79d88a11df23cb404285c906c20e6c2468381106a21cc445815f20aa43347a491790bca45ec7a648a19e863cf4070889b106a21cc4458f2d010a0e6c2e490cd21ee445c82a85a11e963d1c7a484830c3e410c37190a2913700c402b8085073617241b083810ba6121c7a6881b855a0472256c031041e3cf423d90910b7212b47a380850bde3cb434e86bf162912b6018881b0726021423d90910b7240c477c8f4722023d2c25685c91dca3c8c8508f3b0e723d343ae849105221b0c089870701ba228482188af04a2226a850c0850b92206c1c9847b006242442dc8ee51e4640c477c8f47095a4484809503180564212772c031005634a602b807091fb0f64203481b895a34a440d8f231e5a2b5447e80850b9200c42fb806d110622b486587ef1d3a060c0fa8229045a02e45348ac500fa01dc8c4481b8062206c0ce8f3a9a570a74183481b9e5a3b9477c8d29095a02142e483610bee220c44488ad112a20c440d83811a562ac40878a4c9dcb00c469484ad010a038479680570b920d842fb8883111222b444a883110360e04243811d1a570a040c482c1045a2a0a694cd291e463b9479d90311a563be2772c4ad006202142e485f7110622b43f790131df2015407091549a5300c402b83c5231512b601885a12141083e0428f3d041e0e6c6948f23095a17241b08ee51df2123480fd01f0701426e0ac905503fa426a80fc83510e63cb444587f502b217e411881829dcb3cb40188055010a0e6c0ac85c906c2446444188ad0fde20c40c1838103ea07ec887901f1d39044e36184910522044a107c08500623d0c79e8ee522023d2c2d283931a523c8c0ac85c91e5a452474e81fb03061fdc412888d041e17ca8a4c03121bb00bc85fc05300e1427600480b8a13305640fe86932139410684c85f49dcb12b47a18d291e463b9479e5031810a17241b087390e7e3d347a586c3092245248794ee5806234ac77c91631e9a1ce41e28ad49a57056404285c906c234ac7a585a5219a220c45687ef106206141c08281234134ae88080309a5312b4440c19d006112ce2af877e895b3cf485f8f431e763b9404285c911023c8c2568ef9091a4372256cf43006202142e4839b1e762204791802f22ea3d346958d29208222b442f88830bee43dc2fc91170b423d2c3448f472346121c25984ad099e119c81851a3810a1724018811b209e3a746f08f490bc2187c881867f0e2623fa8adc5e10c3e167a820c03100aa02140ac85c906c21fbc4188183070207d4243904121963a72440c085073617241b088810f973be42468381106a21cc44587ca910322047a68085073617241b082ad1e5a456c44188ad10620e048d0c4870235467e36291030cf61cba440c0850736174c41a8873111602142e487cb810a17e43528f2c8227044c38388810f9542fe7728f3b006244047a58261010a3cec0188f3d22023d2c2d285c91e5a1a941ab90bf0be5466e1bd8a90a32742642fb504f80aa413a8c1d1011e95435e2f390d6a2a321dc427c8b5109d40c61bb903122a11f3e3e78358a2d30d848b44481a1021464074846488ef120423b517b810a17dc88b85a51e8e3d2c881861f22e7414c7a441158b8e0452894c5a50bed44262f5838ea08b05640c2501382b2172c8bd403180623cb26f0c1592332080c894419580c2057c1568194822b223445490128063378408a8031090e02142f781af208a3cf40329108a2b7021410785f8a08b02141d383610b9201148224031806202142f790bd035d38f6010806a806302146f08115098617bc79e83cf22b606bc02280850b920e9c8b98ee5004201ac01887b50ba620947a6888d1c7945ce04283a721ea3be403082a5207d45a62468380a2b702142f781b4822b04547a1510d82b244328abc47909e144ce031838aa263172c896512780be0e4288cc6a50bf1442e899884ea1ef1694866504580620e0271ec5e9054e083c86f85f50b4a3d2a107c6a5010904566f080850bde06bc0da81150e721cfc7a68f4b0d4a171c2d285f3110622b4418820f1e7a01942f5904509be0e32107c08506c20e7c02290f3041e3be208ac0850bde06d408a8ef9035e083c6f0421586ce13aa107c2a500c234ac69480c7019a3a7471e90211ff2083c10a830702720d740a550bd80ca3fa23e4c75d18a5045608a83ab022a0e4c6f08041010a17bc0da81af1e7a0d842e4803121e60e047a684870bd20a9c39590df0e52163c3658f4b0b4a446404285c906c200c41c084871a5634a423d803909d60ddc2ae88ab0a320fd41f990f71e8e01ac34e87b5217a17d208acde1010a17bc0da81af022a0a043e48041010a0d842e4839f006243cc1c08f4d090e17a486f8f4b0b4a442c88ccee50042) (ReplayFast.packedGroup 6 0x3a5474181a91d320a141ab8aa3156e0d241af82eb055d3bce77b85a9057e00c40d48fff081e3bcc83280cb1e3941960259065221e3ca27ffd0eb1e83032c7954ef79dee0afc7418e950b523a5c01890f11d3621cc75381ad01a23834567848d1d3e1ce47ff4ef7a1e216a415f80311dee103c7a090e09def3bdc02381ad01963cc47958f1d0b9222ec83c8f4710e63cd414090891e72220c2f090df1e6e169435185f49def3bdc20791209e9f103c5654f278d4615ea78fcf2f091e3ce22d4c0310b523c7c74a80572212068484d4f1f857e16a474180311e9e3c7c875912f1cfe44047528e9b0bae06a474c827b04c2466c3e14f1fa1363a8402c82b72142172c8808ea71d463a9414886910b4a43e487645a98b523b8602b918e8dbb00bc2d983728b5342648788f4f057e00c40d490fd1dc203140658e391e523cac43787f1220216cc8978819215a3cdc8488ee31e66119c13085a90eba1b72770c1a91e3e3c743549101225e3c9c13d8ee104c22a643098a9aa1fb032c77a5099a1e200c406590989e9f00c487e8f4f1d3e43ac1ca8e9aa1fb00c479d80cb21f93cee0178f3a9de7012c88c8ef2a2630dfc888857aa2433bcc0248ef72233419477a510f850a41e287ecf2f072a3caa87ac5070af143ce2ed873121f917ee3f184fa8bf3220c2bdc5fb0af617e2342c4830d0943c602c838aa1d7016482350e38aba15e2040c3d901011e8e3d187f4a1c3032c0628e389fff00c474b8ea10d4e206435f8c189e833cfc74d8f211e563ffc2e590c70d06220c2fa85a310323d02865c5c906fd431e0249130a14f172c0c150a18bc60e3a84dcea1072e3a6a84ccf2b072e3cc27a7ce9f07423a8234bc6a70d2e3d3a83ccee522c23cb27dacfb506bd41de3a686c50e9541962eb81fb200a3b92828c5b906e540f62e486a70bf2220c844837f06fa012c74f848b1d4d40c630687350e761b442cf50219e8e175c80fc1fb2009406e207840d1d45401641b84ad03053ffe79586a71e7d3ff62f0919e9fcf172c8754faf8086438a7d4c39f21e13d3618c8fae9e97172c84c4efb8b96426a6f0c5cb223122ee2e78de0916b0e7487a48ad80a24652452c05b2041226602d9004912b057c7ff488f8eb23ea23f7c0610fdd21f61cd90f690f7010c896487380a2458a438c36121e521be028919090db055c77d46f98ea61be23b5c76b07d502a621280a8905f3fac51e4131824604c209fc125027d051609281448ec71d3c3b1416782ae059a0b5c15702d504ce0918132826b048c09a412f824604ba0a3c125028d050e0928142828304940a0417f82b205fa1c0c3610701060e0ac8182830305640c047738ea21dca1c1c36107051f8e41787e28faf20bc3eb482190fa2082420c87d10f5209643e88408f6b20943da47a390e61e8a431c87310c520d6439883480eb226403a483f913220fa3dec8990f79207e45a881e8f3322d43cc483b916a20ea411c8bb1045204645d881090d722544524005915a001230ec88f0c3913ee43884fa90d321ac27d486790da13ea411c86709f5208643784fa903f21a427d42e790460b9a3dbc82105cd1e6640f82e680eb1edc03a40058f3200123d1c7a300093d262cc86589e8f175c028840f06fd3d0e2f183889e7b012c8cc4f2d80a244d2791c39d22993be60ae90c688bf1d5c22f41698b5605a2772c051214d1df62ae877c9d3b1d4c83248af8aae41da1d8c06307612236031901a81db04a407646d18eae1b420e2c16103891dde3aa87768ef71d543bd413d824e04f20bdc15d02f518a63ac86288ed31d4c3b447678ea61d9a3b2c7530ec9093e0b1824e8edb1d4c3b6488186a241e2430c0651fcd15fe02580511d29083e1fe8372810b0bec17a82b0806315fc79e820f00a23c8c0258e9d0062021402a90508fef062405d47cb88ba12da2bfc031010a3b9415fc055231d07ce362872e830b172c0ac919303090216018808500ae3be40f9804f1e7a17ac1c68ef903e6013c7728f3c83e715fc018808500ae083c43085eb057d07b60f682ed03e515fe44080859df23c8c026820f00620ebc018804d041e016404282911e9a179c1c64085809a083c3e58f431e8e00c402c80850b9643b479687f7104a2234454838d010a179c2f18f4d1e921a4c383857f0be51f2e018804d041e02142e588311e9a0a4479690ed0fee209444680310f9602142f98693115e3d227a3cf4b00613cee02c807090c321847a18ef9041e00c40428f3b1e8e3c8c0ac85cb050a43843fb882510ca22342fb85a1075e12fc23384cf1e97121c24782b71e990b061ab86a5058240f42fd4f47841e17ac0188059071a083c772c3af00612186018820f010a1f2c4188f4d0b8e22bc7a488611e46426479648af8772228602c889b8bc60e32430c3b900b23ff2418c3b909460ada40dc5c91142218486648198b7245623f7c0e110351f2e01880850b4a460a256c8250fed083e0428f3d095a3d0c1cd820f0b920d8444d87cb11fe1fbc77c848d07022c1c41a84bd10e6222c40c47ef8fde02141cd80310b920d8402a80e1221e407a3f7c8ff010a0e6c56a81590b9200c479d917500da3d3440c8883115a1fbc8659013030a3a7477c828120092066042839b0b9245ec2f091728f97021479e84ad1e860e6c2e483610f9620640428f3d095a3d0c1cd8031041e))) (q (q (ReplayFast.packedGroup 6 0x3e9a79fc0770002381c79f80211de245c41fe90659f3240f60698f769e7f01dc0008e07008a3e948198fa30b8a40f47cc83fd22e23bc471e87ad1e7e3d7402e80b6a07b000470380451f4a40cc7d185c5081a44741bf48138b8a1a442068812a06700047038f7701a603347cc8e7d204316cc1df820e8d0b00e4342420f806a083a80fc3e7203720fc43350138ba24432802c0011c0e008c0d28f509fff01948194fe980c640721d8c5dd07613d0639e8fa69e7f1a0c77dc1831def07d405d486d87ae18a23e2c05b0fdd03d63e280f4800b00d400247eb8aee114a2d4c05b01690ece02d90aa87630ecc13f40058002381c1c983991fd10006000800507623e3402c83b922fd0ec63f58f79076217242d443b18fd63de41d885a983523e8a1d8c005005200043f58f791eee3bec1d8800f00ae014c7ae8edb218e1fc434187e7110616a47cc83cb03463d441fe8371014611ec0e38ef1004e21b21d8c005005201c41e28000800b1fac7bc80011eee39f41d88f1b034606a40ce8f511f463d740e780250b96013443687e50d0644b476d80531dee0e4c1dc80051f193bde3f58f79033a3d747bb83b11e3601340d48fa30b96068c7a88e7d004a073c43687e50d0644b476d8053030607d4750d09d00e116a635383970be90ec673e87eb1ef23ddc0d181a9033a3d447d18f5d0b4e172c79287e50d06431c76d83b101a23e621d8c001079616a41d88f8c9d3315dc2774813a2260dfa3f5c0010fd63d744098fa3079a3a842eb8e989d433bdc7504f25804a073c8434ef780023c947a885ad1ded3c9640981a71f453a864098fa30fd63d747508f1b1d361fc43f38f249d43204c7d18f770fd63d7400090e91f1a01447508edb225a1fc43f388131f463c960009101225e3e9c77881a704c23d44013816a9d43204c7d1800121d23e341e687eb1eba16a602880551eee01c4004801d005a00a47a88e7d039e421c2d487e49d370134142904490273ddc3f58f5d0002172c7508f8d00b20ee44098efb0be6220c3418e9b009a3c6c25290f09df700042d28ef7a2023e9a74dc5cb030607f474d4ea18fd63d742e58f770002014488083c51f4e1694750868311063a9e35285f28fd700041e28ee0848313f425d40478fce22142fa4001805e3e7c02387eb1f1a3a9c00082411f45221e02885d72219090602a916480033d4402a8f770bde17241cd85a7005e09047bc85f7035a2214441815f0fce422483f8ef101c201c41e0801b1f320004128825f0206120c7d3400182ce05ac0e780011cfa0dfc03b840f1db509062d3839b0b9201547bb8071033a3d7402883c11f321a9c12088870be93a9e3f58f8d008e3e7c0d38fa31d4e06647ae4ea7805a0e6c02a807100a2172402a8f7707823e6435382410af6221e76d88832112221c24383808fd700bc3f5804690271a4c74d41a1826e0532023c0471f1a01647538e7d0052204a023cf1b1df63b6c0238ea71cfa3e7c2468ef71e4a3d740d08fa3033217241cd8f510702169c79f4f25891a011c0148f7703f6175c7a08fa3203e3c947f4cf990b66083a7a0c5d7073640141c04ef79dee3b6c0658f769df73a9c77d8e7c9e7f44448664f25891a0e541c04efb80a642aa753cea71db63bec86e4f21805a01c277dcf7701a23bde1e08f989d4f030c7bb4ea585ea07ba1ddc05907751e863d088329d43463c80980551e353a6e44d8fa49d333e3402c901c8fd7015440947c58f8a1faa73fc0150205204e1d7807084af1ebc3d687e70d0605ac8438183208a0c4c12b81b9067a1e64409829499a3010c71e48878d061fbc7968015227900162eb805102b20d8434190890fde3cb41c08073021a00123f7c5d700a216a6341912b0305085e10c81f98bca3fea037c1f900ae221c0378fe91d3501be44381f900ae16a41c98031034206740378ea11d2e1724353857b1106222484490151dee3a7c2c48e83042e406c81e82ad855a046a2c4c04f22d1085e74f80d11c1a0e4c10b8ea7207a122c2c442179d323344666815f0fde0ab40ca8e7f023a3ff410b8211002a039c752827b060e11a41308139233a2a4a77bc3c50b513bce36f859e910f07e40d088869dcb0d241af4ea38ffa1eda443c887009600c420785a90726032c77b8f309d2b1a9c3488f34999f092c22f48879de6221c7954ccb8386167a337c1ff0cdd2316241837680f3189c03c81c4910f032c01848218296413409e47958ac2110c84547618a6615e23afc351060d187609685f98ac205322c4c43109a112262e9848b091115fe29a8764891320cc80a84d08817178c1c84409809a404a0fcc5a9078e16a41c9803103f23a847928f311e7e0906024902083f316a401881ad07260ebc2fc8e951d2e3a6c0ac85cb0d4e15fc2bd8efb110a220c44386832112231479681831dca07d40fb81f90812102c12083c51d3d090614083811d460d846658ccf0ba6122475385e1222a437c3b78ea50b4a159c3ca875d0ec21d7c41082e70c3a09042c445f98bf23c7479086a7081e012c2e491308bf317e47a08f2a8bf3431c35386830bf13cfe1d78f3e9e9f042c3cf4f478512123c5554f2787263c9a77bc5c91dee0dfa7a0cf471def42244418f269de70ebc2d4c0311de616a402b8e9722fe034470645a98b523bcc02b910900623d3c7a04ef38b520afc77b8ef31d2e) (ReplayFast.packedGroup 6 0x3b6e1978eda9ebb14242034f518b720dd27a7c32f1e8314d43b44f1b87a60f82778c8150fb93b6e29a888c9cfb16f41b94e078bc2041a42ac7d710a936ee2ab80b3028d36e622e84b891a70f4c20d488d8c963f92404d0070835081e3db8805040d1fde2f383888fd7155c087837b2012051a3d6c2f503d51e7e27c83e684b30d2c11041df84b2077a2bec25707c511f6189852501220f5607881348587095c09a428f9012212a12bc83f0fa507362f3877483930f6c28c4165907e0f9a088c03920a104360c4821a80eb1e9c20b403f811e02b4114814520f600163de87de8007010c1ce85d700d6425c1c04001807e3b6c00188d311363e3400085d71eba067c0b2400184ae11f40028f4f007e3b6c469889b1f1a044400180ab0002381c6dc8dbb05863c6c7bb80cd02ca067c7ae806b02ae0d843d787ad0fce1a0c84490871e5a0dfc1c081cd03920a3c145810d0f6e1e7c1ea807482cb3b6c0008e07000a3ddc0668e7d00ee059401f81ab00ba4532161cf77007e3b6c469889b1f1a0b0c3d686830fee016c0008e07019a451c73e425784ae3bc400288d30b5a1a147d342c388fa3d3c2be4257800a3d3c01f8edb11a6226c7c68111000600047038db91b7611f41618f79033e3d742eb888d0fd6095c03547eb8fd60b0c7bc800511a600fc00185d90b4216b47a08618911b1fac01f8edb11a6226c7c6800305863de40cf8f5d0bae11f47a781110bb20004703806b0f5a1a0c84487f70b121a047cf858d0e8218623f5c03f00063ddc0008e070d62034c7cc42c388fa00147a781110002381c12e806b0f6240ec16183571eed11f601f8edb11a6226c7c680030002381c1ce83991f3e3e6435887ea800b00fc76d88d311363e3400180011c0e3ddc23e8005019a39f223ec0031ea206947bc80011c0e00fc76d88d311363e340cd8f5d0bae3d3c088888d1f5e1eb40fa8683211211f27a7c03f1db6234c44d8f8d00060004703801d0046008400f90051ea23bc473e8f7902ba066c8978077000a3d747cf88ad1e36016c7e048d380060efc84547f782223b6c01f81f504323d743e3c5d7030511f64378f2d070211f478d457d8222223223ec281042f121c8ac4111807e000c76d80011c0e01147c683ad1135000e76d803f0002381c0018043008a3d747c682190fee2182001c0031f1a00fc76d889b0752422a06ec0e3049d000e0008e0701ba0074010801f1de239f40888fa30b920004703839f01ba007c73e800303ea3b6c03b857d1ea2222c81e80b91f32016c8988f1a822300047038fa3073e17242be8f510b823e8c894911880073b6c0008e0701ba007c73e807700423bc400e8fa3073e17242be8f5102ba00fc0888381106620dc86c84ad0f6a429c7ae805d0216006c14080e100063c6a088cedb0002381c06e801f1cfa01dc2be8f510b820084778801d02ba044400d80e11e3612347cf847b06ea0ef483241118002381c06e80211de23e8c1cf85c90afa3d4476d801100ba016c7ae8f1b214e12343418f9f110611ec80b91291f4d03760008e071f460e7c2e483611db600fc44687af0f5a1a0c844838122aa03748538f5d00ba086476d88d3017e28dc0398f4e81bb00047038fa3073e22343d9888b01ba0a047bb803f1db6042c7ae81111f45056e313830682230004703839f1bc1042e02e821681bb15f47a880011c0e3e8c1cf888d0f5a42242e491550b123e7c341838106fe1ecc44587c70f5e0d8476d803f0cc63cb47ae805d22523e9c085912302223bc406e847d202d042e0fa80ab115e042c1a180bf0fbe01cc402879f02b608328aacfa30b920004703839f111a1eb48448381090e1a0c76d8f1b22aa3d7479690a7050207d48acc05b22f9455676d803f043202ec76d488d800201ac703457d9db600040b2857d00ba06ba2becfa30afa3e348aa8e7d0002381c1cf80232292169c44651558002059476d9155007d15f60b28edb007e000402f857d1cfa455603b81af229b086405c457d800215f470347ed8fda1ecc8a4c47f00d544fe10488050f6d44f62ae877a9137017c44d51358f4e219a898c0011c0e1ecc41a806b0b12007c7cf8e7d224317041de820e8b33166437f511d962a2c6c3c08b1ca2333e9c139848302f60ddc04e8100a22316548cb44118b821042887c307221b1b2412750fd95e2109458650eb90b2124a870c03506e14286352857a9db700047038edb018e3dda84ec4b107213c962d38f24a133170401d8376a06701ec82e4fa5838a0c1a313c62703893cfe344857a911b1ecc44580011c0e0e7c866466f8b4e171434980471e4900fe0008e07007e39f42bec0cd1eed104601d8374807f40cc7d180011c0e00fc1c983a5073e0e9c7cc8f8d1f3e00d41fe907f20460dc42d0858b0b7a3d44233847b111a3e9c0118ef11e36098c06f80f581ea05aa01fd0990002381c84e8edb007e01ac84e8edb1e7e3e347d290331f4617143d687b31126222c7bb86930bea15f42d0866f20fe10447cc509d9e7e3e3402f90aaa137080c85350999e7e3e340008e0700463d442e0907f21173e6481ec001207a381a83fc3a9041d41e613680fc9e7f00d40008e07008a3e9479f8edb1e7a20dc41a87b5111601ac76d80011c0e41e40648f98a0f340cc7d180011c0e008c0108f511de217041fe820f06ee0ef42418f9f10fa)) (q (ReplayFast.packedGroup 6 0xa9c88187270c3e400a2efc5c70bed0dae68684c3024e14342898379091a12e40178c69116a28a41b585cf811a2b7a17ec2fd005e357464e83df18d1160e2d3803b1a490f7e09380cf12ae356217ecd5d05fa25646ae438f8b720ef41c1c3fb06e50bf60828d61193a04a40958d59003605740af85911a4a34cc01285a70b960e0c17e85f5110a1f9c0b5838f2122160a1c7c47b08f233ec1318d6c85fb0574692859107be0bbc17e8393072e0dd46aa847b08f20e3c67d827d1ada1364131898c870704146b086a31ab10416094812b0706006c0828d5d05de0c040ae81e90706055c2d78c9d02ba3494177812705fa44bc1e18cfb06ea11e46b6827d04c6244c0458952820b32741c183df02ae04141df8d59078e160e0678c68820b057c699815d1a4a0bbc18081e90b3616bc094812705ee141417e85830d66196430c87690e7a1cc437586ed1a9e0ac46b88105050e33ec12e897c8b070574177830103d2166c2d785050b06196430c83750b631bac3b445839ab2130c28685050c2615e42b389f887bf04a409591668707055c64e830105de00ec017803903d231a42c1838307be104e1e182ef0a0a1acc1fd85b10ed219721c1ccfb18d20c0417b812b0b8617642ef85dd0bb635a4699821d1aaa35c402190db1a1a173c24390e705023cb43fa88350706104c44845cf825204622c1c02f18d200746ae85cf0b06177c2ee85db1a6635546b8848b0005173e0178c69077e0f7a2c1c02f18d200e4282851307be1acc1fd90d520b219740b4c6eb0909055e2c1890d1aca32744ae803b005e31a400e815702d20f7e0678d5882d335846928c69077a05a41ef8d55073e1fb21efc27f12c105a66b08c6902d20e7c6aa85eb035d05a669287ed18d1055e01d8d251aca32740b487e50d0600e467d802f18d20034177830103de0f7c66681571aaa177c2ed8d331ae23cb486d828121ce34321efc3c3193a359469281d519f60bbc18081ef0a2e141417e84071ab241641ef84791ada09f41318b7c82af0f0c2d98d251aca05a43f281d50b56055c67d82ef0a0a0bf46668d550b9e1ac42d8876d1ada09f4131875d1701173e1b08d650a2e14342828513111e35a42cf861b0b9e1e6a666c3b112c3030466b495d805e31a46ae896107260e741d3895c92c300bc634803b1a4a00743f6c7ed02d125766b0901d1aa925460688c70921b160c486802f12a23f740618c5a92b3049c4abc577029925460178c588b6316c439d8618925f03340698ca8921b03348cf479b8d821e6a31ac04122d9160e094812b207224342c182ef060207bc09482f70256006c0af821d125e255c4a889590c6a32da4acc1cf03a634b24abc95703fe07ec6a249578a2e1434282851319a607f4814492f825602fa486c58305de0c040f7812905ee04ac6b28c9d1ad234940ea801b02be087469989510406224605f8cd68b070bbc18081ef025204ac2c18d65193a1fa469281d50036057c2cb892f1a66469c0b48d550fca175c0288683030607d405f895d0166335a3f4c129025640e231acc99191232540fd81d112a1160e4ab81290256160c0e881d3192a057400d458385de0c040f791a30a2e04a40938505025640e400d895d121a160c8d5840712b210a40468ca88b070bbc18081ef025604a400d859112ae468c28b82f70a0a0dcc20387e90b0632647ee91950c6a32223f4c12b025240e46918fdd025604a400d903905ee4654666863583f625422c1c12b0252006c2c8837307ba24bc4ae859b0b2e0bdc2d581690fd21f9c448888512c23f748ca868112a21a24059863519d6160c2f949618b36165c18082f70d621a047ee821a92af0bbc18081ef2346145c094850d05ee14140958cb71a82006c0ae85910b2e166c69681cf234e36344ae91a906e6255c203837b234a25843f887e71e4a36bc35886190cfe1c443bd51a982ba32dc177830103de145c28291a912b2101c8d5c3bf078206ba8d4c127011a24328d3c38d075e0eb40d751a58256175c028912d030644ac67751a3825204ac0af801a92a304a409589510035467e09580c7016e322237cc53b06561be23d0c48b0f42174a8cec0910265466e31c86450b3d4666212851f012204cc12b9186a32f0cc42a191691fca1b7c8c146258eb2189428c519582c2057c10d51938a961d440918523103d46461399162a30f147c7c651838c8618dc2cf517d8dce1bdc2cf517b8a8e152c60551798b2a162c37f41e18a4645ca04cc5bd0d0a0dd404c813c83b7078416e81daa2e70c640458132a28b1abc8a251718a7a1bac8b4c3310ed140ce81985189f47150c7d1514d861a089c8a651638b7e05ea8b0c35322ab1c44111c55f0ef5087e11182f5043d45360dc81dca263062415a51238cf2425a88cc55d212f0d4c801508b816641ee3358208a0cb14d47f248bd8cd622f43b95051864a3f927dbc559068e1c147db4fa78abe41b2147c209051e106a23ec31908fa1b5c3eb88b71f4d16662db85990cb540f6365846481bb1b3406e4fb7821e1dcc7db8146a077401410450178e261dea60fc7510e9e307a802c7e1100d3f062df85bb0ed93ebe0dc822b03b93e9e319852b0ec53e8e1988fe49f3f19e48684f998c2606d27c6c3d307cd3de637687689eef16dc8a2463b8c8e18ec2cf4e078a6a0cbc2ae83511fca1dec801863f1c0d) (ReplayFast.packedGroup 6 0x7ac133c267060d3f7607d813c9f1b19f42cf4f558e3a167a7a5c08f1e4b10a47c64d6d8c6635b277dc55302893be6196809d03dd3a3633d886c9b5f043c6cdc5530285363629791729b0b167c6b88193056135c638687170b3d35b604781dc904b20943ff4d69841220044134d65837607aa6aec6730cee167a3f5c33f0fd500fe1a1803e8b8b172c2e24d55863246626a7c39d22b9204e1cb8812813316f404c4ca98a7a32a26a2c5a50bbd3506212918699a30e9c6684d3380b60462698c043213534b6024912c9a470c6466e4ca18656328264cc31d19311f1e02887c69a1b178c84e4871809e21c2631c5bb18c5316e1348c5a918b16f44624cfb864a4192677c54322d11b761e386dc80cb01948844ceb80763be2673c34d20da456c3bd4ce386a619f40c68fd899bb14b48ce47cf8a5a1f3c8ce40f981f204f2669c189218933363868717233533162ae83510ef532de29984490af132ce186823306b102661b78541013132be294917298f314b463c4ca981f61bcc2424497892e050a06cc145000a0362651c2371e9904361a7810c99431bb43b34c998a5e04ca64ac34d156d32462458e8c991b10f406b4c8980ba42d2640c6551d3931f62b0815298f302340994c7586a619e43bc4c718aae1dec3bb83330cc620240a24c6d8e1e453a634c61302de06d2632c335044e06e41ac82e705070a0c1024c638066079c0bd42df87e6100428c42998b6e041214bc29905be0a5a336c61b0cd9317e01185a71f51316e071910c98b3010c85348c580722312251c4a30e510e36003838c96fb41040c14b4587f6195a4bec71b0b3d22ee02888ba92b3256400149618c9a02824aec05d21550dae1df836a8a27000c2898959806a10148574957800e3f724a9c3a906d525461d4892f87f6408a3f2c12902561f92489c1290256166c00d490d8bc21a0207ac5ad04c603d2289c5131b36243400141158b7a0452486c03507fa42ba45ac30105de049c09580a1014a00cc0f54619825204ac0af80650035144e30c8513196e0c0417788ad83d62246093812b006a027a30cc129025640e430c8cef0196359230ccd6500a6034c63e45138a26033c63e4513818a144c67745cf8ab205122e2c5a30be9144e0298fdc87bf143417b9002817f049c0a54003817e0f7c00180c3018e3162001c3df017e0074003851318b23224497805f00ba016c6518c991922000c6508959195e0e744564003824e17140018957195d000e24680028b8b04a409380210b8a41e4646451387be02fc00e803d05de049c17b80d1019a31c462d805f00ba016c6368c6518be175c0a5814d0aee0d7c63a848d0a2620dc2568efa8a2731942eb830105ee0e041c9839b017631e410e85b30d62176416b861887bf02fc00e805500b2014c28985cf12b20f7c65180c319b9173e2e78c8901a2338a2e7c0c3019632a2289cc91018633121efc0bf003a014c2e7812702960bdc177848d06be007402a850d0a26016425c83de8b9f32bc0618ce687bf0bdc00e80530602015c10d80bf05de29f4114909f14c502fe00e83010a1a0bdc2898c9d017e335c06080c518d2356402a805700b22564686821b1aaa357425c848d02af055c5a280b116bd055e0568a7c817f014c02f805b18d2033c6ac8d0d1aaa049c2868513029a0f7c6ae84b9091a22d451484450b9d00760ab80bf070600723f2c59100350e0e2dc802f07820e0a337cf250b4e011a00ecfdd003916be1d7889a803b16bc00e80d10cdd1e6e30f91408cdf16bc00e80cb191116be654801d01863f7467140bf803a02fc2d7892f18e116be2d78c5901a200722d7c01d017e24ba209c6df0da1053e093814e82231b7c3b440bf817e044463c801d019a32ca08ac3bd0f350446180812b02520bbc08881e902ba0452088c11102ad05a617782f706bd044635985af0a0a144c1fd83bf02220dbc32d865d0b26104c0b490d48b8b008c00f8c948b0700dc8c8411582e2006a05fc157060204a4177812b017e045481c81e90b05045600e85c5022a02fc1c9801d074a0e7c6c2889b018e338a2e2c95118b102fe08a8393003a17141cf80cd194602fc33745c58fd2007462c8c8118c61a4c2e285a71e4a1f9c44285f2817f0c0417b812b017e403413f45838b72160a3cdc47906dd19be06380cd191119860288f4a822b0074094812b022a316481c8c631e4a19bc3f38c81110a04ac094903918c6169c2bd90cd0d4e31b47aa8c70822b00740ab830102520bbc095903903d204548cf46598072198208ac6591e4a1f9c08a4659825604a481c85b905fa1ecc445857b20aa1a9c69880310b070fec8a242fd803e45220c2c0450701045644290a0820b187c851401d803a0bbc09382f706be052a00ec2fd020a35840ab8129003a046408b8281054a0aa469981150f36160c0c280430cb104566b885cb090e04a409587e50036057469285a7030a045402484ad19ae44ac0c0401d803a3274180812905de049c0959039003607a43f6c8cf0116231a3f2c393074235641b5c5b90705007617e81051ac232740ab836b1a6600743cdc3a70cb300bc634401d8b96160c64e85f7003a222c3d9802f229231a21b5c19d06d635542f58d611a1a31a402083a70b060074006850d05ee00ec01c8d2519f638f43d787b30fce222c0b582631ada177c6b887330d8a)))) (q (q (q (ReplayFast.packedGroup 6 0x106a586c3170ec5082e8348153161e0534198923f24aa2c3458991f91492156453f82310cce427c1058b470fc222fc3b9828715592d1e16b8b468f531ea40ee4e7f801239fa933c34924cd3f7e26f8fde8d931b247c6528b832e07a204dc171013546ce8d9901c82230cbc0885289857a4272943c32f060d4a167d591eca5070b3c158528187ae2432407c315101e04c293fd13b22d949863889260a4fb0c8493d8b0e8137026c0f4527b869a494a93cc6cf08c6093a93bc24b056149d60c4834f1fb107ce3a581f30e99485690a81aa849b1d5c1268306a4e7005400580a0a4e30054050523b86420d2c91d526f86424952646c2311919474e11891d2a433154490c4c81865e3202936c15d02be06b2935c1730e0149a60df8686a4cf0b341af45b18a7616c220dc3d30852106a407c0f1101d49960b8809b03d9498e190923ea4c31364882523ba4760d7a92fc6490ec91e8e1b087a2a48f3ee4923525d904e490615e9240a4b7005c006809ea49f14fc92752598c2a1afa91ec1ad247a06ca8e1c7fb2385495e19292558696494e16b835ea4a30c943b4524f8c9e493637487649de714fc74e87690c7a193c779523f869249228e9c34323a53a8e2ee859e84ab1bac3b241d784ba095475181d69f5f0c4c91f4cdd9f5e459c66e524b864a0d7a8fcd1f9176a0d045ed524985960d7a3d1c0510f461f1a923c8271965491630b81b29f6b0d243898fb4a487198c35b5241866a32ca03ec21300f948fe3e687d3103a1ff4172523d805a458a172c2e504a6075a91dc2d7161d48e63698744a46f06e48ed523584961b8422f52338ffe4072229c453006148c637786e11f1948be377874c82630c5429480f1026136be19f8dae9de3004407e4295821e154c14a8ef1028548b60d08a96901f203c132522b8dde167a8f1c52f063a478c64c5229802e003405041d9861a07627c6c67b1f19489e18681dca44b3b2c73680c11be9488e0078007014548862ac83470285173e1a385cea43f0e141e7521d866a0d620d0c15305a206840a951eb8bfa47aa4aec22112ba087290dc18d043d48663828772a2731d6489c51b9815e10cc3ff90a08343068418f8ff0a1430cfc80e50378eae4282729c32b1ef1189e29c903680fb01f43134de59bca46e406080c91ca506860d082d102a5485e2318518a42b185c03850b98de642e207dc6f30a7a03ea80bc351202d484e13a85bf04f148461a280b10cd6155421483d3051d483e905909e8343054c0a6832923e20682906c1b923ed474e05691d281f703ec90051d3a3a6427a905c7e105cd22f62aa88bca41322fc3b94057835a06d402b8ffa8343068453f503b8cc640ea0d0c1a114ca08a40d08a65162629240dc80ad15de19ac8845207907e0f92902d16703b9480e0be82b0a40313647df51ff8c221d328fec6130d6941ee1a280b120f547ee2f38726a3f30cf41a28bf8a3ef19a488451f58c563a728edc3431f7220040a282090a8a476a82fd05f00d547ce30986be85071f6c3ef8799100a0a0a8f1c7d723c547c61a6835ea39f19c48e751ef8f9a0d147dc909ea3db10a405880d6a3d717a43a2449788b2154c24b51e9867e0362139c32704e6079c09e47ad8c961eb41af51dd8dda33bc0a6412f811a04ba8afc31d18f121fe18e887e834347748af835b22be0bd417983270341479e230870b0dc6091a0d0c16f034147962af9096a3c30b441af515fa2be2b0416891e0a3c722dc3b1496192c207a28f0d15f15820c9c1af51b99baa383c0678eb09bcb37546e380c51bc92d1e5a391b8a3bf1efc64c51dda2be2b028edc6632005082e056909f0cce082c3ef429b9de20a6a0d0c27503423f228ecce551bce030475945f7872617da85ac1b5035a015c85a41f980ae07e28ebc09703d1472e04e91ca9fbb14f47ee489d815e155c06c46db913a1b6a8eac7fd0fbd474e333903aa3a3192c65051cf8c7221b28e6c5e10e5d472e0b781eca3931c4c08f8768a38f198c86851c58dda33ba8e1c62b03b9470632681eca37f10cc80e91bd815e1ffa8ddc83b1e4946e605d8eaca36f192c7d151b5815e328a8d9d13b18f146c60468faca35f10cc06b51ad8c923a728d5c30f18f146a60c482b0a34f0ce480e51a58c2e1d328d1c6f10e99467e30986b6a33b13f47ae519985e609d286dc759037e0c1a0bcc32702f21bc413b50d5824a3ee440090db1039427e2ac909e841720141054fcb813a43523ffcfcb0fbd1ea63d487fea32b10b48c8c37b082d461e309816f035946160db81ea9f870d0c0a24245825209147e1516d815a0d0c77d5169a29a459e3fe87d2a2bb111c32686b4a06704ec04e9032a2b743143ed50b9865242e27a5c52b0c663d2a8a7c61f03d545262c59184a28b020c64c514185f60bb41808ccaa25b0fec1e74247848e1b42895c2470dc6416a259c7110965442645783432075436e102828b027d43562a0813ca18b1efc6c64f558e423d52448c007005e0e441e743d987ae0f640e24215842a0f3a28bc5050a2e22442034ccb8f82332c18350af82de06ba853c6110d7942861238306a13f02b40a2500d821e04fa5e5c58f0b161caa5b0c327201922560308894968f2d845e580af168d2d8605680b116c142767dd8358a13700d41bb50798d96167a832c3ff08a1410603e81c4a03b02bc2ab8144a01b) (ReplayFast.packedGroup 6 0x1ac40528023008e373c4508e65022a385c15680a51cf2395c71f81d10b56059c72f8357005e0dcc1b885bd0a6239ec3b2875d04be2e249718b8082cf00bc0b3819d1c95059e72b85d71a5a1fc43f38167210e09440138e231de2463a156c4490896408a08ac6b1008e1124052844b004643746e740478046112405286af08961a242b58047022a0ab46e0889b05850ab66e885a3055a0b0e6e4839b0aee3732156d1071b8a07ec98441158046112405286af008e37442d1856b08961a2408a8dc91136441c6e08b231b8904560118449014a1abc0238dd10b4615ac34485c9022a3704591804b1b8a15dc6e685f1110642241c085890ba6121c6e182ad1ba504560118449014a1abc0238dd10b461a2477b8115261a371208ac05116f9011e22590dd1036112c4508449014a008c2b586af0d12011c08a802f06e622142d08e671c9a172416148858b4622844428e470b960b0a442c5c9073615dc72482c3a1f2431a08ace111c320e6c70a9023005e04541b885711c1a1d9470d84e303a21d745d440478892029422584210d122e2c2d380470b962c8c2fa8e19110a07443f382c2808f169c7268e4703a2172402382c2971711242258b8b204639025c5c6890b462e2c7238e11164701245914b8b8b46112c34485c91716383401685f5110642242bb90851c2a16247054b8b8b92168c225868900962c8c71b802d222615dc8428e490b1238a2591c1fb16f9206e2258ee085872e2c5918b8d02ce421c1e9852d062a009c16183e28ad71abc224844b0d12371c72c85a30ad63b84722456b8ad64c2c4508e510b962eec2f888832112162471590850016206a5ddc0551c5615dc72a91130b1115ae4508e51193a327c1cd8e55005e15ac2b8807106e2003c239905d0a312e3e3eb915e8047112c22486b1004601a498342c190861f5c69140238892029435886af0896441c98780231ca2399c2d185771cc60e9c5c78e5d05820a04063810b1c212e3e0638e1102160b3c0cb8bbb171d008e22584490d5e1ac40528689261e17241cf8bff1cb2168c2fa888b0f664c2c01190231c712ffe22584490d5e1ac40528689261e108498880c7073e432c70c810b05960b3c5c7823317fd432e063839f0b92011433185a30bea220c84490cb030a4c540cb8bbaa62b153c5c58b2307a614b420d8847262720ec1f14bbb846607441148e0d021608641658bbaa62301a481181b4a61f395c0638e17261b086405d530b8aee3952984c5cb0be6220c3418d2d0f8e370444d8dc8a60f408c0d7530585a63fc2981c5d90bca06ba5bec5cb16f9080619c830b047e0d641008826a41315641a288af0cd61f8490453018c9a1aea906c0b324193de619585351ef1202e1a6877a895f12bc3fb423b80a207f4809880b047542962eb90a4a5ff156c6dc52e3863e4b8c1af4f53864a1d9a2e6c5cd1ea54bf629b813c9f7f14c426a8fbea5f721fc89d8142a5f3192412a52f7864a46b297ac3530ef14bce31e886ca3ef02cc4045187816647da097c52d025d353e16a91868047008c6a752ab865e4aaa806c33f20193a360e18e8c9a1b018c68652f18602144c31582ef03dd31964038c649037014440d50318c0640c2089c05102251f3e18c87ce849b04a4126427784ee1a1413a52ef86660c1a96dc5b325b54bb62de83769f8702b47e152eb9bca031c06180cb1b954ba606980d11b814b9e0078007013d47662f5859e9bb347649738dd9019a385284dc40521354b9e06180c71b994b96195876ca5c70bcc1748276a5c3005400580a2a5b3057496c52df8a861db27eec3291fb94b762918f4ca5b700d41ba52d982c207aa600c51f0a3a30025e2c51f0a3a2f12658ccb1019a31da02ec05d03654b5e2d98374a5ab2af42628abea5a72bfc2628b08a5a30d241a588609667148c28f851d16654b3e195917d0ed94b2e0ae92caa59b213c23552cb82be06aa6facf7b1f1e0e7c6fa52c98b720dba84dc5b9213509ae3ec814284cf09ac133475f8eaa090c3af52c7960e131457e52c58f660bf2961c22917793096290851f0a3a3092960c22d0466294a95fc547092504860078120a45704c489d8dae84030d0c09282008dc31b8491542558a76095266ec0910c6233727bbccef1eee3e8a408c5b70cb50a4e29d90710ed108067dc8811103a04fc1008292a57b08fc94652bba13a407295cc4911de90a76183829d0435037606e8306a4930c8c92452b78a86041a105c20b161d4ad62df86fc9d430b2c168824e821b014c7504085859e0624042810ca56716ec0bd52b18c061d2a105c20b029a475c0a952a7891a3aba8ebc32324f5056e00a824902b505c60b891d685570aac95352af8012001c05b52ad802a004405a5079a0f21462955c6510dd21d9a954c08b067246fa953c0e7254b1b341274faf847e0a5619f8294968f15540588b4687ab0c5429483d483af16dc380413582463ebc0eb81349f970cb47e540f98a7a0cb404b80f8a4330d0490c52a3815a036284fc345213d4a86803841aa53f0c94933480f847e203a94ec3250b614a6e3818742a5231c2c948529988c2146294bc70b08c212da94ac6d30e854a4e38587150c7545fe911917ea5231c548cd41f783ee0a4a846c5e721194a3e016908497f30cfc1a38bf8a51b06e41898798a3f3193477c506980e20f2c35e4b478cd6)) (q (ReplayFast.packedGroup 6 0x20c423d9101072e07ec17882ff04f2178416182f906be0454441868303fe354c69b8d7f1716404a0ffc1a71a6a33e46a4826106ae2a2a0d3c05110de34448098d1c822b3a9c25f85f28227012c02480010726068c0cc81a7022a07fc285851109821044880846708f6044c6c18d4b1a42341c88f8dbe82270bc417f827905860be415782891a6e344c6ba8cff1b02037c0894289858610246848d3919f23524144849104c22f8a204c2870812347c67b8d150b4a0984361889f1e59102620487f310d616ac24885f19b26447c68045ab850e1d4c3e18bf717c61c1c36a8d0483ff142c28884c105860bfc17c82af072607fc6c484111aea34e468a8d95050a123c3e18bf51a02120c3a444bf8d1e35aa25ac6a506ff2e8c5ee8227181907fe1cd83971a7a357c6bc8dad055a014485485a30d3a43e20fdc5a30b4a36841c18db68093000402481a71ac6068c6bd8357034e066469f81a31af6346c14282f9060600b4000839305fe0abc85f821b1ac633b40fd82f106be2eba08ac00100b20e4c790404f8eb21d545c0404b800201261c9928e8003069c000804b0092362a025c001034e16ac34181a31af6066469f8d630096346c844875500a2175c3e38f2d214a404c69681f5050207fc24391151b61012600081a70b561a0c0d18d7b033234fc6b1804b1a361d5c3aa804f19da07ec0248d2d02fe42a42e18281096a36ca027c1a70332068c0008d630b561a0c6bd8d3f0096346c7f68b8880971d643aa804d1d360a1480985c302fe17c46d840018b56422434181a303321d6417c875505fe2c8c00082af0096172c8638115009e1d5c28587550a22344c664805306fe34845be8d150972014439790130bc234721bfcd190a161444381828722ea12ec0c08d1503fa102c68e4115a18e172c08a8d1319920dfc69082871e5a060468a81fd0772226c68e437f8eaa20c468a80510f8e429480981f5090e445468e41158b961d643aa804f809a3a6c87d8183202635fc6c181f50fcd012e0cc82ff05f2068c00082af0b562c8c844802d0eae1d54684804b058634e42c4804f10e234f41c0837f1a96121c39785e1022a351c66a840d00a634ec1e58070809700040cc8d09034634dc17f82f9055e00b428585110cc2179c6a5804b1a7a12ec7a3404b80b20ee403840018002170c33040018332068c2d58b230d061d5c3aa804b0002431c0c1904503ea0a040ff84bf0b5f179c25ac4b50e5d12fe844868320264114140818303ea431c28a87570a16140c3aa8511097e1cbc2f088a5205112fe2438381114a337a0ffc281034607fc4528cda83ff16ac34190a9114a33d2000c04b0332068c2d58b232112000469c8381090e12fc0ff875906060be43aa85e10fe21a1a25fc115209e33520ffc1991a7216ac8448d4b0ba634f41e2928e800306640d185ab1646000444490150cc2162c1d784bf08ce44cc24384a5099e34f2025c1ff16fa07fc0cc81a30b562c8c34187590eaa012c0288b8d0b5e22140fe87e71b2122160c08281114916be18182f90b5d012e0cc81ff06060be402585af910a0872025cd39009602ec66a41ff8332068c2d58b230d0607fc2d78b8d1a72012c66a4b8da18e014466f45af85fe0be42d74b8b9aea014469b41ff83fe2e2617f82f90332068c2d7c2b1113107fe0ff8199034616ac5918683005a16bc8638cf5050e336a2d7ccd5019634ec1da908483ff0bfc17c819903460ac42d58b230d061d6418187550b5e086c5c481ff218e07f45c08cf283ff1d643aa8cd503fe2e046a34b8983022ec466a83b5019634ea2d7c2ff05f206640d182b1060622942d7821c9703178c3434b238d060be417f8d351aa6172c59182b11ae60a1c8548f2d030201246ab8cd90eaa0ebc2d78bed1ad619ac5f54b238d0642245918d5716fb179c3304b239aa6102468887550f8e3cb485281f50502121c88a8d6b1176413c66c45ab834606640d3815d110616ac6b18d351aa62c8c6b985cb225235bc3ac857b222e440c6b385e1070635ac3488d5a9647172c8948d6f0af6445c6b3866122020e0c6af8d5b22ea206e3488d570bc635aa2d5c883034606640d382f905fe00046bd8d3f0b56362c028881b0e0621cc85482b11a361fd441a88a1a342429240dc1a70332068c44180010b56362c6d9881b110b1784330481b9a7e0c0c17c821d1b6222ec05d8cec8fe3413c10d47e78bc21a1a330c7590eae05742e0859e8b57069c0cc81a30b5517c60fa86868bbf07f453845ab9a7e35ec3ac83030a2a1d5c182850b05f2140c17f815d0b820ebc846859f1b660ac42f18287043a36c40fe8bb0800300b43ac875702ba00042e0859f0b86178c7a2857b20aa1a9c6da89531b3d000600085aa858717242e58d38800300b43ac875702ba17042cf85c30bc200047a28d430af60e0c3538d3a800317c41618f450af61a9c00091751b1e0e0c6c3400180020e0c6d142c39b06177c2d1857b0d4e0b0a2f8c5f100a219846bc8d83220235146c046619e8a44a433082ad1b5a1a9c7f34661878a44041b98db71b7e0fec7f386a71b4117c66c491292202364a2d5c5ab20aa36422d5c5c920aa3d146da83831b3e15ae353857a858735f41c18d76855b369c1c18d9682cf045466f8cd50cc233ca08ad0890d06431c6a38f3d1a71011e20884452131008e22584490d5e) (ReplayFast.packedGroup 6 0x7bc156411580b61a0c44180f30b9601240d2815d02fe00ec2e0866102ea044c14483bd071e0b5408a81770d3a17ca0bbc30305f2363c0e6821d1b6a1adc34981fd17b905d62d185a51ade364c6db80cd0756206465e411382260e942fa86a71035044e6ad8d870bc6367c34985f280b7010c0798049034a016c1c983a5074e0e7c089817f058605d40bb82d502de0b4402182b104de0c12158cd5b218e404c158430598b207d40ae838f2242045418281cd019a3292182c6b7096904562e581590eb21454182850b0a06355c6b78d67211a07346b98d6b0d6e1b0c34581150c36280c7d842c385860a246ad42c3a18e404c1588289851233aa158cd9f1b0e226c672428980760c0c17882c284df168c2d28db71b4225446c9417f8eae1d4c137873f2569044e6af9013034d016e0798049034a1984089805b02fe178c8298d6a82ff016c3308c5903ea1d5c3a98d5721ee35bc13792b504da1ccc0bf85ec84db17043ab875304de1c04241847919fa33446af405b8cc2172c02190450502220c02d8d6b0bc617846ab8d7321f60a24688405b98b207d46988cd900b609b46ad405b91161ecc44185cb00b60bf464f405ba1121704890907f00ee357c6ab85890fde016c688426d91161ecc021826d019e327c63180771ace168c4098d5700be02e2136c26d1c7a33f2089c0432026044c15880d31b3d0ac608980f30cc201242f080cd08120ac41438d45097e1304631856b195513062b58d9c897f17043ac875304de05bc6db8cbd080a197a158c0f30092172c0219045218e044c33085e1056231640fa840921f6033414087551106422485284870e0a02f425f82d502de0b445d58227182112fe02481a50982456425f8c8a8983324c25fcc630d7d10260698da282ff1d543d9888b02fd0ac633085e301a6361a0c1c26f2569044e021901301e6431c3308c5903ea172c0c18883019a0ac42f185e10226337c6ca8ca521f601dc2d48d148227198407985cb218e010c80981831106222c3d980cd056217848449045050231640fa804900020c0c1788755214a02f4357811308120ef48908cbf03de1c1467582d5183910268638dad196233a487d80770f8a3462089d0a5090e172c2c48cd11e463484683811319e90ac684485c119e632ec890907f00ee36a46c887ef0b12016c68e41838086404c33085c1007603cc02481a500021d6428a8757060a142c281875302ba0a1c0c185e1211a36d46c8838f07f636a432f887d215e36f439992b483070a1c02190130cc20ac42f18182856319842f689511b690a1e34e85c48307198462c81f50eaa17b40bfcf3f017903ce02481a50002358c63d8d3f01e6060c14382b10cc2170c2f185e11b1636cc4398d1b08121fd443d817f19d9102641a80cd1e4632d48908da482ff010c0bf8db30baa4114140889882ff1d643ab87550bc23f44343828103ea05fa158c287030601240d2800118f634fc0218d631b62404c3fa80cd196a20d42e885c1224241fc6d28d8b0b120ac468d428780920694000828718f50ab61368cea839b1d6418182f90eaa178c44d821b0d0d060e1c98049034a000463d8d6306060bc42e08183039a362c1cc8d99041e24bc65a81ef018633ac67682c71131073602481a50002073463d41838cc2170402481a51a7e358c3ac83030a2a0c1428582f90a060bfc0ae8d1b0306362c84685e3057236cc10e8db10522177a0c1c1a5000231ec6b1839d073236946cc9121055903ce02481a51a7e000463d830305e20b540c18d1b01e600ec67581cd1b160e741cc8da51b320b0e890838f03dd03ce0d2800118f6010c6b180d3018e03346cc8ced196a01dc07980210586340a079c03300ee01ac3d7902b0586340c06f8409025a03cc23383fd213110261fe90b085870ff48a9418380920b3c0d28001030631ea158cd3f1ac60c0c17c821d1b6222ec676805b019a451c65a41839a7e0c0c17c8661039a362c0c187390bc2369410e8db1073a22ec4528cec830734fc6b18db303060ab60668cb4851342244504183839a362c33085c30086358c14391211b4a3c8c41b84ad10f6060c67681f511490a1e0fd8d62839b17046b181cd196a41fc0fdc0d31b3107360668d628093000402481b28227016c81f404ba0c234ca024c04b03f6198430186010bb618142ec80490ea61d5460d8c1d0f023062024c2ff05f20ac40ae85b5050e104402481131b29012617f82f905620bc41ce835f039a44bc23c8279055a012469a8cf905123522156cd731a0e36fc144c35704c22f920e6cdad009234f2025c1cd03f6000463d866118ce31ac18182f905fe180c2ed85d90562321c10e804b19050a1e3ac87571d4507fe6a185a31f5107ee3308755039a35ec30186010bb617646a98d831afe1a543b88c54839b00042f781b2834f36246d481998bc6198208ac5a30d1617ca089c30305f208746ab8d391b22012e14381fd1771012614387530eaa2fa45fd878517f900060cc81a300020e4c024804b0226073408a82ff05f20abc1c9802d06061d5c28587550a220b0c25c872f0b820dcc2f0821d03f6069c6ab8d391a2a36446c482850d2607f41d08bb71766361c22484c91769069e1cd83971a7a357c6d482ad034e1a4c2d190f883f735e41cd8d74822b0e4c41886610822440423d81151aea34e42f88d14822b))) (q (q (ReplayFast.packedGroup 6 0x492a2dac34b1fb116be16b8f988b5718443a545a9864a494a2d0c1250ea20d1c9074589869a1de22bed2a1203915ae081813c83f70c7c0fd4515a1be1dea285c5490ad1140e0bd81b0898315342b444bf8632337225ac00106060bc40f544a38ffe051223cc2cf22610b0e18f82c288130cfc1c7c10f092d0e162b4837f907e21e2182c7a710f215a217ecfb91b5d0b163ec856885870b4c1af42b186864a8a156d19906bd0aa63248fa285430cbc325876685130cbc446428782622154237426f844e09b60dc82438166442210bc53b041f192c82841ff869a45520fec331027907ee1628ee4839b0c7c0e641e78a7e394a0e6c243058a09e20d3c6110d7d066e20d88450f99066667d814a830b156c25b41838a6a438a0c0c7010e99034e0698f6282ff156c25c41778696424a0bac4911c61059e2af851882b30c8493d41218226457a08ec31f2609045605785ce822702342be40f381de21fa076c55d196d034e7b784911e01031e1508d2a8173162c2c9865a80b714d4928404f8d321f22024cfe30ad100ee0ac87a2800300ec02d8393220e016c024803b033600046378d8b074a0e9c6c3804f1b11016e069805b009200ec0cd87590eae142c17f851102ba170433090a3017206340c781910bd236446c58d571b0e1a4c02784b70af6222c3d982fd018e329466f83fd21fe01dc8ac80ed2071034e02d8049007605742e080b901a6355a05cc7590eae476202dc0490076000463785eb0cc1012601d819b00021d643ab850b0a220de40248c7b18d6172402d80b918ee044c44190890b1231842e08661214606340c785e9190612dc0794113a19a15ec2d0811481e73cf48ac8c5c8173016c01d819b0002012463d85c918d61d643ab85c10cc20454851818d031e17a46418c870af6220c8448f3d10e23174630804f18e6103410b837c809f00ec0cb82f105fe0ef4027405b8076066c000804918f60de40cb82f105fe0e4c84a839b18e631dc027c05b0821012601d819703360bc417f8049009e0e4c1ce8399082236946cc805b88f211ec13c8288809f00ec0cd80491ac6011433085e91b66013c41b87b500d6007c65a805b1b4a1e8423380d321320ff46cc405ba24207ea027c0490076066c33085e91b661d643ab85c1214636c40c7818d0b86061479e8871090e33b48ac8d1a809300ec3ac87570b920e7c2e090a300921d643a991170af61a24027805b20aa367c5a28db480b71d643a98d67168a356a027c6a70d2235aa024c03b0cc217a40c8818f031a1d643ab85c121460e7c2e488832112061424380491ae635ac4388f3d1a22456466c4049873e1724022888321120614243888b0f66034c0248f231c7a0bf46838da3197e031c1fe90ff19e90126022806b003e008402780c70091013e0278cbf10e2324a027c04f10e236b48908da2809f34648908d168093048408e80b901c2330a01dc001009e319c0248d3501e6069418182f105f21704330803b1a72178c10e8d470d26034c69d895120fe07bc67582d505a21adc1bf403b8002013c6338d350076034c69d403b809e01240798d350002319c02d8d3d073e0de433085c306060be401d801f0042326c67c83fd118a35242d2887d110642240c28f230b12121c6a58d090bc20aa410e915902cd00ee02780f31a6a0004633803b019a031c64d8cd507fa42dc0f381fe80b717040698d3b077a083c0668c9a809f03cc024800100b605d416a817718de013c84a839b18e60a2463b404f80b60004079811311061a0c635817718de01448098c830f8e07d40bf85e1190e43ec63085cb218e317402782812112085c852417f8eb21d5434341778332000407985cb00b631ac08988830d06013c14087570eaa320c809804d18c205dc2d78c8682ef016c0008c83009231ac089888303fa03cc349830305f2087444985cb034a1d543b8866d17be31fc4a886bc82eb000407985cb00b60124635811311061a0c0278281211205dc0bf8c77030631bc0c08393074231cc49781748303198414081a7190e31ac18182f90bc60874641818103fa0e145e141a78eae1d548fd41838eaa01441cd85d3214a45bc643417f81e6000402d80490b9631ac08988830d06431c62e804f050205fc64390fb113231820c0cc6b06060be43aa821d190607f45f0870517ad013e0c08f2d03ea07f4637804f190505fe0bf8281055243b4630417f8eae1d542518fd118de221c64141778eae1d4c0c141158eb21d4c34486a70d3a31cc5a28c7e8227016c00085c118d603cc2e587590ea6044c88b857b18fe1a24353865707f631ca089c05b0002012463580f30b960e4c08985f30b46169463f8c85125e05fc63983a118ed044e353869d18e624bc63f405b81e6044c1cf805b0d06220c3fa87b3009204540bb90f71add05de02480f300b61fd43d986831106044c1cf8115019a0a1c0bb887d197a12fc6318db682ef03cc02490cd0af616943538dab097e0a246d041159bc209b2089c05b0d06220c3fa87b301e6172c024811502ee044c13681cd1b2e069c1d290548227198408985a504de35bc1d2856a839b0e9c6f04177884205dc2d1826f04da1a942bd8393074e24bc6d341778b9605dc753826c82ef172c0e6817502ee0ea46ab41cd8bee24ba0bbc17507260ea41438d8e82eb170418182f10a061444208820f090a) (ReplayFast.packedGroup 6 0xaca505c53b0dd6095432186370ed21d0c17585fd08be167a503c60d245d01ee03d83f120b9280619892de92a713844a949f986e60dd4239c3f907da11cc28c46af8f161e0c56346298c521bac35749658862259217fc75705fd272e115920c8be714c42f947c982c61f2234ec4d50d3919b61908ff086070bd418143f787ee19b24dcc0011a4d04d618c813485070cf414149af867a4352416c82d18c90a761a7829c931b049c81946c9869e36120adc12902b50b960b186c885b70b6c172497b8a9e46524bac31b1ad922f61a288bc84cf00041334951869249224a6c2cd1f690c0e18191408eff157c3bf81c3103523fe2af881b0ef523e62af8325069a20d2472c24b0da120d641a906c91bb06ec8fc48d984522362469c16102c61d541a68306911b1d4c94347ad86a60c1a32ac339251236ba285c2bd0f9d053e47f875303a20cbc28587c112a2053a285c88d03a20cbc47f815d0a160d6c3d688e50caa082c46e808311a623e43c3823111b22532469c34b12f61e1c4ba450b911a074419788ff02c20574285864b03e23e8c469488d91fe22341a68152911b23fc446450b8a16082a4b2c22901624b72446c88d0299142e28589b90f0e26ba01fc54d007d249e18a8c788033166c00680130032167400b807109b6138423281c891ff249c47f4961887a46c48d549279ef204f2472c16102ba0c940f4809e91bb10ec22189ca91b3206405687fe91ab058c0ae832704e9233e93f8d8c919711641434887941e1e145054727844e0d6237ec7cd1a45181629f925e8be7156c26a857883a3074447f809f05aa04f40a9450b8f261e2c503432994161e3c50042f186524bf20fec4310a1507460e892cb24da0f1c47241d1a5960034009916a81fb150c0fe40b581fa282a04fc8cb013e074405a81d585ae236205ac019013e0d2400981170696005c05a834d0b2e167439388dd02be02b40ea8229119d07567548ebd05223a120e8c34b11a9029e33580b31f6d027e04f81d5014e1d540e880fd81fa27e20e8c0a703aa1d4c50540fd8f06283a04fc2f103a2029c0ea800d002e03f40a4809f0be618ac37e898d02ba249c04591e30c0a325a37ec75312050bc64b281d585ae029c0e9c2f106bd074605382f123c1029e00681610026058c00b81d1064a22341838513003a18ac74e80a683a307440b0801302c60d740e941d1919e07444b041d3860e049c92d801c83a30c8c18f8b2324b607449368613110d07462c8859d02ba1bf40e8875d141507460e881d503a63cda0e8ce4303a2396a4b0c16102c625841834b238a261f045918b4506ba49b25a2c00d00264592591c35d259525860068013002e049c04f801c92a305840b1832125b2256418346558caa0cbc96c4907864200340b0815d002e258496c48eb8cae4b6209ec8d90576254409e831111960ce447583590f0a1e3c116890711f2222446a48eb91960ce4475413d827a240a4a8c8d905ae238207ec00d0032052407e48ef815e46ba14ac705052923ae4138fb9203a23aa46cc15f001a004c0ae921524d9231e22590a6840308b410048bb8f1e23e23f6c53109c615e209ec13d09ce0034271859106e904f63f6888d22e20cc429a800d0032040c0a4813d117623844658083066623e411c91bf11d522ee00680171db646b405147ed91b2003400c80fd119622ec46388ef11a603c43a98013002e04c43e68fb9016e23ac4a880af065e1fb4704495182c2058c057901d19824bba45dc5350dd6121487a8951117525f62228578917714d42c8800d0dd6121445d850706e6254e225857892a30fec12a48d3801a005c04f8c81245122ee2cd85910b620954197865a914314d465b84490c923d7244fccef00b6052a44dc55f24c12236093875306621f02444c55d2245221e47c862f120518a6387870923060952284c2bd1f5d140631b8501200613f42848fe505da18a2280c2e905ea3f942808628910b3d54816471f8e3e1fc243ec2bd101d21ee21388d2819b379497592e91bae033470948798ac221e487e8ae290f310bc21c8ada84370884082821a801f003c00380a090e7195477c48718e9e149c40f419b833631e2437c54f085a0dec20e48559dd23b742468ee68387070c979483da03a10c48de483787a610a441f83e2906b1ebc3bd481b8e3e25f240cc54d1f852046045920503c111be26284590ad2454423747f58aba202a32cc65909091fc62af87768fdf150c7d18cef0f8620423f3c5350ab615e412a86eb1f7e36e401c89528fb3157429a877b0f5e400a3e5d1f7115d0a1e29480f1050d1f262ed8ff68f8b1da427e85050ef61f0463647c3865e04449558fe50c7e167a3d7c5e120de3f923d1c71319891e8602f838a8e4b187c2f1859e8dab139c30887428d5f16c412a82eb05d2416c3bc867523051a9e30986bc85ff0bfc3a982f1000209d4380469d8ab61f2a135c54d04d615a2349c72b0ebe1c92348c03521360ddc2de876c8cdb188403d83da855b0c7c15646618abe1c443bb461b805e0dc22f9c0010be6349c64f81d51acd1226022839d091118161318c8e8be7000430285f31a5d18160e881cf197117ce0e98c968be317c42f98bd50cca2f622f9c66b0cd231322f8cc391792199c61a45df801643922e9cc2d0f1630122e8c851107917162ae87768b870d4480145c1869a)) (q (ReplayFast.packedGroup 6 0x27861b792c90b7a1d924dec43711cd25b64b6896f137926ee08988e692df02cc4384435886a109c4de48d186a61f62458c5350af1228621488ec90d320fc1f4411382262332425c555127d124e09185fa87ab05244854113824a124c08983d5084211142258869016a26944d38557109602bc4b5887106a60b8c3ec88b10662245a434c3d5088a10842498869022604945da89bb13a62f641718cfb0c5617ec5d943d5892621a45db81831211044e2498bb707aa060c2108445114202bc05689c312de044c1a9891d06621f62450c33910e223b2089c363235614b4089487186c20d8c2ab88d087ab21a44f083390aae21a42498bb706c20d8c057901d0fb61f7c3df87a710e2105c4e98433141246b4450833106560d9c041892d131e0f544f64bb590d20d841b1842117b2278405788d1a0124072434c86911d22f242498c810ab20d1c1b0836311da2344057901d0fb61f7c3df87a7195e105c464843306622ed25e4cbc906ce23c25e4c86911d12ec68d6897d8662052a458c36506c614b404688230f9a20e48d583e3087a26c2434c8690ab2173c3ef87a711da21c61b083630852105a434c0af11d9219e80d83e28bf70d941b1852d011a407a249cbc9120a124c2fd887111e214c43a78bb7024a21a42ae88670fb62df4295897d11d1219e2fd83390286219c4804869920a124c43485fa90e30ce4092836506c62f2443887db0286240443388698f0a2422433c7a31762237c08788f28bf717ec471814911922f2418e85270e9e04941b2836310e2208c3ed87cd11623f0c43f91731932235c23488d101061d8c3158fe08bf723c42988bb70bf62f2443388688bf70d1c2ac88e30e9e04941b283630bf5219e222844b10cd17ee0a488c911da14bc2fd901c90cf219c5f18429086627325f1c9c3087a276a433c8e90e9e04941b283630a56208c41c83e10c5a26c40a4886697c314cc4be4bdf824a0d941b184fb0fc61f5c0a280c502652f662ab855913c1219e4338bcd8a5e14ac48d48678e9e04941b2836309f6219c3eb87a7179a270c8af891c979b0d841b180af082d2f0e03a88668927124c4798905178624025e4c55711d92f0e5d889090ab62edc5e1857908961e0447d4bc38ab21d3c092836506c6146c299853709f623a45c788c897632edc8aa835311ae2ec44764493976e240448284930a3614bc29588c911d2052422288e30f0a21a6871890889271d3c2a98bb7024a0d941b0836309f621a43f187a51b5e124c46f87030f4624245e188fb0c221d2c166878511c52f0e3d1878112112eee1b2836110bb043c24a885d0fc636ba5dbc4e712012ed68d688fa976705244964bb19762155c092836506c61d3c40f852f0a562ecc222844b123627343c7814913492ece1b181251762155c1b2874f103e14ac28d887101660d842bc855d115e1f7c3d3841f0cd6274c1b389ec9097155c059836106c6108420b884b0fc622ba5d8c7db115d2d8e90387d296930cac37691c884cf099c05880ad16c5099e5e680af1691078e0f18266975f16448cf4b8d82de42d25c5c32124a52df61b18365103d282e1e9814526261f6a4a9c5350e7e1ce43b482e92279241e54d82bd158923fe02f90468e5b14d447c8fe50eca0ba419585bd0e5a44f247cc3fb259123ae3268fe0914f06e41149210904b08a40dc8f4b104a25d241ac34d064a14fc41a46db90c6229a0b5c2630db605aa310c5b70c42027a006c00d16f923860068a0a8c5300343144835801a20d246ac00d11f1234e00688fe8eff00343bf4885801a2212392c00d0e49206e006881a8f5f00343d747c3801a1f0a3f7c00d0fdd1f6600687d8917700349674887801a41e2149c00d05251f0600692b68dc30034370479d801a4a423b5c00d25251b260068ef28d6700347c64693801a48c231dc00d1ea9167e0068c6c8b3b0034666459b801a18ea2cbc00d0d9116460068d5c865300346b8427d801a339a0eac00d232d0746006918282c700348cd4161801a45f207bc00d01ed057e0068e0682bb0034818414f801a3ff209ec00d2205041e0069070816b00343b540a1801a041a04fc00d0b3d006e006801a809b013489b4019a2961da200bc3d312f5004e335826c801b003400981d502a5004e00680b502a500360a781d1001a004c0a489068027004c09e8018802700340e8815f02c205746a78fb30c9a005c168888703a200340ae81611f66193400b82d102be353c009401782c207447e4801722a62352006c1d1013e00342cd8591065a0274475400d813e07440068017014222ec190840525b1027e0e88161013e3f245c540b583a20c8496c862b0a26234c0a780b48033221c194801391c215743aa81d102c205743ce8127065a14dc4a992d903d2004c2bc813700321f042ae85970b22057c0b0859d02c605740d581af05b21ab413e87770df61354349401382be00340b0801302ba005c225844900e2028c0d786b303d52e2e09e8328813f05840ae9189013d19561858654936702448b48d229207156c26e8cb69177053c47088bb12051f063aa83510f810ca619489b292a702743268b8a910f221c4d9475f8a62254a193c3270ebd2e2e0b0815d065a07c25c4c45d09aa12ea5c0c1731ac92df61928ef2968b1af430f86be805b06cc01681ac96470eb43424a0f890e18d2386c70d0496) (ReplayFast.packedGroup 6 0x2802182c3dd060a044c4fd43058ef2242c1ee8919123628345088543066223542af89b510e227a428e89490a9a1e4c501884b139e3e8c31b864310361ddc4ee8663060921c6485853d11aa1c7c438485388d6214c41f83e188760f8238fcfa319de18dc08386750e3d246e3bc83dd13e524664f98a1111b625242a6874f0a4204945be87db1102268419f901d13b9236e08988f487bb242c3bc811307ba242446d8911123227bc0ff89ac92331d3c290891906ca0d8c4eb8549086215a443a8823024a250a48cc5210e9e0d941b083630abe07fc3c689b1224619844d3896b0cc624e42a480b3024a44d420f491193ea07fc4db48db91b627d448b89111409245e2af811313fa0d841b191230cc2277c4bc89330cc6252c2a480b3083e401c0a2491182261e4c4fe4305884a0c1246dc7910622044c4f781a10abe26244a2833904162204891899d12e6276415e822d257513061b083630a9210521eec3dd0662044c1b28fa319de16c436988db13fe274c4f6851d0c9211ac504884f10ee110c260894e91b70cc41ee811311b6245c4f789c7235a244248bcfa3066216c42a18e530ea6049c2af82c121360b7c07e84632085236e19885b107ba044c48e891f122e147446d89ef123626b248bc3310b62247467786d302260d94235884d108a245c33081ff1232198c4d6854911cd245e67786d306ca0cc42d8891d08d6213c43b811313de110c48b491f87ba247c4f882a9138d247e19885b103fe0b048d689b0923b27144f189a91237157c41a491983fe269a48bc4c1128524463c989f087bb0f748b882c0921f19d4330490b8ef2044c4918921123a243c48b87910f161e4c495892d124a24a42af912322aa2444174890b235a246c48ac4250925243e3bc8921121e24b40ff8928921f044c491891d0a921de4490836506c61d443c18787125224ac492929d064a4bdc48f8b331236109448a846b0da61da41508767121e0294315808f203e32b465384df20692456089910b1245239e1b08363085e105246fc36106c6152420b48db8226236c4f285251391236e28e851f1389235e4ef843117d92316119865490e326d43c98a0290cf1b4c96647799192044c47a87790a3a23c4290885d920a0cc442e4779822623d42a3836506c20d8c3bc8703257e216443389050e9e207c09288cc90cf0cc408988f506c20d943bc8703257e21644278cef0da611ac478885d8b6224023bcc867120a044c47a877912121e2c3c388e3120223ec97b929d05811de608988f50a8e0d941b088cd0ef20d4442e88de8ef30cc408988f50ef2198c4768305022623d4217842511f646b4474430586c20d8c182841490cf044c47a87830f1a242447d8c75119a235c4768343016210c4438484ba35a280a3f3c7910f16284a391c11302a51a4649e893925ee110c4a3451b885e269a160c3310a861a4407e8039118a0ddc2dc8a0082431e2c4db41138582052408987231191044e28d84670242044c5ff88e68e471c8c28d85290246212c160812106ca0d8c3a884fb10461f5c426813108da11ac07786d311e6236c0e687e68e471c8c484484b8e46048442585590aa627da425c7230242250c2a8894e8e470b040a487228ba30d941b185d08fcf1d4409187e70e0a237a28dc9bb11c6146c0a489090e471c8c46647e786ca0d845db4723816a241409088f30e9e04942ae836506c6154c464852f09f61f8c6d788df202e240228dc9bb11c6146c160890111e24a7408987230a5e26fc4a583470fcd1c8e09188cd0ea20d941b18be48ba314941f185d108d917ee1b1808d0a5a0f8a28dc149119104865d9812089270d0c4b7443586ca0d841b18bd9015e155c1718bc282430484160c9bb11c50486391855b022604840a482c1084215e428d8535086a10dc49d89bf1382307c2ac8347063a2f7a21ac43712310b0609082c10e450f561b283630246023443342c1886a0f7416089d107aa24b460e8a1287ab0f744e8836506c61d441ea8123011a0f8c41c884310461f5c2ac8c9912950b0667d862b05821d44425849307ab0f541a38bf685830d8c4968a090a5a3b6c1f082c112cd10d6484843519f618ac46487510246212c2fd443587ba0d941b189d1086a24ac509894b024602343a8855910cd10d63c08c1d125904863918113016a07fc4408149024210d41ee89d1122a252c5f6833f1345245648a89488243044c4de80b507ba27440908a05183a2492090c0b507ba2744444812112962fb41a1897882430d8c48a81211215245660e891d179a245260ec36302411c8e39188e881430c9431e80a098370f5c04f47238ab614cc2bc842107f61c8c46688ed179b0cfc5ec472399f6156c65b8c1b11be1c8c5e64c1b8fea2f3647d89090f0224124e8cbcd125614b44e84b898ab62e225f5d06b092926ee47689bb085a2faa5f1c7db17c51f9e5f6842d13bd19663f386eb0cb12fae5f588cc98330e241c5858b000e0dca5ffc8f1098e23ca5fed06321c24bf25dac3890fee2ed25fbcbd9123925b64b6893a909715644254be397c623325f6c94b17b2277a5f5c33917b12f962ac881f0fb62f8e08a88ec97b302bc4384933866e0ce44994bc981620a3a5dbcb7d21d52ed633a85c49767137448043db8a6e049c2ad8cef1f4616dc31b881b0b8a19d40e8816121020fdc1ed8e7f01f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1242b38299253a0c1421a89188533044c46d85230246252c21a89de80931c8c46d8049087210bc4ef929d1386275429f846d1ca6260a024c72305c6044c46d852306ca0d8402485690e0621d42c4880b108a215c331850709fa239c24a86e313be04244cb87c520a2494416682990569107e28d88da8093044c46d852306ca0d8402492be85c70b8c46d43e983fe24e208fc3dd11b6047c171c5470a9a24e40ff8942823f23ec08f83dd08560fa4171874f07ba121c0ff89110c521ddc4d443e987ba1dbc08f88fb08561d3c3cb88c11126236c371841f07d224e44a5929d0da20c144a0846d1269107e08989ab083e27d43ed929d0da21efc46643e991b616145dd8daf07d2159c3ef84930f4e173426046e391b6269c4eb893f13be2eec94e89188857044c46d852302460d941b1882309f621d43f187e70dc6184408988db0a46107c6d78779127e24ec21585688fcf07fc8aa8939134e0d4c42946e38226048c46d852316fa211c1b1836509f61f8c41188750f9a107c6d7893f08620f540f08569098224f449884c90cc6457449d441f928642844eb43e991b6151c1b2836110b9047e1ee811311b6148c091836506c6047c3a7875b063a0fa480b90d10a8a198c41184fb16fa1f343f188470266020c371841f1362251c4ed88af098210944bb8421139a19b48ce85b91fb5107e80b85450a0e1c4c868888106a219d4338841e8dc70b34471441f8226236c291836306ca1d3c09188230f9a2df442c841f0fce16f404f86e310d223364f18131130d21a61b283610e1a042424a861309861d2a3f3c7450c0e239404f441f8dc21d143039235013d0fa608983dd023e1d3c46d8523024626440ff899b132e151c5be884707d2107c2b388df015e24da20fc11311b6148c1b18365024607fc4cd8547104621d42b48425085626541b3899287d3044c46d852306c60d943a781230a8e208c43a8999098a10c42b4411f91b6047c4c889a3133e07fc94e86d1133626644bf84c508d9047e1b083630e26405c86885450cc60fa408f8a0513be31d44bc88af0166107a08fc713023e220446d811306ca2d243f389f11362262c928929d0da6279c26282868fcf1c4c80b85070f8a047c86886750ce20744926809e8f8b092c20943e992724a7c4a543dd91b61e2c3c983dd067224244a38335067224dc3898c7512650f7646d878b12120f741f488db0f221e2c3c988cd11f61dde8aa835305d21c4408988db0a461b448d6877708da04c4261856709961f444b688510c224a54090477791b6260c49a8969130210944b743e991b61e4c3c888d70fcd0f7646d8791120a21a446d87930f160f744f889e71412151c262846d13162d244cf8bbb128d0f7643488db0f160fa43e283dd0da2236c433854711c211b44aa87770511238646d854712be0a2427e901712822eec4cc486793c611b44c347c58da223cc1ee88e1130e1b4446d85470f8a219c63a893512d2260c5dd81b9044e25fc8e3824290cf044c46d852306ca0d8438187090e1e4afc0e8885910ce1d923e2c8db0a8e1dde27e901712fe2eec49a46d18ea6394c650832b0dda13fc27e86430c6e1f142cf82f30da21ddc33a81d091c30f7408989e311c226143e68e531a4614fc4e243dd87ba236a479c8f302260c3c46d83dd11b6151c089852308da23843e688750266348c2b48083138a10848d6924f0c920ba4176919d239e23c62cf877a91c3236c1b283611f72215c95f870318ea25044b888af13a911b646d8113026203c43e8885108d90fa646d811306ca27b44fb84c511e2259c1f489d30a7e192472988e10ec923c6089836505424744470c6d3050e263a1f4c11311b6148c1b180911a461f4c3e8883f10a20fa4236862b01e232844c7486991b61e4c3c587910226148c1b188e11426282429d825525f20a2431589d312ce02444348d2291c3236c3c988e10c5223ea470c8db0f222412434c8690fa5233646d88cd22aa0ba41a988d70b62279c4a08971235a275448a89c491af245c50248cd93da284c504825509b22384321863711931c54385809e90e302e48a1445f8a761da43b282eb0c9e18f431d888508be1aca123c461048d1db6338850088e319443b6412182260d9407884708227044c09088f4883f401c20f485d821e36bc835849c8243232442e8121119a23c428e854b0ea204945be8be287bb235c478412192120484438885d07ba242a48cc9d7098a2752427c3310cc21b240ea861f0fdd212e40d88d30fe20d4c2f1868087bb044c48c884f11da054a04cc331109602641ee80fc9233150c46a87229217284c4f584c51216283242ec87110b9242e4fa8911122e1e4c50248ed921223c40ff88d7898a23ca438c121119a14842b38125086a23b2429c8af12d5213e4f984c513d11de6264893a860b250c262894082430c1446d878302411a4697b815282430c1446d890b02421de4429869112824a744a4469186aa152c1b2851d19de1b4c235884f10ee15a421d869090a7214c97b878711f5214e47481250a961d441b283630a3e208c43a843b0ad11de618288db12960d1c46b4121860a236c090830511b61e2c3bc446d86ca1474236484b80721a147a88a008ef3236c485836506c61de44d2851f19de3e8c4da86d30c5645c442989a88ef30c1446d890b05521e1c4d843dda136) (ReplayFast.packedGroup 6 0xc3e2838abf0222054c20f8c81061e2ce411c8c3716de4aa45cf446b811646fa187cc810aba08e47bc924f0b9a1e8c187858708d61b8c3f383590f8a16c412a82e90c7a23c23f3c46b04721f9c04587ff237e2d4415e8b528fff2f9c15e8bee8fcf2dfc15e8b828f8b209c414882b1f721efc3de87c5011632bc06b87ff185d1f163f38b428dc711ac59287c5165a2cbc7dc925c8a171e245d04507957e228455f8239083e0cc4088815311a232047d1864f0c7a09b461b8b6f173e272c5eb426d866223442cf85c515da291c5318a7d0cc609b2088cb07160a141c4508adf02a6107c28386e311d214d408887a31ef20c3c11c887b14522a54555850b14c521ee11c82e1066a2cbc5c191ab22ce21ea474cadf0472055c4b08b29166a0d8c59046e38a0e107c0a983310dc6234445046e395be29f45768363148d141e0a9841f1812300c2838b59180e02bc4738c0b0aba234484b83090662198c3718b3091cf02bc2ab81150cca4a82283cbbd1812300c2838b5891cb192c15092ab0dbe2eba280c6790a02448c27e8c750e1e1c2446b81d12499238e2a483d31791238694291aa91bf147c265856906fe0f9246dc6631109235e2cf92f4812f025c00d430f861e0c2c59648c382220d4c19881270ea647144618cef1f461b7c37480b90d66332c8688c5b049e233697080fc91870cc4677924f0d921b7c4614111a5561f0c08888c38d661c3c97a48c1886630ca450c7891615224e38486b290f7023c31881dc90b317a43974435886a2162439c0af141521a693590b490cf281c2cf485d90ba2f5411b8b7890bb08c41148b9c90b32de41168b848f5702bc3d548578b1e3d22429d289115d214621e84fa908f1534423484da3be1f6a423c54916bd210e8f7915e90471e34105441f883e2c223d5cca30f5623ba2bec663015e155c2be481585a205bc15647b9885202bc2c042dd8f721eec8ed87bf05ba31e220fc41f085e205456f87850f1e2c1c5858b050b9a22242248acf14fa2bb411680b1085a02ec758481586221d3c52387850f1e2c1c5858b050f4622245558a7d045a02b440a8a630ba206e44d787f8902b222453e80ad045a1e8c555833915da10a42ab901d01b23ee4034882706b20aec15e8c691529202e30987448fff02bc5b547e7a03a2e4a3f1c78916751f463ab904a8f8b2c8480e8b348f3f06ec77c477986760ce45b8446b867211aa2c3c4410866304a005c00b06e90126024905e88db112c2c3442f883e2afc217846d0ef205244448a291616291c57681150fb61efc64c8d8d010623ac5314779960a2c1c5238149145249bc531808b046e36343e987bd11de2bb2236c42f157e107c56f8779029228a418e88891616291c1a3846c8ef32b7c55f841f160a18b40a48a29011a14ac5768f25171e210a217cabf083e10bc5838a7d0ef2291c056814914521e5c58585cf0fb61efc6c6877714c51e5e224855d07d61fd4076867520e61cd40b186be8ef329f40a48a2915be291c18e834308db46cc576442f883e2afc5838b050ef229f40a48a290a5e291c056842f161617345678441194611b23bcca7d04620524514852f15be18b421e8a47011a13ea1b2c6bf0c5616741b2477788921d8e32691f28e470b2c91f82eb19a51b8e2ab819a8db3139c8ff46d18642499a314c0af0335182629386d7161917ee22581a68ba308a40dc89748b9b14cc222858789ce438a2c2cfad193116063ff85ce8a3708a4009450786c6301a27dc0ad01ae1ee43dd8fb910761e7c7e144c1813a470224ac0831fb9124e1168337037235a4659446d82b2298a20fc41f02a511ae19a8b52886b08cc961441f883e10d40a644258636109221cc64d20e910d658591d7160d10be3c08b04885705bc7e481370559107e20f8b02884b06e4141441f8f062c221f4c543041d0f8638785c483ef1f6c3ee8799102a07da1b1c55706c50f763098b8d0e950f5610f88c70f410d9691c876286c719a405988af200e21ea1b0c425060b0f4c45780b30cd62022005c00b08c90b8e2718cb6853316ac30886bf20ee1af42f0859a84fb06ec43941cd864a0a4a090c6090d7d01260248900823f14ec083876482271bcc0e640498226236c02487831209012602489088227047c024811311b6148c192929d04fa1f4c3e887d7107e214414c89ed05c60c144e9853f1ca61da44c786d302410c1608988db087217ea171c11f253a012413e87d7053227b43e888510eb60f7408988db0a46161c1b285810f2e230c85682e30db223b423542e393da236c476846c8533044c46d852302460d941b187510a9613ea13ec11f253a012408988db04fa27b43c389e725ee2714691895f23a2249c4c2427d80922424089813111b6148c091836506c61d442a58787104620e413e898b1942394c315853f07c2273213ec11311b6148c2a58751023e4bdc13e856707aa23a213ed2f70226236c291836306ca152c0918751104621348c988770ad211ac36982a1114245cc4ad411f87ba238a024c3dd023e01240ff915507d20ccc1a9841f12d625bc4d3404991b6047c3c683dd02261c8c1a6804912224a744f1829910ce394c65082d30dda44ac27e853f04fa16ec4e392ab04f610e44b180ef0122174214cc8db0092250c08985230246159c21a89d680930f7408f88db0f1a1c8c08985230246)) (q (ReplayFast.packedGroup 6 0x436a476c1bf229d228e58d8783114523a658e8783163500ee06f803a916b02f4486822288c712f425b90e708ba118a3b3cfe50ece14ec8bc45c196361e3458a45b5869606ec190824f1faa16d44ae928a831706ec19085c0810305dc0c5808090d3144c001880f8c5622d23e1c66514f1059e3aa81668f2b147c28e8c228e672c743c38b148973450c25c4059805e016403844b98e661a0202cc05500b236e20cac19509710a66873800f053117067f0879503d5133e55a8a9f101e2c0201ec03d0bf1115622a80ad11d111565b480b1169d0f7604984ba87834a5c04f4299a4e2045a0b8cc3d0f0630fa07cc0f9079d043646486e10e8d03e601792ec81273fa425b405d8252406201ecc7d007a17047ef8c7d007a150c3e18cef0b823e8c64091c5253a46dc0ff83210ac2115407c873f0e7619b41af82f502e20a64956810d00ba024a14cc0bd070e01c40da8c63019903e663e803d0a861f0c2e080d585ae4ac201ecc7d0642495463e88ed01f2137c368803d05a60f7201ecc7d11da02ec07c84390c22137c368868903fe0c84243890706be0a642d5907705ea10843b5871503de020c09b886908ce0f040d98ffb007a15ac1c988fb08560f944828819099e1f7c43288630f7a1ed444580d51c7a15ec740456b8a42147c573453d8d7a2d14343442b815a02c452140f998fa03e416982c305ea10aa07ccc7d11da0c842b089071fe20d7c05d82f523f211342b584d901f214f4038805900aa47cc3b584bc8ad7158463e88ed0642241c1af82f523f211347f881ff0c2647cc2b586bd168a1dac34390b30e89241e16b8c7c8a7b14f422680cd026e39f490049058a9a0b1440c4181a0ee0602480cab30f062ad247dca8711eb1e0c54248f395b21e0c56b48f189be0b5c7ef91a50c2e42d42df88c891db31f40ff839090d3137c19092671fbe469430b88688b7707bc2dd81e88a23144493c830691d7292c3c68a4e91d302bc5e948c3a1b6027a460ca81150e28dc53c88e714ed163605880ad16c915ae323858d0b162e042b548bb85aa0f723d6c6e10f5922861e980b318e1226e3c38ac890f700bc1e7485d8abe448a35dc6bd0d7617f42cd483d8de2181c3a647ff8bce176c1e747ad89b21c443a186110f591f9e29f88ba8fc71acc3bf47c58cc6106a3d6c4d908ba157c388889b0fe23f1425b4583865e13fc23087690b063f923cac03321611de65748a9f124e28ca238c129242d025619786e908e10206040809500351cce0df81ee82df1d540dd87ac80af05bc02b46e38e361d54371824f21b6206a371c58b0b1e163412790828d6f39cc6fe80c11da11a2e6fb8dfb0d1637e233cc22d04722a02337c90d2005188e11c822d17b917c64838ab08baf2f440578b4c8b83150c38a87c2848313fc12045878ca6190404f40818102006a2b5c6870d6d118e27f84630ad506f623084ba810306f4040402b805603f21c3c387032217b2049c1030036024c07e41c9802a118c0e440098012040c07e4171865a05c204bc093012d160e32886fe89e7192c7e744b38a3a12ca274c1bb03d112ce28f8c26890710c421d8c20886b19e425943e594a21e0c52743cb96ea1e0c5b943919fde1e0c3c38b1686b7017c00d42698ac2084e050814c81bb128c27984fa818f031c3e885910439028658380a1083e04448e2854320a2052410980fd18c60372109c0a1083e04446778543041e05242c180dd864a495406e41e586b60b4488741578c7631d2008c011000e040a071c59f0cea162206ec325247e4a7416b86130b5e42d40d681f90e961af41e584e8814304440a4820b01ba161c20f8111029203742a190510c560c9491f820b014203f4041834d04262dbc61b815703ca038a0abc41f02ae21743ed8c811076350456f41e599de16dc2a181270ea618fc67181e50032027a109cb6f186e20f419f8bf481c72c5411b8a6881bb04440a491d707c90286050811102920f92050c11101ba04dc0a4841f0a864944241841f0a86044492885c104e2141c07185830a16409482885b70696049c1928753086a45e437f80a100324bd410982111bb200ac081801103520e440388393186e2dbc0578eb31d3e38547698eab1d8a1a942eb866e81c7107c2a1811124a20d2c82885b7024e0c9432d867b2272162413480e3221a0a7e14f8ff08a0f150c1a58127064a1d4c0dd866d111a006407185068a17150c46140dd8222052406e834d07cb082c0c7cb050f0e2c2a0abc81914f9037606e818f0222052420f854324a23204241885d204a02ec0ab84351d65063e20f8543024e04441928753253a4714828800d249e3204677863d0a16040c00485df038a0c1c88682cd0652063c15a40dd8176055c088814907ca107c22885f101ba2c546148b6f17ae0d8c61b45f18be202f476740dd99de1ba42a19051238a049c192875302b202e432d91430c46162486880dc8b0f312c3c38c4e8a1700540718fa48a0f049c750888c886b4b1c58143e58f2a2304624426d8b221aea088c41f02222ec4136814a87ab02bc251426d960e107c0a9811119de3b6c7bc81d50bfa09b421a8677031a48f41ea87330bd909b620f8fa30c6e190c76d826d16162b7c5318aed148e023c3dc430f822a1f6c41d83e482232c1455f8111083e141c1878c810ef208e43f1850b01161e2461c91bf16e1) (ReplayFast.packedGroup 6 0xa4c0e887d100f200240e2480b8dc213943a146ed8dda328416486430c6e0ca4405489b967e1e0c5a048378fc222fc90c41578eda055c3218fe48e371b340b740e39f46150c92885b701c607522e9c2fb05da09e22d4c6130e9501b62a385491871014e03680530b522ae42e9878b22c22ba22e9c5d30abe448c38d8c048b5316a40298ae3106e07fc3c38ae8906f014c57245a980da21741a5805315d21e0c57385a915c91e4e41b8793113520de58c878b158510d6533878714d9087633186730ee61b8494d405380da014c10e8a3d0f161e4c5268a51086a292a10ec05300da0d2c10e83e5064a494c526421d83fe2932029c06d0ac2014c2af8353106e45848f2877b043a170241bc06d10ba014e2b0815300da15841a581cd163a01b43c5878700a60e4439992571585014e2b0815300da15841a581cd00a51c563dc8af480a701b41a583470ea200f4092851f0ac223a45348753064a21a4047814d1fe233bc7d185430b6e014c91f82d10e2a2a6c37f8313003206dc57988370f6d245e3dc8af280a723a47d1863719de16dc37c802b00a524565348d23145d242e5338d231459104e23084128f833c9457b421d8cf619f43e0814c839b40bc92941c185a23fc2083c677243503de2b08ba51215014e1a58107039a19dc30081af043e087402990ef038203dc07e490997561e0c5d448e3a05e499a0e6c18d039917fe33b85fe818f06ec27492f10b7600040634715956208fc54d406d98fa01b40ff88e280db01b453b806d0e2a237e543878715011c560368a8718fa238c484929d00da15842a5803d0876294c53d808f029a3e8c0ea862b0e2a237c7ef8a74921301b447d48e3950601b663e803d00da07fc2af906d0cc6238c5c88229037230841218b5c91c731f403681ff007a29a4114803f037210ec2af906d0cc622040ff8b55067a238c5b2406d80da2ba40368909007e2942485cbad10462e9a484c03d14d922d63a792bc85170a2c106481d9a46024490241df863618cc3a78d2301221f343e991e3103a1ff40ef436189be22d2038cba90f1a2e8a036c78700da2b8c0368c7d121201c44858915148200f452e8125154a2a3c1b0909e922b31f4484929f00e300f40368b9116ba08a4038490980da23c63c18ae686c324243ed407180263082036c06d007a1e1c525803f14cd01b663e806d0bf200f41b08fa319de47140ea86370c8600ac2fe82d712a248f4478807103f216ba488ca5f060a28d2485c6ed23ce328416981d10c261c543a243618a961e0c3b78af506c20f92484c3450ea24af2036c06d14d2241e4538af291ab150c46a48b58e320b342d543878c5a18c4535407183aa1c542fe85af070e00a403844cb95b2132c5804195832a12da2ffc5ff0d79160e5128d2314bd14461a28a3685cf2bdc54388af14a10a2e14582e68a1711742c145078a0e03f2237c54708dd00ce01985108a03140428540e38b26038a217c75b085d13ce19784f290471a244114269807a09a2451c3af1e75080615e8200905b0c34416446f8a3a11ba3f7c1d50fdd03d601380f490230c64408485b8a4615a23e0c3310f811c6e3c98c2a86770cdc19d8bc686571c6c3304161865605843b4480f8abe293c5738b1b0e22228457a47ad8f162c7238dc90f0ce21eb2378c3631575195e5298d23143117b6047822923d917960ee85b590b615a22b1caa7057a2a42288c511177e08dc5bb4511846208a45c344c1a3ce1bc404f417b89b20162019c239045a08cc5bd402b82f600dc01980fc805300a401541678a22059a126c513101e4bc207dc0fb0299088e017837681371c542f6403d98fa01b42b0809b10ba00f438d814c8137158c1114081864206ec04d8fd706963fcc0bb80810bca065c12688ed013d088e2b0845118fa01b443484c1069606ec1909061044644e4183888d096a16e432b42238cda0b44190923f06964a9411185b489830c84434923f03760d2c33682d10a223fcc0bb85e5033a065c06688ed0cfe1d542af84c1131a49ca371c6710a7913063bd86e3200501b603688b518fa00f42b0814d19020c848fc84c105ea06fc0b9835f0a7a228a45ac06d0ac700f464085c080db31f42b0814d00da3e9c01e85630e370fa4474460b8cd6066a2b1cc7d007a01b47d38732870b16345e780af169501b605d806c8153182c04f406d98fa0c8491f806d0bb21e6c3318c7d0ac202a42b183848d0312d41908b6106bd0e1663e803d0ac20e140a64563869a19c430588d2815312d44348321017a1a041a68563037e0d7c4838b61015101b663e8321247e01b21c2c3e9070914f61a688d280db1584036814c815321a419080bd08a2157c1a6877b019a49cc371406d90d2198c01e8c7d0ac202a42b183e900da0e1204bc5e30a7901b619087550abe0d348f8877b0cea19c40d1871b0b361afc0f6844d027601b40e480968ac70c8405e834d06be22d40d188ec815331f401e8561120e0fa4054866307090f2e621878318810e161e5854d11f62b9421588190fbe1e9c20d8af2815331f42b0890707d2198c01e87550abe0d343bd86750ce21c6c40d859b02e61afc0f684210106263422e8c250ac62b944848549070a02a2484ca79120a290a2b1caf30ac629340578ae50836430c054490790d20c8405e84510eaa157c1a680cd06be22d44c682d124f2))) (q (q (ReplayFast.packedGroup 6 0x14b404881350f9d00661058049010e025400c814901ba2b8c5168a81016a2c642968cfb0c56292c84f808d0fb620ec285415fa13e290206ec095003202d405e80bb1182080421580db84623ae200cc05b19f616dc19285350ea60d2c0dd866d049a223400c821b20c23a8204ac09514ce2b8c67d862b011e0524516890b0a5a16ea04accfb00b616dc32d861f016a036c7bc929d01ba0524080809514ba29dc5748a23151e2b74115866701e23baa04acf79253a040405a80a505ba02545298a6d142e2954530866701e2389204ac095045612fc0dc8a25230e3faa06ed25701b72b940a4815e810f012404380db15c62b0c53380dd162a3de43d18a99155e0cd415e81db145a08cc3e741db962a1e8c5578f791532299c1988fa311a2292c05c884f15022c14113865482cb023c8a640dd81b62b0c58c8a6715c6292c04782330f722bc206dc0db02ca2ae45398a59045612fc3188a1f0662076c3ec8a3d066610f404780dc83b729cc0dc8ac923a628f20b2c0db02ca297453b81db1ef22a3c3c48ae90f462a9415e81c5104e20a47dc87bf03d2288c0988add0b620954438877c83d31e8c5528fa3148202e44278daf15bd076e572816581b605940ed8a5282cb05940a540958c6229e450c80950cad05960b280db0a6a1d4c093917119de3e8c36f80b90c4207a42ae884f0a32119407288cc83d308d4139820103721e241c3824315ed05960b28a6883b728d41b18a5e82cb08d406d8a8303722bcc8c38a4c81b7036c55c8a590c62023c0b28a1f0a5a11fc691416581b62ae419888d1147a2b244738aba81b7059406d814b0a0207a206dc165045e0b7411c878901b629b43d1845a81b708e416e8f790c620c3419787a32232458421e86630222036c0ed852d1a4620743e982e1107e0d641f383d30ac5076e50d92411439036e21e863105ba209c414882b108a1efc3fd87bd112e160c0ed86ab07a6153c06d8c5f08290cbe318878905ba28cc2968d230fa620fc3e0422f8662234411c8789070e29b419c808f237e2bda0b2c0d915ca2344198815f94d224545178af30c6202563e9852d01220f4c2138164810f13ec024808715c62a0458a8a4b012a2c6484f87df0f4e2d1c578409594960cbc29a8fe50c7e0254571855d0b3e2bc486788a0810f13ec024862d010e2ae453b822f03d229047bc8a8f06160cdc0af8aa510a62b6a316c08715c914964578ada89f70124197853509f62b0c58a8f4f0dd63f9457d862b14962b8c2928af1219e469c3ed883b1e3516ee3e9883f0a173c9457844fb80920cbc4688087157207a63c48ae8810f021c024814b065e07a406c4387947a1e2452842fd84021f0c54342c18c06067482b427394e61e2454342018cd2199c57b40d9958a1e2458e408780920cbc06c808703d316c41604087865e23440b085350fb20bd40f48a83010e0cbc468815f0be20b645418d510a6a3f9431f87690b6e15745588a4d15361954100843d022204247af881b0a1615dc25d41e982c20cbc7f2862b0ed21be413981e91506020c5268afd087a149427d4161846219e453940d9865e14d43b486d311a2057c17e8f790b6203640b0838706c628f450a8a4510fa28ea1c3cabb144a2a9c43e8aea85fb0cbc4688a83149a0d8c579416194720d8c54840d994e628645388a6f10fa29ea043c6f114790126105804901b205840438ae314ba1e045748ae502921e8c0ff8a23154a2b7c6c687cd05fa2902043c04902c2197406c838714ce052448587d3107e021a2bec1490afa28da1c3c62d02920b7405283871cb1116e52f8a352372295a1c3c6a90d4a39c473c83bf089d0b76047808d142d058606c816115c61e04574815915c905860a481611496058406c8a2d22be1f347dc832105ba2c6484f8b1524aa2a0216ec2dd0f1a2a020b0c0d90f0205240b08a5102b229320b0c62d0a56116c0b08387011a28ca0b0c34d0afa05840ac8a2e8afb2864541915f0f4607fc3e68a7105fa29f222dc62d05ba28cc21e915f011a2d8a1c3ca870462214216ec1490cda09340dd832107d61fd40b7867b0cfa1b3404f85bb24e63a8206cc0d9163e2c5c5738a4f11ce2bd206ccb1715ce0524518852d01b229ac1c3823722e60c6440e87cd05c23ee448c8a4e81b32b9c0a48a31087a0d3406c8a85149e05860568231011a0b7464640d986420fac33187f50eaa2b9c33681bb049a0a8c57a8a4f01b22aca024c16120ce1f140248ab91586116c51e447f8fa620fc7928aba88b710f456287a315421c9c88c8abb0cc603661e990a10aae0226057880880931e3c58a80491495021e7a58af080931e8c557833515c614ac3a7855d0afa19e454080ad024a0cd447b8ae315e2433c1e991a70aae228425187db0fbe03643888089010e207c3d3847f160a25ec22d80488f8b1f1452740dd815a03723e2cac702c2419c58b8ae715ea0d8c8d38557015e2a143ef91190f4e1f1248cd01d15e91e364578af08edb049c196816e8afb44642be8af08e4f1bc453945ad8e2217120b0c15715922c643c78b1e82af055c3c08789158d055e5618785162d00267d18643236e150c3b68331024e1d541a8816102ae00220b5c5ad02d505863b681610b1619d444242939f76071618683370e4d05c6319831b1039056e0b887870f1a311203cc32123e10026442867502b6) (ReplayFast.packedGroup 6 0x3b6c57a8ab3015e469c1e984290fbe1e9c20d84170cc60de44638ad70fd604442ad84dd252e184c8cf859b031a026a187c07505b615643c28edb15ea02bc8d387df0f4e106c331927485b7222457b8a51111210a41e98edb163e0c44295874f024a0ce42ab80af234e46cc3ed87df1466207c3d3832d08ae106c20b866306f2231c56c8a0b06f60ac604181111f9e156c26e876b096d071641b8dae80eb222476d825280af021c00c804900ea2ae456d8a4114ee08b476d8ae706220cdc3c291a715d23ee44138ae506b21e8c0f482bb154a0af4547861300ad01d60438019009201d45398ac5038a28f214ec54f0335071676d8ac7068602b455d83d30852155c80e87cb0fb6198c33587bf1592457c2ae87a32006287c5508537038a11b464a42878dae0a1a03ac087003201d4024417b88522bd203ac17b00ea073676d8785149d05ee03a8edb039a3b6c3c2909f0fbe1e9c5a38af480eb0a7451b8075053a08b43098a510aba02ec521842b1d6a10a40a5904d1d620cb42368577147e05ec759429d80ea184c14e8a870aba07a453c83d30852155c8d380af18e21f7c38487a70b36490c20d429d867201d4116814b015a184c3448537065a02ec75a829d1d62112c2b785771d6605ec565857b0aae222c25192c5056105ee1d3839b1baa3abc5fe817b21e10a76214843715ee11b456541c587a6108c1974075838a01d20ecc6630b8501d603a8a4c811310a45124075950602240ec844b045a02ec21080ad0aee2ac45798ad51d660f4c2ab91a723d21f7c1ce807481130a74543855d06a22204801811114f2198c2a983d3085202248d3429d83b2112c14e87df0f4e2c745798ad5015a220400b8110853b0b9c440916d022108d633187ca83b308d41ab80ad0176076457942359db608d4116831106720d644138fb9115e2bca11ac22d015a02ec57a81d988523ac20e6c7851509071676d8234820f18ec6624049810e006402481c5157207640a5888915d2041c0e641d995ca071644481c514b22b240ec8ac715763d2c41c8fb9022a28f20ecc1c514b2023c0ec8a1f0a5a348c3e9883f15760a561e9842907c508be225925883b322245648fa3147a18ac55d8429061d071644481d9045e0714536422f846608ba12bcb1f14662bdc69182571e9508be0ec808f052a1e14117429591122c7c57b8f4b10723ee48d38a5083b307640a581079ef23e8c0ea8643005619dc2fe818d020e231c86e81ae84a72c7411ac785163508be38a8a4e83b30764534421ba3662bca0ecca4d03b2023c119891683b3222458e41c58f0a29aa0b2c23f05290126043801902ca012455c8ae9039a012452e8ab914ee0594574833b038a288c04581230ea2089c18681b915b602c4335907b092644fc4018ae50ff63de416d8a8e838b07140e6c78515cd07167d1862b14821d4452e8227061a06e409280ad213e16843ed8fb90fc21fec413882d03b207145528ae504a61bb4547404982ca01245398a53150e4b040478a790f7228da024c16500922b2452c88a7157501260b28049039a1e144128af6809308bc14e822f02ca06e4113821b044e06e419b816507b63de411a8751114e28940248a90846b2bdc11a877887b7241c58e422f82ca08bc5368a35213e1f7c3d38b4714bd08be0b281b9044e08bc5289211148508be04782270372086c7d1862b229a1fe47dc909f05cd086e58f921115e905960b28ab914ba29dc10d8a410e9e089c18681b9024a02b41178827038a2b943d18aa505061492117c9af23b60d44552421b957229740a58ae7044e002410d8a41154a028432a8a8f1ef22b920b2c1650a5608bc5298633011e2a0c1ed86570fa620fc7928a7887b729cc3d18a71066a14ac29b846d146e29d421b8a790aae21ca117c165045e29644128aba845f0594117829d0c6626cc1b1c825144908be0b2855d0a6e08bc51a80ad14d21e8c2368a5714b610dc52f83d3065f22843f58711022108be188874f0372089c11787a3104a17443fc842b148626bc553422f904a2bca0b2c16514b229cc1178a1f1a461f4c3de85ed157508be1148a3d068608bc562416582ca2a14960814b0012086c51b8a71014219545378f7915050a7616e8a5f142e08b447042359f5617b20b2c16503d208d453581d5029508d60b28337044e052c117c1e90a6e11b40ea8a4f15ae023c05684370946203c2a980a083d319d41f0416594d2052c1138337149a0594210844b03d2044410d8af5011e02b4919421b8e3e0f6a0f4d16d0fbe1e9c2a98af315aa0f4c059919082cb29340b285f307b62c6a0b2c0a122da1f6c3fd8b1b1f4618ac0b241db8f0a2ba20e6c78514d9062e0098af481bb1c14284408782a6021c91d80dc826b06ec190875307d2083c32584f305423fc4282818b24e60a740f240dd95c229fc0a98087149249f4589909f0fbe1e9c5a38aee810f054c043834b039a2c3a043c08714910256114881c810f299453f815315c20064587922d068604940dc831301ba2c443a78087155a08fc04a87b6810f0374588852b0e9e021c589909f23aa174206ec31303720244556823f01ba168458940dda53a2be40ff80e3160648ac51540958ffa1742048c325247d021e09290d111021c4c80b86630cea19c45818aef0a8a0f4c45787cb0fb6108c40f8ad108b218444058af88093)) (q (ReplayFast.packedGroup 6 0xf419d80f702b608a44e5801316310cee029807103ce1cca038c0530abe20d40ff803d068615340388fa71f8602b40dc822920750cbe436809e862b31f452683150f0607fc528431580a6079c527428f868a19ac14742dd863e0b720cac86103290c4621f8904861f479c388890f0cc219c4260809f0c0e1d0a184c5210a3a30c2182ca6f0ac22a0c63e831f23ba2a143c1927b150d0b7616891f083c321240f0424f8d9e093a16dca9f0f0e2a62016c1ad005a4aca15cca9d0f062a7a158c33d051d04862238120851f08a40dc8549016210c4864828f100e13d442081fc841b05f4106429d898a2c0214dc5d90d0d0a560dc8810852719348e5428b868636ea142d1430b163f6a12bd04906da306a123cdf71bea0e6c6f5423580720dca07fc0e101fd08762f0809e825f1414286812f07bd086e1a2908a83cb0bac36441df821e0a6c6d741dd8c061b2204dc09b013d076e301809e823f047c22f863d0c9e1b943598884823f3a3422f811f0dea19f444241cd839a18f432787e310361b9c12341cd8a7e4b9474687e70dee19f43bf419b816619a4806817ba00a43220b8c353249e05c436482eb02f61acc0e1809e82f71b7c82d41718b2619f446b415f8c7a193c31d413f860e084415c412f8f5e1dea015c3310a863f0401540d9852622ba063c4bd04821c947f240a5885629e40578a36812b0d1c2884091942a043c50e408d8e0a2ac2044c5510aaa2bb2043c317063a286a024c76f0047036458a4019a0061dec88885e1121a1cac24f8624802f0064043801700460124336808905ae2b92044c0490642022492a8a4c81130c8492a8edb064222241a581490cda02241a38a2f011a0c7410d408d811a14b476d832111120d2c0a4866d01120d1c2ac8af502f621ca044c1bb15ee2c7c5198557015e0c740cd91b30cc60cfc4ae80c7156901260248a77148202245748ae50da22a9456d92090e061c1456f84dd05ae16a2044c07905ae2b94024cedb012a02440a48049146e28545278a4308560c742aa860a809315641a3804903b6210c51280890609024676d8091061e3fac5288a3714860c741f581ff0856198c14e841e812305243688edb009202448af87cd1f720c24173916d03fe107a04acedb029202545268347009228bc18e88430399025604a830f1fd614ac8af808d0fa620fc052412395661c1458440a5852a290a04acedb0092024476d8095063a1d3c092832122be1f343ea8fb910020b9c18488af22da0fac33880ad06862a9c20f8663027e14f4145864702e6461204ac31d22be1f347dc82e707d62204331841f0aa645b43148a78812328645198a2501120fac1e985570469012657a85570091015e89d8fc2809328c45428fc30fb61efc493812f153a03bc40a4023802e021c00c814900ae024403a802314ba288c5738d8d0f9a3ee456d81151481008e0488049023a05240118a17146a29541a383152366297a011c049029201d4048811d06960d5404a8d230fa620fc0118a4f1e96290a011cd230f9a22e47dc831902460b740528559068e173c05591b315ea2a4423e81df15d606dc27182210cee008c10e86dd019902565188a251e9620e47dc8115105d0246024814911122ba4536825702922224519811d064a4a7402d929f1fe21b4c15d84ce80af2b945348017010e015c5268149068e28bc18c821a80af005c04380190092052416e888914660c6463c87d3107e095c0a48889146614b467d862b0f81012604880490292015c0af8095146a28dc0dc822906aa20bc0b88a4e812b057c04a8a3482bf0d1c03a815f150a076e50c831d039b46cc53c415f8ab20b6c50b884314d501d667d805b0dbe07442fe86370c863de416b923d214617a4353857701a9015e0e680750f46015a024c0490123297453b81b904520524511809115d2076c3ed815e83b70c6404587bf0ff636340ee8ae70c5633ea048c22903720fac3318adb04862902024c049029202940488a3501220d540ed8095946e33ec3158355037220bc18c809483b720bc0ed8a82812315641588559062202443a9832519f6016c315863703ca195c3e68fb9061107961a3855905ba06e428980ad04523f0c70787db0fbe4ab445290410f7e20140f28e2b1a4608147278285143902462ac82b10ab20244188ca8305b73f0c3ed87bf0ff6348c2e88a308563294c52f8429122101260248057856205240e6807505ba0d3416d805719321f343e98fb90ffa0c2445785d114bd0c2653c90a114e10b6e50b8a1906c628c2024c049056101d65368a8714662c7c18c863300e90ac61aa8149105e28d451b81cd03b70c6411481b9149e18cc40e4049809248fa02bca6b00ae1bf20e6c0b519f629b45438a330c560c6403ac1b9012901260a482dd06920d541848325063e28bc29681330f9a3ee402b8049110210bc2a98fc30af9015e58f8a8514d608a40569236809304945368a87153e06e41a181de802f021c00c804900ae01d451e8075157222245648347002e0c241968a1f23662aea00bc88900ea2b241a38559024a2ae45628edb158e14ac3a78abb07a610a4057901d0fb61f7c40f87a708ae106c20b866306f2231c55b8a0b002e0ac204dc34f03120b3c194927680eb222476d807503b62b9a03ac0750136073416d430f9db6293a04dc07505b60c3c3c282db0ab2) (ReplayFast.packedGroup 6 0x35c08d80f7253a1404004844305ae038c51d8a35146e290c19d811e81c709440158119021e0cfc05d80a51d06331c743825d04b6038c53d81b914c104665388a5713962a9a004c07d0bf214040ff811b0142002408c8aae81ef01f42fc832324aa03da0afc819015a0d0c0bd40f78ac2057c411800901ed057e06b807d001217e40ff80a1155e07fc08d81198176099c525810f198e2a0408c8a6681af01f494f856100fa17e4191800901ae208c92a80f681af01f400485f906464954106400581ae00140a0413f8cf61a4c4338746823320643ed8343024a0f2c946405580aa0462071c12506f101f663e80e300fa0d342fc8cef1f461944526813f03761db428382e512b904fe07180bb00fa00f409f811b00121584640845110f209a405c83111d1504fe4a885f8817302bc0568bce80fb293405c807d01c604fc2fc8af311aa02845588a69046e0c4c67786d3064a08fc6d791b90fb6020c40680fd01de099415d8ff0817302e4526411f8cd20ac205cc07d0c3a038c0048251024a04fc107802b11aa02ec050811b01722fc45e78b95047e0cfc6d7810f015a0cf43ed40b994d202bc0928313046e272c5dc823f067e36bc08791b90fb6331c74181cb0f3101f6526820901c60c941a6800904a204fc22185f9017201f40578af2817333bc7d185b7069a04bc1928755017101f64408561023e4b1c03e413f80122c5205ccf770b3202e42c486e5053e332a03eccef1f4616dc440812f0eaa047c31e815f0dfe13ac442824b0fa204fc03e85df21763b2c83280fc8413293430e80e3001208245348af313962a0a107cb37086e2caa104cc3b17462f7459e81b9007e08a46778fa31856090c2db863d11b5038e00485c080f3020c8df400998fa1584104800901c60532004ca4d04a231f4104800900f24bdc2fc8fa311aa02843158ab11b5e29a45728af30fb6147c04791ba80f300f41078078801308242b0800902990cf6663928c83bf08fc19f81de841317e463e8323067a082463a885d247e3fc415d841f0e06293416ecfaf1561082663e8323247e10f419e8c7d0646049c16e80530a8229345418c7d069a3e9c3318251041208a453442098a9a3f0c1a180ad0fbe201410490c9036e2e540b3843107a20f6a16ec43d067a0b745268a831f8610a43ed443d98fa0cf41918079247e07de15d803d04d202ec08d8ab1149a029420d823f021e04946638e8516360c5c0fb8a82867b475c63e41e1898a10ec0f0430b86164872120cafb0f0e2c02063d15505e60cf417487110cc2031c12086e90ed103de4758a6b01ee2a12106d0d10cc623ac5408a6715e206e41a188af01661f7c4a688050419066e19f819a886f2cf44e58b26885f1314465442b916a1f6a214c12515622a0c11f833f163629a43a7928c884f28cc50a8a1d1432029c512442394da1e0c535441b9b5e2a9c4578a70882b23c457444138f5a2b121f3cdaf021e04941858655057a08fc0fb428788b20a1a115d0c11495066e115819a87c72a1457a826f14d5083e1a68325041e192c15084fd0ece14521f0d1e50cf6234a1efc33f06722fa20b0c68902c10f6e2ab87ca8243191409040759db601d21e9c3251fe104be177812e826b4bdc09a433d8e16104a12fc56b002d093e075824e83ef0cf40fb410d89b204320e4c129039105ae1de89f8804f009c0b5425985da096212ec25f04ba11ba1e5c23f155d0de611f920b1b5d0dce2f3912686c73bfc7b5848d1ec10d8678a8f95091a3e0a1acc03523390cd619a8b5686af488c07e429d853a2c2a19dca45098a291a18ac347067e2ad2188c10f15610c1619c833f154101c62b0815304a2048c03842dd8a8e211a0f0c1e110b50b163578b1f0f222b22036c54b00d906ce0c6860303650a3e1cc8f84811b023458e426d888e17fc0b1812104d9070678684911ef5048e18f81c080e301c41828c7d063e0a3c1629267051e15848ee82d3090e0b0c0a682f32172048c96987830539048e1698561029a0b0c17990b905ba4774480810f10323ee443a83430a8e048c29087830ad210c457b4123890e2c7c57f8123092d0c26557878715690b762b091dd07c90b161828c7d00e20a3c14ac34d05850a3e16e8a4d0e6623a437c92f70906121c963854710321e5416241e78b1e162c397415b8c2e06d207dc78f149d01c613480fb00e231f4182841f25ee2b7c0f38a4681f709a41828c7d00e203ec0ad81e7807e298a0adc30518fa01c407d841f15be079c5cf8b05139630da07dc31f16da028420f8b21046209a45a184bf052a47d45ad407180e20c5207bcb1713962bd2038cc7d060a01c41828053017603dc0ad805325ee00f42b083090622148c2b280fb051e2422184c05325ee00f42b080fb0ace24241e58965051f236424a889a82b7157c836836d0dc503de05d803d05ba014c97b80f70622148428e830917360a3c62340f78a9a3f0c3ef8805015a014c97b8343098623a4169833b0f06132c5368611088e16ac0ad80f68677014c97b8af500a64bdc474833b0996146c535433b89864bdc2d5870324122c7a188c54d1f863ee443a87df100a02b497b8343024a0c440fe890508420f2c169833b0e9e1e0c60b8b9906c2137c0dc822906362fcc1418ec086774bdc5cb8c1501ee137c30885ab02b7198c3ce86b481ef08a4864407180e2)))) (q (q (q (ReplayFast.packedGroup 6 0x50c2ab8c16832b0674181819f054a018490f85eb0bd2091c074c11701d212dc2ad81de802b0c0c15280150253157c030819501d2045a051d107048d005610882a500c20c0c16890e71fea045c074875506a60914094801502a6157c3aa814b209a0bc428c83f50145084618183090abe0a941a688950eaa01841ae90970ef6084433d82ab10360c1c87387e486130c0c15282d90abe018408b80e922c20652181c2a50235044e3a7842481e703cc089405f80be102a172cc5711022fea15cc09503ee0ac63488016851f0cc42d882a900220d5a0a6c2d705ca0532123c24705620a3c15c8dec85df3a5479842e586463fc207cc6110896178c2f080f90da90b7601c8fbe85b706bc0da82a7191102a630080a88597229406641a18ea21d3c0d042c58ab6137445842c1958a1e3c58d42b985620e5c6ff42b1848e0a3c1d083951bdd0a3e1d283a3051d091e1238df5074e0e747be42a18c4a212a14fc3b921e10a765638a8b0dae2af2144c48b091a3c62135cf7909ba14d422e865884d3157417a81bb037e19bc89e426587121fdc2f185c482f704c443e87cd1f7205ec582922b149505ee5618b1503fe2c641a08af1203a292a095c6cd2235035667d863d00b616dc19286c909ba232406a401b91de0b843d4400f868602b40bd916c8007000c1a589570252049c095801b25ce144c315830105de07ac007808306be144c3158127029a33ec16581a504be097435086991ac1097612e8b1684bf112435f425d95e22abc5258a2d109a428212dc08b0b0109462228016803b00743f4830105de144c31588ac83b71d24667860d03b5092e0588208848716cc2dc86be84830f1c847423d8fe20e2207ac46901e900260048488847700245fc422d80122922115c00914c908860048a7e842f0024266420f80121342106c00909a5082e0048ac08413002454b420580122ab20fec009162507e60048a2a83ef002458841e180122c3a0efc00915a1072e0048aee83430024628419180122f6a0c7c3211fad062e312867e82bf1644181822082a31d5c3ac809e802f002400b41358012173400b41198232047e1a9913c8233224c88c40e385d23a9206bc0d701c61e3c3c28c5481c730343c08c1081af314c62b8789181d02c600481a080d70e4c03540a1845a0cdc84e916c812b0024105408f837222f203ec719235101c6807827e80db28c40988afe80a708e41198a66807f0ce419a403d8bae02c40568b668013002463e4029a3fa1c240b1400980e200f4004802905b500f6038803d001228e201ec071007a00fc97b800900a62a7c5478a95068e10ec28f8a9b253a2a4c262826b021e4a7c544403f80e200f400482b8807b01c4014c5f906460d349298a9b001300240148793007e023c03e802900120254050851d007a32040c7806d219e08ac07184c501ae15a43368875059a3ee46d78308807f023c192807d012a495406b803f01c71474014800900a6433c11580e3031d00fe03e808f064a495406b82290bf20b5c7d18cef0b6e00a4004863d007e1e1c528820102bd00fe58c8a4b213e401401f40d78052002446f40a18052002421a409580fa023c94e802900120902047c02900120e4203ec02900121cca01fc0ad068a0c4c11481b90b4208f411f8aaf040a0d24194920280530024014803f00fa023c20988e50129023e03e803f0012035c1548fa30c56104c8b8805301421e2c57b8ae9053a023a050c05315762ae496a808f811e028206bc07d02a1028628f8d4106fe07f203ec03f00520f4c16b8009007e01f452692f700a6028401483d30576254404682dc80fb002401f92f715ca147c21d805300da00a409a8a2f124e1efc43b856914d24b1c29d90510c563554579403f80120b142fc80290646495403e4029807e09a400480290f16035c150864b05121b4c7d1853b146610bc5804029807e09a401480d70542192c14486d31f4614ec50f842f1579038e2628904807f0024071878b007e2a1a07bc2bd0615038e01f802914e500fe0148009007e025652c878b14d900fe04a803f0052002411481b901c61e2c06b917105523e8c259805315d218ac088829d0876023c2a385b5244d038e0dc82290626025401f80290012035c8b882a91f4630040298ab90c5645ec96a843b011e179206bc02900120b1204ac02902a100fe00484130053038c014803f042e0fa415082690da628642178a7a807f00a4071800901ae03dc01f929d178a014c5438a7714f602842a5843b098a15a443a8fb9146e02540528efa81ef00a4071800901ae00fc94e80531432294c5438a7714f629f42a581e0807f2a0c014c0e30ac200a41f4814c8053038c192923f01ae09442fc8fa3005618dc01f87ef05ae184c2d781ad005207e40c89069058100fe5728a4d007e29a2071c00911f6002406b83550d1217e44a880e3038e00f4134841511d2097c1f28901023610ec16b8613015a043c48284c309921d2c83b88f30e06473435d8859248a0ed40ef80bb1d123a1411d8e9081c7002420a83e5007e108a06bc0f701c6035a07bc5f906464bdc8fc82f506be25445c581f681c74bdc004842325ee17e4191923f00fa494c199800907ca038c4808125103210ac58f40e384521e0c97b800903160f9206bd2f711ea0024543407d91d2002663e807d02b201f40ff85f90142) (ReplayFast.packedGroup 6 0xc461db90d6847b06a4101c0c91bbd064604a83b70bba0ec43588f351d2e435c8838f39047a3c7410f8771040606420ffc27903fe3cc2145c557053a1164087815f17d6403210ec15f1d11086e0dc828b200a086a099c10f01222acc53888cf14ad02e60308f4c811b046c51780171562112419f810f011a15743fa888901da02e405d8af30e06130c7458061092e1d7c57e408d802e4bdc58d852f063a2ac46d787db0f7e04cc08784490e52023478a80d11e0905e63a6874b043a1af2051c2d305860bcc0bc832101620c3c18884e301450c46368811d11750c3e46384e70db217ec30f821d0b550c2e2738be08613057c0308ec2843b1b1410e413d8bc204f2183ceef1dbe123477643039cc239b42468e2e85ef123c71642f59caa38ac2468e50856f123478f82b71e550bc61c985f4841f0e4c107420d87260832177c39307010b461c9837c85630e4c2bd4061885a0182155c44100c10a861d18060853b131c0304299873e018214bc39d00c10a561cd8060851f0e64030428d872e0182144c39500c109e61d3806084ef0e94030427587420182135c69705dd003e114800e80fb0d3c03e426580020992123d17104d509062d98240825f0bdc09742459ef202c211ac151110d07fe2d9823481c7044405a841e80c700cc008ceb3254e3a12000c71103fe000407184dd0b5a45848aa866305ea091c03180ed0b9a0914888914900221c043a1879b1df200cc05d80a51d763adc14e875d07c6293a031c27501c6157c26e82470a6e15e43d1890f08da018a13ac0e304ea04d4030427581c6157c26e82470a6e15e41c9844e848f07fc0a5424581c6455417b91610b5a157c388832b0a621a7422e9149054108e620e84f9083108460158094800300040584093a20a117404940018e22000409a84dd05aa1a143a34001a2aa0bdc17482f309ba157c00b85330b9a15e416a800104e9081e0889051083d06f638581bc83ab075410386a501a7034c246848b1e09081e1448f1709223e720eac1d50d4a077e77e80d3091e3da20ecc1bb06420d2c18341d59e163e142478f8a83a321bc03041c9895612c416f419980a62b0a000c001204610441f68626832b16e4848417385220a34103415f86f601820aac64502c6054494c413b840a0af41044131879e091c03041178e1a057a07bc2b1012903ce24d84f70931038e0ff815280ff01fc1ad406180c2038c08b81df01ee288454680f315b202d456b8d8d14b6056456a40f381ee288408b8131159a005c0ef80f315a64bdc2248ad7193236340418a5b0c9a2b548ce87ec81e703cc3c08ad681e74a7456a40e381e6045c07180f71442005c5668c81195e296a071c0f315ae2b5409d80f71442045c64c8083002e2b346578a5b0f022b4c161864d01c504ee56a829515b103ce37c8ad70276045c07b8a2101e62b5209dc0f71442045c09d80ef10fe1be456b413b947e2a8c0ef8531063e04ec0aa8ad90df2107c0e2866315aa1bcc16984e30e9a12143a3827904f6174c00b860d00ea1f24497886c82ab077c7df86f315a904ee14a8ad4822f1f347dc813b15aa28fc0ef8acf1b5e2a8c3d1811682772b540ff87cd1f72045e08b8a3e82730b3438c83dd0e95045e56c8115159503de030814903bd01860308ab681d30cc43644061822e2b64074813900c103a60308ad50d12077c07b801101d103de0ef8ad51ef21e8c551813b12a60cdc0308239002e2a3464080f7057a08fc52d88291a9a3544946413b827629d2030cad5159604ec53a817303be157400b8ad300562b5c3a78a3f00c21ddc52d413b822e2b640ef888915aa055409d4173822e2b620aac171002d04a6326825e822f045c3c28ad6822f045c3c48ad2822f00ac56a4105857a3ab207ec36f06ea0d6465b407589fe43d2015c02b0c92005a015cfa30056005c97b80750d6a11240aa40f99c22382c2468e1480eb17f4303802b0c0a46b436f82ed065d00ae3ad82b90252190c08b8edb01f2227c36f810500ea3de40a5802b035d03e607c8331064a052a07cc0f90252192476d8f7922fe01d40a5828f23164bf207cc1290c9203f444f86eb0dbe03e40e8412999f63e8c0a541178bfa1ab40ea819881fb03f4356873b0afd03f607e8605002d03f607e86df0dd21cfc76d8f79168a1afc851802c81fb1d6c15c80e58892005a063cfa31ea615fc0aa4063a2461d543888661061e031c35886710252439c3a181c9210a045c0d7806322c605cc1e040c78e22198425e84bb0d6219c4883877508c21d0c04f85bf035d004629b90e3024e1e8c2ae87551ef233bc8b88fa30dbe113c1f783ff0a3203f4072801108ca045c063413b95a604e63c78ad681d302d40a540a3882209da030c8af0fc202cc092882d04de07645514015833a0a940308195002a03a40a885b906d212d408b90610145009e234802681d303a40cf819d002a0f3c18184b10ec2067c0ce8015079e0c0c1528061022e41842588195032e3fec066829902764b8409c847107ee3592074c2a5033e067400a83cf04220c0c25584b101d2100c1528061022e41840664211a1ce1862074c19f033a00541e782a500c206547fd82a500c23fe408b906102a60d7496883070376028e97080cc802b06740cf80a3220e0a940308015060605f408480e90e062a8c15d8297102e1f8451f833f2442)) (q (ReplayFast.packedGroup 6 0x1cdc893813080a33b2476b848d1d250136015888909ce231c30886d90bfe17ec33981f320ee130437081d6808b3b0c2468e8a808739b46e582791cdd01061a78efb1b3602ac08481168043041c33885c2803f188c5e0823118190056298845d1b7201fc28c400980a2007c0da80511bbe013479780151e72002479583ad009a3cbc0288ddf002a3ce40048f2b003e080a00ac01f00a2377c0268f2f035600847718015008607fa00ac051003e056c00a8017088a078200ac3ad009a3cbc00a8ef503c23cac246804f160d0086028801f0356377c00a8ef5008201347978021002e010c0ad860f03c201ac22287b1202a08340bf84691e6d010e0288ddf009a3cbc4dc8d2505420a5c0188f2b07f20fb42548064803f01446ef804d1e5e010c795801f04f20a84798803120420ec471c80c11d2d007e0218f2b075a01446ef801f1dc600840218f2b002a3bd4020804d1e5e3cc41d48031008a3c7c03587b10f664054445820d056211a434d826b1e6e04f4799404580a2377c00f8ee30042005477a8041009a3cbc107819f10c9007e0218f2b00a2377c0268f2f008a3cc413c83a900a2010c7958045006201bc798804d0bce377c7978279002e007c107848700a2377c06491271d2d007e0288ddf009a3cbc13c80151dea010443288630f6a222c03582b1003e1a6c71c84051e6501be037846700a2377c02280cf1e6e09c4080813702d5033e0288ddf009a3cbc7988279002a3bd478f820f10c6222c79c85c70b4a17da037c0511bbe013479780451e6209e40218f2b041a218c44583a9006201446ef804d1e5e3cc47938278808b010c795804d1e5e01446ef80151dea26e46928045054207fc01885b3164600e41f68f371ffe0dd478e846708ee12bc79c8f1f0d86175414882170db61c1a022c043075a3caa021c0511bbe005477a8041009a3cbc14b848d0012005c1078f3910be422417785c91e621cdc0f08b070ab62f8200ac0151e6201446ef804d1e5e010c0288ddf002a3cc41df8031019e03240c88e3880870a5c7f48f2a802b005400b806f1106222c3418045008501be00a80511bbe01347978279002e0d9c2f789b91a4a17dc15885a50b463cdc799912d07f607241f9840100621204686826a802b01446ef804d1e5e09e42f785c90b963cac78e83a9002a06d2022c0511bbe0134797827906ce008400f806f1dc5010e43187b3002e01446ef804d1e5e09e40218f1d041e01ac24390bd008a3caa021c0511bbe0134797827906ce010c6688c59208a3b8c0fa828101c203fc821813701621114165406fa0fa38e2028c19d075e3cac1e38f310b9201bc0268f2f041e217c844806f02fa00c40ce82d105de103c20680511d2e3cd49868f1c83230ecc74b406f833a01bc1d78f2a80df05f4243806f009a0644797417d833a094400b817d033b01347978f3b1e560a54798828900621b740ce8449049506760268f2f1e763cac0ce828908a506760268f2f1e763cac14a8f310dba090429c828900620fb41c189b91a4a06a40ce82068353156c313419d805e06a4243804d056e3cba0c8c48d209e3bd20bfc6c50e62083c106848708ce43cc0c186fa809f01d40bf404d809a0ef4027417d888e0252027c1911e6200c435181ad1bbe00c410a804d009e0eac795404f84c238e40be8f1d035a377c0ce804d009e138401881911e621724022909b1e66168c17888131106086479a4261835a377c067803084330864085908905b60a9417792b91e7104f630f813c82fb06b40c8817d035d06b61e2804c833b01341e281910369013e0268191078a06d402683c51bbe0644018804f09ca02540ce86be809f01341e28ddf07563cac02281911e621724027848709ae0bbc41990d9035a09840d7810b05020a941638ef50c6a3b8c830904284c3377c018821581923a5a0d6c04d078a377c0c884d70062025435c819da13605ae0678e38809f01341e283ab0322085400b404d809a06440d781911e6201346ef8299220e3caa026c1ad1e5201340ce8f1c809b013415f8ef4809b098413d81911e6244041c18f371e660134278861b0ae21124027404da2023cdc13d816b090e26e469284d5009a3ce42508473089901360c88f310b960a44361804c84c305ac24381911e62172c0d68f290e721cfc79c8f370d860afc130404d8e0e22a4256804c82d700bc0b581a8809f1d94027416b83223cc414f8f2b22023cdc2e5827b035a3ca40b58f2d0fe621ac8928f390e723a620b5c02f04f606b479489b91a4a0a041488f390e722f2c39484ef0aba05aa13dc1ad1e5206447988031051a3cac880819d10623cdc78e8f390d860a7c0c88f310b96121c25282619dea0134148918c835b0aec0c8802f1a5206b20d4d0851de906460c88ddf079a06a41308241005e135485f806e84c315dc0d4424b8c2607820d4c1a90322377c8808f37225e3b8c794827b04c208220d4c1910352377a0c8c27f032200c41e4824b0e76455a125c27f04963cdc13f912f1dc60984794874103c109fe13f819183223cac1e1828e833f1ed403541918322067c018423d800e0dd20c8c5770321067e8748ef5076e0eec101819f1e3a0c4479c804d0fe643641488ddf047a3a5c89788ff141e3b8a13fc5770061080e88381aa83230eec13f8e970322080a13fc5dd076e09fa101c2030061) (ReplayFast.packedGroup 6 0xa628986a10d3e3562007cfe10cda446433e8e8d023e1574299857907e20c840408b81000608d2002c04d00c6005c00780050232194c3cf8028800b00140a4800f0232005c2e6888902e200043d180e306da00fc03e878f155e292c578802d15f501f65598a4f15ea00b457f403f954228f455d8abd005b02bc14540058296003c08c800509c60b5c50340058002005c01680e30842003c44485cd0f4600fc14e8a4515f629845758aa9144e154c0878237015e022c002403f86aa000400b80e3001e047c38181190c1a05c43d1803f00f20b4c8d1403f8aee00b6007811f0e06005c44481710aba1e8c299800121c61fb4261803f005a0d54071812300f301f403c882f148a293c1438a3880f30cfc087807880fb28745548ab3050e2a2203ccd9b092e1f6c5308a27218a2bfa016c02d157e2a8451e8409157900b63c7802c807f2abc5258b0508122bea016cab3149e00fc584838f15fd003e00b800f1902000407187a30236173405d80a504ca00b40a480791d12331c0af8aa714f22bd45218abb07ce1e3c548829315e101e600b8079147a293c521806102be3b0c3c78449149501e600b810f15422a9c559878f00c2057c55784491d8500ce553810f148500b6007802982b2052a007c00101c61e8c08d80170b9a003c05a814907d61e5c01480bb014a0994142802d02663a24747815f15e218bc57a402d9496293c521862f02be3b1a014c00101c61e8c52b8a35021e294c056811b002e173405d8a5f04ca0872007c00101c6157400b85cd0f46003c52b8a53146a296405692c10caa29541228a6b0f1e299c1718a610516297a007c00101c6157400b85cd0f46003c51b8a7314e223145378245150a1e3c54082e314f602941458a78801f000407187a30236157400b80290066003c2e290030e1e0ba419986c9005a2a8451e8ac303362aea016c1b9061a00b403c807d0f1e292a03ec10f0f1e2aba03cc30d1a161e3c5578a4b1b3602b408980a0805b2acc527810f024a154c05680a11a1e0a0c0a3400f8cc6003c51e8a4b005a03ea014c00101c6005c2e68449176a02ec05280290cc6003c1848a42805307a422480290b89018e0268001045a084c031822b00f2088410881f7063601f410580b10142003c8e3813a80fb08b4110821103ee000410988cf23ae07e203cc22b029a0004109822d041602c411982090caa08147cf809480c701340ac815280af058433c8ac2809b29440268a6d00ae2b240fe801719022c7c3c78b1900c623743268449260204a42ec92691df1018e02b814a809b015c5648063163e01343c78b18809b018c58f874f00ae2b24186812503fa005c224804d00f22a1c11381b9015a01bc2f9861309c62c2c17380a1001e0aec141866320ee1d2c55a86b50e2e058a03cc04d00c6015c03781fd002e1124481861309c61a9c8f98b0b15ee2d141b386770c8a3d0c0af809b156a046c0878f071e1209d4785404d83fa005c224805715920ce45808b1d1206184c0888079150e1a9c8f98b4515ee19dc32280af234e026c7dc8ab5104e0a2c65982bb009901e602b801703fa2c7448181110892003c03bc6630d4d018e0fe8063163200b458e406380562c7202bc01715ee018c5368a5100ae2c7c97b80771631015e57b807914a2155c543806314da07f40a48a330a5e015c8b9407980c629b457b8079163201dc528407983fa0524519806314da2bdc00b92f714a22c7c2ab852f22e602bc3e68fb9028a050418a81090e45018e528807900fa3f8404181fd029228cc00b8c81163e2bdc2ab80af19321f347dc814500c60c5203ccaf714a2155c543807d002e07f46408b1f064205245198fc30fb61efc64c808303de06fc03c844926020a6c12f4079817a2c645438af7016601e203ec0170c9a2c6457b8a5100ee29b41908b1d24aa29440578689150e02f403cc2fd0176036a03bc1fd029228cc18c8433015e022c11b8585237e23bc58f82e10f76470c67d40638da22c7202dc78515e900b600b8c81001a00ac029924f048a00b43d185cd02320004071811b04ca029405d8eaf00c6057c4a98abb15220414553402d801a25f4016404b95160594550402d801a005c02d9061255e01dc0888245005a012c0428c810056014c2d8810302960e1c97e830500f101de12282c5048e052c08183311f460ffc97e404b848a0b3c0c4834f01c2012c7e6807d048e01dc73f82eb25fa052a070c2af056a0bac38b86c8810b2bdc55d8a91148603745534055831a180c2c9859508f20b3c2cb80e70bbe0154281405b805a005c640800d0a7e091402d80e10c0606342f085e3010a04047a08fe5247a1cfc08382c50ab60ffc231814a820f044408d81d482030ba48c040e1802e00344be86c880b7087c0c686c905d2402a016c01719020034015805304e602f405280bb04023ae2006c017190209140158cfb001a0c9405a82d724aa180c05e80a5017600b42f4874b0aee016c17e8ed90d463b3a02dc02b048a4a7494f805b0da6038454c40ff8b2a165c38b819305f609243a582b50bb234cc11240e182922abc57d817b1459033e31e857e81931134055c447002d01fe2aa80af10120452037c2531589014e0cc8053046e2962022c0451d95014602880cb00d70d840e0848f09163c1a028c05100d6123c2488ec480d7324474440658ffe))) (q (q (ReplayFast.packedGroup 6 0x2d140bc406780fe019c11d82b90162032497b81a1024a072c104820521420c5c11f87db0f7e1e640db81e100f201dc11540798c9a0c848fc81ef228a07e203bd28d029a0882036c1b9043605cc047406781ca01f2031c0d303bd017629988fc807f00fc00940559dda098c7c040418082015414a82991c0101566f882791f0d01067018f9b052e3e22019c23521021d12014c0ab214d003e3b780051499003600b80630292003497b802901c622240528041148628545278a370a5e003c51a8033045202e2020c00d002e018c014879725ee2c6c00b8063001a00a4076879701c61574007803309da01041b68020808300340148063002e038c0078033176a222405d80a525ee11240a4811b083604cc3ed8e891d163a143df815f01a232645124033802e14cc224805d01da130c3fa870307d619d43388889069a157497b814906aa04843af8021013e08d403c83d9063e40da007c0170ede1934117800e8053013400b800d25ee018c2248149083e00a450a8a4f149a0c742978033146a36343e687d7117222dc30986bd0cc6486451d82cd06c900ce3bb80168053005c00692f700c6107c014804d011205240198041145e023408a87db0f7e36349318a688083018c006801700aa010432681290872499496b404180c60524033808700aa01341a38017001a4bdc20f80290112112403b8349059a499c1758081056604240a1806d0fb61f7c51388b30f4e02bc29383650c2a0102040c4490b3a097c2fd86070e6a03f203bc06700aa01341a38017001a4bdc031841f005202240a480770122043c08a915b14ad01de0a187db116601b450d8a27143a02bc304828b0c5617ea036c1430fb61efc97d8d8d14c203c452a406780aa01341a38017001a4bdc031841f0112052418f82c30146047416981fb05e604cc21392fb01de484c156830f0821015600b800d25ee018c20f802906ce013405781150fbe1e9c020c017089201dc0e84033802e4bdc224814914622c6c05781150fb61f7c3df87a700660d9c0af806103a2105c33184f5260245cc5354033802e4bdc5188aff00da32bc54e80a314d500a60268017001a018c224814915da28940148a5f002e4bdc57a852f063a290c1a388cf22e629e43e687d71f7222dc910803315e60b341b285fd0c0e0102014c017148611249808663038a2a9c3688af2801b00a4006800515e50036031802900261e04579800d15e900fe33183eb05f900a603180130292020402a8029086629ac00680b5007e013202ac1c700c60204009814900ce10cc2a78055046e10cc0a480b507d628c4527866301161eaa040c01302921e040028a2f149a00a429780af0866328c534406380fe08140e58213010208840f08063014e08b2040c14d03c101fe47181e080fb1dbc00281e080cf0524071841f009a0034219803e80bb256428b4055809a0174006805480bb10cc0a4803e80ab004c3c08a3114d6293c11b808b068e0f5201fca4d145e29a4057823704b500de5188aff14d6293c29491b4802700fc04a80170026015401b8b1509ba1c640a582cf066207743a54037806e00fc0ab405595e2292c01b803f155e2c540ab8037007e2b0c19c8017190209145338a99057a491c08a4013806e2c145788b150026057c5828a4b007e2b0c00b8157249e32041228a6715320374557805d0e061dc41378a81069e062402a81e52505017601f81571586091454c80dd155e0b3c00b924f0aae0ce49048a81069e0624070810924421f743f087a5117e1274079877308b2130c3318afb03861bac19481da80272c5401f8af1012a139c0ab82451532005c6408a67249e2c14525803f1586052c02988c51f460cc40098aaf0c7a1b24540834f059e03fa01fc037012a05245168a4b15e200a408a8a670fb6022c3df8c99162e003458a4037800a2c52014c02d0aba005c0a5834d07d61fd419085e1006e00fc5f084e109b600a4940855d0eaa14cc28c903d0d960da407588c28053005c222876f000a00a458a403f806e00b40a583eb0fea17843b79143001d00de016814b07d61fd42f083210ede005c01b800f0c56161c289871a806f052c336802d0fea1dbc002855d002e32042228be109b600dc0018177054e4bc4041802904b900de0dd83210fea1d540b782a3025500b600b8c81223a01340ab832124aa005c640804d017a02ec052802d05fa1e0406d8a84805b029405d80bd002e320402681571502292c578909f0cd61f7c6798cf1223a1e9c0168b050ab613741858ed500c201fc11c83d1052e0a540d48ddb04823b62016ca4b014e1b44557400f802e0134002800f005a498c0a5402d998a1c74390888106a215743aa81271f960cb404e802d089209a419381f100ba00dc08183ed08ed00b6299857904ae13b2007c04d002e1574299800f02963f2c04e802d0af211ec20881ec805b005c6408005089200661608b14801f01341a6832106be01341f587f50bc20c840078017003211241fe84b88033001402687f506420fac1a6855d002e14cc3aa8579005a07ac47681ed0602006409480a90d96100a016c04d0fea005c299855d0af2129c002926507d60d340d281a3032e04a405d801921ae24340338912801f013400b8c810eaa0d4c444811f03761e7c0a5866d06423f840f5808304ba003c2bb802903b2078c95290610101) (ReplayFast.packedGroup 6 0x28405b4051806a1af2022c7f721ae04f201ec03301e500ee219889c8073115401e878104cd00ae079801680232bcc015812d01820042015caf3007200ac002805b157500e60428a24806b02e400b402981ca0162013c14102610096006802d0c82194c29e4021855201ba007c02501b6009c08780c901fa002400b86450c9a192401080e3001e029420d81251f72209c014803194d22ac45628a8316364b040894029860a29a46598ac4804f005c00680db01d9009607680168013045c04680090c2200ac01980ab002e0da401282cf0301009601982c900ed0046006814a8013030401a809100a2079c02f8611006602ac02883670056107c0fa807d005201dc1368129080a053c36082d519d600240668011075e009418180cb01f1009606180d1008900260148611006602ac015841f0d1241841b9810b00ca410c7de80730012009401d848d004e034401c803100aa3d640e780d2804f39a471d80271c4100ee01d80d11c66389c0138e1c807700cc1838031004e3c4a012cf5b004a1f1c3418883056239d40688038804b398c0688f7a801300cc004807f10aa00940338f631e0200ec7ab406780ce009c7814067891a037c07a8f66802303341d7836305ea0314008405f8c2200cc0558091006a01440f3807500be019c2ff889106ee32a40a5405f812200d402881e70c2202ac015807d005221a45a285ff0cbe16440a880870d9a07640a540518c2200cc05580fb012e224402892ed168a1b82028c0330056107c055807d080a00a4028805f00d6018c068809901ba05d473140dd89160bda04cce351cee12347354051819a0ebc0284097815617fa01ac11b1132184401980ab016e00d47f6887b048603ba01ac0ab01f6025409985bd04464bb401a80cc8123184401980ab0132024409886110156025c0144091815600cc03a802b075e024420f811b01760146028806281a7169c0b6902705e1026604c80c18266005a04cd115005101fe0198e1f1cb6009c72a404380861adc912807f091e03046ee407980660452027c033005e42144518079009e003203cc017114600cc0508103013204cc01580050c26090c35e80790cc6050a03cc03300f1026604c809b8556004a04cc02f006642140278033022201ac04d85e1013100e601c8f8e813700cc08880170142040c01780991fa64004047c08f06e9026601980991efe3e4c2468f108133004c002866502de2aea047c255003100e67be848d1e1d00ce07080d300661d04044809900721ce40028153011e1dc4002876f01ba003404c802b028600ca01cc1950d7d00ce00b8099011203840198243212100ce04c815d0112034c070841103621afc04c815d015a026c0b580d301ba03847a8815b0b7200e4019859523d6002c17f82de806718e401981628133034c0b280dd01c2055c04c814a82df00143c4801282bb034c07092d7006a44bc0b2816f0a1e0f5c0ae82eb104105be04480d301c24b5c01a80ad080e44bc2d9809b02ca03740a580991f964044005861310ad05ae0b280be82a7037407080d302a5059606e800c816f039c06d80b280bb0174957837080bb4abc85580b71ea201720b0c76f0009023e0478f971c0a0a3c7c5415b87e64b220acc017017200620abc00d0031027e06e80e7037a0f5c306809e82a70e2c1c4858b0479023e0478df304ee3e0a0a6c14d1f2e09e46fe414d84ea0a84702414380de0b3c0a68785149e050c584414d947a2afc0e28aa082870714559406d80da050a0a4c153029205320a9c15302923dc20a9c1490d2a3e820a6c6a50d1e3dd20a4c68d0d421a647b941478bb2434a036c147052e01b20a3cde3052a37a20a2c75308ea1d920a1cf6d1bce0a647b141418282025460c4141a0b20dbc30d83710b160e34098405981ce016209ec0e7016504ee07380a1016501fe76682791bad019e03f806680f301e4033405d80ba019a01fc03f00cd04de1858066826b4bfc033404f809e019a010c02100cd033e0678066802b005403341339206019a095cbe100cd04a6094806681c7038c033407580ea019a093c2dd00cd048e3f680668243091c033411f858a019a08ec26900cd046612f806681ab03540334117826a019a08ac8b100cd043e117806682132ed4033410791a2019a082c72d00cd040e871806681ff2e2403340fd9112019a076c0ed00cd03ee36a806681ef060c0334047808e019a079ccb700cd03c667d806681df22ac03340eb87d6019a073c55b00cd039626a806681c3138c03340dd89ba019a06dc4db00cd035e298806681a7139c03340c98aba019a05cc44900cd02d62228066816715e403340b18aea019a056c57300cd02a62b78066814f14dc03340a38a6a019a050c53300cd026e2b680668033055c0028018812b17cc0334091830a019a047c28d053237f2043c067065a049c043801711ba00b43aa855d02de1e7c12782de811b0d9c00b40898aee019a043c08704fa005a043c017010e237403387a3005b00b40334087824e06ec1a7832d0fa2021400b927511ba3f5c35980d6810b0524033408386a60f8203ec0ab034d01b613c8f6480cf08b403e81cb03fa03dc0fb81e10f0a082c04a8067029a08844718205002e01b43b1822a80db19ac05783470ea2049418d822900d902060a480f680ff0b4c273883d061d01e6309844900ef)) (q (ReplayFast.packedGroup 5 0x540188a4d21422ac200ac009002e0a4c07e803d010a2b145268a6901b22a0a002c0350be20b640308ebe800700440308009014e00d40598009002e0aa401e808500de0164019803501fa042405d83851d85000600480330002018c0204001801200ec00280d7024600d400180bb002a046c000845d017a005c00980a505fa0fb48144015801200cc031800d0012001400a86ef024600d4227800301764a7406b800108ba03fc46480bd00720f5c01f9028802b00240028123006a113c00180d700661d1c3a68a070bb60034000845d021a049c04f80bd06d6223a001c003000a00cc09f80ea800700ec011906111324abc0048003000a00cc03580150019008e0168023000a00cc92a8071026a0032011c009000a048c01a80d70076046c22e802d0052008c0b481b3031500b6004804a800b00240198085001a005c0368005000204ac079809b002600b401b403b801200cc00687190e961d1c306801700da04ac0fd813901261b1c380402384b24952004c0e7001a0022010c23708d5002601180090192005c010814a804700240648022801302a401984fd007600243098041009e011201dc04701920134009802d070e0d1c02980330296039c02f813102de01a401d8aba80bf005c30180e902ad011e019814b002e039c02f8157008e0cc43a585e70d91017e073917680af01043a64055806613b2013c0f3004d01163a580450261012e09b8016808f0b3c023811f001a011c122811f0082002415d8111000a05bc0258a3c808f010400481570082010e02a8016808300cc02b80430082013c098404180ae010416b8047006a004c1c18148808f058401a8fd3006a00bc1c1808e808300d422780330086015c1fd80410066010c02b806480870b5c0218035008e015c019838907161fdc2c580070e860dd43758018808700cc02b8073008e01d402f91331e861e843fb8077080a01e404d804280f300cc0088061008501de01986b50026026c7c8868b029a123c13c8f0e80eb00cc02b802700e743c4023c8a30066011c02b80270066011c09d4071a20e0ba417680710201011e451803505ae011c0908018808f441c02b8047035d00ae019802a80af015c30982d701ce01cc03c801880e70b5c39e801702b202841fd876480af184c16781a505ae1cdc0198111030e046c02b40378f0200dc57a406d81aa005a035c2f903a5019e2ec84b880c704ac00b4057802e052c031805300ae0cb404e84e880171d4c47c89e1018e0fb40054065806a004c350806c801742042de851908ea002a02fc00d0221016e019802280b3005c02c815f0021015605a805480b3044497b841e80ab) (q (ReplayFast.packedGroup 4 0xb40fa80bb0b1a00dc931800b004a005a005ccd706423adc34686990d3e3ae475a8eb1004600c400580b5016201ec1a6802b002a059a016c1c7005900de1188237005b005c0168a691506063c041401b8032000e00d81110026005c0018af3149a22041ef8c81203a3ee44138ac514d232cc4e585f1039a2a0a007c0a3003a003c08240038006013200dc013002e320404080f10c5628bc5348af3149a08dc18c808b00360082001c0030091002e00180668013002400540358006016a012c003004900c60018146805f000c0ab401980060062009c003002500b6001911c803f000c00f402b80060472013c0090469008e00180bc803b00240594015869a0934340400f8012028409780f707f60fb40a24007801204da001c0170006043c0038649001a000c0078022800f010c001c003006a0254003801515f9000e0068002800f007423392db25ae001c120803500ba0332001c00302950076233801d0c3600bc7a8811880470054037401d80a2119c00e815b0045007601384670046002402a80ad08223d449648007003a4c0c0aa4027801200d401340298066015a011c0350d7d0056004802a802300cc3a3400580661d2a001c009010a005c01e82a900de002400b8035010a00f415480fd014a02ec008800311020014149806119c2) (ReplayFast.packedGroup 3 0x18487001a052c0008a4d0026000c243802f000a00240038433010a02bc0008331020e007c05d80891d6100260428034800f0004579400580260214053801d000a1e2400b80010006121c05a802f001e0132002cac50003005c0008003090e00ba000c007008200cc050801d0002493c05f80050dd60954067802900220fbc2ed8026800b000401980a1017e000c243800700120072001c0030002052c0018017000e0104005924f000204447d183310c7a1b2446486030009002e00180010031000e001841f0036004c526800b14d200dc5798085002a2cfc0108347067e0b9200ac433010a02bc7e38a2e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30119 : (runProg 6 (evenMask 217) (s30119,get4 s30119 0) p30119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h60 h64 h72 h76 h79 h80 h84 h88 h98 h103
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30119 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1160,(R Z4710 u60 60),Z1160,Z1160⟩,⟨(R u98 Z1967 98),Z5718,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u84 Z2661 84),Z6864,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1360,(R (R Z4975 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u98 Z2180 98),Z6014,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R Z2836 u103 103),Z7047,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4111 u12 12) u60 60) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1496 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z6200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,(R Z7336 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z958 u20 20),Z4435,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z6524,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3266 64),Z7773,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1198 u88 88),(R (R Z4911 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,(R (R Z5793 u60 60) u103 103),Z2030,Z2030⟩,⟨(R u113 Z2713 113),Z6908,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3852,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1391,(R (R Z4991 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2221,Z6058,Z2221,Z2221⟩,⟨(R u64 Z2855 64),Z7089,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4167,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1528 93),(R Z5067 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6288,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3043,Z7492,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4503 u60 60),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1835,Z5498,Z1835,Z1835⟩,⟨Z2522,Z6620,Z2522,Z2522⟩,⟨Z3324,Z7833,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1267 29),(R (R (R Z4928 u12 12) u76 76) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2049 8),(R (R Z5835 u60 60) u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2770,Z6954,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z354 8),Z3887,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5007 u12 12) u76 76),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2241,Z6102,Z2241,Z2241⟩,⟨Z2893,Z7121,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),(R Z4227 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5191 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6430,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3098,Z7534,Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1082 93),Z4587,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1857 98),(R Z5539 u60 60),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6713,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,(R (R Z4959 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5968,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2786,Z7001,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),(R (R Z5024 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2279,Z6137,Z2279,Z2279⟩,⟨Z2975,Z7202,Z2975,Z2975⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4346,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5287 u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,(R Z6470 u88 88),Z2435,Z2435⟩,⟨(R u64 Z3171 64),(R Z7652 u88 88),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1121,(R Z4647 u103 103),Z1121,Z1121⟩,⟨(R Z1945 u34 34),(R Z5585 u60 60),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2612 113),Z6798,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1172,Z4719,Z1172,Z1172⟩,⟨Z1978,Z5739,Z1978,Z1978⟩,⟨Z2666,Z6884,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z260 8),Z3797,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1370,(R (R Z4979 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨Z2840,Z7059,Z2840,Z2840⟩⟩,⟨⟨Z512,(R (R Z4119 u12 12) u76 76),Z512,Z512⟩,⟨Z1500,(R (R Z5045 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6244,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,Z7363,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z967 84),Z4451,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z5462,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2505 49),Z6576,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3273 64),Z7782,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u8 Z1204 8),(R (R Z4915 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2034 8),(R Z5804 u60 60),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),Z3857,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1396,(R (R Z4995 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2229,Z6070,Z2229,Z2229⟩,⟨(R u64 Z2860 64),(R Z7095 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4179 u60 60),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z5109,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),Z6370,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3048,(R Z7501 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1035 84),Z4527,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u98 Z1845 98),(R Z5506 u60 60),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2527 49),Z6640,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R (R (R Z4932 u12 12) u76 76) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,Z5853,Z2070,Z2070⟩,⟨Z2774,Z6964,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4051 u12 12) u76 76),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1443,(R (R Z5011 u12 12) u76 76),Z1443,Z1443⟩,⟨Z2247,Z6108,Z2247,Z2247⟩,⟨(R u113 Z2928 113),Z7143,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4243 u60 60) u79 79),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),(R Z5231 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z6440,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3102,Z7542,Z3102,Z3102⟩⟩,⟨⟨Z1096,Z4603,Z1096,Z1096⟩,⟨Z1861,(R Z5560 u103 103),Z1861,Z1861⟩,⟨(R u49 Z2578 49),Z6722,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z1343,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1343,Z1343⟩,⟨Z2152,(R Z5982 u88 88),Z2152,Z2152⟩,⟨Z2797,Z7006,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4087 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2290 u76 76),Z6144,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2983,(R Z7231 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z906 u20 20),Z4371,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u98 Z1750 98),(R (R Z5291 u79 79) u103 103),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2457 u16 16),(R Z6478 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),(R Z7658 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4663 u60 60),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1949 u34 34),(R Z5660 u60 60),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2616 113),(R Z6823 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1187,(R Z4727 u60 60),Z1187,Z1187⟩,⟨Z1987,(R Z5751 u60 60),Z1987,Z1987⟩,⟨Z2671,Z6892,Z2671,Z2671⟩⟩,⟨⟨Z267,Z3813,Z267,Z267⟩,⟨Z1380,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1380,Z1380⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨Z2846,Z7064,Z2846,Z2846⟩⟩,⟨⟨(R Z533 u12 12),Z4135,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z5049 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),(R Z6248 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3031,Z7373,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z972 84),Z4471,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5478 u60 60),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2510 113),Z6588,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3280 64),Z7798,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u8 Z1211 8),(R (R Z4919 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2039 8),(R Z5821 u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2750,Z6925,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z310 8),Z3873,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1408,(R (R (R Z4999 u12 12) u60 60) u76 76),Z1408,Z1408⟩,⟨Z2233,Z6076,Z2233,Z2233⟩,⟨Z2872,(R Z7110 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z694 u16 16),(R Z4195 u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1536 93),Z5142,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3080,(R Z7506 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1039 84),Z4539,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1849,Z5522,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z6660,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R (R Z4936 u12 12) u76 76) u79 79),Z1307,Z1307⟩,⟨(R (R Z2080 u72 72) u103 103),Z5868,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2778,(R Z6973 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4063 u12 12) u76 76),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u84 Z1450 84),(R (R Z5016 u12 12) u76 76),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6116,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2942,Z7150,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),Z4314,(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1592 93),(R Z5241 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),(R Z6451 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7559,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1108,Z4615,Z1108,Z1108⟩,⟨Z1871,(R Z5564 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6726,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3741,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1349,(R (R Z4967 u12 12) u76 76),Z1349,Z1349⟩,⟨(R Z2161 u34 34),Z5998,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2815,Z7011,Z2815,Z2815⟩⟩,⟨⟨Z478,(R (R Z4095 u12 12) u76 76),Z478,Z478⟩,⟨(R u93 Z1488 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2294 u76 76),Z6154,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2987,Z7285,Z2987,Z2987⟩⟩,⟨⟨(R u84 Z921 84),Z4395,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5302 u79 79),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2472,(R Z6486 u88 88),Z2472,Z2472⟩,⟨(R u64 Z3216 64),(R Z7673 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z1146,Z4679,Z1146,Z1146⟩,⟨Z1954,(R (R Z5684 u60 60) u103 103),Z1954,Z1954⟩,⟨(R Z2649 u60 60),Z6851,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R (R Z4907 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2000,(R Z5783 u60 60),Z2000,Z2000⟩,⟨Z2675,Z6896,Z2675,Z2675⟩⟩,⟨⟨Z291,Z3830,Z291,Z291⟩,⟨Z1385,(R (R Z4987 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2213,Z6050,Z2213,Z2213⟩,⟨(R u64 Z2851 64),Z7084,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4151,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1508 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6268,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,Z7386,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1018 84),Z4487,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1825,(R Z5487 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2515 113),Z6608,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7810,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3671,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u8 Z1221 8),(R (R (R Z4924 u12 12) u76 76) u79 79),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2044,(R Z5827 u103 103),Z2044,Z2044⟩,⟨Z2763,(R Z6947 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3880,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1412,(R (R Z5003 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨(R Z2889 u88 88),(R Z7114 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4211 u79 79),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1556 29),(R Z5180 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6416,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3088,(R Z7510 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u29 Z1044 29),Z4550,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1853,(R Z5529 u60 60),Z1853,Z1853⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6681,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R (R Z4955 u12 12) u76 76),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z5954,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,(R Z6977 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4070 u12 12) u76 76),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1462 u76 76),(R (R Z5020 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2271,(R Z6124 u88 88),Z2271,Z2271⟩,⟨(R Z2968 u60 60),Z7159,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4334,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5262 u79 79),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2398 45),(R Z6462 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7597,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1117,(R Z4631 u103 103),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5576,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z6741,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1356,Z1356⟩,⟨(R u98 Z2176 98),Z6006,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2822,Z7022,Z2822,Z2822⟩⟩,⟨⟨Z503,(R (R Z4106 u12 12) u76 76),Z503,Z503⟩,⟨(R u93 Z1492 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6184,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2991,Z7312,Z2991,Z2991⟩⟩,⟨⟨Z927,Z4415,Z927,Z927⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R Z2482 u128 128),Z6508,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3259 u128 128),Z7725,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1153,(R Z4698 u60 60),Z1153,Z1153⟩,⟨(R u98 Z1961 98),Z5701,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6858,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1167,(R Z4711 u60 60),Z1167,Z1167⟩,⟨(R u98 Z1968 98),Z5719,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u84 Z2663 84),Z6869,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z247,Z3793,Z247,Z247⟩,⟨Z1362,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1362,Z1362⟩,⟨(R u98 Z2182 98),Z6016,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R Z2837 u103 103),Z7054,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4114 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1497 93),(R (R Z5042 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6212,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R Z7340 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z959 u20 20),(R Z4439 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1791,Z5448,Z1791,Z1791⟩,⟨(R u49 Z2495 49),Z6528,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3267 64),Z7774,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1199 u88 88),(R (R Z4912 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,(R Z5799 u60 60),Z2031,Z2031⟩,⟨(R u113 Z2714 113),Z6911,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1393,(R (R Z4992 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2223,Z6066,Z2223,Z2223⟩,⟨(R u64 Z2857 64),Z7091,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5092,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6350,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,Z7493,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1029 84),Z4507,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1836,(R Z5503 u60 60),Z1836,Z1836⟩,⟨(R u49 Z2523 49),Z6624,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3325,Z7835,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3679,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z4929 u12 12) u76 76) u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2050 8),(R (R Z5836 u60 60) u103 103),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2771,Z6956,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z356 8),Z3888,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z5008 u12 12) u76 76),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2242,Z6104,Z2242,Z2242⟩,⟨(R u49 Z2895 49),Z7137,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4231 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5216 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),Z6432,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3099 u128 128),Z7539,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4591 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 Z1858 98),(R Z5548 u60 60),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2575,Z6715,Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R (R Z4960 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5974,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2787,Z7002,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4079 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1476 29),(R (R Z5025 u12 12) u76 76),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2280,Z6138,Z2280,Z2280⟩,⟨Z2976,(R Z7203 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4347,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5288 u79 79) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u64 Z2441 64),(R Z6472 u88 88),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3183,(R Z7653 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1127,Z4651,Z1127,Z1127⟩,⟨(R Z1946 u34 34),Z5592,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2613 113),(R Z6820 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1173,(R Z4722 u60 60),Z1173,Z1173⟩,⟨Z1982,Z5742,Z1982,Z1982⟩,⟨(R u84 Z2667 84),Z6885,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z261 8),Z3799,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1374,(R (R Z4980 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2197,Z6032,Z2197,Z2197⟩,⟨Z2841,Z7060,Z2841,Z2841⟩⟩,⟨⟨Z525,(R Z4123 u79 79),Z525,Z525⟩,⟨(R u29 Z1501 29),(R (R Z5046 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),(R Z6245 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z7364,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z968 84),Z4455,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z5464,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2506 113),Z6580,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3274 64),Z7785,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1205,(R (R Z4916 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2035,(R Z5811 u60 60),Z2035,Z2035⟩,⟨Z2734,(R Z6920 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1402,(R (R Z4996 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨Z2863,Z7100,Z2863,Z2863⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4183,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R Z5112 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),Z6372,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3049,(R Z7503 u88 88),Z3049,Z3049⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z4531,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u98 Z1846 98),(R Z5507 u60 60),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2529 49),Z6644,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z4933 u12 12) u76 76) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2073,(R Z5857 u60 60),Z2073,Z2073⟩,⟨Z2775,Z6965,Z2775,Z2775⟩⟩,⟨⟨(R u8 Z363 8),(R (R (R Z4054 u12 12) u76 76) u79 79),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u84 Z1444 84),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2253,Z6113,Z2253,Z2253⟩,⟨(R u113 Z2933 113),Z7145,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R Z4247 u79 79),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5232 u60 60) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z6444,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3103 u128 128),Z7543,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1101,Z4606,Z1101,Z1101⟩,⟨Z1862,(R Z5561 u103 103),Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z6723,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3430⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3737,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1344,(R (R Z4964 u12 12) u76 76),Z1344,Z1344⟩,⟨(R Z2157 u34 34),(R Z5984 u88 88),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2807,Z7007,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2291 u76 76),Z6146,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2984,(R Z7234 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z907 u20 20),Z4379,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u98 Z1751 98),(R Z5292 u79 79),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2466,(R Z6480 u88 88),Z2466,Z2466⟩,⟨(R Z3208 u128 128),(R Z7660 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z1143 u88 88),Z4667,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1950 u34 34),(R Z5664 u103 103),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2617 113),Z6848,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1190,Z4731,Z1190,Z1190⟩,⟨Z1996,(R Z5762 u103 103),Z1996,Z1996⟩,⟨(R u84 Z2672 84),Z6893,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z281,Z3818,Z281,Z281⟩,⟨Z1381,(R (R Z4984 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2210,Z6040,Z2210,Z2210⟩,⟨Z2847,Z7066,Z2847,Z2847⟩⟩,⟨⟨(R Z536 u12 12),Z4138,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1505 29),(R (R Z5050 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6252,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,Z7374,Z3032,Z3032⟩⟩,⟨⟨Z980,Z4475,Z980,Z980⟩,⟨Z1818,(R Z5482 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3284 64),Z7799,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u8 Z1215 8),(R (R Z4920 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2040 8),(R Z5823 u103 103),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2754,Z6929,Z2754,Z2754⟩⟩,⟨⟨Z320,Z3874,Z320,Z320⟩,⟨Z1409,(R (R Z5000 u12 12) u76 76),Z1409,Z1409⟩,⟨Z2234,Z6078,Z2234,Z2234⟩,⟨Z2878,(R Z7111 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R Z695 u16 16),(R Z4199 u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R Z6402 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3082,(R Z7507 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z4542 u60 60),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6668,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1309,(R (R Z4952 u12 12) u76 76),Z1309,Z1309⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5869 u60 60),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2779,(R Z6974 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4065 u12 12) u76 76),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1452,(R (R Z5017 u12 12) u76 76),Z1452,Z1452⟩,⟨(R (R Z2268 u12 12) u60 60),Z6118,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2946,Z7152,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4318,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1594 93),(R Z5252 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),(R Z6452 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7569 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1111,Z4619,Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z5565 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2589 49),Z6729,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3455⟩⟩,⟨⟨⟨Z194,Z3756,Z194,Z194⟩,⟨Z1353,(R (R Z4968 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u98 Z2164 98),Z6000,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2817,Z7014,Z2817,Z2817⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4099 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2988,Z7307,Z2988,Z2988⟩⟩,⟨⟨(R u84 Z922 84),Z4403,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5310 u60 60) u79 79),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u80 Z2474 80),(R Z6488 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3237,(R Z7674 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4683 u60 60),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u98 Z1956 98),(R Z5686 u103 103),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6854,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3585,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1195 u88 88),(R (R Z4908 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2001,(R Z5786 u60 60),Z2001,Z2001⟩,⟨(R u49 Z2682 49),Z6898,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z3843,Z292,Z292⟩,⟨Z1386,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1386,Z1386⟩,⟨Z2214,Z6052,Z2214,Z2214⟩,⟨Z2852,Z7086,Z2852,Z2852⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4155,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3037,Z7390,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1019 84),Z4491,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1826,Z5492,Z1826,Z1826⟩,⟨(R u113 Z2517 113),Z6610,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,Z7818,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3672,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1223 u20 20),(R (R (R Z4925 u12 12) u76 76) u79 79),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2045 8),(R (R Z5832 u60 60) u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2764,Z6950,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3881,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1413,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1413,Z1413⟩,⟨Z2238,Z6088,Z2238,Z2238⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7115 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4215 u79 79),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1557 29),Z5182,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6420,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3092,Z7514,Z3092,Z3092⟩⟩,⟨⟨(R u93 Z1070 93),Z4551,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u113 Z2555 113),Z6683,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1318,(R (R Z4956 u12 12) u76 76),Z1318,Z1318⟩,⟨(R u45 Z2096 45),Z5958,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2783,(R Z6979 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z4071 u12 12) u76 76),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u29 Z1469 29),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z6128,Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z7165,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4335,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5279 u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2409 109),(R Z6464 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3158,Z7605,Z3158,Z3158⟩⟩,⟨⟨Z1118,(R Z4635 u103 103),Z1118,Z1118⟩,⟨(R (R Z1920 u97 97) u103 103),Z5580,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),Z6744,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R (R Z4972 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u98 Z2177 98),Z6008,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2828,Z7024,Z2828,Z2828⟩⟩,⟨⟨Z504,(R (R Z4107 u12 12) u76 76),Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),(R Z6186 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2993,(R Z7320 u88 88),Z2993,Z2993⟩⟩,⟨⟨Z934,Z4418,Z934,Z934⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3260 u128 128),Z7769,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1154,(R Z4699 u60 60),Z1154,Z1154⟩,⟨(R u98 Z1962 98),(R Z5705 u60 60),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6859,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1169,Z4715,Z1169,Z1169⟩,⟨(R u98 Z1969 98),(R Z5722 u60 60),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u84 Z2664 84),Z6872,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u8 Z249 8),Z3794,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1368,(R (R Z4977 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2185,Z6020,Z2185,Z2185⟩,⟨(R Z2838 u103 103),(R Z7056 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z510,(R (R Z4115 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1498 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6224,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,(R Z7341 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z960 u20 20),Z4443,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u49 Z2500 49),Z6570,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u64 Z3268 64),Z7776,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1200,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1200,Z1200⟩,⟨Z2032,Z5800,Z2032,Z2032⟩,⟨(R u113 Z2719 113),Z6913,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3855,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1394,(R (R Z4993 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2224,Z6068,Z2224,Z2224⟩,⟨(R u64 Z2858 64),Z7092,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4175,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1530 93),Z5096,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),(R Z6354 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3046,Z7495,Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1030 84),Z4519,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6632,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,Z7844,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4930 u12 12) u76 76) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2067,(R Z5837 u103 103),Z2067,Z2067⟩,⟨Z2772,(R Z6959 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z357 8),Z3889,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1440,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1440,Z1440⟩,⟨Z2243,Z6106,Z2243,Z2243⟩,⟨(R u113 Z2921 113),Z7138,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4235 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5229 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6434,Z2382,Z2382⟩,⟨(R Z3100 u128 128),Z7540,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1091,Z4595,Z1091,Z1091⟩,⟨(R u98 Z1859 98),Z5552,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2576 49),Z6718,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1330,(R (R Z4961 u12 12) u76 76),Z1330,Z1330⟩,⟨(R Z2133 u97 97),Z5978,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2795,Z7003,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4082 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),(R (R (R Z5026 u12 12) u60 60) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2282,Z6140,Z2282,Z2282⟩,⟨Z2978,Z7207,Z2978,Z2978⟩⟩,⟨⟨Z883,(R Z4358 u60 60),Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5289 u60 60) u79 79) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 Z2449 64),(R Z6474 u88 88),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R Z3205 u128 128),(R Z7654 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1131,Z4655,Z1131,Z1131⟩,⟨(R Z1947 u34 34),(R Z5605 u60 60),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2614 113),(R Z6821 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1174,(R Z4723 u60 60),Z1174,Z1174⟩,⟨Z1983,(R Z5747 u60 60),Z1983,Z1983⟩,⟨(R u84 Z2669 84),Z6887,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u8 Z262 8),Z3800,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1376,(R (R Z4981 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2198,Z6034,Z2198,Z2198⟩,⟨(R u64 Z2842 64),Z7061,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z528,Z4130,Z528,Z528⟩,⟨(R u29 Z1502 29),(R (R Z5047 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),(R Z6246 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,Z7370,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z969 84),(R Z4458 u60 60),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5465 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2507 113),Z6582,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3278 64),Z7789,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1209 8),(R (R Z4917 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2037 8),(R Z5815 u60 60),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2748,Z6923,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z308 8),Z3866,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1406,(R (R Z4997 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2231,Z6073,Z2231,Z2231⟩,⟨Z2867,(R Z7107 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z671,Z4187,Z671,Z671⟩,⟨(R u93 Z1534 93),Z5121,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6382,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3050,(R Z7504 u88 88),Z3050,Z3050⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4535,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u98 Z1847 98),Z5508,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2531 49),Z6648,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5859,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2776,Z6966,Z2776,Z2776⟩⟩,⟨⟨(R u8 Z365 8),(R (R (R Z4055 u12 12) u76 76) u79 79),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1446,(R (R Z5014 u12 12) u76 76),Z1446,Z1446⟩,⟨(R (R Z2265 u12 12) u60 60),Z6114,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),Z7146,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z4250 u79 79),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),(R Z5233 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),(R Z6449 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3104 u128 128),Z7544,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1106,Z4607,Z1106,Z1106⟩,⟨Z1864,(R Z5562 u103 103),Z1864,Z1864⟩,⟨(R u49 Z2586 49),Z6724,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3738,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1347,(R (R Z4965 u12 12) u76 76),Z1347,Z1347⟩,⟨(R Z2158 u34 34),Z5994,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2809,Z7009,Z2809,Z2809⟩⟩,⟨⟨Z455,(R (R (R Z4091 u12 12) u76 76) u103 103),Z455,Z455⟩,⟨(R u93 Z1486 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2292 u76 76),Z6148,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2985,Z7257,Z2985,Z2985⟩⟩,⟨⟨Z908,Z4383,Z908,Z908⟩,⟨(R u98 Z1755 98),(R Z5299 u79 79),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u80 Z2468 80),(R Z6482 u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3209,(R Z7667 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z1144 u88 88),Z4671,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u98 Z1951 98),Z5671,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2626,Z6849,Z2626,Z2626⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1191,(R (R (R Z4904 u12 12) u76 76) u79 79),Z1191,Z1191⟩,⟨Z1998,(R Z5766 u103 103),Z1998,Z1998⟩,⟨(R u84 Z2673 84),Z6894,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨Z1383,(R (R Z4985 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2211,Z6046,Z2211,Z2211⟩,⟨(R u64 Z2849 64),Z7082,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4143,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6260,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,Z7375,Z3033,Z3033⟩⟩,⟨⟨Z988,Z4479,Z988,Z988⟩,⟨Z1823,(R (R Z5485 u60 60) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z6596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R Z3285 u60 60) 64),Z7801,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3649,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1216,(R (R (R Z4922 u12 12) u76 76) u79 79),Z1216,Z1216⟩,⟨Z2042,(R Z5824 u103 103),Z2042,Z2042⟩,⟨Z2757,Z6930,Z2757,Z2757⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3875,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1410,(R (R Z5001 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨(R Z2887 u128 128),(R Z7112 u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z696,(R Z4203 u79 79),Z696,Z696⟩,⟨(R u29 Z1554 29),(R Z5166 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),(R Z6404 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3086,(R Z7508 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z4543 u60 60),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1310,(R (R Z4953 u12 12) u76 76),Z1310,Z1310⟩,⟨(R Z2082 u72 72),(R Z5870 u60 60),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2780,(R Z6975 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4066 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u84 Z1454 84),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2269,Z6120,Z2269,Z2269⟩,⟨Z2953,Z7154,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4319,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1606,(R (R Z5255 u60 60) u79 79),Z1606,Z1606⟩,⟨(R u45 Z2396 45),(R Z6458 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7570 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1114,(R Z4623 u103 103),Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5573,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2590 49),(R Z6736 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3456⟩⟩,⟨⟨⟨Z218,Z3758,Z218,Z218⟩,⟨Z1354,(R (R Z4969 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u98 Z2170 98),Z6002,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2818,Z7016,Z2818,Z2818⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4103 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1490 93),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R Z7308 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z923 84),Z4406,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z5311 u60 60) u79 79),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u80 Z2476 80),Z6500,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3254,(R Z7678 u88 88),Z3254,Z3254⟩⟩,⟨⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R u98 Z1957 98),(R Z5695 u60 60),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2651 u20 20),Z6856,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R Z1196 u88 88),(R (R Z4909 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2002,(R Z5787 u60 60),Z2002,Z2002⟩,⟨Z2705,Z6901,Z2705,Z2705⟩⟩,⟨⟨Z293,Z3847,Z293,Z293⟩,⟨Z1388,(R (R Z4989 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2215,(R Z6054 u88 88),Z2215,Z2215⟩,⟨Z2853,Z7087,Z2853,Z2853⟩⟩,⟨⟨(R Z562 u76 76),(R Z4159 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),(R (R (R Z5055 u12 12) u60 60) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6280,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,(R Z7489 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1023 84),Z4495,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1827,Z5495,Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z6612,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3319,Z7821,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨Z1254,(R (R (R Z4926 u12 12) u76 76) u79 79),Z1254,Z1254⟩,⟨(R u8 Z2046 8),(R Z5833 u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2768,Z6951,Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3884,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1414,(R (R Z5005 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2239,Z6092,Z2239,Z2239⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7116 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z722,(R Z4219 u79 79),Z722,Z722⟩,⟨(R u29 Z1564 29),(R Z5187 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6424,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3093,Z7531,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4559 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1855 98),Z5536,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6692,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R (R Z4957 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2110 109),Z5960,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2784,Z6983,Z2784,Z2784⟩⟩,⟨⟨Z406,(R (R Z4074 u12 12) u76 76),Z406,Z406⟩,⟨(R u29 Z1470 29),(R (R Z5022 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2274,Z6134,Z2274,Z2274⟩,⟨(R Z2972 u60 60),(R Z7176 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4338 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),(R (R Z5282 u60 60) u79 79),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2411 109),(R Z6466 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3169 64),Z7625,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1119,(R (R Z4639 u60 60) u103 103),Z1119,Z1119⟩,⟨Z1924,(R Z5581 u60 60),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z6771,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,(R (R Z4973 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2178,Z6010,Z2178,Z2178⟩,⟨Z2831,Z7029,Z2831,Z2831⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4109 u12 12) u60 60) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1494 93),(R (R (R Z5039 u12 12) u60 60) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R Z6188 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2994,(R Z7334 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z936,Z4422,Z936,Z936⟩,⟨Z1786,Z5434,Z1786,Z1786⟩,⟨(R u49 Z2491 49),Z6516,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3261 u128 128),Z7770,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1155,Z4703,Z1155,Z1155⟩,⟨(R u98 Z1963 98),(R Z5706 u60 60),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2659,Z6861,Z2659,Z2659⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1170,Z4718,Z1170,Z1170⟩,⟨Z1974,(R Z5726 u103 103),Z1974,Z1974⟩,⟨Z2665,Z6876,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z251 8),Z3795,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1369,(R (R Z4978 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z7057,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4118 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z5044 u12 12) u60 60) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6228,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3023 u60 60),Z7362,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z962,Z4447,Z962,Z962⟩,⟨Z1811,Z5460,Z1811,Z1811⟩,⟨(R u49 Z2502 49),Z6572,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u64 Z3272 64),Z7777,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1203,(R (R Z4914 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2033,Z5801,Z2033,Z2033⟩,⟨(R u113 Z2720 113),Z6918,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,Z3856,Z298,Z298⟩,⟨Z1395,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1395,Z1395⟩,⟨Z2225,Z6069,Z2225,Z2225⟩,⟨Z2859,Z7093,Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4178 u60 60),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5099 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),(R Z6356 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3047,Z7498,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4523 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1838,Z5505,Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6636,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3335,Z7846,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3682,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4931 u12 12) u76 76) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2068,Z5852,Z2068,Z2068⟩,⟨Z2773,Z6962,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4050 u12 12) u76 76),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u84 Z1441 84),(R (R Z5010 u12 12) u76 76),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2244,Z6107,Z2244,Z2244⟩,⟨(R u113 Z2927 113),Z7140,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z750,(R Z4239 u79 79),Z750,Z750⟩,⟨(R u29 Z1569 29),(R Z5230 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),Z6436,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3101 u128 128),Z7541,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1095,Z4599,Z1095,Z1095⟩,⟨(R u98 Z1860 98),Z5558,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2577 49),(R Z6719 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3422⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨Z1335,(R (R Z4962 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2136,Z5980,Z2136,Z2136⟩,⟨Z2796,Z7004,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4083 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R (R Z5027 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2285,Z6142,Z2285,Z2285⟩,⟨Z2979,(R Z7229 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z905 u20 20),Z4367,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u98 Z1749 98),(R (R Z5290 u79 79) u103 103),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u64 Z2452 64),(R Z6476 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3206 u128 128),(R Z7657 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1140,Z4659,Z1140,Z1140⟩,⟨Z1948,(R Z5626 u103 103),Z1948,Z1948⟩,⟨(R u113 Z2615 113),(R Z6822 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z4726 u60 60),Z1186,Z1186⟩,⟨Z1984,(R Z5750 u60 60),Z1984,Z1984⟩,⟨(R u84 Z2670 84),(R Z6889 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u8 Z263 8),Z3808,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1377,(R (R Z4982 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2199,Z6036,Z2199,Z2199⟩,⟨(R u64 Z2845 64),Z7063,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z531,Z4131,Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R Z6247 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3030,Z7371,Z3030,Z3030⟩⟩,⟨⟨(R u84 Z971 84),Z4467,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1815 u97 97),(R Z5470 u60 60),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3279 64),Z7797,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3620,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1210,(R (R (R Z4918 u12 12) u60 60) u76 76),Z1210,Z1210⟩,⟨Z2038,(R Z5817 u103 103),Z2038,Z2038⟩,⟨Z2749,Z6924,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z309 8),Z3868,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1407,(R (R Z4998 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2232,Z6074,Z2232,Z2232⟩,⟨Z2869,(R Z7109 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R Z693 u16 16),(R Z4194 u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1535 93),Z5132,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6384,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3051,(R Z7505 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),Z4538,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u98 Z1848 98),Z5521,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2549 113),Z6654,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R (R (R Z4935 u12 12) u76 76) u79 79),Z1304,Z1304⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5861 u60 60),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2777,(R Z6971 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4062 u12 12) u76 76),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u84 Z1448 84),(R (R Z5015 u12 12) u76 76),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6115,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),Z7148,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4251 u79 79),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5234 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),(R Z6450 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7553,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1107,(R Z4611 u60 60),Z1107,Z1107⟩,⟨Z1869,(R (R Z5563 u60 60) u103 103),Z1869,Z1869⟩,⟨(R u49 Z2587 49),Z6725,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3739,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1348,(R (R Z4966 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2159,Z5996,Z2159,Z2159⟩,⟨Z2810,Z7010,Z2810,Z2810⟩⟩,⟨⟨Z459,(R (R Z4094 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1487 93),(R (R (R Z5031 u12 12) u76 76) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2293 u76 76),Z6150,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2986,Z7265,Z2986,Z2986⟩⟩,⟨⟨(R u84 Z920 84),(R Z4391 u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R Z5300 u60 60) u79 79),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u80 Z2470 80),(R Z6484 u88 88),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3211,(R Z7671 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z1145 u88 88),Z4675,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1953,(R Z5681 u103 103),Z1953,Z1953⟩,⟨Z2628,Z6850,Z2628,Z2628⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1192,(R (R Z4906 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1999,(R Z5767 u103 103),Z1999,Z1999⟩,⟨(R u84 Z2674 84),Z6895,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,⟨Z1384,(R (R Z4986 u12 12) u76 76),Z1384,Z1384⟩,⟨Z2212,Z6048,Z2212,Z2212⟩,⟨Z2850,(R Z7083 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4147,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),(R (R Z5052 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6264,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,Z7377,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4483 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1824,(R Z5486 u103 103),Z1824,Z1824⟩,⟨(R u113 Z2514 113),Z6604,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R Z3286 u60 60) 64),Z7806,(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u8 Z1217 8),(R (R (R Z4923 u12 12) u76 76) u79 79),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2043 8),(R (R Z5825 u60 60) u103 103),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2762,Z6946,Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3879,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1411,(R (R Z5002 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2236,Z6082,Z2236,Z2236⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7113 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4207 u79 79),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1555 29),(R (R Z5169 u60 60) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6408,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3087,(R Z7509 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z1042,Z4547,Z1042,Z1042⟩,⟨Z1852,Z5528,Z1852,Z1852⟩,⟨(R u113 Z2553 113),Z6680,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3366⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1315,(R (R Z4954 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2083,(R Z5872 u60 60),Z2083,Z2083⟩,⟨Z2781,(R Z6976 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4067 u12 12) u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u84 Z1457 84),(R (R Z5019 u12 12) u76 76),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2270,(R Z6122 u88 88),Z2270,Z2270⟩,⟨Z2965,Z7156,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4330,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),(R Z5256 u79 79),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2397 45),(R Z6460 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7571 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1116,(R Z4627 u103 103),Z1116,Z1116⟩,⟨(R u109 Z1905 109),(R Z5574 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z6740,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R (R Z4970 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u98 Z2171 98),Z6004,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z2820,Z7020,Z2820,Z2820⟩⟩,⟨⟨Z492,(R (R Z4105 u12 12) u76 76),Z492,Z492⟩,⟨(R u93 Z1491 93),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6172,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2990,Z7311,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z924 84),Z4407,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5420,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u80 Z2479 80),Z6504,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3258 u128 128),(R Z7680 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1149,Z4691,Z1149,Z1149⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R (R Z2652 u20 20) u60 60),Z6857,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1197 u88 88),(R (R Z4910 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,Z5788,Z2003,Z2003⟩,⟨(R u113 Z2708 113),(R Z6905 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3849,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1390,(R (R Z4990 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2218,(R Z6056 u88 88),Z2218,Z2218⟩,⟨(R u64 Z2854 64),Z7088,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4163,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1527 93),(R (R Z5056 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6284,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,Z7490,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1024 84),Z4499,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1828,(R Z5496 u60 60),Z1828,Z1828⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6616,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3320,Z7825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z4927 u12 12) u76 76) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2048 8),(R Z5834 u103 103),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2769,Z6953,Z2769,Z2769⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3885,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R Z5006 u12 12) u76 76),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2240,Z6096,Z2240,Z2240⟩,⟨(R (R Z2892 u88 88) u128 128),Z7120,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4223 u79 79) u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5190 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),Z6428,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3094,Z7533,Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1077 93),Z4583,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1856 98),Z5538,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2557 113),Z6704,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3725,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5966,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2785,Z6986,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4075 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R (R Z5023 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2276,Z6136,Z2276,Z2276⟩,⟨Z2973,Z7180,Z2973,Z2973⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4343,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5286 u79 79) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2420 109),(R Z6468 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3170 64),(R Z7635 u88 88),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z1120,(R Z4643 u103 103),Z1120,Z1120⟩,⟨Z1940,Z5583,Z1940,Z1940⟩,⟨(R u113 Z2605 113),(R Z6794 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,(R (R Z4974 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u98 Z2179 98),Z6012,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2834 u103 103),Z7039,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4110 u12 12) u60 60) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1495 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2996,(R Z7335 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R Z957 u20 20),Z4423,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1788,Z5437,Z1788,Z1788⟩,⟨(R u49 Z2492 49),Z6520,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3263,Z7772,Z3263,Z3263⟩⟩,⟨⟨Z1158,Z4707,Z1158,Z1158⟩,⟨Z1966,(R Z5714 u60 60),Z1966,Z1966⟩,⟨Z2660,Z6863,Z2660,Z2660⟩,Z3533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30119 ok30119)
