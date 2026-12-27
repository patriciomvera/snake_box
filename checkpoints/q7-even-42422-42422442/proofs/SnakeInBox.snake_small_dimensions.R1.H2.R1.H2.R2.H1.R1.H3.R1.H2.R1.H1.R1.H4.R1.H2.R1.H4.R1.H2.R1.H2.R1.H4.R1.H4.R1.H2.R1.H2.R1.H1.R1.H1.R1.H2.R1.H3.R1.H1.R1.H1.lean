import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 127550328864816) (lf 57349)) (node (lf 6510092319) (lf 2080894) (lf 6510092319) (lf 6510092319)) (node (lf 516123) (lf 1071941932995690510) (lf 516123) (lf 516123)) (node (lf 16980353237) (lf 1098953083654291464) (lf 16980353237) (lf 16980353237))) (node (node (lf 92919001325701) (lf 3522875) (lf 127550328864838) (lf 92919001325701)) (node (lf 31339370061833) (lf 7896026205547059920926) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362543153) (lf 91269867372582) (lf 4362543153) (lf 4362543153)) (node (lf 7047274567) (lf 78070023585806) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3162487) (lf 1220629) (lf 1220629)) (node (lf 91277957943850287122169894) (lf 7896161322331974303790) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153092) (lf 1130534361507938372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139654017663150) (lf 747680004737122326) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7896026205551422750854) (lf 95668786282536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424645268) (lf 738675560167014408) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 6051171642093026263048) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007731) (lf 1044925280483328036) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2483101701) (lf 3391763) (lf 1153055653616320560) (lf 2483101701)) (node (lf 95119098552453) (lf 9371729699350954491928) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056363) (lf 85222083837972) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 9003083039456151584776) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3260743) (lf 1153052355081388102) (lf 11476787339)) (node (lf 1044928033423917192) (lf 9297933724652820332584) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 55531042086981) (lf 1130537658029604902) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 1044913185855569934) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719405) (lf 116560447045686) (lf 3288719405) (lf 3288719405)) (node (lf 7449862215) (lf 138005084799046) (lf 7449862215) (lf 7449862215)) (node (lf 7986913395) (lf 9076680872263355498518) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410057) (lf 112161729380396) (lf 3825410057) (lf 3825410057)) (node (lf 135802102669491) (lf 1130533257969762312) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 9076473698983914684424) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445872513900345000124) (lf 9445804912619148918820) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221666949) (lf 3277089) (lf 1062950674377670712) (lf 13221666949)) (node (lf 10847144912192706764806) (lf 139648178307096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953559197) (lf 828747553654112278) (lf 12953559197) (lf 12953559197)) (node (lf 1594336947366314084) (lf 1062926485121531916) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112710479093893) (lf 3473751) (lf 9076861061328427384936) (lf 112710479093893)) (node (lf 24741897609229) (lf 7896161319033439420456) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839069255) (lf 138004547862576) (lf 5839069255) (lf 5839069255)) (node (lf 15772246187) (lf 81369766428692) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 1245208) (lf 1237015) (lf 1237015)) (node (lf 16308953267) (lf 9371954901322555981888) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1071984265065775208) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 9076870023447705403414) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253979) (lf 112162266251316) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 882790748511567884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8707610875103090622472) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 91265371258918) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 1044942872669519940) (lf 11208302727)) (node (lf 26940786663461) (lf 9297978754052024352796) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341879) (lf 747687708499165220) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 9003074034455920082956) (lf 7852564517) (lf 7852564517))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130303739076749) (lf 7896107278036934131756) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 1062950677531951160) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 1098959680724058132) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171548823) (lf 139648446742556) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322573477) (lf 138552827412566) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 1099009161364930670) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 90164651491364) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 1153059502712422412) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 828737104132898824) (lf 1810525) (lf 1810525)) (node (lf 141304291885280) (lf 1107986671322202160) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 135247849783344) (lf 155659)) (node (lf 6510092313) (lf 85772107743256) (lf 6510092313) (lf 6510092313)) (node (lf 1548467) (lf 1130538755930636302) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1062924286098604040) (lf 16980353181) (lf 16980353181))) (node (node (lf 756688309476966532) (lf 3473729) (lf 135247849783366) (lf 756688309476966532)) (node (lf 101716168335525) (lf 109961766567966) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788228421268288241712) (lf 882796796832153638) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798663) (lf 828740401459822606) (lf 7986798663) (lf 7986798663))) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384971407) (lf 9372080992216517935150) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124504285601103884) (lf 1130538759554515012) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8657952877) (lf 9445480645749396258838) (lf 8657952877) (lf 8657952877))) (node (node (lf 48929945346069) (lf 109962437656616) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638441930791) (lf 137997836484616) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038389123694614) (lf 639585919782993928) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 1044925280483475492) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575925) (lf 1130531059751780372) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 9445408582657800060940) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3457357) (lf 1071984262045827160) (lf 1155085)) (node (lf 1400875) (lf 7822203205952626606120) (lf 1400875) (lf 1400875)) (node (lf 11953940565910847266820) (lf 1153059504457252902) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 128108541542568) (lf 9445795893325266255886) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 99516071190661) (lf 85772107743256) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737416605737) (lf 139650191573046) (lf 35737416605737) (lf 35737416605737)) (node (lf 1504253957554880526) (lf 140754333728838) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16577880275) (lf 1062931982679851030) (lf 16577880275) (lf 16577880275))) (node (node (lf 84122774184073) (lf 139649520484396) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 1130537656016338952) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972287513) (lf 6789140484234552836104) (lf 48933972287513) (lf 48933972287513)) (node (lf 70927023792239) (lf 882796790993518630) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1153022668267257912) (lf 1006706695)) (node (lf 127005338443943) (lf 6641584557038233780252) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091061) (lf 137998776188950) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 8560117989505461846028) (lf 1925351) (lf 1925351))) (node (node (lf 918820095354028164) (lf 3277145) (lf 9003083094431732973676) (lf 918820095354028164)) (node (lf 33538393350157) (lf 138549740404776) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933166964805) (lf 138005084799024) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389500973) (lf 1107966880112836628) (lf 8389500973) (lf 8389500973))) (node (node (lf 30238650327059) (lf 92369446043676) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864371) (lf 117661166649416) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089988771796639890) (lf 1108013062084804712) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 134705544077493) (lf 9445840933719586553878) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 139650057355316) (lf 1269907) (lf 1269907)) (node (lf 31339772813353) (lf 85221547114508) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056413) (lf 828737101985349640) (lf 2056413) (lf 2056413)) (node (lf 70927023841345) (lf 1098969576328708134) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 747680011046158471) (lf 3408183) (lf 1107993268392230980) (lf 747680011046158471)) (node (lf 31339370061863) (lf 112160655638556) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 828752501791981604) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 9445831921022773657612) (lf 15638241477) (lf 15638241477))) (node (node (lf 95668115988614) (lf 3211625) (lf 95668115988614) (lf 95668115988614)) (node (lf 1062952877763674252) (lf 7896161321232462676012) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 630859) (lf 1130537659237564472) (lf 630859) (lf 630859)) (node (lf 1957999) (lf 1098959680724205588) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 98966650126366) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (node (lf 990909030104334484) (lf 1153052356893474926) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323383) (lf 1071946878650023972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 105014031999119) (lf 139651399532616) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288703145) (lf 747682759824424974) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321693) (lf 9076626821371245559816) (lf 6510321693) (lf 6510321693)) (node (lf 141304157438144) (lf 1062957271447273520) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1153049056546455600) (lf 1204357)) (node (lf 29140078370853) (lf 7822176175558769311768) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564851) (lf 1130494775867523092) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 1152996279988191240) (lf 8523620447) (lf 8523620447))) (node (node (lf 900812294652502150) (lf 3195205) (lf 1099005860212703302) (lf 900812294652502150)) (node (lf 128105521160359) (lf 139648580960286) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 91269867700262) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 882783598196326414) (lf 16577798375) (lf 16577798375))) (node (node (lf 83418980840616371656237074) (lf 3416479) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 855780147877691534) (lf 112162266251316) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832738501) (lf 16845045830) (lf 14832738501) (lf 14832738501)) (node (lf 8657952817) (lf 1107967979624464406) (lf 8657952817) (lf 8657952817))) (node (node (lf 48929945346057) (lf 1376296) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 1130511267736879112) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 5534689829625983565832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658419772) (lf 1153011673150980132) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 101160975908920) (lf 9463472261)) (node (lf 1026919682631073957) (lf 9371810764144247308312) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4094074925) (lf 1130537656821645332) (lf 4094074925) (lf 4094074925)) (node (lf 6510321753) (lf 738667310608580620) (lf 6510321753) (lf 6510321753))) (node (node (lf 9887652997285959254020) (lf 3457359) (lf 1071986461069115480) (lf 9887652997285959254020)) (node (lf 15772000427) (lf 98967321215016) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 138001863180336) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108407095464) (lf 9445408587055846572052) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117108525670533) (lf 95667712540696) (lf 117108525670533) (lf 117108525670533)) (node (lf 11215908654132681343016) (lf 7896161332227578953792) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101173961) (lf 138004547862616) (lf 15101173961) (lf 15101173961)) (node (lf 2007157) (lf 1062931982679998486) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 116559910174766) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968418967) (lf 1153059502443986952) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210438565912) (lf 8707601867903835865096) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 115457138711704186097745982) (lf 1071947978161651750) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1543626759) (lf 3211559) (lf 9445804923614265196600) (lf 1543626759)) (node (lf 100617059360903) (lf 92369446043676) (lf 100617059360903) (lf 100617059360903)) (node (lf 9298023808193998979228) (lf 1130531059885998102) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1876069) (lf 8560172032700990390284) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3391835) (lf 9445840980998586548332) (lf 918828892453707908)) (node (lf 90673421238059478307651620) (lf 7527082324569524437036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 140754333728816) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639757) (lf 9002839851673342902292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864357) (lf 9298113888429124780108) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 1130534364192292972) (lf 48933972254741) (lf 48933972254741)) (node (lf 1103514964915290292) (lf 747687704002871332) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4093878285) (lf 138550679928886) (lf 4093878285) (lf 4093878285)) (node (lf 35737953542185) (lf 1062934733606715404) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1044909887320358920) (lf 2056415) (lf 2056415)) (node (lf 8658067553) (lf 9076861025044543668262) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9740205143286557491204) (lf 3277113) (lf 9076843027138708570180) (lf 9740205143286557491204)) (node (lf 57728185999399) (lf 6346436652957855711262) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292335) (lf 90170356072484) (lf 12819292335) (lf 12819292335)) (node (lf 15906676901) (lf 738668407435853838) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 26941189349415) (lf 7084369475098456277038) (lf 26941189349415) (lf 26941189349415)) (node (lf 614411) (lf 138001863196740) (lf 614411) (lf 614411)) (node (lf 909359) (lf 9003083046053221351444) (lf 909359) (lf 909359))) (node (node (lf 118208171532423) (lf 112160789856286) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702859460773) (lf 16845045787) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 1130538762775740532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050111280365750) (lf 828752496087728164) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 999903581552459926) (lf 138552156323916) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495992488) (lf 882790748645785614) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 8707745983091911983112) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 1153029265336860720) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 80273610948740) (lf 3260685) (lf 1099009158747635760) (lf 80273610948740)) (node (lf 10773348923201055662084) (lf 7527046284777389129752) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1466539) (lf 137998641790996) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 9076842994153359736840) (lf 6376054815) (lf 6376054815))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 1099008059235991622) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 7379472340983537303592) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441906360) (lf 1062940781927301158) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577781927) (lf 78071231725582) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 3539325) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 7822284278442500816950) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 138004547862598) (lf 130305886822541) (lf 130305886822541)) (node (lf 8657903665) (lf 9076626829067826954262) (lf 8657903665) (lf 8657903665))) (node (node (lf 5972893717) (lf 98967589650476) (lf 5972893717) (lf 5972893717)) (node (lf 93696104730989123407855654) (lf 137997836812296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 9002677715489687502856) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224719085) (lf 8781713118765142343716) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3359007) (lf 1098979471933358136) (lf 10000375941)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 8389107757) (lf 747682760361295894) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668572) (lf 882782497342357516) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 95118293049483) (lf 3424597) (lf 1108016358136594520) (lf 95118293049483)) (node (lf 1053937981860438154) (lf 109962437656616) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 954875284611965060) (lf 16845045808) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906726091) (lf 9002758786880050085908) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 109961363914776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12282405043) (lf 8265105220901695832128) (lf 12282405043) (lf 12282405043)) (node (lf 15034056904) (lf 135250333057112) (lf 15034056904) (lf 15034056904)) (node (lf 64328208916533) (lf 9076843001849941131286) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 101165338640520) (lf 139649654702126) (lf 101165338640520) (lf 101165338640520)) (node (lf 7010591510958326464662) (lf 738675560435449868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (node (lf 141304358887647) (lf 8560118003799113007142) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 1071964470836248644) (lf 4764917767)) (node (lf 1035923583082487942) (lf 7084333436405832597532) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 4362592287) (lf 1130537656955863062) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1044912086343942156) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154370575) (lf 3318163) (lf 3154370575) (lf 3154370575)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 138001057890360) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 9002893894868871446548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834835) (lf 116558702215196) (lf 100615582834835) (lf 100615582834835)) (node (lf 93091568025198314593337364) (lf 123159530176596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762089264516544363790356) (lf 1108015261108060268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975162455) (lf 9076545771971115532324) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 846763051944411276) (lf 116561118134336) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11511056563710617518104) (lf 1130537656284774412) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728667) (lf 1107960283043069960) (lf 1728667) (lf 1728667)) (node (lf 141304359002337) (lf 101159767834672) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9740205152083657170948) (lf 3391803) (lf 9076861041537218084932) (lf 9740205152083657170948)) (node (lf 57727649128485) (lf 7895963155152276619294) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325167) (lf 1071946881670430756) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041038983332) (lf 747675606690611214) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 61026184060943) (lf 7379562416274619760686) (lf 61026184060943) (lf 61026184060943)) (node (lf 128656552321162) (lf 1130531062973005892) (lf 128656552321162) (lf 128656552321162)) (node (lf 140203773452463) (lf 738672806958759958) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 1294366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759972) (lf 698136016694919176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1153059509825962102) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372058511608756486326) (lf 882795692824231972) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 4362330141) (lf 139652204838996) (lf 4362330141) (lf 4362330141)) (node (lf 499763) (lf 85221681332238) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 9445615746041636225032) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 130849266253872) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 129749620555824) (lf 155653)) (node (lf 4362313753) (lf 139654889193596) (lf 4362313753) (lf 4362313753)) (node (lf 417835) (lf 1071934784895041550) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 1107960283043250184) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370117) (lf 3350935) (lf 129749620555846) (lf 110511187370117)) (node (lf 57728186064937) (lf 100066161770526) (lf 57728186064937) (lf 57728186064937)) (node (lf 70922862534705) (lf 137999849750566) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274535) (lf 78071231545358) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944596496403) (lf 3252619) (lf 15944596496403) (lf 15944596496403)) (node (lf 91277957943850287122169870) (lf 116559910174766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052438445024641036) (lf 1098986071620747332) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139654017630382) (lf 747680006213517334) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1253401) (lf 98967321215016) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 747682759421771784) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 6124958618387998687240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007723) (lf 1062939679261245476) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630585349) (lf 3424531) (lf 1153056753127964720) (lf 4630585349)) (node (lf 125905692598437) (lf 98966247473176) (lf 125905692598437) (lf 125905692598437)) (node (lf 2056347) (lf 137998641971220) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 9076870015751124008968) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624270987) (lf 3293511) (lf 1108019656671526982) (lf 13624270987)) (node (lf 8560118005452542083208) (lf 6641611585233067819048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412128261) (lf 1107976778201088038) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108608430249) (lf 1071934784022446094) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 86321931657349) (lf 3473791) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416622121) (lf 117659958689846) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375923727) (lf 135250333057094) (lf 6375923727) (lf 6375923727)) (node (lf 16577896691) (lf 9445615753738217619478) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972893705) (lf 116559775957036) (lf 5972893705) (lf 5972893705)) (node (lf 105015777091751) (lf 1071941932593037320) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106505241) (lf 9445408580458776805384) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513899808129212) (lf 9076897052742051069988) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221798021) (lf 3178789) (lf 1071957873766629432) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 86871887822876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16980123837) (lf 1130504671606538262) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1071933684510490636) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3490135) (lf 9445795942803289505896) (lf 112711552835717)) (node (lf 33538393350181) (lf 116559507521576) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687899719) (lf 130852286480432) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234301610) (lf 1044916484390125588) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 30238650343447) (lf 138548666662936) (lf 30238650343447) (lf 30238650343447)) (node (lf 1089971177462849682) (lf 138551351017536) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14295916691) (lf 1130534363923857512) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 9445804904922567524374) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 221203) (lf 116560312827956) (lf 221203) (lf 221203)) (node (lf 9076653868811560468630) (lf 1130511268005314572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 9002758780282980319240) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105473) (lf 1044926379994955814) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3244337) (lf 1062957271447437380) (lf 10134610055)) (node (lf 31338833174565) (lf 7379562406379015110684) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228243487) (lf 1130494776941264932) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 9076861010750892507148) (lf 6778560549) (lf 6778560549))) (node (node (lf 86871016292486) (lf 3162467) (lf 86871016292486) (lf 86871016292486)) (node (lf 846771849111306380) (lf 7822338316140471222316) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15638012041) (lf 1130533261190987832) (lf 15638012041) (lf 15638012041)) (node (lf 1135037413930401964) (lf 1107966880113016852) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834823) (lf 92369580261406) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573461) (lf 138553498501216) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1130537662861443182) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 90165859450916) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 698139315632504846) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (node (lf 141304291885248) (lf 107756837699632) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 1161938600137375748) (lf 3227913) (lf 140746079010864) (lf 1161938600137375748)) (node (lf 1297071879068287000) (lf 6198817661073102192664) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1548459) (lf 698140415546802196) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1071931485487562760) (lf 1826911) (lf 1826911))) (node (node (lf 900803497552822404) (lf 3522881) (lf 140746079010886) (lf 900803497552822404)) (node (lf 92919941079177) (lf 116558836432926) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744825) (lf 1130511269750145062) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798631) (lf 8560117990604973473806) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758980293) (lf 1153029267149291588) (lf 13758980293) (lf 13758980293)) (node (lf 7449976881) (lf 82468070096918) (lf 7449976881) (lf 7449976881))) (node (node (lf 1677910025) (lf 112161460944936) (lf 1677910025) (lf 1677910025)) (node (lf 31339772698647) (lf 828747552714588168) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 8559928836122088685576) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056427) (lf 1062939679261392932) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 8707746009480191049784) (lf 2483200005)) (node (lf 125906229502117) (lf 7896071238244798824472) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575917) (lf 1062934734143586324) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 738667307924226060) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143932939) (lf 3490125) (lf 1099005860212703320) (lf 42333143932939)) (node (lf 3154485291) (lf 9371729708147047514152) (lf 3154485291) (lf 3154485291)) (node (lf 11953940565911115702276) (lf 101165472088112) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1049465172316979368) (lf 9003083042754686468110) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108257235077) (lf 86871619387416) (lf 117108257235077) (lf 117108257235077)) (node (lf 3288703017) (lf 109964048269376) (lf 3288703017) (lf 3288703017)) (node (lf 1504262753647902734) (lf 127553751547992) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16577880243) (lf 1098960780235685910) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 100067235512366) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669463) (lf 1107970729612066824) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287234073) (lf 7231862342004387381256) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186634747998) (lf 91264163119142) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 8707908139066776682552) (lf 1543577607)) (node (lf 100616656707719) (lf 6715371533333206204444) (lf 100616656707719) (lf 100616656707719)) (node (lf 12684992669) (lf 85222218203158) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 8707691942095406694412) (lf 1990887) (lf 1990887))) (node (node (lf 918828891447050372) (lf 3293529) (lf 9076870070726705397868) (lf 918828891447050372)) (node (lf 59926672416781) (lf 139649252048936) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 135250333057072) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 828743699994705940) (lf 7315497005) (lf 7315497005))) (node (node (lf 47830836371475) (lf 94568469331996) (lf 47830836371475) (lf 47830836371475)) (node (lf 29140480991253) (lf 123158724870216) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1130538761970434152) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 747687701318516772) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269899) (lf 105565330604086) (lf 1269899) (lf 1269899)) (node (lf 31339772813337) (lf 137998105247756) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 882780298319101960) (lf 1810587) (lf 1810587)) (node (lf 8658083937) (lf 1107976775717666854) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1153029265337024580) (lf 1122313)) (node (lf 26940786663433) (lf 116558702215196) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 882795697320525860) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 675618014128947214) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206178758790) (lf 3260777) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7181279307) (lf 1130538758749208632) (lf 7181279307) (lf 7181279307)) (node (lf 909415) (lf 1153002877057957908) (lf 909415) (lf 909415))) (node (node (lf 118208171532435) (lf 100066161770526) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 85221547401228) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364884) (lf 1153059509289091182) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310192311) (lf 1098968476816900132) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122606218043535) (lf 116561923440716) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703129) (lf 1130494775464869902) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 882780298453483528) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1071964470836232240) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3457291) (lf 1071986461069115440) (lf 1138823)) (node (lf 55528894341157) (lf 92369177608216) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564843) (lf 81367081902100) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 8707908112678497615880) (lf 6510338079) (lf 6510338079))) (node (node (lf 900812294652502148) (lf 3227973) (lf 1108013059601662022) (lf 900812294652502148)) (node (lf 128104447402121) (lf 9372080983420424912926) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151800) (lf 137999850078246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 8560172033800502018062) (lf 15638257831) (lf 15638257831))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071961176664260774) (lf 117659824472116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906480325) (lf 127553751547974) (lf 15906480325) (lf 15906480325)) (node (lf 8657936489) (lf 1153003976569258006) (lf 8657936489) (lf 8657936489))) (node (node (lf 48932092846103) (lf 138549740404776) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638307581975) (lf 85221278531592) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254360342678) (lf 6789068426640514777096) (lf 135254360342678) (lf 135254360342678)) (node (lf 114852675792889672658288700) (lf 8707908128071660404772) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 1044936275599605816) (lf 10000343173)) (node (lf 1026915284316102788) (lf 7822320290746845429784) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4094074909) (lf 1130538756333289492) (lf 4094074909) (lf 4094074909)) (node (lf 12987084341976450695256) (lf 747674507178983436) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9887797112474035109892) (lf 3490127) (lf 1099008059235991640) (lf 9887797112474035109892)) (node (lf 11745452171) (lf 7379517376979811090472) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 10402447408) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 738671705970737172) (lf 1925227) (lf 1925227))) (node (node (lf 117110136348821) (lf 98966247473176) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 1671368) (lf 130852286480472) (lf 1671368) (lf 1671368)) (node (lf 68727329415253) (lf 1071939182068957206) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 84122707067016) (lf 117659421818926) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642742935) (lf 698136016963354636) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 9002749773083725561864) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 1098969576328527910) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 107758045675588) (lf 2617368583)) (node (lf 127005875364007) (lf 7527046286976412385308) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564735) (lf 1062934734277804054) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 76971720097804) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3440987) (lf 9076897093423981297774) (lf 1171471)) (node (lf 90673421184014633310388236) (lf 7822230229749414133804) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 882806692436803640) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 882786895523250196) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64325255864341) (lf 139651667968076) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 1099008061853302892) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 8560036937906308562980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663780156267462668) (lf 139650191573046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953542169) (lf 1071941932861472780) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 1062924286098276360) (lf 1826971) (lf 1826971)) (node (lf 8658067521) (lf 9445795906519405789222) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740205152082650513412) (lf 3309881) (lf 9445777908613570691140) (lf 9740205152082650513412)) (node (lf 57727112241161) (lf 6420223629252828135454) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292319) (lf 1044925283906158628) (lf 12819292319) (lf 12819292319)) (node (lf 16443547845) (lf 6789140487533087719438) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (node (lf 34637904994343) (lf 7896026214343152943150) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772262603) (lf 107762542116932) (lf 15772262603) (lf 15772262603)) (node (lf 8523735143) (lf 9076870022348193775636) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782210711) (lf 116558836432926) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460757) (lf 129752774959212) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1153055655428358260) (lf 1761367) (lf 1761367)) (node (lf 1144050111280234678) (lf 8560118002699601379364) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 999903581552459918) (lf 139651667968076) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992472) (lf 1130511268139532302) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241755165) (lf 8781532959386884407304) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 5906153520) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1089541) (lf 3293453) (lf 1108016358136594480) (lf 1089541)) (node (lf 10773348927599102173188) (lf 7895981166252251250712) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1466523) (lf 1130504671472320532) (lf 1466523) (lf 1466523)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479))) (node (node (lf 9597722763) (lf 3162439) (lf 1108015258624950342) (lf 9597722763)) (node (lf 128105521160329) (lf 7527046293573482151976) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 1130533259983028262) (lf 1613893) (lf 1613893)) (node (lf 1108016365787996326) (lf 1044913185855422478) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 117108257235091) (lf 3359103) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 130852286480454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657395038999380072) (lf 9445561710542689075222) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 31337759285257) (lf 100067101294636) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 1044920334828765192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 7231799291609604079624) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719037) (lf 9076861023945032040484) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 1107986671322316856) (lf 11074117765)) (node (lf 30239724216359) (lf 116558433779736) (lf 30239724216359) (lf 30239724216359)) (node (lf 8389107741) (lf 1130494776001740822) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 76970511958028) (lf 843877) (lf 843877))) (node (node (lf 112710479093899) (lf 3359063) (lf 1108019656671527000) (lf 112710479093899)) (node (lf 1417261) (lf 9298059825442386935848) (lf 1417261) (lf 1417261)) (node (lf 1026932878649892996) (lf 127553751547952) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726059) (lf 828743699055116308) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 116558433779736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 138005219033176) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 9445777883324803252246) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165338624136) (lf 100067638165556) (lf 101165338624136) (lf 101165338624136)) (node (lf 9076653869361651925158) (lf 747682759690207244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 7231871349203642138632) (lf 761939) (lf 761939)) (node (lf 9445881521099734106334) (lf 8707691956389057855526) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 1098986069003124804) (lf 4765048839)) (node (lf 1035927981128999046) (lf 98966515908636) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8523358271) (lf 1130538756467507222) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1062926485121859596) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448981879698046982) (lf 3375457) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130303739125925) (lf 7527136367765052981292) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 138001058037816) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 9076680871163843870740) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1108015258960576620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 9445480653445977653284) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990878240020267148) (lf 117660629778496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11511056563710483300376) (lf 1107970729880502284) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 2056395) (lf 1152996279987863560) (lf 2056395) (lf 2056395)) (node (lf 141304359002305) (lf 101160975794224) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 92919001325703) (lf 3440955) (lf 9445795923012080205892) (lf 92919001325703)) (node (lf 31338833158153) (lf 92369580261406) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325151) (lf 1130534359360454692) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 747675608167006222) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3195253) (lf 14161207443) (lf 14161207443)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 1062957274601717828) (lf 1679437) (lf 1679437)) (node (lf 139654017663206) (lf 738672808166719510) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7896026205551489900690) (lf 138549069316126) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759956) (lf 698139315229851656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 630578717843881992) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 8560172045895129923620) (lf 2056315) (lf 2056315))) (node (node (lf 6509813789) (lf 1753174) (lf 6509813789) (lf 6509813789)) (node (lf 499755) (lf 1044920335231418382) (lf 499755) (lf 499755)) (node (lf 16980386013) (lf 74772696842248) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 134148203790384) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 130849266401328) (lf 90119)) (node (lf 6509797401) (lf 6198808653873847435288) (lf 6509797401) (lf 6509797401)) (node (lf 94905178124558540946620442) (lf 1130534357884059662) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 1152996279988043784) (lf 16980353229) (lf 16980353229))) (node (node (lf 110512261111941) (lf 3375425) (lf 130849266401350) (lf 110512261111941)) (node (lf 57727649128457) (lf 105563719991326) (lf 57727649128457) (lf 57727649128457)) (node (lf 8657575993) (lf 828753601303609382) (lf 8657575993) (lf 8657575993)) (node (lf 7449927751) (lf 1071934784022118414) (lf 7449927751) (lf 7449927751))) (node (node (lf 29139004497941) (lf 3277175) (lf 29139004497941) (lf 29139004497941)) (node (lf 96218744414351) (lf 9371909855430677545006) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 1130537660042870852) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1144045712696983726) (lf 747680007421476886) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910037) (lf 100066832859176) (lf 1677910037) (lf 1677910037)) (node (lf 31339772796967) (lf 1130494775062216712) (lf 31339772796967) (lf 31339772796967)) (node (lf 103366625961301253300994070) (lf 639585917098639368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072827) (lf 1098968476817080356) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1409392645) (lf 3490067) (lf 882806686732550200) (lf 1409392645)) (node (lf 99517145063557) (lf 7084369463003828371480) (lf 99517145063557) (lf 99517145063557)) (node (lf 9224227824150015983770) (lf 137998642118676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321375) (lf 675616914617319436) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624500363) (lf 3342663) (lf 1153056753127964742) (lf 13624500363)) (node (lf 1044936279962468488) (lf 6715398561528040243240) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 11953868503918762827780) (lf 1130538757541249062) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 128108474212521) (lf 9003056021156922195982) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516339658901) (lf 3506559) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719401) (lf 9371909859828724056118) (lf 3288719401) (lf 3288719401)) (node (lf 7449665551) (lf 138005219033158) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 82469278236694) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155865) (lf 1409068) (lf 5973155865) (lf 5973155865)) (node (lf 135802505339063) (lf 1130534357481406472) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332425) (lf 6125057697579801018376) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 9445840941416167948324) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 1098979471933505592) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 1130511268676403222) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1107962482066325516) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3178841) (lf 9445804950002544263272) (lf 112711552966797)) (node (lf 26941055082509) (lf 117659019165736) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858438) (lf 138004682096688) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941613) (lf 1071938082557001748) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 1099005862830047336) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 9076897045045469675542) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1286299) (lf 1474612) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 85221546967052) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 9076545756577952743432) (lf 1827037) (lf 1827037)) (node (lf 8658083965) (lf 1062940778772873254) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11208351879) (lf 3424565) (lf 1071964470836396100) (lf 11208351879)) (node (lf 22542605918217) (lf 105563585773596) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341871) (lf 90170355744804) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 9445795892225754628108) (lf 15906709733) (lf 15906709733))) (node (node (lf 95667109314694) (lf 3309923) (lf 95667109314694) (lf 95667109314694)) (node (lf 1062952877763674276) (lf 112161729380396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 127556839309448) (lf 1071957876786708536) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298226494919463764140) (lf 1044916484390453268) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879239) (lf 94568603549726) (lf 118207768879239) (lf 118207768879239)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 1108016360619688046) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 1044925280483147812) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2080563215) (lf 117661166649416) (lf 2080563215) (lf 2080563215)) (node (lf 106115288719513) (lf 698140415144149006) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124213952) (lf 107758045659184) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 1106053) (lf 3260681) (lf 1062977062656868400) (lf 1106053)) (node (lf 1297089473536032792) (lf 6420223625954293252120) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548443) (lf 738675560972320788) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1098953083654438920) (lf 6510338135) (lf 6510338135))) (node (node (lf 900812293645844612) (lf 3547567) (lf 1062977062656868422) (lf 900812293645844612)) (node (lf 128104447402149) (lf 117658348077086) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728441) (lf 91269867552806) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 8781478919489890746382) (lf 6912794663) (lf 6912794663))) (node (node (lf 83417800140907063963435012) (lf 3375485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980237) (lf 1153059506470518852) (lf 13758980237) (lf 13758980237)) (node (lf 8657952873) (lf 82469278056470) (lf 8657952873) (lf 8657952873))) (node (node (lf 5972893719) (lf 116559507521576) (lf 5972893719) (lf 5972893719)) (node (lf 65424767508519) (lf 1130504670667014152) (lf 65424767508519) (lf 65424767508519)) (node (lf 135254830145746) (lf 8707502788712033533960) (lf 135254830145746) (lf 135254830145746)) (node (lf 2072701) (lf 1071946878650351652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3211543) (lf 9002893914660080746552) (lf 4630683653)) (node (lf 125906229436549) (lf 8265006119719660945432) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575901) (lf 1071941933398343700) (lf 4362575901) (lf 4362575901)) (node (lf 1144037465621446814) (lf 6789140486433576091660) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 24740957888517) (lf 3359055) (lf 1108013059601662040) (lf 24740957888517)) (node (lf 11745468587) (lf 7379508369780556333096) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 138001057775664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1049465172316979368) (lf 9076870019049658892302) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136316053) (lf 92369177608216) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362477613) (lf 112163071557696) (lf 4362477613) (lf 4362477613)) (node (lf 1504262754990112782) (lf 138004279394392) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16309182643) (lf 1153003976569438230) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 105564793733166) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 1130538755527983112) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565960) (lf 738665110377365512) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 115457138711704186634747966) (lf 91265371078694) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 8781713129760258621496) (lf 2617319431)) (node (lf 127005875314855) (lf 7084306414808068325404) (lf 127005875314855) (lf 127005875314855)) (node (lf 16980091053) (lf 137998776336406) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 882782497476739084) (lf 1990891) (lf 1990891))) (node (node (lf 918828892453707914) (lf 3342681) (lf 9445804952201567518828) (lf 918828892453707914)) (node (lf 59926403915789) (lf 7084333445201925619756) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 138005219033136) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 828743701202665492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832446984211) (lf 95667980976156) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538930286629) (lf 138551887888456) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076869) (lf 1153059508886437992) (lf 51133264076869) (lf 51133264076869)) (node (lf 1135041812513980596) (lf 6789149506826970382372) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 1044920335097200652) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827027) (lf 74771488702472) (lf 1827027) (lf 1827027)) (node (lf 8658083905) (lf 1153012772662607910) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 40134926082057) (lf 3178809) (lf 8707908145663846449220) (lf 40134926082057)) (node (lf 57727649128487) (lf 138548935098396) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953575583) (lf 90170355925028) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 675618015336906766) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 1062952877763625100) (lf 117659287601196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5167996939) (lf 1153059505665212472) (lf 5167996939) (lf 5167996939)) (node (lf 1040495) (lf 9003056024455457079316) (lf 1040495) (lf 1040495))) (node (node (lf 118209782145171) (lf 105563719991326) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 137998641618964) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098995421161226388) (lf 1108019656671526939) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135805189939383) (lf 1107975676205858852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 855771350710796430) (lf 123158993305676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 85221681004558) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369941) (lf 882780299661443080) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1098986069003108400) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1108015258624950320) (lf 1204359)) (node (lf 10773132750418941878276) (lf 9371702677753190219800) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1564827) (lf 85222083657748) (lf 1564827) (lf 1564827)) (node (lf 778327) (lf 8781695088973470040072) (lf 778327) (lf 778327))) (node (node (lf 1138699) (lf 3260741) (lf 1153049056546455622) (lf 1138699)) (node (lf 101716168319113) (lf 6420241649148895789096) (lf 101716168319113) (lf 101716168319113)) (node (lf 140750441922748) (lf 1044926383417786406) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 8781532962685419290638) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840616371656237060) (lf 3473789) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1071952929991475342) (lf 138550545711156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 13758931085) (lf 138004279394374) (lf 13758931085) (lf 13758931085)) (node (lf 7315726385) (lf 828744799506333718) (lf 7315726385) (lf 7315726385))) (node (node (lf 1677893641) (lf 139649252048936) (lf 1677893641) (lf 1677893641)) (node (lf 65424633159703) (lf 137997836664840) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145686) (lf 7231790284410349322248) (lf 135254830145686) (lf 135254830145686)) (node (lf 114852675792889672121417788) (lf 8781695104366632828964) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 1062950674377523256) (lf 11074084997)) (node (lf 1026919682362613892) (lf 7896107267041817853976) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8389107765) (lf 1153059503249293332) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 747674508655378444) (lf 17248821471) (lf 17248821471))) (node (node (lf 9887797121270128132100) (lf 3539279) (lf 1108015258624950360) (lf 9887797121270128132100)) (node (lf 15772016811) (lf 100066832859176) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 16844898352) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 747678905225494548) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 100065759117336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 116561118134336) (lf 3691421747) (lf 3691421747)) (node (lf 1835212) (lf 138004682096728) (lf 1835212) (lf 1835212)) (node (lf 64329148440629) (lf 1107967979624792086) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 101165338640532) (lf 1425454) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802505322663) (lf 698139315498287116) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438467608) (lf 9076536749378697986056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304358953199) (lf 1153012772662280230) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764852231) (lf 3260711) (lf 1044942872669372484) (lf 4764852231)) (node (lf 819750800968704134) (lf 7895981168451274506268) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 4362592311) (lf 1071941933532561430) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1044912086343794700) (lf 7852597349) (lf 7852597349))) (node (node (lf 2080497675) (lf 3473755) (lf 9445840982098098176110) (lf 2080497675)) (node (lf 90673421238059478307651596) (lf 7896017206044386557996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 1130511270958104632) (lf 57730333745221) (lf 57730333745221)) (node (lf 130307900154029) (lf 882786896731209748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546404981246148614) (lf 109961632350236) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64324987297813) (lf 9372081008709192351820) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041811574325428) (lf 8707610890496253411364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 103914386137229) (lf 109964048269376) (lf 103914386137229) (lf 103914386137229)) (node (lf 94298575369917379513745432) (lf 1130534357749841932) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728715) (lf 1071931485487235080) (lf 1728715) (lf 1728715)) (node (lf 70926889394241) (lf 9003083055948826001446) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 79791760605869319544422404) (lf 3326265) (lf 8781713136357328388164) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 6715371534432717832222) (lf 31339370061861) (lf 31339370061861)) (node (lf 17114325175) (lf 1130531060825522212) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 738668408912248846) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3408241) (lf 12013707411) (lf 12013707411)) (node (lf 26941189316623) (lf 100067235512366) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 138001863344196) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 9445840932620074926100) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145159) (lf 117658348077086) (lf 118209782145159) (lf 118209782145159)) (node (lf 134702322458773) (lf 130852286586990) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106587207) (lf 1153059509691744372) (lf 48934106587207) (lf 48934106587207)) (node (lf 1112522164304265398) (lf 8707691955289546227748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 1736788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 833265998702641304) (lf 85221681184782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369885) (lf 9002893888271801679880) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 127550328717360) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 872488965) (lf 3162383) (lf 1153052355081388080) (lf 872488965)) (node (lf 10773348927599370608644) (lf 94568200896536) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 2056371) (lf 882790749048438804) (lf 2056371) (lf 2056371)) (node (lf 778271) (lf 8781713103371979554824) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3211591) (lf 1153051255569743942) (lf 11476770955)) (node (lf 828755251310133384) (lf 7822194198753371848744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 46734412161093) (lf 1071947981182058534) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1071934784022298638) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941189365801) (lf 9371810780636921724982) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449698375) (lf 138004682096710) (lf 7449698375) (lf 7449698375)) (node (lf 1657395038999380016) (lf 882787995034877974) (lf 1657395038999380016) (lf 1657395038999380016))) (node (node (lf 48929945329673) (lf 105564659515436) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957927) (lf 1130531058946473992) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 675614716802023432) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224653501) (lf 9445795905419894161444) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 1153022668267110456) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 117657945423896) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953559221) (lf 85222217875478) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 76971719917580) (lf 942181) (lf 942181))) (node (node (lf 112711552835723) (lf 3408215) (lf 1153056753127964760) (lf 112711552835723)) (node (lf 26941055131685) (lf 9371846801737359360040) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276696404100) (lf 138004279394352) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943819) (lf 882786895388868628) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 117657945423896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 140754333728856) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 9076861016248450646038) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1130494775330652172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 747672310840082440) (lf 761931) (lf 761931)) (node (lf 9445881521099733975230) (lf 882796791127900198) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 1107993268392083524) (lf 9597689991)) (node (lf 1035927981531652230) (lf 7084369465202851627036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 4228309039) (lf 1153006726825377814) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 8707908114877520871436) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3408225) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 1044936279022436408) (lf 15638012101) (lf 15638012101)) (node (lf 1135037413930598604) (lf 81369766608916) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421443301511) (lf 1277980) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 1130538762238869612) (lf 134704470319301) (lf 134704470319301)) (node (lf 65427854778423) (lf 828752495148138532) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 990895282651873428) (lf 123158187999296) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719541) (lf 1130538755796418572) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 7231952413996934955016) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 1044936275599491120) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 110511187370119) (lf 3473723) (lf 9076870048736472842308) (lf 110511187370119)) (node (lf 57728185999397) (lf 7895990176750040891422) (lf 57728185999397) (lf 57728185999397)) (node (lf 9371810785588483047582) (lf 1107975678689460260) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449944167) (lf 8781397854696597929998) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161436819) (lf 3277173) (lf 14161436819) (lf 14161436819)) (node (lf 34637770711055) (lf 9371810776238875213870) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 1130533261996294212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 9076536757075279380502) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026202252887867526) (lf 139648580960286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002839869819446395028) (lf 1130484879457419272) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 8707493781512778776584) (lf 65426915254295) (lf 65426915254295)) (node (lf 1024123) (lf 9445615761434799013924) (lf 1024123) (lf 1024123))) (node (node (lf 4362330137) (lf 1835104) (lf 4362330137) (lf 4362330137)) (node (lf 516147) (lf 1130531059349127182) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1044909887320539144) (lf 15101304989) (lf 15101304989)) (node (lf 3416479) (lf 135247849635888) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 134148203937840) (lf 155655)) (node (lf 6510092317) (lf 7895909108658213191704) (lf 6510092317) (lf 6510092317)) (node (lf 1564861) (lf 1107970730014720014) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1044909887320686600) (lf 14832738461) (lf 14832738461))) (node (node (lf 110512261243017) (lf 3408193) (lf 134148203937862) (lf 110512261243017)) (node (lf 57728185999369) (lf 9371810767442782191646) (lf 57728185999369) (lf 57728185999369)) (node (lf 8657575985) (lf 1130504672680280102) (lf 8657575985) (lf 8657575985)) (node (lf 7449927719) (lf 1152999578522746894) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 131403384971431) (lf 139649654702126) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249124504285601153036) (lf 1107993270875504708) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976937) (lf 9076545764274534137878) (lf 7449976937) (lf 7449976937))) (node (node (lf 13745439023113) (lf 105564391079976) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772796951) (lf 85221278351368) (lf 31339772796951) (lf 31339772796951)) (node (lf 103367511432038939215151126) (lf 6789041405042750504968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089211) (lf 1107975676206039076) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 882806687940509752) (lf 2483134469)) (node (lf 125906229469349) (lf 100065759117336) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 1044920335634071572) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 675616915825278988) (lf 17114587351) (lf 17114587351))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 1062977062656868440) (lf 7453250302387237781643)) (node (lf 1044936279962452104) (lf 7527055300772736909352) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 11953940561512800755716) (lf 1153012774474874918) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108541542600) (lf 9076861011850404134926) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477615) (lf 138550679928886) (lf 4362477615) (lf 4362477615)) (node (lf 1504262754990112838) (lf 140747891277894) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16443662515) (lf 1044917583901933590) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 138550008840236) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107859607) (lf 1098963530357309448) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 738665108900970504) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089087) (lf 828753594659766310) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1107986671322464312) (lf 1105927)) (node (lf 96218610196615) (lf 6420223628153316507676) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685058205) (lf 85222218055702) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 828739301948194828) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3211609) (lf 9445831971600308535400) (lf 774704907278172292)) (node (lf 59926672416805) (lf 123156577386536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 134150821412912) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 1098959680723877908) (lf 8389501005) (lf 8389501005))) (node (node (lf 47832447000599) (lf 86871887822876) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638579237) (lf 116561655005256) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1130537662458789992) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 9445831926520331796502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 138550545711156) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 137998105100300) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 9445480638052814864392) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 1071947978161831974) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 1098986069003272260) (lf 11208417415)) (node (lf 57727112241189) (lf 109961632350236) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341855) (lf 137999715532836) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 9076870017950147264524) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988618) (lf 3178857) (lf 95668115988618) (lf 95668115988618)) (node (lf 1062944631225090188) (lf 9298077842039919706156) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 1130534360702631992) (lf 1663051) (lf 1663051)) (node (lf 1135037413527748780) (lf 1071938082557329428) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782161559) (lf 95668115193886) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447573) (lf 9372081019704308629600) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 1130538762373087342) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 1062939679261065252) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 86441664369572064459407374) (lf 1638472) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 738675560569667598) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 8781478916191355863048) (lf 8389402717) (lf 8389402717)) (node (lf 141304291655872) (lf 1044942872669356080) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1071984262045827120) (lf 1138821)) (node (lf 1351717) (lf 6641584554839210524696) (lf 1351717) (lf 1351717)) (node (lf 2056381) (lf 747682760227078164) (lf 2056381) (lf 2056381)) (node (lf 794719) (lf 1107960283043397640) (lf 794719) (lf 794719))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 1071984262045827142) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 138549069316126) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115624304824) (lf 137999849930790) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040927463) (lf 882783596988366862) (lf 16040927463) (lf 16040927463))) (node (node (lf 83418980732527781374738436) (lf 3391869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 10402594886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449944113) (lf 1071939182068629526) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759301641) (lf 117659019165736) (lf 31337759301641) (lf 31337759301641)) (node (lf 65424767508503) (lf 882790748243132424) (lf 65424767508503) (lf 65424767508503)) (node (lf 122060220809366) (lf 8781289765007005958152) (lf 122060220809366) (lf 122060220809366)) (node (lf 114852675792889672658419804) (lf 1107975676206186532) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 9076680890955053170744) (lf 4630814725)) (node (lf 810742502202318980) (lf 105563317338136) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8389140541) (lf 1098963531162615828) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 738667309400621068) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3408207) (lf 1153049056546455640) (lf 42334217805837)) (node (lf 11611234443) (lf 7822230227550390878248) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 107762541953072) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541313192) (lf 675621313871790100) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 99516339626117) (lf 94568200896536) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362477609) (lf 9371864829330008408128) (lf 4362477609) (lf 4362477609)) (node (lf 1504262754990080014) (lf 129752774836312) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 9224480056519836713138) (lf 1044917583902081046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094446217) (lf 109962840309806) (lf 101715094446217) (lf 101715094446217)) (node (lf 135801968418983) (lf 1153006725885853704) (lf 135801968418983) (lf 135801968418983)) (node (lf 103971162662587912732344344) (lf 738665111585325064) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 115457138711704186634616894) (lf 1044926379994775590) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 9076861034940148318264) (lf 4764803079)) (node (lf 127004935774343) (lf 7822176177757792567324) (lf 127004935774343) (lf 127004935774343)) (node (lf 16980091037) (lf 1044920335768289302) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319460) (lf 882782498684698636) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 9076897092324469669996) (lf 7527046286980775231620)) (node (lf 90671650296583557193433100) (lf 7379508371979579588652) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 140747891277872) (lf 57730333745223) (lf 57730333745223)) (node (lf 110016824868412175078228012) (lf 8560117993903508357140) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1071986464089030764) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041812513849524) (lf 747687702794911780) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1946329101) (lf 1490998) (lf 1946329101) (lf 1946329101)) (node (lf 35737953558553) (lf 1130531059214909452) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 74772696662024) (lf 1827019) (lf 1827019)) (node (lf 70927023611969) (lf 9445777892120896274470) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740061028098481635332) (lf 3211577) (lf 9003056050843736145988) (lf 9740061028098481635332)) (node (lf 31338833174537) (lf 139648446742556) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341567) (lf 137999715713060) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 6125057700878335901710) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3244397) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 123156845821996) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 107762541969476) (lf 876619) (lf 876619)) (node (lf 8523735087) (lf 9076861015148939018260) (lf 8523735087) (lf 8523735087))) (node (node (lf 100615985488007) (lf 109961766567966) (lf 100615985488007) (lf 100615985488007)) (node (lf 103915996881045) (lf 10402881584) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 1108019659154571380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050111280365782) (lf 1153011673150652452) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 999886538786652302) (lf 1671244) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288604825) (lf 828747553117241358) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241820701) (lf 8560172030501967134728) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 1107993268392067120) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1153051255569743920) (lf 1204363)) (node (lf 10773348927599370633253) (lf 7379472332187444281368) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 2056383) (lf 81372115238932) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 9003056017858387312648) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 3293509) (lf 1071986461069115462) (lf 1006739467)) (node (lf 128105521160357) (lf 7084324435803647606824) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441922744) (lf 1130531060959739942) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911015) (lf 9002893891570336563214) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 3506557) (lf 86321931657363) (lf 86321931657363)) (node (lf 1071961176664260750) (lf 139650057355316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480269) (lf 129752774836294) (lf 15906480269) (lf 15906480269)) (node (lf 8657936433) (lf 828744800714293270) (lf 8657936433) (lf 8657936433))) (node (node (lf 3825410069) (lf 95669054717996) (lf 3825410069) (lf 3825410069)) (node (lf 93694038668630720082395158) (lf 85221278679048) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951382) (lf 666607517547266056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852565098911132447113276) (lf 9445777891021384646692) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221568645) (lf 3522845) (lf 1071957873766481976) (lf 13221568645)) (node (lf 1026919682631049348) (lf 109961363914776) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4094009373) (lf 738675561106538518) (lf 4094009373) (lf 4094009373)) (node (lf 17248821469) (lf 828739301008605196) (lf 17248821469) (lf 17248821469))) (node (node (lf 81000834017453136196747268) (lf 3391829) (lf 1153051255569743960) (lf 81000834017453136196747268)) (node (lf 15771984011) (lf 7822320299542938452008) (lf 15771984011) (lf 15771984011)) (node (lf 1026937276964864197) (lf 10402594864) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16040960235) (lf 747678906701889556) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 105563317338136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405331) (lf 9371900858127027437632) (lf 3691405331) (lf 3691405331)) (node (lf 1835208) (lf 138005084799064) (lf 1835208) (lf 1835208)) (node (lf 68727329169461) (lf 1153003976569585686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 828746454143238280) (lf 138550143057966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135801968320663) (lf 698140415009931276) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210304249880) (lf 747672308155727880) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358953151) (lf 828753595599355942) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 1062957271447289924) (lf 2617434119)) (node (lf 1035927981531660455) (lf 94568469331996) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4362592303) (lf 1130534358420930582) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1062926485121712140) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154239499) (lf 3490139) (lf 3154239499) (lf 3154239499)) (node (lf 90673421238059478307602444) (lf 9297969755648862617644) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 101165472202808) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 8560172037099036901396) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87421443301523) (lf 112160655638556) (lf 87421443301523) (lf 87421443301523)) (node (lf 93089501971846011145191444) (lf 117661971955796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632900) (lf 1108015258624950299) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 9002758795676143108132) (lf 2023543) (lf 2023543))) (node (node (lf 121506572181645) (lf 112163071557696) (lf 121506572181645) (lf 121506572181645)) (node (lf 11511025036863824265240) (lf 1098963530625744908) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056403) (lf 1098953083654111240) (lf 2056403) (lf 2056403)) (node (lf 8657838145) (lf 882806686598234160) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9740205152083657170950) (lf 3359035) (lf 9003074065242245660740) (lf 9740205152083657170950)) (node (lf 26940786647049) (lf 7084306415907579953182) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819226783) (lf 1062939682415673380) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 8560027918612425900046) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (node (lf 61026184060967) (lf 9371765740242601426990) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 1044942876092203076) (lf 15772246155) (lf 15772246155)) (node (lf 140203773485231) (lf 738672805482364950) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6715326495144419672198) (lf 123155906297886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 6936804533563976614036) (lf 698134917183275016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232775721031) (lf 1153056754939986038) (lf 52232775721031) (lf 52232775721031)) (node (lf 1144050110474928310) (lf 882795691616272420) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 2080612377) (lf 138552693194836) (lf 2080612377) (lf 2080612377)) (node (lf 864792845495894168) (lf 137998239318030) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101305045) (lf 9076680864566774104072) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 129749620408368) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1108019656671526960) (lf 1409359877)) (node (lf 99517413531813) (lf 7084333434206809341976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1400987) (lf 1130511268542185492) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 9076861008551869251592) (lf 8523603999) (lf 8523603999))) (node (node (lf 13624254603) (lf 3227975) (lf 1108016358136594502) (lf 13624254603)) (node (lf 1044936279962468516) (lf 94569274638376) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 46734143692805) (lf 1130534359494672422) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047028777) (lf 1098956382189174798) (lf 7047028777) (lf 7047028777))) (node (node (lf 117108525670547) (lf 3408255) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622125) (lf 109963377180726) (lf 35737416622125) (lf 35737416622125)) (node (lf 5033746447) (lf 134150821412934) (lf 5033746447) (lf 5033746447)) (node (lf 1657395038999347248) (lf 882787996242837526) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 48932092846101) (lf 109962706092076) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107957911) (lf 1062934733338279944) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 8781325793804024987656) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445872513900345131228) (lf 9076870031144286797860) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3244321) (lf 1044936275599753272) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 123155503644696) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953559213) (lf 137998776008726) (lf 12953559213) (lf 12953559213)) (node (lf 942183) (lf 1044912086343614476) (lf 942183) (lf 942183))) (node (node (lf 95118293049477) (lf 3424599) (lf 8781713156148537688168) (lf 95118293049477)) (node (lf 26941055131661) (lf 9298077839840896450600) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276964839556) (lf 129752774836272) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943787) (lf 81368558469140) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 123155503644696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 9298167925027583557696) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1062977065811017832) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576181) (lf 9445795897723312766998) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 109963242962996) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 85221546786828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 8560036922513145774088) (lf 778315) (lf 778315)) (node (lf 9445881521099197104318) (lf 882796792335859750) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 1153029265336877124) (lf 10134560903)) (node (lf 1384489) (lf 100066027552796) (lf 1384489) (lf 1384489)) (node (lf 4228309023) (lf 1153059503383511062) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 8781695091172493295628) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3490145) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304812884133) (lf 7527172396562072010796) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 1130531062167699512) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598572) (lf 1044916484390305812) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 9372081013107238862932) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 1153059509154873452) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 882795691481890852) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 990895282651873420) (lf 1572928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107974313) (lf 1153006726154289164) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 828737102924939272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224555201) (lf 1062950674377408560) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111943) (lf 3506491) (lf 9445804930211334963268) (lf 110512261111943)) (node (lf 57727112224777) (lf 98966650126366) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 1153059504323035172) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 882783596853985294) (lf 7986815079) (lf 7986815079))) (node (node (lf 7748434236364146507923) (lf 3309941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026049777679) (lf 9371846805035894243374) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 1071964473856475204) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 9445471638550141501462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900678) (lf 94569274638376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857884217955877012) (lf 698140414741495816) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 9076428662987640897544) (lf 65426781003847) (lf 65426781003847)) (node (lf 1040507) (lf 90165859631140) (lf 1040507) (lf 1040507))) (node (node (lf 6509813785) (lf 2064508) (lf 6509813785) (lf 6509813785)) (node (lf 516139) (lf 1062934733740933134) (lf 516139) (lf 516139)) (node (lf 14832804045) (lf 1062924286098456584) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 140746078863408) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49c301856a82ff137433486a682f705fc00a817aa47b00ec117523b81e604d23aac73714d51d3e3aa86470e9d1b9e00b80bb22191b8e37386450dc548e648a885f91f2217a91bc6810d4148d633b8236a4670edc1d5829ea463157c2ef522f8d6e1bf2916c09b018d48ae391874c874b1c8c339874c83e71034203862503e50e861d283a1084948a6239847704b943f623883b886070c0c3bf90fca44f009c1668218a44b1c8c908522381e604ea910c09b01c9487e04d80e0a43b026c065521b81e6026c00c520f8f0e1e143f247778e461d423b9c7730c961dda889c1c72226177a08fc11f241d486634c825ca2cf11ac8b3521781ca0abc04d82eaa42b249c440c405111a2202909c39b10d72484483886aa4231a543da8770a41f180c86c520d8ee21dbc1db858ea4170eac2c741df838a077a904c09b0191481e0e581c5019148162a0872ea407227447dc90b11f5480604d80e2a3ff1ed437d51fd855e00628fdc38d048147e617a89aca3ef11ac24751f585de1bfa8f9c05b098923f642488f111f947c619c8424a3df103420f82e2a3db1a5c32751eb809a013c7e151e98e02201a8f3c28f0d2e018412c51e5852a0b8a8f1c073108b21148f0c90b1011218e4818862a3bf1c0447351dd80e6476e44d8909100d476600a801701c522e648388b8a1e31df487851d7806e12f28eac1f912c5474e34786a8a3a3454410e51cf88ae12228e6c5e70f1d472e484889a95670e3455947918efa1e428e4c05f0115471e49581f9126d47160f28962a3870c4437f478f8efa1e3a8e0c2470dfd302e6058b7f030a2dea605c1950316302a8dfc77d086a1e428dec68f0d4d1c963c48724a377205c42351b98dfe0ab421247258e4a177a8dbc34f0cb200ac10d51b58cae135435051b387ae213c484886ca3631d1c3d051af83e211ec23b80e881a318ac23d87be819b033400780d0a20b11cc88251ad8f0e189c3b587bc8e7b1d0c39e864e96cf10e4366879483e3071c0f847a38f0e11bc31187dd0f7a1a5422185fb0f4616f635b813e8a13188c5b345058a0a16f428451ab8be21b1c8784b678f0e1f745a0c46f0f7d2cfe5b38b410f8a2cfa5b3c7cd0fa62d9a24cc6050f4504fe3c287a10f461c8c336864e827304e4008813e892f00d433a836b052a08d2049c499080e125a048c093001a02428d4c04109711fc62a3858e8fdf002c3f887eea34f1af427c51a5813e143406551a3a1da236a8d0c4790f81467e33484b6a33b19ac14686aaa3370e9c148825aa333196410c4a15941a1bd450a5197877a164419c91958a7e04f22b0c55d0ac2177a8c9c6670d51464639183ab0ee9463e1a08424a31b0ce41dd518b808204ea8c4c0410aca04ea437d17d10dd461e48488e6a30b03cc0be47c18f0e1f02438c8f110e1460e021801891ff14fc2ef411386c20dc42124007800e000408948279216209a3fcc7f911fd30066028c010bbd46068be88e8a2ff19dc02184baa293236444b4113822645242d9517d921621128bdc7230ee928ce2a88a32a2f303d4212484d81e600fc1ba813a8ff71fec42640a78396029a8bbc8eb119323c446451758146038a880c221003120ee400883a9163440445851738d6e1bea8b8c69904b5437e2fe90dea2df112c0ee516d8262047c00c516b823604ac00c51698c9a1d328b3c2ad062d077630181dca2cb17fc2b45155838a45528b1c4410929458644988179206205a8afc4430929454e0e29152915b2474456482991e220a2477c90311dd4576391874aa2934524413515b8f0a1e8a8acc90b112122ee48e88ba90032004458485d922221728abd0ef11b9230e47088c28fff1ffc45f5141838a45028aac60722a711040ef5151912e2364425514f887e44928a6c5b3229722448a4c90b118d438630390e0a28318248a05147855a445a8a2c891121623a28a1c1c70396038a8a0c44f03bd44fe35b86dea27b23cc38e513b90ca241c4895139855a0c4a89bc6910d4d1ac632187708d5f1abc32186b0a26b192c32686faa267190c32286fa92371a543b848f39236247447948f7900223da47ac43711e944c6876890ca25f1dfc30d86ed0f5544b621f848ea2570fbc247512987d6438a893c0c103bd449615682e8a247034c18d512189ea177a88fc40b062544763c2844d0db61e92884c77d2211446e34886ae906b244441a51198ffa122288bc21f088a0b8a88ac0df03e5444e07d81f0a22314f42c3490f8d920b5247ac5f50d921e52443c339100b0ab422284248ffb43bc44345b98efa10e4364871d11e623d440287fd115a243c3ca85b921cd443e223812521b144360ef81db088e04ea885c3e7037144262fa8792a20f04b40dd5105838e057c0f851038cce1a9a471c67309791c0e42187019212213a074c7010c921c0a073c0e7002603a2445c9270912200e401888a8fdb1fb44718640a1fb43f43d8510191f2248a87fc07b02c606e287ec92310c323e443050fb8a62279a87cc47908d61f8a87bc0f3003143d60e381f2a1e714fc2b550f18e3a1e5447a90ef9222243a41cc91d107120f649288e1107943b648e891aa1d7123c874c4090775439e2de852ca1cb0fa4871c43d091d43860e280c521bf112c0ef50dd934a02bc4f741dd838a049c0ee50db8c9a19240e381f102c2057c3ba50d9838a077286bc0870375) (ReplayFast.packedGroup 6 0x8344208818a4930e0c3bc52438bfa076a7a9d2431eca09a47a9524384e20a0c7a5520d8d2e09628d8c829001546ae02d9284a24f1a5493351158d324832886c05924b12d9e0299248946b0134921491d89a64952488c77d2355243e0e2910c92171a0c9874909838e4c22483c04d25a120be02d882e920b134451a490380b64ae247cc439121d23d626792e291e3012497348e5809a4b1a470c05b2541237e02d92bc91b31df45b348d78f0a46c23d1c7a30a11235630391268f2f1df43cb41d3837e074a0f3c1c103cd234e23b91148f5b1dfc3d647b38efe1eca3d7c77f0f5d1eae3bf87aa91a31df447a47938efa1e4a3cac77d0f291ec63bf87b0911b13549914837911a20da43dc8e110f503c647080f09167238446f48ab91c222ca441c8e1115521d644188749023220c40847f791b21fda465c8d91195228e46c88a29037236440d409991f20262454c8f91151204e483881290cb241c4324879922221e2410c91110411fd648887f4914f2444453487d923a21f2433c91d10cd233e4788904908323c4420483f920620fa40ac90b10291fae48487ea8c83239432045c391a6170a43fc8d50b8521f646785c290f7235c2e1487991a2170a202c87f0809209643d8404904721f4202482190f21012078c82501e1204e41180f08feb2084078409990260262005c7f500151fce3f9800a8fd71fac00547f78fee002a999c64d0dbd4ade0e292b6a513016c944529d89a24a72902c7892409489e32e922689331e1424c51b784fa46da896c46b22592d063c38b40a33b1a4c8ce50df838a437a07fc1c901fd1cbe3c4872e8f771e1c3dd47bd8f0e1ef23dfc7870f7d07660e281d883b707140ed41e1838a0782361c78b0d851e863c287a08f3f1e143cf41ef838e07ba0fac1c703e907b60e381ec8f4b1e143d25109887644228b8c06722e1466e033919aa35b11d48d640d18f0e034288ec60522394cc628a84baa65f106420983baa65b073c4ae532b82e6091407353298a7e1632993c15700314c461a2923aa61b135498842ed8d064c3412042e785ce102c1765325820206d2990c5c3080a4c8446b52ff89aa4bfa991c02d25fd461e35b86dc909f1a044279187246d0d9e3378366910f11c4443532191c221fa98fc2bb01614c761a2813aa63701841479298a6330794505485991062162978c27125e1226e2e3858c909f213c44d9317848213141c1857302f90e761ce8424a5231a549485315839e2942989c6b70c9d4c4601691b5228a4bfa45fc5c3117e161a987c27123f64c368ef86a0a617003c0725171876e45c2984d22903d94c1e32b9236a60b1fbc44e4831848a48820aac83102a94c0e1d493018d32095a373c6070dcd22de48888b6a5ff195c93052fd8af22d2297dc699075245ea97cc7250bbe4bde07d8548a46303dc2ef45638ac648c297ac55509514bce32a86a0a5e31a0c94f52ef88921092976c69525294a463da876e90e719b4948480f901e23644399292a5d7007c0ce8074a5d315ec26248bf917e241c46952e78d064b1a972c09f0bbd4b8e32a9236a5331a6494c52e18d6e47fa96fc6b90bbd4b768a29236a5b71adc96cc7990db94b5e8f08074a5ab03bc0c4815482a306bc0a845a58b4a28ea969c65f0aaa1cea968c26f071a46cc8fd481d92122072967c01701d520be1ca8581105e4a220a8c033011d0026004815090ef247443b8404a59b47a411e52cb833a154c2d952c98d7e1bfa963c26b250d4b16391876ea57315ec95c52c38cca01e2960c38302a14afe32686fea57309bc34692b9257b0e2c94452ad8066022a953c89b121223142d94571a54e05422b6c56d0b8e15c244fc05b255920c641888831199207e40f889ea5771a448bd481f9206207c06d52b9a4ee1312923d247113d4ade30181daa56b191437f52b38cce4ac634886a8a55f102c188482b921220aa94fc38b04810d9e01e929e86bb0d9c1ae8424a55b49fc93b91fa912322442a8890b118e16da955c72b08494aa62b98772a54f078c90052a5873e1092951c2ef01c94a861ca9257251249de93b88a2a53f146425d529d809e49fa1d7c3af076a109244bc1a300ed1fe63fc889692032424480529b802e033a8fdc68b23f501e635b86e080ef01dc0008078a5330ea412d5297804612a294ac6b70dfd46160d59184a52712041ec526da4da1b72948c7230f321d2a947c7b501d10ad615a8424a3c34784448528d83aa04f2945c02324d54a263468240a3371a4c8cd528785ea08fa942c68d048213141c185730ee94a0e17780eaa503228c93b823ea4ff1a242bc84c4a4fb11ec31581f0a4f723b435052798ee61dd434a8508a4ef236442b52758ca61a82939c6950ef219343825271a396239a937c2f7047d49b6326874aa4d7197c2a784a8a4d31e7421252678ee21bdc32745958dda28022c9c5930b9a1652932c53f0b21498e39186730c9d49862a884a8a4bf012c0aa800300e949760c58074a4b70e549205259898a054c1c088a0946b06442bd8a34a4af1a242c084c4a4ab48dc02788ed24a701d41e0c8d9101d0efe1df841107814946018921ca49f01440f28152a49b199c356524b88de44a2924c2f5047e036c42992479206207a922c00d02f1490e137823f23d201d2920c68300ae0902417c15510aa0e06478882e86fb0e04204837ca47f)) (q (ReplayFast.packedGroup 6 0x405426384e321821a0426288a510b215c47e8826d250d15c62638f3d0af63a9c02884e321821a0426288a311da22748ac806109be41e44468eef0ae202249a191b08ae3097c8da410f8016398c0188f3d216a405402e810f011a022426381830ae23f4402b909b0af61a34262889d114a456442c9375209e06bc77780ef221a078c90f82ef047e098440f8f9b2182125c27090cf267a41e22b8d09b00ba043c7c790cb0016398c018808d098e026c79e90b51aba356402c857b0d0a131444e915902a6430427088870d2641e47cd82590cc600bc253830509f6032c904844b05c9054e865870f2029043e0058e631e7a42d412f810f1f36054c26385711fa20a4c8608659213601642bd868126a213122b8c4c72136015c12f809b00ba15ec34684c5114a21649c74153a16a3cf40058e6302a6413c14d90c12136164c26783d98af627920a9c05d00623cf4087825f01360f64436870102a615c486082931fa2015c951823c8ae30f1402e90150d3a0a7c418857082a7017480a838307163f4499b920d02a643021ecc25f07b20e0c416838b21820a4c7e8482d878a017480a869d053e15c6906815287b30f6480a410f84be026c02e829505160a648278fd12182064c02b868325e20e2c42a87010702239c8da9079230603b42b8400b9e7a42d480a800b1d4e043c416825f238a0a541458299209e3f44860805725e20e2c42a887107b312041ec51c5815240547cd82e716cf0b144d2499f8cc608648a884a8905b01740549015011a00dc01a90791f360b9c162899f0992426a087d09b216a3cf40058ea7021e15ec2c9898f09c6430440fc05d202a09b47e88f8f02a71c3c865410f80163a9c85a808704be131c02e8f3d202a043c7e88153209e0a5414d8f9b2182009c162919910864e5484d4153878a064c1c583bf1269043e05491c52029002e0548f3d216a405404b810f098e20b40f1800b103e054c12f808716ce3f448e2c28f0516413c7cd82e703260b144974b67a02a2d9c49ec68d2135054e01981530111207e028901500c2426c7e8857b0d1a0bd440f84c482a7034c80a807d035e4d0c0f6904f09023f4423b846d23f1002e0f180971e7a3bbc0778189004a0144005838102a615ec84d482d821e3cf485a893d0106021c03e91b11dde03bc012882ca36340546ae8d59035e413c8e28275050609a47cd89dba182221c7e8482d80fa021c0c1809700a202a44168eef03ca073c4a3800b24864adc1c0897712e6166492748878d2619ac12d8259046a221c119482d8306014480a81af209e07948e2828304d21fbc8608fd1105a1a4c960825a927b3cf485a909b0b2615ec0c6893c92df19dc11a410f821e276a49cc9e5127205144b749dba16a164c4f380911e7a426c267936321820afe14d904e821f405406980a91e7a42d40878eef006606bc827848103ca276c4b7896d01261f0c15f8387887e123c164c41305d10afe80a8f3d03ca12044b693251f36034c6ab8d5b23620b2415f8387225208bc91a829920f21354860438788a611ac234846f12ce25ac4be82f9070e48543d649db83da07bc984846d0c5227544ee859f13b54c9606980a9041e0b1417391b1933a4cfc4b2410f8306405404b8f3d00a203bc0129325039e043c7cd82c50fe702c440b87f2821f3cf407790b5092e433c2a991b1021d4eae01b84df01194ea633b8232a74f4ba42bd92a6a60b03bc04b802526094e9602f81ad01114c1698292e8a74700d411753a1a662398a9cfd17d04354e7601b84e101194e6e09284470c0e436298ed30d1ddd21a601784a90436152c98e439b8d0609cc11f434b9012201c8be87010436086411f824108620d2c155845d104221a41cd5399809a09cc97553978fd21f8424587c0a69b1c049c99289002e4d329cac68d00b61c048e593932512131404a814d0fd54d960169364a7271a3402d93918e024e3e951823ea71b27ec9c5c9fd271316644fa520d861e1a5c12e4f8f861e483277ecefd0af63e3a1ecc19307b14ba602c92e8a6ef0f9424746bb884a0b7616e86bb26ed4e1e27d86dca6c715ec9b1538586720dda9c1c69904b14e062d089faa6ff1e6c3a7537d8aca12fa9bdc6490db94de635f9377813a0ae27c3cf871df14dd613488dea4cf1a5493353738d1e4a528b0c65b012e00a416580b522c2129a9b8c56702754dbe89991d2a6db1a3c9b0536b8c0e4d029b4c0ef249d4d9e2a881890b654d962a884a4a6c7064c49e53618cca1aa29afc47508494d7646488a0a67749fc2bc933aa6b717ec3cf439f873e05f29acc05725e14d5e1b685669123224444653558bee15a29a9c47b0c5643d29a8d1cb11ce48da931c6b724c54d3e32b82eca69b0e0c0be534b8e464a429a4c65f09514d1e01b866909754d1634886aca68707b4239847704a94d0622090d8a67f11b40f6533d805a49aa7c7c5811f1d3bf677d85791df94cee45088c90b694ce619d80fea66f0a4c030808c9ee71a449624f539ea63dcc7a6826d1eb94cd630381daa64718ec2534f878af615f47c3530f85261aaa984c62503dd4b9e2b288e2a5a318ac0fa52c789ea029a95ecc6d18de177a53fca83079229fa287c09f0a1e469a95cc05305ea1a0c11f52a1a4ee4a22942c6650d4d499e89a876ea4b344cc8de525588e6210631290f4841b025c0e780250166) (ReplayFast.packedGroup 6 0x8432c8905068a0db410d904f1096063c1e0806e920b3a9c80a862d27ea3e6c9fb93f31e7a1a740058e1f0276159485a909b0b26139448253f78016387c14280390082398c83c93f109b2212c1e08520a7eb00fc33a837504694fce00a89099e7a18b40058e1f202a0a140a986971d4e24240c593188c5b18b484d53d58c5e14d2868c03d097118b685a86810016387c2699015050a3a9c02493d5078223b431691b520f118b60058e1f09a63a9c024901527aa0f0447682850c5a413c1448f9b0cb248da316c00b1c3e40541428ea70092134c9ea83c111da23d48678681100e472c9748f3d098a15cc40688c9103a202440a869d078a069c153871921a218b42a585b70c5e14d43dcc4ad0a6d18b602186730016387c02481531aba35649f784bd09f614c4288850b0a2a4be473187b90c5a007404b80b503c60c8406d53d584be002c70f807300ee00840d393d51f354fc632c92f0a7df19dc02184bea7db11a489453eb813e469a15cc2b908494fa635f82b8a71f002c70f84c7099a4e3c35553e789a6426a9f2c02300e94f8e1e088ed0016387c2699236a7c319343228750a7bf49ec290c01d009201ca0a9c52102a643029eec04309794f6e025801d27b323b41e08072a7af142c2ef527b878249ea9eac289209d4f460ca8074a763159485a88f5219d432e33484dd279914860058e1f2136148426890b48a43432c84d86850016387c0279015263a148483c866927623f4417b823f10ae13741e093cd00e6007473153b18a4241e484d800b1c3e013c9d8931d1aba356403293d127a7010c44353d18cd213749e68e63202a002c70f8f9b004201cc404917d05ce0b1497882151532198414890cf209e0d3c77793cf80824b9a9e6c03d26611486865909b0d0a002c70f804f202a4c746ab8d5b004601cc28e85211012201c8ac917d0e02472c93784c51fa24f1c7cd866325e24f2e25484a70bd614f49e4c507115221fa9e3c693051a4f1633586a8a7873e6c01d8887851a221a937c68724dd4ec69d88ea6a7834cf477753bfa68641e29dec00b1c3e006c010801f1f363bbc9ddc2970cd64ee61b48234a76f440c9d690cea76b1a1c47253ad86a24eb29d9c00b1c3e01bc0d390b4a763432c292909aa75f198c25353698d0e00749b453ad8cc2086a9d0c1a300e94e7e27986c2a73b0ce41de5395898e1aba437c86f07ad4e46263899e905b002c70f882d099a00f483c538f8cd241e29b4c2ff00e647a411f535184be1aba356c66b0d594d0e26b90b4a67b002c70f819d21694bd697a90cea66f002c70f818f030e413c1b48eeea63b002c70f931d1f3609dc80a482d8016387c26384cd10594c96005818b1c3d4c760058e1f263a3f441359014a63b097c0058e1f202a0a14860866b262f1a4c35452f1804e0b1410c52c187162ad2951c02d069e086a94fd39110854a0602b929e8b8722e42e1521f8cea08d28e2c6932499043e01784cb021e086a8d8d39f11d127962e2859093b7190c119486d825a43ca418c15b01fd023e02f81ad011d207e33582328fe711ac872410fa2fa23a491b4051812e0b14013805101de073c3f9400980a22074415800901b5002e85a90150016426c418886d1f36043c00d8037006600c483c8eef1cc613242a882c5133d043e85a800b213621b440f90c11f36017c80a810f098e13240459079035219a425e8eef2662398c17392b7058a0afe0e7894a821f42d4005909b10da207c8608f9b1062017c80a810f0c761944331866120f2433c27089e525ce022c99b84bd1dde060c7e8854b0056016c15f8215108621243808829250e045475381cf137f4e4c04d8e62857f0b149d0410f903e43047cd883100be043c4df91b120f203cc0178eef24c222643fd821b13b60d3c15f8088821f207c8608f9b106240541a291c5030606a40d68eef209e00ac240810f043547e643883daa38b017c271808aa36320c402f91c510a222744df9079005e46c444c87fb0436276c04482931fa2016c346931693b706a40d689da937f13844f289bea38b20c402f915922fa46c483c84e113ca022c10d81a900563bba8d8c02f0952152c2a88eef035204ea4f2c05f09c24e74045829b0352276e827834f1ddd207e7cd883100be1a042678659103e279482786a111d245648be91b71dde06a4079808b10d2276a40fd015003600dc019803120f23bbc7318551058a207a4f2c1ad0cb2017c9d2808b051e3f4402d84cf0d0220c402f84df109e41e4079931c90db426c00590b510da4304340803513ca46c41458fd0a36300d4267883100be016c8d88eef035203cc045884f09be195c83c51b1806a1a04267883102024c3483c867709be12f49988e63256e073c4aa49e59062017c046808903523bbc98689db89be41e2436c0350016017c14c84e3011920c602f90151aba356412f88311f3600d49d2904f050609a44ed483184f2098413a90c11fa2466c827481f84f213544cf4571869e46dc087c86f07b5002e84d8f3d021e3a9c028800b1cc600c485a857b0ae2207c7e88061266e0234860825f05161a042678f9b098a19649a8481f8af60144018901505ea1a3440f90c110622284452838110b24a1c9ba825f209e02440c181af26d23bba418c57b098a1324416d0790cd24cc240fc68d099e09b494084c48ae33cf42bd8ea700a2))) (q (q (ReplayFast.packedGroup 6 0xcdc86590c0866f002c70f84db066e002c44b8e1e866f00247e8800b1c3e3a9c4038701066e43044789014866f18b4059c0d5008200247e88ea70016387c05990c104e61a0c19b92e7219e195485a84db27bd0cde26383369027192c95f433780123f440058e1f1d4e02cc860868304e61484403870111ca4052059c4dd01aa42d40058e1f213613440048fd10d1a19a40a9868f1d4e025c00e8041020201246ab8d5b097613ec355825f0a42202440388150fde1c048e580b5016608fc94492e9098a10dc17d82fd066e15d44098824a51b007c26b9260a33b4a1c80a5189869e085206ac0d51ddd283633b93dc839b13340bf907881ab405499e8ea700123f440058e1f04d6007c024806f100e1c0449e92868013002c70f8ea70092054c80a80092182073482793bd23360a4499b8f3d219e03547778187141a282c7cd4a0d84ee19841aa806f061b211410d40d5801243040e6904f202a002c70f82131f3609dc06a4213807e4eea06ac009218207348278291277a002c70f8ea70092035442583c1272a01ca06ac153001243040e6904f266e433c330919b1e7a4ef40058e1f0432062c00490c1039a413c14880d5202a054c1908a0d061a002486081cd209e466c79e829101aa3a9c0f69318839b035400490c10016387c753901500920a041098f9b00424ecc404880b22b220fc8ce8f3d031e4a6c9469079068a0d3c3318eef2312073409c519d8016387c0d08067001243040058e1f202a0a041098f9b00423a9c02493b3101245f49d690cf0cce456406a81530d2e4a341a2834f1dde03cc35384c7233a398c978866309ba41e28ced293007241e4434c66310d1203e31490f484270024860880f02a5035600490c11d4e40540c180d520f2084c827929b1f3613748ce529b8cd24a341a783511dde433c2b2804109ba12f2109c6692536054a06ac183001243040058e1f1d4e40540248153004603548678213209e4bd47cd827700de20248ac90b509ae49aa97ac291141719ac8e942138016387c011815305024ecc404917d275a282a06ac18300124304753901502a64cdc8279343051a3e6c946800b1c3e008c7538049202a060c0a986970012430497a80711012456406a917d26860a347cd8663094e13ec99b904f05024bc473182190576202c41f8f3d069e3bbc10980390026033c0e6c1cd03ca1204105534382a6199c8e953378cce4a6e14891d2910f0a3411a4213801243046ae8d590426198c9e14213868a002c70f80231d4e012480a818302a61a5c00490c125ea01c4405883f101245f48ac8d5d1ab212a4253854b09f642d49308eef0072221c7cd827704320aec109929b02794bd633392c9898e1a9a8c4c00b1c3e008c2a593430951084e80a80d51e7a060c75381cd03ca0cb410540d583060024860800b1c3e3a9c80a81530d2e01246ae8d5900ce466c827828101aa096c12e828d05de0c341838f9b004201bc404880b22b245f443193ad219e199c9468345069e3bbc07990b509020cc410982c51cc64a4c83c84d70952152c8c484250e4f1c9c1a152938072159400c84bf017604f2946c00b1c3e0a04010804900de20248be821b042a198c16290790c5b432c73140d58016387c80a80092182466c827828103063a9c0a9869701aa18b4505cf9b101f19ac505462d8016387c024802100de20248be821b0ca2198c83c84dd0d4d03561d683b302a61a5c6ae8d5901aa109418392c881ab05640058e1f202a0024860919b209e0a040c18ea7009203543169079004601bc4049159101d282e14691d2901f002c70f802302a642d426b84a90ca2198c8e9828d1f3518b62058345001243048cd904f00ce35746ac866927a63e6c1a8834f219e3bbc02085650c590356205834502b20024860919b209e019c0058e1f1d4e40540248d5d1ab2152c06a90790cd24f4c7cd834f1dde0104316d18900324b1c25f40d58706002c70f919b209e0a040c18023101e01ba004c00b1c3e3a9c80a81530d2e0a1431693e701aa060c03b8807101a21c4505825904b60bbc1c180091e7a2424949904ea31300e4946400983ca0022505d3e70016387c80a828501aa060c03b88072396019c84d8f3d0d02241697490b481af194433b867525ea41e206ac62d0016387c80a828502a61a5c4828eef01aa2424827819b125903569f3800b1c3e3a9c0249015050a2414777801f00e6202431681531e7a061c07787ef01aa035c5058a0d061a07b2484c067074e096a482d3e70c5a002c70f9015050a3a9c0a98697009235746ac890500ce03cc12c825b061a0c1c1d383ad084a413c4848f9b004219649fb8073101245648be8869275a086c83c90cf068a4622484c03f06de08bc225923a920b4f9c316800b1c3e3a9c80a80491e7a241499b8909003600840118f9b12de41e2484c00b1c3e3a9c02490150c5a4f9c79e8905266e0a140398809101645f441f93f31f364fdc8cc89090316079400a8135065a073410553f3a7ce002c70f8ea7009240541428073101245643168f3d120a4cdc8678655007e08d433b90790952152c9f9813aa66f433c32a800b1c3e0a141a293f9101245f49fd821b266d4fee0058e1f050a008499bcf9b266e284a9fcc00b1c3e01cc03b8021266e3e6a9f3c00b27ce387a482cf3d0c5a002c70f9015050a3a9c02493f51f36) (ReplayFast.packedGroup 6 0x7c00e93bd1f363bbc731904f051a026c4168fd1216a240c79e883f80c643da202c563097903c608684dd01e10bce49e931d0012054c177830f1fa20bc6346823e83a31d443a5833925dd03c680a800b1c3e41e401184c70012426c078806500c63f4479e868d1d4e131c42740f18016387c98e893d098e41e401180f11f36198c10581d11cc5082e8f192f083a341e484d800b1c3e008c263893d263a00240a9809b216a3e3c403939301ca0c3c7e840f1a0f2426c0058e1f0046043406a84c7127a4c74004828d052e4cdc7e8904f100e202c3468701239620fc940823f0482131479e82ef05e20bcc1c18573259e078c0d08481041626fc08680d5051a3f4414b904f0e0224f498e868d04820e149408f3d0016387c0118d571ab6073c0e88eef080a00fc0798019012a42d43f5857501e124f6005893d1c3d04360058e1f021a24f6027909a821b043484d490581ea0d0a086d2d71f3643040058e1f021a008c00f801d20f23bbc7318905219e18b2482d0c10d02002c70f84d3021a0074731890505de002404d88ed01ca018c49e8f3ca19f4c749d849058012002c70f810d003a398c04d801f1dde006c86084d30d024b5c7cd80d5263a054c48284c5114222941c0885910220e6c7e8806505120f5400c904f070603cc79e818f24bd2416004800b1c3e043400e8e630136007c777801b219e00640798904a19f00240318905a33a3cf2086c00b1c3e43042698681266e201c8e5890502190f56032920c821b002486086810016387c26992d71f364cdc40391cb098a15cc79e931d0e020f547e8928907060e6c17792cf03c6018c405883f264a433c82791851dde40549498e63263e026c8c1810d20f14c7e79e931d0012018c00b9392a527073c94952cf80c64b3c0c05293864e082a867c00b01aa0f1415243d58012018c96b8f9b0016387c86084d3266e201c38086812396131499283c111da2034438880b107e202440a80d502a648341878289202a413c9498eef25ae3e6c98e800b1c3e4304269868125e6433c33a83830012018c24083d5068a4c7c9108e62a63f12040e7820b03c603ac0078095263e08da949d2d71f364c740058e1f2182134c34083c111da4bcc86786750012018c01f837501e64f8c11b865720f24a4c2b291fd05d2112c09e53258ae64b5c7cd80d50016387c99e93431e7a4d241449324a693002c06a931d1fa20a949448383230a4f029a1c0d5263a002c70f818f028e413c94482891fa14cf698e800900ca018c7e88f3d028e4a2299bd31d001601cc70f52d781aa0024005820f25ae019415052d7a182426c96b8e630016387c98e804f09a64054985c02123c64fc296bc00b041e0354004815301360a84886c30f01c93e3e98e800b2742387a427d31d0016387c0258075032242d219bc1a700ed0b6601c80ca81ab42d484d884f02a600240598fd105b2002c70f80d51f360084026931d066e430403983c111da48da19bc1530012213c19b82d90016387c06a8f9b01663f4498e8d571ab6137483c8a358d1a008402680731012201c8ac917d0e02472c25384a90432086c944823f098a13a429e854d08620cd422e82ab0c2a4c82427c33701aa3e6c331865920f2137486046ad8c461ef219bc2d9263a262216cc00b1c3e426c26990c102a61a3c9c740d582a6002c70f80d5098e426c26990c10d1e1ab2089d2d724d5035606a909a821b42d406bc01f25d6478497f40d581ae035486040ed8aaa4d2206bc00b1c3e4c7442780ed01ae3bbc01f93f506d2433c11a86552219035e076884f02a600240598fd10d1a002c70f804d263a007c03a8809100e1c0411f82ef01ae0dac86786551239035e0058e1f003e456406b8f8f00124c2c11a40ed909e054c00480b31fa21a347c7800b1c3e013498e8d5d1ab2413c19b93371dde007c03a8a351012201c1e082ef22b2209c38091cb11da035c94484c5070615cc97990cf267a195c83c8043046a08cc1a2836106e203b400b811303d20602076c00b1c3e007c0048d5d1ab203ac8c181e901da109408682d9039e398a99ed31d0016387c4278337266e3bbc00f891c8227003c050811304694cde7c7931d0012002c70f93f501e6433c32a891d0046007483c8e630136460a427c00b1c3e213c992c1a1209d213e0058e1f109e0da40ca8eee909f060c9928f3d27823e3c0058e1f02a600240598fd1009a4c7401f80f3046a19444274f8f8016387c00480631e7a062c7c7510d8cee41e4011891c90ff200443f4f8f82a600240598fd121361a340058e1f009a4c740318f3d01aa4304269893d10ae08fc17780e703c63e3c001910d233b15ec85a4f8f8016387c269868d009a4c7403a8ea7900e472c482493d9146241219bc153001202cc7e88f3d0016387c82789032169035633591d302a502ce0328f8e8013002c70f80091fa203540598265066e00fc7cd42fd8d061a82059c0091fa2002c70f8ea700920bf40599079004601cc4038701127a467298cc345043524f6004893d1fa14bd634191b4a5cf19343a8529b8882123a17ec00b1c3e4efc059c0d500820cdc05990b485f71964010868300922024403917d0e02466410d88f10736090419a843105f60bf4412c87710b60b52316c51527dd0cde06a80091fa2002c70f826504de09cc7cd904f27764302059c0b31cc6)) (q (ReplayFast.packedGroup 6 0x172c2ec81cb038e0654078948781d6300250ccbd3003617740e285cb0a3633fc27f8a53094e12aca438ba30066020461681071431521e2668d1aa90b51d4206841f05d217740e481c50b96072c8c1803f0a361c2c67f8bd3185a13fc16581cf14a5520e64e8d410d260962a40d28d179151cea40947317a1520616282cb18ed51fea3f82f905ea3272a3fc5dd0ba6172c2ec8be905ee3002a3ec1cb038e03aaa3dc0eb17d951e68f4807298c33184130827717053186630826b170151dea3b827904da3182a3bcc7304c23252941c23f25062ffa93dc04f0d02195c93d8072a8eb07240e58018a8e70b1c5dc54718396071c07880e3176551be4bc81f712b9235e300844911ad4a9e2bc92a724fd51b61b58230a8d719bc3368566a8d31af42ef54678c06028c04d85df081e077aa32d141007250daa31c207041224a20b8c16b02e2006243cc6110efe06fc2f48878a8c314fc2b4544b86ea512aa2fc2b3062d1cfe39f87450c9d05ce239862902e607c2a2ec64b0c861d42a2dc47302be07b2a2cc62902c207ba294c5291183200446054578c5205840f8545588e605bc0f643fb8ce64f3c25e82d781820782169c2d707f60b4aa29c95303f625b2a28c24b077d21ee3be87d310f5513e35c84f8a89b113c3d0483d88ce20f2a01c609280550de3049436a88f10ac18f9446a89719d411b54398c1250e218cc6270f790c5618c84130629512609392b6a833111ca0c48d98bca467446c544785560b52a22c53d10f921ee43d8794a8431daca1054438a9e2d1a997c245265e0c4aa20c165037150fe3358236a7ef0cb436593f6a87b1f8c31c543b8bfa443aa1cc125286f113c86c5435889e450428b8498a82b17eca0a543388d60c4a1acc73706b150c6237848ea85f11ac895542d88824ddaa15c4430fbe0e4aa14c4430fbe1252a13c7dd2839509621e83eb0925508e0328254917322e4489542182ce0ef2a0fc4670c3e1ec2a0ec6230c71506e23787db09254a4e2379292a83304940ec54058ce208ca70fc46b225110de21b8e1f0e6e20dc48c9404a82f19b4973d2e70dc150563ef915aa82717c43ca482585562092a08c7290a9120f641e81e690b721dc42d82d0a81f019c12a540d8bee398aa05c5070b7e18caa04c2450625501e33a86710f49501636685f10f2d500e227915aa80343b499b53ff8be223629fec44f03b94fee39b90c0a7f313a428353f78f9a116c376861b22794fce31187c0917322e42ad53e784a243f29f1c45b0f5d4cde30d9336a6ef11a49bb53dd886a1cdc3c953d39186161a9e8c3e3091d4f0e10f833b06ed4f0630e8467266d4efe1e8832f09114ef633784bc90f721ec48b53b784960ee29d9c80900e11ff624487fd0f2914062748500a76323cc38d538f8bfa4e3a9d0c6230fb218e29c7d0df21b200e405c81170031430621a90c10f25465600680150c42163c8ca81b2a69317f486c53438a8603fa99ec2651f5d4cde37687b0a64b187406c81e6a63f0b8c98ec67104694bbe21f9076a5af0fbc03d81b8a57f11bc21f92938fb6125293cc21f06f1497e21f8f3ca4bb14fc2c7439984760e62296c4e90a594836096837aa3b7019400c519d922e22cc319518586da1d3a89ed13d0f6120ee41d852ca2c718948824823866a08ec411886106013e3e3bf875b066a3e3a89dc4431e79443630d90f789d222c2867c6f50f61430689d835891631ec4458852ca16b1064172509b891e41e620982e4a0ef11bc3ee8494a09f49e434a92bea02b04cc86c4fd1910624927cdc87b12493e3e90a87b29e7b11ac24a4eef8bfa4d02753c75b0f5d398e31086389c3f10c42f580af1abb042c0e94d5b8bee18e26abc3ef012526fe3ee846f22c524f634786aa92071a4c12b48c391862492437c883122d21a617182b10db9213e23483dd21c508be01f822e905b0914188450f8cd608c2278c5fd22a510162fe81de872711a41f28492872311c41ce831a85e70134268868d00ea476c26242c38cc64bc215ec19f0aa200b48a684a883af24c406c892a839b00d4119415384ea4bc20a6d3ad06a221ba086c6670cd241da078c04900dd03560cd92a30133211403b400b807204f40e281d70bbd002606a810d213600243468fd10522054a004cf8f039a213c4168009213624f408680d5263a034c0058e1f1aae356c0788f3d202a082c0a982911fa24974404880722fa1c048e582192512131416182bd07260e440a688230fde13c404c41538012002c70f931d127a07344168f8f109e40541058e630136083c06a8153053a07ae032910c81e340540a9800901e2426c75388070e020bcc404917d22b226fc77780f300c63e3c0e6884f041e20b449e810d01aa4c740058e1f1aba35641058e63013600e407581eb080a41e443481ab02be240a202c0390cd2143c2024ea7839a20b449e9336937f213c416909b127a043406a931d0016387c6ab8d5b039a26fc82782911fa21a347538f8f06964f427c7c0f102a6043434786510d4d3a9e0a980f1213604340e6882d127a1a3c98e800b1c3e061c03a88070e020bcc37f86450d4d26fe0e6884f105a054c078893d021a1a3c98e800b1c3e066c03a880922fa4eda481c3d5053907360a9909b021a1a3c00581cd1c3d213e7cd815301e2043433591bc905b002484d810d01aa002c70f801b0042) (q (ReplayFast.packedGroup 6 0x226435587fb05364a8c6554845843a1a3c04c86650d6e193c65b80b1195e135c6598845057f013c26b8809100e45648e5928b24fe331c3918cca843b02c46578cb7057e2e1c26b801b0132199420f840d043a00fc1718c650cc62114404915922fa4a2c25384a90436331c27d854b068a4b9a422c897196d08760588caf196e0afc5c38cc3177e107c20a85cb0bb2305402285690aa221141468c81062608746594845838a073c52742bf996e02c465780990cca172c2ec8033182a15a42a884e3057e12c6349930e857f330c20f841519020c4ca3e8bed05fe26c210ec05b0396071c266936928f502c60218037008231945c38c150162010460a8037170e006c65b819d02fe1a4c3488c811966332c081c57905e502c612f827b04ca32ac640929923361a4c12d8ccb187a0e0c0258cb70afa4b541c088a1253a32ca04cc41f081a0ba4a3a80b1197e2efc0818caf006e2e1c65b809909a232ca10ac84500dd026601b8b870082305465b819d0086319416681c50ba6176404c825f04fe09ec1328215197632ac640929923361a4c6658591187a096c2be8a5514362ba408583e115a9026604c9226842b00dc5c3804318ca01042e585d9095e15ac54c827f04ca32ec8e28c80820702c45df8cbf28ea006c32d8103059a319401a803f170e305465b84d7033a4a3444c881100e2013c65941038b96177424d851b01622efc65f84ff081a107c1748ae4816351d4206841f05d202c45e88103173e00d4a3980331856071415f4103a28602c4206841f05d251d40818cfb00362f4410a8c77007e087469f84d9050a30ac5ff804901ae34ba10eccfb042a31dc10e866b04be09ac98b8c98843b33ec10a8c770cd630ac10e88070e0212c468b8a17193228661469316942f072c0e3868d11ca4a0a258c04f1a2d085613b82c310960f0468b804f099a01ca081c01b008600dc020947318ee2e7c61582770206085410ec21d1a5d0896025818700dd08760ce807709a2345a10acbd104ee2024403917d239608649f891890c76198469f8ce11aa634bc68b804f09a2067494e8a99098a285c6ac83e70ae64aea081c037173e010c63b8277008230ac00d84b1095e040c404880722fa472c10c82150cc20d146a98d171a5e4a743a887231ab1040e2638077033a34ba058d475081a107c17485dd0b9628640588103043a00dc28d822515a6138c5294ad3859613fc4d042258b9600dc2ee851b0a650876206841f05d251d450c80b10206087427f8b8f153e2b4a10ec0b1143251d4206841f05d2040c1128b93172e0b2c00d81cb038e2b5ca458b8f00822dec10e8847102e2b7c0718b7895bf025c05a4ad78bba172c24d84c90a362b7a112d475143202c4206841f05d2040c2ee85cb15ae126c27f851b04492b5e5c784dd15a71c545cd4225a8ea2864058840d083e0ba408182cb1341087632e820f0596489c10e825f18c209e41aa8697173649345d3410380362ddc01b803500662f04a398bb9176a040c5e682250d1e138c8814225976a2ee45e0840d0b96106c2ec8bd706fe15bca46410384f24664425914925fe2f22058c0b1178a02c450c94750e2a2f343478225020613445e441038036013c039880922b245f45698bb90cba040a569c1c90396460c01f8bc1176a196ca404225979a097c13b93c51771040ea398219177102c6a3a822515ae2b4c02782cb0036025c38a8ae319ee010c0208c73184e09dc9138843108e212c3f58817078202c4081806e95c7133463e4ad78e2a344a569d1430e2a2fea529c71519ed089611282770cba4bc442583c1143251d400d81cb038e294c1058521009e0134568cbf529123232529ca530d1e2b4426684d102fe33ca568c40d0596107c1748d1f041e10342e5841b0bb2343c26b8cef00820dfc610856b06aa154c5694a5384ee19749788847102e1a3c165801b0cce294c05a80052592082a529c01b14a62a7e347817e94a713fc333865d0d1e1a9c13b84c70416282e0278cee844b286416594750036103420f82e90bba07242e585d903962a7c505825f15da460c01f866b044a0a5c28d8a5315ca13fc6698c89183a066c026806f100e1c048fd8d070e4615a43a84a538b96177428d840d038a17643d2856f15ae2b445298ae715c61cdc0858c2e95af13fc6698d03183a0d4c3638ad695db0b2c206841f05d22bb434785dd0b962b940bf851a95db1a3c27f817f18d5282e54f82cb00d6103420f82e9141631844bf4a0b9416286254fc40d083e0ba4576916105020b2c54f516194320a348b094918396071ca44c30f01d5458657682cb28ea006c5f3809722c2202440a80b509fe31ac26e8c68a2c30a0400d948901e131a627d853295db2bb4146829118d12bb650c868f05964f145764c7d89fe4582576c40d083e0ba42e985d918d2466c94c8c3718fa31c42c8857d15d9523e20d85d9253251b4397548d8aaa0d54569548ba916010c01b8b80a9172e3c01a8c6a9433107c20a8a19290b450c18b4a19a8ea103420f82e9290a1c2c50c5489834e31c2a41c04d24dd2866a3985dd0b962f4c63c8a1929122e8c01b851b19fe13fc54d827904c2520aa44ca1917a617740e285cb04ee2914a448c2d0082146c67f84ff153552260e78bd2943319745e9801b04be489c42583c12292286401b8041174630b412f85dd0ba6) (ReplayFast.packedGroup 6 0x1e427d86b70dbe1a3c57180b119de2f143fd8899094e198c6368d0304611fee40887fb1a0e31b4118825f112e1484a3e8bf49a0f09dc1614ba7813230bc571800501622f345cd8cf7003a341c5d38c730586198c42583c11ad2082c290804d17f6524464a4d69899a344a5d3cb9b1a0e19c45d38d730cf61a5c8f58c9500e6201c8a18d689ae71adc6638d73009252445fd4d738ce201e427d8d0715c633dc039880922b2129c32f8d451ae6309c9b28d2a9ae700fca254d698e0223945fd4231881a172c20d85d904621cfc32787a123fe1cba683c6b704be09ac13b8281192a31cc66e86970ce2523c3274c2f81320014058841f039210340e582e30ce2460c5d38c2f1a0e2f3467b801d1a5635cc12f826b050235a464a8cdd1a921a5c059825b12122fec1c18c4f009206442be80711012201c8ac882b24d64b546a293f5184d35de27289e69ae734ac0e581c9230633dc2e585d9003200fc1108569184e15444c64d6f809e477494e4d6984be09ac1408c95253233726b0c25f0d51342e34786fa9a0f0264206841f05c61a3c33886b70d52340e1468cc7883e10540e581c70dfe038c1884c2f800a0264206841f05c619c40e581c917361a3c00c82210d512f5e14686a8974f072c0e49183098e2b9c8de8b9a95cf131c57384cd237a344a573c4c7237a33da002c099083e072420681cb000a2b9c5d3918305c62b8a5d3caed16df136c26c8cf295db2e4c2658b8e95cf00140588aed09b62b9a576c0b115d31c3c5d14ae78e1e34ca505c70f1a35225e00e852100e62fd4026830f191900160028d0f000a282c0e581c9230633cc44b80b1000a2f24142801d24f52b965e08ae38cde2b8a505c0b1112e00145e48c71050a4c2c387804d009234cc648949117f1225e0028b9681af09e49f84005816207240e580d7000a2ddc5c79183170209e49f8917d11d2072c0e49183170209e432c9237172500160588285000a2f04505870f0e3233fc6858897100e472c6778681253a23d41a58d071a0615cc9a54a0b803a0a1447683c1141601ca002c0b1050a026420f81c9081a07140e5918305c600145dc865900422b9447488ed22fa0f0410d9471068a060c0c8819d176e2ed4020923a95cb072c0e491831772196491b8bc4800b19bc00281cb0392460c337870f18f22b8e2898078800b007414282c527e24c2c3878847000a013c40b80b509f61b8435b8d1a81af02c406b809895af2b5c34b869519452b5e6b2869919390d2e02784c481af0d2c1428ad710120f048ac88ed01ae46d256bc34b050a225a569c1c9038a00fc09b434b86962ddc5c5802915a6097c13c826d17022e0c56b888d24d62dec9fa8ba695af4a645d5867f111e472c3878ba30d2e24245bf92e917252b4e569867f0d062eac5c1929905122e049f8884b2292035a569c0290cae07240e286a1261a23a45bd915922fa12a493582c30a962e9c5c0836d153300fc09e434b8cae07240e2828306961a8498688e911da45648be83c1066e2ddc5bd8029058612a49358b810a962e9c01f8a5386ea04f21a5c2830cf619f433f8a5310120d2c19b86b717561c648ff8bae94a7456406b434b866e2e8a06bc6830cfe19f433d86570e32035c5d18bab25c22eba06bc0232516129c25484fb0a96035c6b08d6f25c235ca06bc66d01ae359496d8d7681af19b439188731ad2329c35b91ec816302645df80b1197632dc06b8cab06962e1c00e828709b6069c03b8809078245648be88ed14a632bc32b926b236a2954663867b0cfa332c33687232626330a529c1c90396294c00c434b816232ec65b80d715320d2c6554a99816232ec65b809913ce13545eb9160869706940e481cb02ee006401a8c6504fa021449641778392072c041801881af51d40bb8cb7016232ec04c80d719020d2c6658a99187a2b4c2678cb295a715f456b8ad3170e020c4f34ad395a607240e5827f18ca460c01f8caf182a4a348a5936695af2b4c5748a54953307242e985d9038e0e9c2c6818086972b4c00d818326364a645c3825f09b601dc5728809195e45f43378a99095e279a06bcad30036060c1e28b6f037a1a0c5768ae7187a06b40d58b87182a136c026807701ae0f0465788ed008629541a58c6482ef32dc0588cbb0392071c571817707060e9c1d58c81199651d46178ae715a60bb452a804d11d22e1c8ac8ad6a31307240e285cb0bb204dc9ab813495c72b8ca3a5161898e135468fccaf18fb19bc50d4ae3996e02c45714aed95da30be26d84d5170e2f5e01b8cae95db2b9c3418ad30d422ba647488ed22b20f0456b8b87032201da573c26704e6319401a8b8695c72b8c6594ae5a532097c144807718ca20248ac917d24d612a410d8cc70a960d14336877695c7006c61e8cbb0d02133c9748059113a22948ac881115ae2e1c0c8807095af00dc0198caf111a305256ac6490dc12b4e32b8659195e010c6324a998036010c0208c65182a086c1a283550eee331a52ac67f0d41294e021804118ca46dc60a4a1b8a2612ea058c1cb039202c400c4845809e09ec42249b184de21160d3807481630264058825f0cca1aa420f84150d1e1a4c6618313196651f4355c52517d9087632486e4816302c4657801b0132199420f840d196e087435b868f108a2e1c01a803305c6319460a86e10cc6154427d84ab09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x210c38091cb2512053c9ca84c4a203097c40f8c6097832e1c3858ba292eb02c4002808516f22e4c0328b830d1a018c5bf8b87008e107c20a866517822e8c18982f712ea1a4435486a704be131c5cb926f24ee4ba25e0c0b11782097c9b64bc18d6e02c43478665000a02145bc806316fe01945c18b93083e10342e58bc126da0a5c17186df0d4e131c4708bab19bb4b8409f4bc18d6e1a3c332806316fe01945c18b87082a106c5c583b907161bfc4c2829d17820aec0318b7f172601945c18b8b26ea214c431838b083610541dc81c5038e0bbc198895103f225aa5e0c6b70c9e003420685cb0836176436f82370e7e1e84970872e816300140428b7916ee02c417780d7838e039a058cb7900ca2e1c5cd80b101ae0a924bacb7f17062e4c2e98415083617645d583c30b2e16041ca8af281af2de40588065170609b40238b930d1a08fc38a8b9f10a245f406b8b810ce2018c5bf800d038a25d415d823707da0da45bd81cf030a24a24bacb7900ca2e0c136804717261a3411f885310c6018c5bf81c5038e0cc423f8bc1043e334c4a38207040625dc495919512ea15ec5cb4cd383f22572058c065170609b40238b930d1a08fc42988630e2a2e7c00681c5038e02c4198896303f22522552c3b904d20e2c5524085810a2e4a60ec51305d102c615d80b095db2bb45cd4bb583ca259a042cb9701a62ddc5c38005001a107c0e28415176a019c5c1831105ea02144a68c6104da09a40e78b9b17164eec5bd4bb58ba617640e38b7f1603163c0f2857b12e902c616294051701021606980050472105420f8311170e1a34023928710ae14944518ba3010a49fc5d5869501d24a543da8b9f0e2e2eba042c4cf09922e6c54f8b8e80a306442bd82f2800b02640028a1b00a202c40429474816302640028a1b00a2107c2069101000a07240e58b010132001450d8051016207145da8c1d058a51d40198081181a073c494819918e130760e481c50396071c4b2894b003207dc040892e976b279c60e8099000a286c028841f082a450c18882931769307604c800514360144058840d082a51f45d98c1d05f20bd45e98bbb23ce123c8b04c1d839207140e581c7129a259c0fb8019010224c25e0c1c5038e26744b281f912952776a2989dc976b2f0466e8bcc95532ed455484cb09aa343a5daccef19ee133c6794aa9a506344a50dc66f006e137c50d4051800a0714a3a8035006630740288bb9262a3032028c00528ea103420f803505c630744bf8033016201441628bb480a33074206841f000a51d401a82e30066014405881c515522f04669808313ce337626a8bc899a72f042e585d90ad22f240cc855114212aa61628aa8983b0014a3a8033006a01440588279177230340e792c8948b2f0466981cf06d23072028d23b179a001405881c903964a648a18bfb148a47ac95d947718e61a5c13a805119ba242462752c9800a02c420f81c9081a07140e5832b0032252c01a82e2a50713246954a45a4762f3400281c903964a0c52252bb984e00cc00c4a45a4762f3400280b1083e072420681c50396006401a82e318e60b145225299a286107c20a831724763504a3e8bfb0a4a344a941c0190066073c613523b800a47fe27186aea3d700d4a3a51e98bba174c2e585d9178a0b1495e51c58392072c01b8018a37725244c580af12fd2e9e20f841523d52c0601a80189553073c5224a478bba107c2e984150b9617640e581c70626521a118c07323d249ba075c2c5132d00160028a470462107c20a8d13290a03aa551c28119b903ae0028a47046235040e581c70a4a03ac5fd4a47846202c404c841f081a105433291bb05c6291c5d18aa317261aa414683130a4a51f45bc4aa39746072c0e49183083e1054349869128ea2e0c189803f05ee2dec5d58b93171e174c2e585d9172e16342b485510af22c02523c0b1238a107c1188415062e072c0e4840d23760b8c8c191dd0bba174c2e585d9148e19ec349869128fe49ec8ff87c104d62e9c55586ed1801291e91d80b1238a107c1188415062e072c0e4840d23760b8c8c191dd038a172c2ec91ff04b251fc00c8229007e15a493d826b009a291c55180731552201c0858701185a4ed45f1527b993a3234926c52517d148ee26386af23ff103420f91bb22030b8c0e481cb220147ae189947ca3bb00740118bc0a38b103420f91bb05c6026433282310396107c20a81c701d6286418951bd881a105424751bb846202c420f841522860c5c8dd9161a2c20c9c190899ca2c345844cb51bb8162107c20a8317081a26d4a3f869304b20a442475169a2d21b7a8b0c32d135930be14886a8974f01244728857078235cc03948978a4a2e4a3fdd1bb016908c605880990d6e30bc5718ba70cca01e436f84fb112e08c48e9825f0ff62ddc5c08b8f058a0b0c0138847102e2b7ca488b788ff7026435b86650dbe225c118868f1a064b243fd4d739ae613442668cf29ae733bc26b8d0e9a07008400e8bb88ff7072c0e380990cca01e435b86df112e474c071825f046213ec57180b10ff6013c6818c6b17820b140398bf11012205456f4d038ff6013c04c86b70cca1b7c03c8897046213ec12f8d030a6201cc404880722b2472c25384a50c76198c2a5834b271631c2681c099198f19948de42318d1e0a3411848978d1e331a3fdc0990cca) (ReplayFast.packedGroup 6 0x163c6488c8d1912303c078c57b0aa2062451c409981e2026463b8191173e138c69f814904f232fa0a4c0f103222e7c68b84e31a7e052467d809918ee198c26392dd01e206445cf8d1709c634fc697814919f6026463b8663005e131c0e481c5095249842a58c2b006604f41a2810e832334bc68b804f029233ec04c8c77005e03c426385d30bb20af4629858f0322148c03a8277197d148e078806b0292139468b8cfb013231dc331802f098e10342e58809100e45648e5928b09524a749748d530a96356434286670e463dcc6a7874b0f6a456a15ec0f100d605242728d17009e33ec04c8c770cc600bc2638b73037a0af451a807323c6326440482bb00ce456495d8004857b026463b826504f632648cd8ce0844b47849754099844a003401d8098844b052467d80f1098e089469f84e3173e34bc68b8023009e0af4291821327ea338412f828d034e285c03a452381e2089469f84e3173e345c027814919f6008c69784c71856148c12f828d25d6285e65f8c99100e4bc43808a168a4703c426382251a7e34bc68b84e3173e013c615819d029233ec2a8866b254e4ac46ac42bd81e2089469f84e3173e345c027814919f634bc33584c71aa64a2c44788992396204494e8d590d220af46158d6125d50af60788d2f1a2e138c5cf84c7029233ec6a9928b111e472c94e8d591132204444a88c90a9e17642e58567009e008c1098ad319c2060c4d880750b66326412f857b17a108960a480f10392172c2ec81cb044a2e7c15e85670a462b4c5ffc07d0031148e0788225173e34bc0a48cfb1a2e1a0432b84c70392072c615802d24c2223c8e592e918a6017c00c42bd81e208945cf8d170d0234bc0a48cfb0cae131c24b8ce10a4630ac98682bd04be09c42bc857b193235645e8d17118a5148e0e481c527ea0dd40438134844b345c1128681029233ec32b80f1098e148c9ef868117fe013c0a48cfb004603c42638bd1100e01ca5e8c04f038e1c048a180e700ca0bbc11f8c988a47013c0a48cfb004603c426381c50396071c5e8852317fe03248a184fb00ca129c0738c99111e294e17792fe8a47052467d80f1098e2dcc0de851f809e008c0398809100e148c28f915923964f2c1a5414982924b6c5e8414981e2137c5cf84dd1a7e0524112c285197d052607884df173e34bc1128c2b033a052463b81cb0392460c00e8d17009e137469f8681098e01d4403870123964ba4629806300ce2ffc64c92b9197d08960a48c77008603c426f8b9f003a345c0278d2f09ba34fc26381c9038a47ac1128075078223b447a8d530aca294a112c677008603c426f8b9f09ba34fc12f8287044a08d28f5c04301e2137c5cf8d2f039207140c181a7026a08961b48ce0829303c426f8b9f003a0524615804101e2137c5cf801d029230ac26e8d3f04fe196468b8d2f098e07141128d5311ea23a49ed891d22fa314c0c19311043508960a48c2b01e2137c5cf84dd1a7e09fc32c8d17039207142b28137030624720a4c0f109be2e7c26e8d3f04fe196468b8d2f033a2472078d23b13ce03c45ff805d261d03c64f3923b01e2314c02f930e81e34b3467d923b001a03c40a48b9f0042007463b8bd10cee4cc20a4d23b1a2e03c40a092cd19f6174c2ec92db26ca2f4403d802718ee0a546708d2f0b1e4d8a078d34b247607940a4807b01e22e7a0a4c1c71256063469740f1a59a33ec96d8bd1012e4d2c12f80d32626326491d8047001a107c2068415197e0c4417482f501e2265c0a48ce128e6201c91a822523d54d2e9a58b9f26cb05049898c99259a33ec0e284150836071c96d809117a207944a381cf185606bc67083b926af0e2c4b5534b81a64c4c64c841f082a071c65f831104d60bd4539c1e514e54c4e4f3923b00c24c3e68b8b9f09a234ba97fc701047d4bc613580470d1a0144629806317fe51e447252cda5e2279a078c26b05ea063c1c592cd01e14bc668b84c91a5d48ee04c923b1a7e4b6c67d947500622e7c973c4d913cd4b6e01e8515240d4b2620f840d038a072c06480cd00760b9295dd0cb19f6198c0e281cb018e00e4615928d1a5d48ee91d8b9f1a2e00148658cfb253313344f3523ba4760264941c031011948ee20f840d038a072c14c800505ca00c406351e38cc600bc8f18218a3d70da461551e786d215aa0a4c81d0e0208f406d81490fd54656a3982cd18c925de4bb81f712b544064fe8a010f9e277a86ecd1b199f315464e80511a65312e2fa843b0f292f06667826b194d2ebe661826b19392e2e65d84d319652dde50d8aa89113217c4444adba1ba25724eec5a3028a312a4bac1c7038a25d44ee89470402256a4eec20703f225da4bac1c7038a2772477c1f9130d1b3e3678c81050a3252367c26b04e632ea359c0d914e102c61408c84810b00140428b7900ca2e0c0318b7f01624654359829717160e2c5bb8b8712ea2e7c165840d083e0ba420d84150772266a359c005001a2e1c0428b7900ca02c4206841f12ea0ba48808047173e2ddc1658bc10d1e2e4c5c1868d00c62dfc2ee84150b962e0432e92271086211c38088ef047e4a241778395175605fc37f80e9171e146c35987b509fe12543678baf0fa62b6a8cac005001a2e1c0428b7900ca02c4206841f12ea0ba48808047173e2ddc1658b9317061a340318b7f038e29c440f8b81244e)) (q (ReplayFast.packedGroup 6 0x91c11a8233057602d427d87190dba1fbc693414b898e13640588cee81e301e4002804700e20b0c26986810fd6019c078801d00e6202440383c1102a472c476814b17ca4ba45fc414b800a019c04c8671001a106c2ec80970a4a052c61e8c550d6e1a5c8f686ff0df6091c11a8233057602d427d87190dba31743f7c73f0f6a1cba0a5c681008e08e404c8671081a172c92b92e915ae1fbc6998cf31a721adc289814a8fdf01c498340f18d02134c0388bb3176e03c440391cb25d22f223f5c68109a600140238099083e105418887eb003a2efc5d98bbb11e2149442b8bd311461adc2628189179215e45ed47eb882a107c188800509a6011c03880990bba174c2e585d900e6201c38087eb17da2fa49378c010d6e1fbc0c48c068fdf35bc5fc47eb89a60014023807100e6201c3808415083e0c4404c85250fd6330c35b8189199635bc65b47eb80e2134c04c92b924f61adc37f8ad71ade324228fc657094d0b0e002804700e232ec5e68bfb003a2a8c03988070e020b0c6278067192a1a3447242c397f62f34002807900d605040348099001a2a8c2928d410d2e1adc023867105860aec8e082328587026435b8097003a01c420685cb00e620244038815239602d492b84fb1a92052e66e86dc80f3001402380710132107c20a81c723de340c35980731012201c8be91cb058601e41778311062e019c123851f197631cc5e68bfb189e082c16280970fde18ec538814b0989147e002804700e2340c0398807103a472c8f78681098a147c5f38bb9186e025c06d814b0fd5147e002804700e201cc40391cb0d02131440e88090a3e2fb45df8c3d012e1fbc0a580da8a3f19640388681013206f49858b6b1766147c57242c39a2632cc8f4919918d901e6002807900d60a84127804700e2026435982c3150228d41fb930b152b1c3c5e94a81a52a0262161c00500d60a841278067008e01c468180990d6601cc40391cb101245f465d8c73179a2fec62782c30416149492b8cf70cc235046a492631a891ace8f78b8b1546344c26c8cef15c6282a03cd1ef00e2071c03c83f715022a8c8f48bf50d662a52551c4d309a234aa540c07100f217742e985cb0bb226045408a3525792a0600280471a0601cc404917d07ee1bc419091991a8128d65f3852518f10fde6598bed0a4a330a03ccd0323de0014023807101321adc57183f7171632ec65780730cae20248ac84a70dfe13ec321807887ef01c44c091ef064225fa0c8c68724de08fc17f8bec830f1c3c64e41499ad233da078c0770a422a02058c51322fd01c604c825f016205240bb867115a600140068233057603c411a836b06d21b3c0328067008e01c41428c27179a313c5fd801f030e025c6898671081a172c20d85d90a4a350435b869723da1cbc97087a10dba13ec28980b515ce20549d9407181620524367825f02ee2b4c00280650ce2003411982bb01e208d41b5836900ce011c20685cb083617645c58cb317da30545df8c3d012e149400f8187198601c435b869723da202439792e1102a1e849c380b482ef05dc65d827f18c905de142827718e50526058817704be02145c38b9b15a609e45c040f181e20a1c1428caa81e32a8c65d40b18162097c33292b0816302c40bb825f03222b4c042800500ce018c9b68baf01e21494659826b191903c65f6826b17d102c60bb825f03222b4c0428005016230f41358c3926da019451a40b196e6106c20a86930786174c347819104be19945698005001a08d40bb808501620dac10983c50bb2165c324881f0b9615ac5cf86af07ee0fac5e0911d27de05241358cb3182a03c465b43f783660fda5e0c5d3272e14c436e4b9f8b9606440bb825f15a602145b9869301621994002800d046a0dac20a868f0c9210345e087a1092a10542e987c104be199435786dd0a624402058cb9f016232025cfc26b04de32aa5b9c25f26c12b4e01d8ad2832305dc579825f03212c963498665185d2bce6308c8118ca09945c347f98ff24b4a540c18b176d291634b92949473059c0da496b835202220bbc177083e10540e38a4515020174030831112d631046558bef190a079417a896692d72a040bb841b082a291403083b900ba10342478a3915e6071c0f2896d079a25aa579cbe904d22fb2569c67105c208ca540c005006251d2522c05f000a00c42914a39987209a461e45238a2e481a0c8c665262d05de51c819104be05dc291808c947306440d6825f00fa01740308a3916ee279a51cc5d30bb2163c20f8415083619949b6934506360f0c51a927b14722fd46918d1b1a1e0bfc1ca857d15e528e620a85d30f8217742e585d9038e28e46b28c01072a16040f28a80947314945fc8c070af60e5457986f5164928d65f28a39188d064612f8191146a0174030805f187230f45f28c4704da313c9b68a398a4a315251ac25f000a285e018808883230644503c00d0a4700c400242bda38e24a20c4c6950dfd03c62bd81c5031203c45228a068323286c0a0825f0ba6172c2ec80910112131c271804700ba01842c791890ad205240c8867104660b8415e8cf7184e344c0788d2a857b1a0c1368bed177e32dc6599305182906462ec85cb0ad2174c0a0858f03220af429180f118e2099c69545239a26099c63642bd98d6099c67b4191984e099c60641498bb2172c2b485d30282) (q (ReplayFast.packedGroup 6 0xbbc17c82f5174629145c140d780a201e4042809901ae014403c8085038e480203cca07013201e4291800480f301e403885d30bb2018403f807d00ba017c2c78415083e0c440e38981125a258c4c78145041630f203cc0990ba617640a5800500be163c03c80f1196630f465b8b7707b103c6038814b000a1054030841f00ba0c4407880790ba6176402f858f0132071c5bb820b131201ec49c420b98720bd45f240f18ba6176402f858f038e26bc4c089b312ce01ec4ee893080f3052c00285d30bb2017c2c7841500c2107c02e831100e20264663807928fe03c414c898081e3001402e841500c2107c188947f01e226bc4d984c123d1052e503814a83231a3402d870123ea08fa078c41f081a265c4c0829905c503560178663043101e66598cc300ba1aaa028c09901aa01e402885211ae501e604c805101aa01e4290820b049619940388cef0296001402380731012201c8ac870103220194646926f1a361adc34786fb0c9e1bfc16182ef0dba03c411f41918ba6082c2e585dd0bb2026402880d50a4233bc0a58bc5049601e40388005008e01cc404917d1a0e4af440387010cca0afc68d819114323232105c0d500a2026410580798042008c0e281cb0a42477403c8c6a8417035404c852304150bee1468ad284170264028866504161adc347864f07ee0bea161c6b7081a172c16142fb800a0264028820b057e018c03286650d1e1adc027807100e6202c431880723961c04125841f081a1b7c15d82e30dfe1bec177833105e230e492b8ca30f6a4db465382970906321215fc68f0d6e107c20a91c326da1a3c35b91c10009082e027807100e6201c380800504960264028866505f60afc34980670d6618ec3428bd304162f5c51a46b3809e01cc40391cb098a1acc62a857b1a651ace2928be50af62fe217dc04f00e6201c8e58701000a019403182fb098a1acc9378c390af63242359c00500ca018c66742fb8d0a1a3464e42bfa4f651fc178424b8132035465982fb00a219940388521195e148c65b80231966013c2e985d9000a01cc6b78807057e332c38091cb0d2246ac3548c810496019c2c787748a43137463e42fb898e133468f40d5801a001401e80d5195e0bec26b8cb685f70354659800d000a00e406a8c150076319401e8caf00360264028866500e2013c3c08cab164a14846618ba70d5503560068005007600e401e801b00a201c420f84150d661a4c17d872f030e0c5c12c829101aa013c3c187eb0fde1e0451a47ef99fe14945f847eb801a001401c8c2d0a4a2f8a3c1cce50a4a2fba3c0c1bd0336494c42540d599de30846368cd70cc60352397c00d000a00f46b942fb80a21acc349800d000a026433286b705f647b2359c6b3001a001404c80510cca14840068c8d193a2e9c92646b3801a001401e805100e2026411c804d1ae61acc5d3947f0e5e201c380926f047e1a3468d472f803601ca359c00d000a1994290c6b70d1e193c17dc2fb0d6e0fde20685cb0df60b0e66e82c285f71b7406186de8463067451941bd8cc64a8a0a4c1491266041c4a741498216042449440b5902201da028c09900a202d4263836716de02d40288099098e0d9c0a440f189f64c8a067c03b003102d60678051013207140e58d1301e202d463940f181e233dc0a58039184e198c027802300e201cc404915924c234aa078c099007a146490340d7801a148a067c051019e035c00d814a81af052c04c80d70a2e03c206bc03b007a003405480710bba174c2e585d9057606f48ac917d23324af406b8c6a837b06f44048072837b072c0e3804f009a012456840f1838a033206bc65700e206f4027868100e6201c8e584c505f61e043c187ec819f014406b8231141602a40388099037a07140e5804f0d0201cc404880722b245f48e584c50e1e2dd41fb82fb19fe03c428c91990576033a17dc6150cae0bec25343f796ea185405481bd007a00ec67f8c790cae4ebc17dc4e9279508c604c801b0046008438780f080f30b8403c40f1838a072c67f823118f1035e06b83f700ca450a06bc41f082a0c4c0788cb31986149406b8bec8463146417080ce830f00348a140f181e2013402880a900e206f43878b750296003400d803b00e631e417d8a468297148c04c40f1830e320205ac2e1007601e628b80ce80a301c404c8005008e01e40328063016a03c40a580511776323461c801d0d0201cc40391cb25d23242028c071000a01e403280b5013203c40a58051003a2a545df4051800a018c023807100e6201c380839b04620bdc6598c3d00a232da118c00500e2019403190dc829700140238cbb179a32546a0801d046102d604c80b501e31acc551814b1a2502d603c80990d6e00140318065008e01c407880b5178a3234623801d00e6201c380839b24b60bbc0c48d22816b01c4002804700f2019403180990d6e03c42908bbf016a1a54970871917bd148603881c7003a01cc40387012396148461c839b05de039a290c68101321adc92b92e919220e6c17781891a7103c66898bcd192a313c00e868d11c201cc6a4880714a6062205acbcd176e2eec5ed84d311c101e603c80f1016a344a161c5d3082a106c2ec872f0f321ef205acbf5196601c45e28099029614844038701257232344048815003a025c3388005001a106c2ec8a0b0d6e1a5c8f686ff0df6) (ReplayFast.packedGroup 6 0x626b2cd6500ce0c425e8c78917a1359618b83111ac31a5c12d48ff8bfe23fa6acc47b1819354e00680e49a3f347c4d94d4f81424fa26a2cbb301150b5e303844705ad350639186b10e952f8e0998447038a181c9cd88d50dce2f8c5b74d3f8c2e1d6c40e859d0a7a051c9e9455786ee19d41bd4503914e22dc28185c10aad1e5e21c82d524721e5a5bdc33916f50976349825c9a7311b487a4d338d321dc2697c46d2251349e13e8fae994f329c1de4d238bae17242b44cb78d1e32da68fc36d286d340e6818f65267a3742681cd0304e609fc7a548b18c3622c268dc05d00c20c4268bc16327cd341e83c84909a07369c1338db699ff11b42494c998d2232643b84cfb8b9e02e40534cf785020a141358fb899e71f840494cef88c25002672cdc71bb609b470d4ce186720ee25d9c05f176533760f8806321e904be222812f017e076266bc089142e00cc0ec4ccf921a331e876881c998732fc5c68283173932fe5c48cad050e32f265dd1d30d5232de34887c0995f00c404540c58c060312655cd811b0e09f46c54ca78d32019412c4ca38d221dc2070c00f01c1327602e92209933191c354435f86be109264ac05f02f93246008817c991b01849c14c8980c2096a37ec68f0df9321680290010e0e400a640c4c70d4131f6153829f00c2486263ccb4b0b522d6263bd30104aa019c2c948fd91fa1cea639c161036931c61f08a3898db1be48d04c6b8d322e3a630c747174d317620982ea98ab171c2c74c538c36433a627c05d00c606ca623c1650b25045624e85048223045400181109883171c2ea851a987b04b419d8c2c987305749934c3780ba0232617c6c905560b42616c157268530ae10f829e984306ec0da805f011920160e4833b10092fb606f8bec981f1fa43c042d7825e0b5a114c2292411303687a809b1789301e3159104980302845e24bfb8e960dea5fcc11d025e00625fac4f517892fc632192b497df1064205837897db037400c4be98a2613925f3c1f1222605f23fcc7f901d92f9601f823297030cec00c480b80c2202a3b4c7691701294e303844714a6235486c88d30dce2f8e08e801897bf0c4c5ed831685b3436416c81de97b7019412d4bd783be436401c921c97a7087c1504bd1867a10925e6c6470c861dd25bacb7506fd2f2621282b10c9d2e8e2228ba2978b07c487a806301c92f0601e84be9777005c0be4bb98e52193a5dbc5170a692ece02e86aa975f018412a4ba7895a15b25d1c2e5173f0d6c2124b8f8c5611ec3e04b8b8df2193a5c0c7630c9d2dfe158939e96f711cc2124b7990be511a099c44714a503162228133018a07825bbc6c728252dd620c82ea96e7049422381e096df111c86c495b9272256a241c4cb090512c627184b084971a34125423189ae08c25b5c1c528cd26c602689b0908b13444224b2589a235ba087c663021d224626a88908587135416146e7801e1b9a1fdc67307f52ba623290ce8fd718343f54ae78caa2952038c66100e12b9623a942095c709c497a4ad7888a49e2568c4db27311fd60169260873f03e41cf405380a64a1a0e1c1c30fe92076230881c92eb18bc4ba4aa3805e4eba178c05b05e12a5602e9142950319d4a36410d8cca043253ec5ed27b929e6221941a94e3135c94540ed805a03b2529c6032029291e2fd93a0910f19ac4434a4584da4ae251ac05924ad28ce2368840943344648df48d5838a2352469c1c711a5148e22081dc86cf19c4291436386c60d9a17cc67305f1282e02193a893bb110ca0a49b38c1251324cfc4e1268d263e021923492b718ac0688781220a1a543ba493988da515a124c4790df2092489c492d8c4a18e2478c1df28ca032a44bc449025a1d1c1bd482d848a43f240ec6171d4d0fee25b860707f52056225938e9017017418a47ef8826101c17247eb8b3244423c1c47110591e06315847b0f791cbe0af847307711c9e18983170136476a359c445216a0de224cc6db09311aae23d92d08a5313a415593208a4700ec17082368907008c32b891d0d02195c91b802311d2239c8ac91cb095216741a540b387aa4cac05943f7a45207c21ecc6150a7a14a42c2439b8042196448e436781ea1c9a17dc04d07350be6020937c858709c49a742bf80be03cc0d4817c84974ba493b92808417360c1308d80829739c473c82651b0903c60a281471505033e0e481cb019d035e336926c80f307dc0ff895a80e30d5410d40518a261b72023c05100f22e4c028807900e22e6c0238b97010a133ca3a803d1aed01c604c80d7083e105407883170622011c0288079010a145c5cb80710392072c17d90cb25862e045c78b93057600bc264899f0aa22dec01c801881e3035c0288079013203c40a58693252a2de444b8ba28297014403c8b8717362ba40788a45013103c6028807901ae2de45cb8b8700e202645c182f500a62e4c1788857114603c45cd84cf0a4a49fc5d192ed175503c602880790132035c5bc8b930a4a4dcc5d1404780a201e40428099172e011c2638367171e13245c9404780f201445c9805100f2035c5bc8b9700e2107c2e984150bb2071c023831100ce091c5bf858f0af6079453c40478132014403c8b8701ae2de40788047172e01c40a58067170614941788ba310ae1adc451818924fe2eaa0a5cb970ba617640e38b7f0b1e15ec0f28a7c81e3)))) (q (q (ReplayFast.packedGroup 6 0x1ca8f9c68d23e53eee6e584c91b993d56310925c9b833d546d88de504c637027aacfbb04f609bc7aa4fbb9eea09947dd53bb8bfe159a8e8d1d10955405600a90149a0f10fc6835151805e4eb48a884aa95431b2c55053b58ace173431c4a1988520cb43648a188f431f7c3d053b38bee43ca5bac445043e2dd2884c5f50c66455c88452dfa8d61b743c592dea3df0cd48f7520d86720f8490653af887e4dda9d4c4770c564d4c9d0c1f102ae2fb29cfc5e912b9485619684889d9f0f1c2444e738efe0aac90a8ae8917329f439b88b8995732ac739440387c6100a630c12d18c10e6e13f839a908b008442246e7838a1b9a22fc45f1d9d20b61f3882c99ff110467f4c2d823630b2629c46518a54d362fb892c80e300ac0384f51883e011c362840d05d1378e031934c90f710bc43d4af188c22bc257bcf511bc516ae22d845708aa2bda2d2c5ab0b494e661bc93cf06ed0cee08c833aa6cb19a49b25397820206c29cac47d08494e3e009800d018d2f0628c8bc0a71745c42c642b7856e1b0a9b4d0611bda4da4703538788921e929c1c411080e0de29c0c0170022032a114c44505ca08a41744cc38c121e9265fccc3197d01e63178078a6fb150c0c04741867a1d025bdc1c716f5330e6618281050a337a7d7cbf921b133de67b8faea6cb00f425e5061a6ca41842669080a6d3132c6fd536589a61364829433b8a8e0cea4f5c5e50bc627aa478c6092282026c4784b3b8cce19ac1bc4a2b8cd212f2495c75b1675169e2d38a290b422cc22d3c5a70b3228aa03cc079125608144a3407980f207ec494536388921cfc3d2535f871a2ad29a7c8c30b09378e7b18fad04ca373a67bccf71bc609b41418db89bc733dc6df82691bc53d467a88dbd04c236ba7a8c27704d63d429a5c3ed025a435a9a3c33908ea0ee2418c67103990cee19d8830843b190c10e533d83f6080453247418e824812998c5e70bca27c24ead381128125564ea820712a94cae4c3820712912f262228bc8a47711d43e044b78cde12da5e0c66f17811d8e23a876324752e7e01a8c3686cb0d945cf53278f0e0ce49af4a3d835207c251dd46312a6081449b4997932e28f42cc8a3a9f5f4c9c7d38faf050e36da993d3271ba209c46e4532784e609bc7ee4b478b4e16ac5a35323a7de0dfa986c06300ca3382194d453040e08044a3431d86520c72615c3ed18552a5e317938c863b26b4986831d152d4c8632586430e954c4e4b3896d0646258a71ece3d059a3d8a988c26d05e10c7618e898696a3179c2f285e316a14c3e98781ff041225b2987c92b040224da5fdc37b0e46155e2ab8bfa932f16842d38b5686534c3c4cb832913012eee0098bbaa61f0c7c191897ea61b0c744ce530b802a003409e4ecf8c32053c0f34e499c92073c767482388c20cac218877f10454c1e574913116ed4c168988794a6030cd495152ff82c609441df413f8c1204fa97ac6750e9945ee391874d0c8645ea978c3e307d20d0a070c05d01c2022a435c0bf024607621d8c3b110d54bb601892089aa7003c6a952eb835a07c2745c00f001a038a73bc03501112ee65dc85de995732ac1438e769ce739cc745827f19554b8627285369ad30a7c14e80870d4d21ae07c872b8e560d0a1ccc4610eb635a443583989abb10cc6ae52bda86e045c95e945a9abb17bc6ae52dd88d21252961c60702464b0a416c15910594b6e445881ca1ef186c37690f69f1f0aac7c752d3829e476a968c16500ba06e2966c2731f691e462308d68858310c41608351068e1e42411c6ef0556208a961c0c103b54af6a328beca57710bc3ca52b99b9e37442678dcca56b3a9c6574bf58b9e2fd2951c2ab08622082945c0e90d354a1ea1b9465027549ee8708534a4f344cc8c34499889a126293bc44d08491ee62ff87b90a3549b63398750a4c719c436e5261802e0054072525790de4fe2929c76b24c9493639685470685433e22686db219e447291dc341077548d61228471227148a6a2b8772a43b005c00880c8a1831cdc2f681092181481e3f0925ea3ef11a49e84d698c2e35a28fac43516ed44ae236912aa3df051c8ed43bd867e0ef28f5c46b27a147a63918770a3c71c8ca2e8770860f09143c1831508320c1a8eec68b047d20b619f882ca1d7150c2a083429a9f0c246a74f8f88ba1bbc30b8f8e8807091423690ea859f100c1a382cea3b711843ad921310391e4644089190f2145a63369168994f516c0af8ca70e5d471e156912523870b9401d91c18cd608d28d5c6670d52192c3a651898cd60b9a73bc27b1ced0d660858358a30717d408593faa287190c3a6511188c24cda4b7c04312dd4406333874c90ef0aa443b50fd88d6124286ec011002a0222867c2e905ca42d601d921e9a3f112468f8492a0f3116c99b4b8b8dee2e2a648cea71922032a34bc6970df50b5621582d4a02b003409b4f73862e0c4c03292009d4f004c00680ca9cf311243a386010f49335e23b8cd701be017c0f64c799aee00d41bb4aa3898e2a8a51fcc79147d38de32586a89bb710f48fb4dc7856602ec9634d8b8cd6199c1be4d878c9a19243ba4d858cda1b7a183c7b5060d360e91c87909b033f7c7ae82cd1c6d35de1bb8557046535ce02e92009adf19c436f4d698eb61eca15ac78b05690c1e18383ba9a67192436f416f9a660c520b4c16f02d2) (ReplayFast.packedGroup 6 0x488664b804d197a108420b83131a8649bc292885717fa0f0403193c524422f3a939c7890f0e1dbc3b88573070649ca669cd1504be01cc619c4d11a59090612080010549090612093110ba2105c20e85d718121a44351868f077630cc2c68bcb0f0a1e1c58f8b4d169e2d243e2875b1af130ce20e8417077630cc6698d249867107420b83bb081e13445e584911a7a34ec6198c92907b187c41e5273a54247ca120d273262200045ce866b17d62e145c48421082e1074348868f07762eb4189824117494f960d3819b18494dc6329891ca6234c4466a946324e6337c3478cad19ce2f2c3888ceca62300041528001171a33642668c870842105c3c3866b195a2fac351868f0626339c967c2f715ff1bb457f527380021a741524de389b24f92669c421082e0c4c65a8c8f04823472619c38d1865328e68684cd176130ce3c2878716362c9c3e48b28981319ac5f5c78b0f12193a5e5c40f15b3105c3c28787091e1f8a566c7890f0e328a531c5d10f0e175c2c78772943f336c2678cd8909b334c4ef4241871a0bdc57a400185160a540008241109a107420b83bb098e1084207889f0cee287c66c8cb5191e34941c68a1b279a123c68c82e9178e12041658ad8943f133ca298cb8909b227ca31884d13d332d42678cb8913f227c26584cf19e9227e68884d519e121363218695289a108420b8313098e103c26584cf1926336c69a8cf505ee286c9e69421091e0ba45e5848105962b32120c001052a0a2c14c8421082e337c64b8cbd1a2a227c1c68d4b04821a54189884d1a85227e65e8cdf081e105c44f848f09022c6a44fcc971a2a108420b841d0776090434a83131a8632f4426c2f728f90906a318cf9044f132469640018532000468a80010532097ca3b8701052a337c1458c97197a089c62891cb0f0e016c34682f1251247cc937805305de0e0c50f857324e6350a113c78b0f0e015c940838b24de19ec11e944b1a850006a3b8701052a0a2c12f878b082e1e1c20e89e900020ee4113868304821e242e887870bae310c4268c5b1892163c02d877924de1a5462b484d989a227c624424180ae4a0492d823f24de339c67582ef28e9089e145841d082e0a5400083b904be51dc4f491cb08421e242e88787187651b46478059146a131465285730ef21a54189941b17d607c4073400184be0a2c14a947713d24c444749159000219ec34182268003097c145829528ee27a43808001109a291411f824105de287c8e5825f0e0249bc1208383047e0bbc3c387730f161e1c2b984c5290d287e1c1947723960a5450f8ceb19b249fc66d4a1f84be51dc38091cb052a103c2e884170b9247ec604848f1a4a12048f98573057e4b3c61990d9143e021c5318c0d039e2f7250fd1cb23e615cc12f8de2909b000412f828b052a51dc4f491cb191e13142b98a1f28f6213250fc70f193d2136652927f1925089e14580350f161e242e485d728c6193c6458675044e32840768c11035203cc9b84001a902000412f828b052a51dc4f4931111d245643c58787290a016c4268a1f05ee521ea3a8d1c943f016ca3f840f082e123c2408a1f034a3442426c421082e0c4c34a946319e2195c2548d110a9622349358c231a4206a4426548585160a5412f947713d251fc2078417091e1204a424a1f95f2021c50f548184be0a2c14a947713d251fc20e84170776103c247848129025216a4289e7010e28baa42c1a51925520602d8d25071a2c6aa3fccd900b6321a4f4c701190632b44f48ccd071a4a2465a49e98e0251fc4749159239632e465a8cad26b230fc3c382f1251247cc17783830ae649cc15f8cc518321bd44468cb109be27a2a3bc28b0532097c4739477197a320ca3fc6830d4249d432b8cc1143632c2a3bc8e7052a0a2c14c825f2622337c64b8d1528ee227c696547785320a2c12f829511ce4c4464b8d150d1a016c6a59477047e215c45191f30ae651fca3dc69528f551fe2108417062651f666f840f082e123c24089aca8f71e243c3876ea8f3190c3b754778532352c1458c970f161e1c17782f71a8651d634a8704a8c71e2c3c486770c9d512e1778704a88f1c3c6a85311a896511ca3382ef28ea518c9888cf115c63442988d31110ae228c8f9857328ee1e2c3c386fb0d2a342444f8cf4a8ef016c3c3865715c6242c9338d3aa8eb1e2c3c287870e321c548998ced19c651c63f090fb0db951b63408683191d519e3c380e8a8c7323c9ee8c8aa88f1e2c3c486770c9e1a54a2387151436326aa23d453288e1c54a31889f14363462a31ca1b0011511e6758a550ca6511aa29c7152841512ea25944d8e1e3472a25c70f0e2a35449ee8a1b1a01511e50d8ce2a843286c698541b8e02291464f8525191d505632b86551a09504e506853127dd5016346826100a61c0c06a47a188861e8294fd29f01a94fc61638218a76b17dc9da53e98bbe004c27c4e31858e38c29f3c061006a0a2c0464137826e509409e53e38f9e4f8a9efc6cb0d9227c29eec657099648da8e8c44103b142d62bc86890ebd23ee312846d03e1214e011865b0951206e33191d08c7f0dac85a424b84c6092a2d9d3a70af618fc2d9873b11f6231a31dc027058a2b7c429881b0c76212c0a9485380a62b7c40b8852a36746cc94453db87061c0494453d180ba022a9e2c01d27894f2e02693c584d6)) (q (ReplayFast.packedGroup 6 0x131c0cd421d8f0a1e1c3f04077843a01dc95042279052206210ec077148a02c60588b94831f01e44bb893e80ef000401a818f238225bc03b889f1a2901de000818f12de00d48e0841700ee01742e8805f03ea01841138cf9043a3112113c4cb044d063e2638001031e024210ec41708420c446458bf319620bd41368a72831f105c03b805d00be01843c584210f1210740c78bf7191e312410e8d150cd6193c1888cb50d220bd41e18d25072a26aa10ec07700be31240308c8f0002105c20e821d078a09c41c583b91309063e03b8183068a017c030818f099e08746498c4d071609c48d9421d898e17242eb889f143e283424b91e6831f01dc02e805f00c2131c000818f03370004357418f882e108418885d103ea2ff465e8c9718a20bd40c783eb03ca4c4a0c7cc51192e105c20e8aa519bd01de01a84c700020232039d3cd05d100060008073196a0a3468a878b0f0e1c3c34b8d1c8097012c0c78de28003000403b8073051a2e745c4878b0f0e1c3c34b8ba48163133c5cc407780e60a3403b8c3300e60a3403b828919be013c05894630d32352c0cd88a51022087400e8bcf1a5a069c953854b0c59066e03b8073051a02c4a318699033502c6039828d00ee013c67c802301620876039828d19a502c640391cb0162066ea368d4a81631e2c3c487870d3209043b88573048a0d2c34287051a8501de039825f0f161e2434084d3016219dc8f6807700a31e2c3c2927503361c3c0288d5083371e2c3c28051198101de0cd80730162518c34c824f049a097c269868111ce472c1a5857311da0f0419b821d00ee060c0be80f327c908766268a351a75066e03980b10f161e2433b91ed051202d6656870f19cd02c60398289016232b438c821c81630b840398289016202d46648719179635d205ac04f04be1e243c28675016a0dd40cd8de3101245643a5854b09b1066e241802309a61a043bd819b16da4f7447488e722b2472c26c851f069617ac29e855b09d218542e140b58f121e1497a40b18162069c67a40b189a61a0412f80b501620d2a05ac0b5114902c62b9807309a602c462282fb1a124a7467a42fb8f121e1c34c83b70ef102c62b987890f0e28d40588d0885c3134c34080730512097c17092f311da0f0403b81a119a90b8612f84d3009e008c9ec92e284831e243c380b0843b2f2c67640b18d321dba039c0b111c200045c280731916097c6478483192501ce0588c8f0162097c12088e100022e1464984d328c619ec21085d1082e01cc00e801f177a304428a82f9194223d447391cb06964a749748573194a30ec34a83ab03560c4c0bd8bbb178901ce058825f048223846418001170a324c269804f28c60a5c3c4878500e61c541e08c9b11da144c47a821d19422f4c97a40b184be000447082e10162239c38082fb0706472c5cc8b950f0e016c267927f23e64aa45d642fd899603b217dd289172902c6170800105f62e4433b88e10d06097c3c58785016249d40288ba081630b8400082fb17222e2447084c70e2a02c45d042fb80020b84470825f27ba2e52170c2412436238417d870111ce0bf4269825f0a32239438a8857078201349e2878b0f0a0f7c5738bd905c235521efc8e105f61c04473825f05fa134c02682410a322394387871510ae0f049e288a323e615cc3c38c1917ba1dcc34a83df288e0d9c5ea4bdd8f161e140048bdd05c30b846b74c198f161e1c37d92731acd23969ee8cb08a33238417e84d305f61c04473824104be486c28c92e31991146612088e105f6215c1e0870111ce0bf4269921b009a097c9e2871511ca23d45ec851906ce3552472c8e104be48dc32a8d3685fb0bec38088e711c2090412f88e52436505417e84db1a21136632b84d9252d23963c487851832315c4724c198d0630645e18cb4983332040584bc38e2a346217dc8e105f6291626d84d31a21239632a8d2085f709043c4878518ae097c12088e111ca306494588ed07825084026825f048223844728c1911da0f049e288e724de291417d82ef17e62f0c04d931124b63114031939319e14c46680878b0f0e51d4684528ba82a097c17e4c198d060134658865724363324350865711d223b48ac83c1252e03b46f1854b1832060c01f8369027603cc0c58c3ea4371e243c28c5691cb2384120825f11ca358c3c48785196a4b8c62b8cc89ac723b41e08077034632e2372c80723964aa48f945198cee1e2c3c2836b043e35545ec85190dc9315e1b592f491cb097c4708683148a013493788e511ce23b41e093c5180a0bec1779466980b472c6028bd5013634d468e939325d2018c62b48e584be013493794630cee2384120829700021e2c3c487850e2a239434a8d511a3a144c69a86e511ea2f4c97a8d6291cb518c17d82ef0f0e4a2a470c241052e000412f8cbd173a325c988944b28f6010ca31867b0d2a34546a588e118a251f442b88e517fa486ca26547d914651b2a3dc241052e00045ce8cf90046512c9888c97197a097ca26885707824f2aa26c04d289a352c68a946d114a51de40893caa8db4a74696544d8f161e243c3869512361c141c182ef0479512e9888241052e00045ce825f2441508601193caa443325c0268cbd1a8649bc42b88a30d0e34b468a92e92442314290dc063003a007c5e7921b18514c46120829700024a865ce8c331a29) (q (ReplayFast.packedGroup 6 0x69c48340ed8842103c174404b809609340768d15000219ac5ca84e3127a090468e40ed849a066c0258077000233c468a865b0cd60b84109921b18463484076888f0d5219ec34786911a3a349435a87210fd90b860258001082e107466c8c090d221a4c6928c8f077609bc9af428d99b2105c20e86910d2634941708c8e849f017c4b5424d8336012c38a8cb4848300d437480770002108420b93e7186e323c5fb831b05fe26ba0cdc04b19e234640008241172a20c415d8ad3178e00a40cd8d15196a01dc3c28787036e13ec28f8893102e2b7c5fb8b9f0a621c643f08d28848300045698bc70052066c68a8cb500ee1e2c3c3870f1a3a06dc34b84fb191e147c8f093ca833732d433880770f161e240cd8b950482323c349864e84831e2c3c3826b009a4f2c403870124de342c68e4231a4d645148da41b78f161e14931404b849a093c34081b70096090403b80010f1217243c287870bae159ca0a828d1a0a1a8447388eb239621c49748c450462154c60f82fb09ca2e4440c929d06960d141b48d090ae6167466a88e107ae190c92442319a0a175c2e4856700ee0004207841d156e139417d8c1f05da08c466a42ed835a0664508428d849e06dc02584830d0201dc146854f0aa22ea461882fb236a316447391cb25d10a362eb85c90ace06dc0008ac2849f06dc025824100ee00042e885c90bae33e412685671a8e153c55b84e5051a093c17d858f18a215ec560424f99be351c207841d185208c61bd8353155d06de025824100ee00043c48785049e13941768cf9173a013c17e867527ea348c6148753046206742a8836b036e4a9c66f8d4b04de45c464b42fd84820bb467c824f0096139403b85c90bae159ca218d4685db093c1768b91050a32c2176c241049e00043c48785197e0bb433a93f506d6348c3a942ed8096175c2e485670482093c272807728862ea41428cc8849f09341274007833e15e400392a6849f012c1208077081e172420e85d70ace093c67c8d470a9e0a3466f82ed18a20bec1bd8c2906a6270a17dc05f000206a473b42ed99be153c32f840f0ba2105c2eb81410af6064c2c785b307a2123c598428d8cbe01dc1468c290fea225446482ed18a215ec9b3424f8096175c2e48567006a01dc0008681282a093c68282fd25d231649d2824f05f50bf603b889d22b21fd4618828d05f72264674428d80021de2127c04b0bae17242b385d1051a0bf40a0857b0b1e0bec02580770d0214646438c8b0a9e093a17ec28d05fa1464643828319051466138826d19590f7e61d827118850bf61768c3b04da30fa176c03500024e92146c04b0d02175c2e4856700ee0004176828d25d2228446782fd0a9e154c6848c1f0e4242d41c1838f1912335432184a485fb15ec2e885d70b1a2d5a146c5d10096175c2e4856705da163401a8001051a4e9462d857905f71e145b08b570e6e153c2a98b1306d2307a146c04b0bae17242b382ed051a0a0c17d428d8ba2175c2c68ceb051a335217dc3df19990bb6025931b0d0201dc17d82fd0a9e0bb217ec51919a90bee00091712636310c1418c3e85db06349d3424f83264e9a025c077049e214c2e182fb19ea336c3168cdb1a762dc432a86810f121dec2e887870bae4bcc47488e711da456438091cb07820bf40258c25173220a402d935905da47cc62683830ae60afa28ec51d10f9012e3408023252e012c1a584a70a7a185427485eb117d2386380878b0f121e1c55e864f0d321a546458d010dea0bc244cc28319910ea63c487870d320ea43b84853849e090403b80010f1217443c385d71a5a33d469d8681243634dc4298c25094a190c3b7920b0ee1214e3c485d70f0e174488a8c9300b603b44478701239647cc2b992670ee634d41c186f1048520a688a8c9290332aec55b873715591de601a8369035e1c1686e813a8c5b0a0c65c45c39a6e093633a824c8a330a0c658424f849e136603b89e685c30eec1378ab2849f093c120807700021e1c6968cf51a6a139401a82e1092e34dc3909133094a08d461283450ff10b8632b80770f161e1c66d82e10d2e324a170c05b1215093e17d824f05c1129601f93b885c31c3469e424f85f60b84321824f00ee1e2c3c2878728e10cde671828717410bee1208d2c85c309046968beb0ce2093e3838d308483093c335807700021e2c3c485d1082e17243c3841d0bae0bec3ab858d049a159c1ef824119ea34dc1708c250426336c1408acb158a1d6c3278ab50d260eea170c55501da223c8e58a35189a0cdc561424185f6093c335824d07be17442eb87570b1a01dc0008579253a2274450915911920b841208a71259633541098c1e8483000412782fb0ba2175c3ab858d0cd609341ef857905c24a7444e915900ee341467482410426154461842e185022b12120c02310a6129417084fb04810f7e2eb85c90ace17443ab858d196232e41468cc8866f09ac1408c932336336a17dc24f0cd601dc000824d05f6008c9588ccd1a7635c45389317113251dc65242fb8f1217443c385d7196234243489115191609ac93942e18bae17242b385d10b1a355467e8d31051a0022127c24f0337138c0cd424f8cd600042e885c90bae2e441278ba90d521a442b38b990b1a2eb4146c54f0af22d5a127c66b049b00043c4878527ea348c3a542418f161e1436e407780ee) (ReplayFast.packedGroup 6 0x2b3a556c00118fe01dc5d88ced03420e6a42bc38319da000463f8077176209ec6548d292512215c1e088451a7901de03b8ca9154b34f469489e704971e2c3c484cf0992353468686930cd2193a03bcd3d000231fc6768cd104ea01dc62f8d2926ea092c428917d155d01de6768cd11a7a2a9442a887110a245f411c800118fe09d42078417092210846948077155a35ac18982f7155e120457c4aaf800231fc26784c91a9a34348658a1b17c2489c6af4077847234f4676800118fe174420b841d0bae35e41dd858d071a0afc61a834f00ed2ab60008c7f19a209d434a92730d2a133c2648d4d02fe3432552c00118fe09d43c587871a52016c178926f23f60bbc6b594751af129ee019805f0352022a539c69524e505460008c7f02a233b413a8cd082a3334412f800118fe09dc1308bb102a232a2533c53f0acd0b4e20c840b06ed042610882d2820f04240834a2d978249b43d245a78b4e28b2067c0cf0009293e0089244945b2ccc59c859d14591ebe21493be8a3b11cc0af83e12739100630b877f0a7a178c31988db21da22ec3d787ab0b06100428e4a498c461eea51accc504ee2e9250fc4750f7d2856378852c936318ac48549af87ba46324bbc61115d125ae2359138927f10fca17490b8fb62d0244ccf53113209d413c82611f71226644c82631a4d241e2328e7291cb46740db48e1835a164a467c7e1092922fe13b826104f236fa44ecf4d1eba09ac6d448999f4e099c7ee48938b3218ca429c3e5225920c67cb826d1eb520a621f912a90374c14a0f48198322210c2ab48178002108420782e4902311bc3ed915e901f0ce46bb456f8bfe15ba249c3dd09251fb622781e08f4311eca2b47959ed63d5c1358db28ef710d488c8a7c8ef30ce41ee846907711d4e30893e28e77468c319413788de04da381c6210b190bee17d8ff28dcb18842c746b588da203a34bcff71ec20b3471d4675887e426a316c6250b8717f431c45b38cba4fc22abc2c701a9147e23b94568a33171486c430788ea0c1a26cc2c51cb513367f284cd1fe5120e83084d109b6135c82a43df8992133c6f743a3805e206a1cec4d51bf90d2e38193ac866f11dc0f842fd887a1252088c1cf032e044217dd0090b023c32146c3a3073909ce3218ad4821304240828a4e820f2abc5248107141d0546030815084df06b464a424d88823cf2120c747241906de21c86c90bce1e52076d163245102d601b88e280ef067c1eb40738d3e29ea003c65d000d0146049848f08861f82025c6230a6d010e2fd87a0800f0b1c13a8218800300040258513036d00060218073048209340768001009625bc028836b27ea518c03b8789081e1e1420e85570cf60d143c287870a96001c5638acb15921f1c05a93e504e502d65be8ba11762067c93a920f11d611fc8fc4007850e09c45be8b95170a001c34c8bac808701cc000804b12de01441b5804300ee174420b841d09be2e7c9f3808d141a017c55c925d07720f7c0fa8b49163e053c54440738002012c33b8a0b0842103c05a84df143601ca05ac001009625bc028836b28c601dc05a8b951a2a137414640b58002012c5058421081e02d412080ed0002012c4b7805127ea518c1a280770a96136426e8c29173a001c6a586950d32325c1379220848303b4000804b12de01441b593f528c601dc60d82fb171a09040ce8cdf0d221a4c26e828d19d651fc506854b254d0bee0768001009625bc028836b28c619ec021807709be02440468a0d0306336402f854b274e310a120c001009625bc028836b19b2000402893f5009625bc1b58c1b171a007c076819d0cee01dc3c58789009e0904675929d254e22942a5881127de2b4403a8513190e0cdc8f6870719cd0906000805127ea012c4b7836b183603b4a3180770f0e0902126c0ed0002012c4b7805106d64fd4a318077282643ec8bf84df09ba06dc1268c1b19c6337c5c68cd9003e194c0ce8cbf123909362a5862f068a093417d8b7d172a2e840038bad0d2a1c1c5d242fba7ca0a1c139d107142509366148b9d1a2a067c00f804f254e16dc6a588cd0d3220444d88c9684831a646438ad104e60902076c07701da43ec000805127ea3094025896f06d60bec66d40ed80a20004025896f01da4fd4612836b19b61cc45058077049a0bee8bf84df09ba2e646968d11036e4f9400f828726e234c2126c0c50f0a1e1c2568a6716962d3c5a686110f8e4422076c001009625bc028836b27ea1e242078785083a155a028c0010096282c0288677094a17242eb856b27de145428980ec80a3012c0008a0b0842103c02880b5a7de145460e40518096518c000896f068a01dc2a584d909be13740288b8d19be336c6748cd90caa013c1268ceb0d2a02d2028c04b28c60bec34c869509b2137426f8077197e01449108b9c80a3012c26c84df09ba32fca3182fb0d321a54000896f081e10741bd812d0cf619dc03b82fd00a2239c380834b191e3474a418cb48697108420b831300ee358c02594630cf601dc473804f11da0f04380800128360d2c64f93c518090d2e3c3926f1926069c50a42fd97121c3c5d242fb8096136426e84df000225bc207841d06f604b42e885d70b1a32fc5098ac503422eb45cc857917290bb668e8d670af234d2170ccb5199a15e465c424d8e4249fc901873a8483201c9ed86e48337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c28691a6969f113c6614b4d87ca1dca089c02309ae044a5a5c011001a05f259dc62716750b6e00082da875318ac1d443df89a20f7a5a4c3cb23dd2cee0b39252960b0c8458249778f9625da3b7c04d0edd2ace0548ab2849f00cc1274b39887e43f24d7c469135d299e2fb8a6696671f3483c424188920902598c66724551b5636a8b7e836f1f440db42c1859a0b02592ccdd17cd294e9cd8a52963f10c47c74b1397763242587c4471f5d0d6621d8358859f0fe41674b05887230ba1b2c00106c91ef631387610f79242e313844308de16f63ed85bd12152c062a18568905f1f644174aff8f0a49da3fdc4790849009e01387fb04312be619a92d295cf098413c8fce913b227413082771b712b863e3881c95bf18842c842ff85fe3da23f6c6090fd92b563e28ae8958b137c2b647958f2a2b147d982651bad2b4675c8ec704da3bb2567cf751fbe0b147254acd913a37241328fa6958b09dc1308dc2832f065c0cc81a3034a364a0cbcac51bc2065c6cb4ac58342065476643ff87fe2b140c581951d5d2b161ff8d97030a36721ffc199034606346c842d5922a246442f880305aa0ffc2444ac18282476a55dc1c10c3a2aea55ecefd1f0e3dfa55dc4e927912ae60408221053921b63a3886c956f4f7c4d086c7134d2ace02386c523292abe1ef8dea955b2fb418b40c9802600340644aa588da50a2539c12d2765295619c83e106f5291623b8840946b130429749e988ee20fa4c4c66722b916f62de87bc917311042fe8405117243623b0c7670ec2193a45cc8fb0dfa28ca44fc6230fba11bc3de483f8c4a210441f81f081c30384736488f8b821612417c6230bf61ef42de87be85bf17f4a0e42db85b60b7c21248198c4603a23fac08317fd1dbe135926e8dfb026c01c883e8d4343d420381de8d1717ec312844f21b21014a32884103e2026c41f45bd8d2a16f48ad465d88ce1f1499b43a98f0e11ec88943818c424ca2170c775264e1dba13fc03d178212fc33987a4844b089494641a78bda22e20c8c037097103be48690ed18a503ae3a783a50ad1023e0208a2a80ef01dc0478bca81631a4c1498c88811f023c0588d1503222e740008c750ba21e1c2eb8cbd01d601741708183035a06bc628858f1a5a30a44f380ef099233e413f93ab192e069c1f3882f0ee6352a170c05d000231d40488caf0116097c1478bcf001e00dc64b82c519f21a3402d929e81d72ff468a8191173a174420b85d701d606b49758c51160234b2075ccbd17fa06445ce800118ea1084207841701220a3c64b831105ea0b8402f8caf179e0b8c07542e197fa174420b8c5103ea2ed20c8c1911979092e02784d1267506460c883a91a963454696800118ea09dc0108b24832301ac00082a118ea09dc68a8d2d09a22622058c08f0002064412580b100d60a8452282e113110786045803303c102c60c889e701620e0444f8a1b17850e060c884cf28a6227a170c00104f209b4631424b85c2092c05889e6849729144f341918322320c1258b8905c309fc44f89e684ff0a3c03093aa84970ea41ca838104fe333465c84db14aa239c8e5929d196906461ca82670d060e044f486a111ce092c8e5878b196a06448f9869505c1092e4f482390842105c3c38cc50626092a1cac00118cd0e06000865918cd069e13c8261192d023e04782910d5d054626b89e68207000451a8c7a811f1e2c3c38d0b011e0544357829b0f0e1e142e8840f08421e2c0008103034e105c18985d70b1a092c2608380834f0004210840f05ca175c2e8858d198a2e9469a82ed034e134457043818de21bb4582424b8de22bfa0d3c00118f60b1c6a84151811e323c692868b0d5e0004637878b0842103c3c2878704be0a6c5ca8cb5004201340818d190cba0b1c10c88430e0208fc93782ef0dfa3472081c6650dbe1b7428b82e2811f17442eb8aac80ef000463f8d290206353440c8151186a01dc68686631a7a13243fa888f23962a94654805b23e649fc2b98a731af101de69481031a9a206412f80770cd24d146bc868902a230d40008c7f0f161e2469e85790496069c450864f07021a4c654826500b62ec401b808f18be0e5496a424b9a7a2064694800118fe092c654826119a120660818d4d00ee17442eb8819155b2b349058a72903317442eb858d155a206456281031a9a34a403b829b1762134469e4aad82063534694857314e635e42bc8d3c94e71e243c388578d221dba40cc1031a9a01dc40c8ca905222ae240ccd29020635343c5878910ae35ac3478cd10c9e1a3c0008c7f0f1619a43328d0d1032357a42bc6e90472108420b878719a20c4c96741a7a3e6131465480592336317a081c1a7020635aa0d3cd291a7a1e242e887870bae069c65491151a5234f426785d10bae35e42c692fc834f133c0008c7f0cb2099c02d81a71af22954938927e834f000463f8267099e29ca081c70f19a101de0818d4d10ae01dc5d88ced000231fc694865904f60084269839b246e2c7c1e591b0820733b40008c7f00ee2ec4207841d1a7a040c6ba837906a22c3c2688d2882072ab46bc8077176233b469e81a7000231fc13d80210f161e24333864f0d2634a40818ca8955b2b3442bcd2910ae01dc676800118fe1e2c2108789081e10745568d4d0d26193c33386690cca2cec6ba8ca31abe33441728351058e) (ReplayFast.packedGroup 6 0x11c69d8f50937326e406c897c9a9b25e46a5c0d913690e9e98183a70b25351e3e58a009a870c944dc4ca58e563292698c7d50d4d0a16142826b1f9d34a6694859286ff34c435443198cda0dfa022c1ad0356011465c418981d2062418c4d3d87de0a924e1c2ad087e270a69dc6c5259134de1b282e2976b059c5da4d358cca4622698c6910b251ac632386b09a5b31049dd4d298a8a1dc2693c53f1a4634840454d25855e029a691c037006615a2690c05f24b9326e1528c9b0539347e075856a8447088c1504d1d896e283468cc51505cd270e8a789c305c90ba68e182e89a2b3f6c80082711f5933d62128cf50e561642688cfb52022099c7b74d0d83760be42724d0b86c21092684c2ad087e4c7c8a745cf8b8a173c28d4d058c864dea680c5d919e933f6620858c99f707248bc486990d20b9a67cd2190b2533d62eb924d08491f5e3eb89de99db1f5c3e88b4290db180443649ab88aa115c4d54ce98f6a33a2675c60526c533a636a876099cf1dac1df4cc58bc629aa64dc66b0d4d270e01d9208937712bc272442d885e10b44af4149998a02f400c41058292256449d810513851fee3c382ad0ff50f361e68c9b13050f361e883cd1375338e32186470c8a0d0c8dc4cdf88964362369c6d319b74f845a74b0b8d7a0f2e05184f882eb05d41e58b1a8f7f06243df417587962c2a0b6c17502da0062585ca2707a62c2a586cb0d16861cdc59a4cd98686192c12d49e58b8e279266ac9c514fa27d2669c9f513fe1cdc4e24c19a8c20e9460c4cd18c861a4425f84e4998b331400c4ccda38225bc272435f80020d7a57dc6f515f52bc622d846515e102fe05c80be9993462c01984e4998b47f496340bf817e05c2661c0b91973059465c4c75817231d2660c1650b1d32fe2098cdd23f905ae314847721ea07c40b58bec997b25e40fd895c991f323c0fd8c9712b9323e64789789973056c00c4cb18fa227fa656c979195307fc4a040ef81de29f2652d1fd0849328e00c87f5288132861008978993f08244a04c9b878e2612647cc8f192f18bc93d4c8f991e324e4ef8c91840e2572647c93919172574643c2051281215ea1a941686830d0442b4351884a0d8c4828b4f0c8e0d42641c72718ff44d4482470580661c1215cc01701ea0ae263dc4770d1531d605f801898df1ca497b4c678db21b4c3274c638c1e222a62fc477055a112c435851917fa2fb461c8cfb21e914660ab81170a31316e6c3818898b3191c9994c578bf218d42988bc698a3017c0c04c4f896a15b2626c407181921ae225886a91f348e447c4c4981824552622c6ff0685310e8988a7c8fef1fdc32046ff8c96193437f8b8e987f048c05f91d098771e248c74b239646050c54649e98bfa27a2614cc29097930d6235843f055a4a9489645078d8e141a379c4dd0acd1a2637987ab0d12149a5e8cbed1b8d2d8621c8b609363455446a811f017605a45fe42e197a20b82467c46b119d256e23d8785038e110c4d887db12b6353c955878084ab508c12a8067267d307637a8c1c986711dc9d08a44974b17f420290d9007211cc5d2809b108130c637a910c985f11a41f1929a985300442a447bd8fbe347a3a1c6270a7e18043c2879f22b61d0c203840d0f7a51a43df4c25856605a2608c3dd1bb51ad6236862918221ad25ffd2c30176030461c8bfe984715f482e41f58c5205c40fa4c1f8b9a150c0958bed21e919be28a866e96d705948a080c18176030400c47d58cce19945a74131826250da350c09b0366313c0188018826318a429f81310d422dac0b887d48d4318a429f8603038a07bc87a86a102e2105c9724c1d85560c0a60dd1550dfa4d0260cc60321e5304637e81f091b3183c46c4c09981a4552602c54702d6047499c4bff989e07b25fec47717da07b25fbcc3924f92fce8b692b68cdf113c304827f0fda010417c84bf0cde2d3a5f3c03727792f8693e9141286e1bf49a94bdd8bf61f7c31c4bd9996e1a9a5eac7d928692f4e3109264979f45ac00c84b50ad12f2e3a3911c978f01dc2ef48c1918216224f4c44b21be02e486c80bf13d120be20a840d105d244619386f112212f0e2fe844b21be1bf486c4ae586720f845724bbd8dda22c25dac76b0b252ec61c58fc0967f1b1c6254a2388ea20ba3eac62924b91f3e21e91f08f8f2cfc3e387d50f9e2da23e3cb3f16861f1c5a248f38a1648c48c546d18da2193a38fc71f11e6507a1e5ca2307960f3c5864a2394460f1c5174ba98bf61e925d2c62502d207c23bbc5fb096e456c3cf8407089219cc3bb86ac896f144c25b4b9f885648525ccc47107c64cba478c44f11e116f623784430c0a16f25cac26b04ee3d625c8c57d0af23c525c6c1a31bcd2e2601f91c0970b17b41e48b7f866a4fea5becb330dda4ec25b8cf151e3215e478b48fd806201749048815195d0d561aa88fd04350b6e16d823292e3275c4ab81f912e1082e105826b04ee39ba134c26904ea3692181c465060528f69c18a3d06f92db6224875096c31b242f390f08b731bc42dc4097812e009a4edc56b097d09967e68f9104ca3842445c5e7233a29f2422c445264d1b86505803f0ad917be30287a48767116c99b832f11150eb61d983ad0849096600c82b323fa276c12c45198a3207c21a8c64d0dc10c363308021108a0d4413d830c8ab717bc085855a96af)) (q (ReplayFast.packedGroup 6 0x1b9e30386e7161d0f7e68883df1061120e36393f887bf2b9c688439da6d221a424183df073907b623b8d6503d90a166728285259a40425a9c5730ee6289c4cb90bc944f289c520408980c2022203fc24700fe01a2184c6a30d4a193a170c477038e03443c083090df20b82534cb4b24f927c664289f10e161c3c85349f1a1621c54854433d88320cf45c5831292af41a42c08f1e92970c3c6358bda926b34a42c741f588ee301416b8bed1b8e07d247cc2af19591f2e46189348b7b27ec3e585bc8fef07ec53747cb89f64f522deccf7136a37bc2de81fb0fee1f0ca12846f0f964e6c60047f783f6492c47c8a6928721fda47cd39b03f6323c4b0894b06420aac67d47f793e2255c3fb8d7511f11f2e3e58b5292870fac3178cf2925f1b2440d45bd9bde33dc4da82af191e16f40ff892f128a0c8415587cb19f516f664793d50c5e189c2de81ff031e24bc6f389429bdf0abc4bc4de7a2aa02a447cc2ab064223e40db4dd78c2213da6b5c6c9087235aa67bc7d7055e18bc4fd8c8f22c24c3c194943927361b8c3f48ab7202d316e08c81ba8edb059c3b68592855f0abc4da4c458c96450a157c2af1389223e21f8c0724fa055c23d862b19ba4d4c3c381c71776354c2128ca518891cb639683428f9f04048b246cd9aa64f421aec899274633da157c35d055e1b3423d91288d9b1b344ef41898c5611ec3c381c701a21e040c48c5a8ce3223c29342af9bae0d74315847b038e19c464782ae8ce31f3c4088de3040a257c338894a9bc7250c338892e8f9f10f4315847b0f0e071c9a986b524fa33745dd92610f9e05f26ebc35d0c5611ec51d8cdd17c64f525e7c321179d0d761ae86cd1a5e277a6e4c7570a3a24aa455c8b31156439c3194dc38eb6297a6c1c75b0e750d763668c8706ba277a35ac6b527a90d7621e846d038e4f54500895d026643845f186072682077c35a899719ba27ec2e88d590ee61bd41ae8ced21710d769bc835c9ab311b41ee930d28a933b63ad89ce8d6b181c9a086b503bd331627488790aea149a648c60f0c652f3e30886ef0d9644f2279c6f121a9062647f84f303111b364da89c50d9a327ca1c8c90939b00c491647d18bd23312366c47f19da32443668c9f27365064887886b0172171461c8d5903de034c4f787d114011b3623f8ced193e4e6ca0c80a90d990c7e18f89a28d9b27fc4d286cd13dd0abe157927c91871d6c40e88c30fd524ce4fc881d1399217e61d854890b7082449942c18862118c160482588c64c921dec5ff179d0d2694a8643227d0d1e42f891511a10b460ac83bc85830aac364877d05a20d1c160882485a31df442d83491b060b426dfc40901fd0046008800d030112ee02084ba9b731a543274db3801a04d26d4c1b906da06ca5efc64322662f7a458c46711611af603381b88d770d8c35d433f8d7a47b208dc33f02364d0a6d2c98f054d353e3148d4e8f23119c0a7875b24261e426cec53d028d2096190882492b7256c9a94ceb8dae33aa01dc44f0c12501c01d486f89d221ba6cbd39703a5329e2398ca69b271dfc29e8f9b0f21364622d92da9b170cd41e392d28443088409e4d798dde0c9c80e4d77a8ba464a6bac0a92831046608c8129003135c6304910f27fa500ca0b89b28c0314fc3004b798c422f72513c75b144d1b363668b7927fd35be155831f19f7187c67d4b7996f22452437c6152889141e217850710de2dda6b5c6ef103522c637784e9116133ee37a80d9060505c6314817091630364458456b8bee15aa557c40b05660b623d2ce8b27a11da68b38f731d16342236cc7690f8105be2c785930a8a48440b7444d889a1b6433387a494431bc43768a2090d34da42418aae863321a420c83188cc3071422587fa874f17c41d343558cc20d5262bc6c9036e48e462b4147903a051c67d4493887a124a600c7cb14dd2eee315847b18024d4a157cbc5055e21145dd4d6787ba4e12612caf713211fb667b8cb70fd90a26144931c946f0acc51b437b8832102c1bd4b7b984a2dea167c2cf254533ee3ad93d28943213c4e741c38386128266dc2dd19b5315e1958108925724ac58d4c318eb610025bed157036d1806300946b0e850f3e1e789ce885710ac2148998968f110c3ed8f3c854709141514a3788e247c2508c98f054119c637883210ce1283e0ff89789107118487b45e58bca22cc441940a8f5750dc3c28441038a11a43e78cfb250d1cee308873b0f551196232877f2601242e304890a8c834524320435d86ba4a6a360c6c109f128165028a110216283a057c961015e26a2360c6c1084916965a385a5146d2d863e2930691fb1f0c62b47d188ca30c2338c7d116c1141e2f88506894723f492843b38f9a2df216dc7cd0765082e33882da8297082c0a543a78fa6128a1b7c3a718ed0d7e1b7835e9ac711149e14c4f8256313a5b5c15b16d51f3e23487ce9abf199489b4a1780ba285a69bd12d055a11ac7a8843f1a6d0b063be82c085ab10ac16a44018b32100250cc7d314312e8e40b8ba2955b11dc55641078306041a529c27d0299089626b822484631354118457184fa15c231dc2610c7504fe227813e9343071452947f7991e2682251c6c72575128625184a10fed3556057899c82e305c40f84d4f82e207ba27bc73b18a50ade27b82b68fdb362c354403b846e00fc01d87ec9a77) (q (ReplayFast.packedGroup 6 0x173402881f083eb037c4ae8383138a02b41fc84ad040e277c236862f08be11940fa84930fc107d62b983830ee607d41f78a8114021d6c7d2899104222692249c20713be11b40df81c701be1e142218a010efe118440e891f084a0aa44e2833508662082232d0eb06c6459222fc4ad0bfe2e9c60f856687f317a430683f90c66236c876881d14010fe62cf89e687bb350c4ca4301870620cc41b90ed1232207418088d114050e6627a8785038e43d460680a124d21ee2028c1ab00a10dae317853686a317341de433d974e14da170c60d19890aae1e4839884a710a412940ad815a0aac317853524fa055c23d862b19ba1e845f08787038e181c16b8bf50182177c8a99411181d0aae15589f4850b0b5c14242ab94020b8415780ef015a0aac478945913f6516c1708a010b3218442f183038c66236c876881d09ee2bd2170c2ab0a3e27ec170859906060ca663189fe8607037c4cc89c111b2271a170c0ad0556037c14242ab855602b416b82af140203be4da80ef13fd0aae05682d714020b844fd893928b2034c1948611135a267415586f522c20c0a194c0ad14020b844fd945708a6516449c92c3228202ec61c9437022e030416b82af08524b442c983c50eae1d4c493880322c21222170c2d70b3218442f184f713690b5e96182d702ae2f4461c42d788ee2ff40f881170a3217346df428588ee071c3c294370c124af422782d905660d42132c0df138902b605693d484a70f1c6c8422d99de24320ffc3c708aa2e7a056c7d113ea257405682070f4227ec4ef895b0a7a166430681ff01be467413240ad92ba02b44fa8207037e037c2cc89fb02e624e428f89cb07f226744de89ad08ca247c62941ff8216069c4ff40ad815a27d20cac6ed0e7502b627d895d03fe037c103822d127227ec06f860d0c66237487782650a7a22dc2ad87390e6a222c4d388351aba02b4085855911b622b4876819510f22074129945b01a610043768a3509de129c3ac864084cb271c468899884a7236c87688dd14c20c02116c3f9137a2784308888a83ff25740ff844326ee25740ff893908be27ea0ffc20713bd07d6317805082fb0f94028411d88864dda07fc5991115037e07f85e302fa4f5406f811d026624ec0ff8972823b05f49ea807901bf03fc06f8133273d037e0be80ff0c62178c2f385e1273e111c86c80df13ee1b9c1a288f9023a0b5c5fe80671ab207d464a87f310d22f9457b898c82fb03fc2f0910f273d03fe0be80ff27aa037e51d8133068a23e4987862f13421b9c0fa82d70c1618ac00a80df28aa27ec5fe8141045a169c12989e3139636744ec4253946228946188a28845b082449d87cb1289078e0948083037506c68cd84e481ff078c1a28def02fa078c31780ff08f206c422394390fd225e4a2b82e126a506c623c862f0652515c9a993a9180e06c4995894b045a1fa460780d1179a474c142803507bd08b61949353180e18bc0d8894b26564ea4094927d08f2515c4fd862b0f0e25d4224825325d608b457b859f12aa14d4630886919761812116c449065249f4315878712ea18bc1b58a0b045a32ec302839d12a9094e4a5862b08f20cf43f641b1a6a64ea404083ed180903fe31780ff273614d207fc17d065211dca2b8265220a0ce4a2d851d07c2345c0af85cd01ba499c397811904a60c1407f81b1258a2ab401a837c84cb05f41fc832908ee515c4fd862f0fce1dcc1ee932b04ca20c481143f992c2081c4f143dd82fa0ca423b94570c5e0f741fc934b0a6d0fe64fd84ed09d50f760be832908ee515c4fd862f0fce235c54b849284cb37241038dc282fb0d141fc88f90a0a10f40be862b26a649f446980dd19161ad44d08bf903b2213c589419593522394501417d8b0a14141fc843d0d6a27ec1a288f90fe6335c099862f132e05f43f083dd19fe2d4c70893d5032a062c5f18eeb1e6e019c1b48265132105f6099843d0d6a265c1a288f90fe6335c3c2943728ca450408e8bfd16f605f4589806710d22f94612458587f2322a282c3f9195913b64fd84ed13f606dc486891721da22cc282859912651416306863289db183418089251166224c4d144eb93a227dc6188a0287f334bc1fc4493939e28042ca8d8288bf273c6188a0087f3078c4bc4301933644444d441c3829e14f43be861303821b1c31985e52792236c46e891709da13ac41c88bb114e2ddc8e6845f0fd6161408a850507f21ccc3fc875d00aa070a0f1c20113be078c656924b060208044ef43018602078c4a18cac87bb11ac1ee8a3709250c0610081ff06021fdc2de8301267a1fde1a28a790fb60fac89d88f888c7053c4614301860208040ff84630b7b50e45174463a67a0c06654862f07d6225ca1c81fb14d6387c4da85bd287228743fb89771242248c3ff88610556118c0fd861306421bbc18181e506021fac11c87570eb626bc52f47f7a8721fda2dec3451c3e16f238fc6ed0e3d28760ff8a1d03f650e452b4897912e10440284a61a1de298446889d094c306dc5304a379bb61f923a2cae704b51b8619c8d170232072c51b433d889203745d98477129631e45c0833d006a1d141be460589ca14d43028be90bde142c97c436b86d61b8262dc32b1349301606e80df18b53006196832b130d2c3e6448ae78d32164a434c6430c8a33aa36fcbcd0dbd20c6197832b1339) (ReplayFast.packedGroup 6 0x3fc4e5412f8ab201448b78c8f13f618342f3807913c627644d6859909ed03fe2ac8051191e27ec8b789d90a7a166487089d7089618342f3877d01fe18cc4de88db11ba0494a0c887d21de295405487310a0613f43c7411f8ab218bc93d805081bf03e44ae89ff13be0ae421889fb01be047c2d08559139e1d6c0a385bb0329047e0e1894081bf10c44fd846d0386113ca329437228215644ea8c9701be00ec08f91eb19ae4f5405d812f02d24a1c3d5933f01ea0c141e18af70eae10044c6411f8ab2070c64b80df0862275422791410412047c9ea80c128aa034c4da86f518a62494308855911550ae60e18cac841311a4227943722821e1494387ab19b60ae20e1c55900a24504a1b81170386148ca1c9465038a01e4a16820908d60ab46418afe841315640288c8f13f64e244f58611060504be22089b081f3280403cc3290ab2037c3c3820908f603e4157880500f24d4c5f6812f1925082603c8208865303e403c85590652325c028885b01f201e44de4329929e081c4de426f8eea1f0207fc60d0ab203fa132c5e70ab224dc4ce85a116fa32420e1c55921c2014207cc0f9038601e45f082099942277a102c3e705a231d40b19450838701e40e1820913bd070e2de81c3192e01e428241c38b7a156464780f90896077454b832913e903e66498079838611bc3c38205191e01e431580f91822387c4028d3914d22fb203cc205038603e43178e1f24f601e207cc0f91389081607c855904c903e60e1846f0f0e0d142f081c70c56204493e935319ba081421f8c8f225a1fec61a83b101f20e7c5c78bed19c609bc4148c5f0dee32ec2e086dd1385170631780c3229e2fa429b42058bc216f49ea82050b8225722f0c1c3168e283c2f08cad0c1e15640288c8f13f64cc44f78cbd22de4e2431988dd21de47d44ff45e18b7a438465e45c1a6a6181c60d927c8b7b156402889408b4f0ab43b441c39022169c31581c327aa11bc1028c0912b9169e50781c39282070c1578345111e169a0e1c9410b4e32f44ff89790ab2323c2918a9721c22d444fd860d13de27d444589c5285a50644e780a90385169e2ac8051126215640288de28b4b03644a643bf8d260efa2acc5591a8d167e6768a008b0b03644db455b8b8a17344b78b890ad115663eb8811196108be4d680d912d9076e91e822f03b514763bf877d16d1146658585de88fb11f435d445188a22d12288cc3903dd141e2e085268a0b28241038a2e85c31bd427b82e118a5074e87788350876312c0e986c501520e1a170c91f12462004170445d95e22bf422e8b1c8233005c08c44ef82c206ca276c7b50b2104661f681191ac50aae3778335055513ae45a8803054513663e28d6a895b0f84370435d84be0d72249c7cd1af111963e98506828f185c0a3445f8bda2dfa228c57312550a8e21482a28887252ca11443188821ad21fcc5a5147d03f607e872c877b1444479436b8c0630621aaccc902750ae60e482b88693186c34442d78fb21dda015c02b06a9014616b81fb00a108062a0874c80a30804028852312b90cce899823680a326944fa805104ca037c100834905ae184c199862f0a6a110430392c322aa436405480bb022e315c00c8cb925ae2642199c9fb01fe2712028c9ff01be08041a48051286e45044bc89c5022e0dac1de83ef14f20fbc2188613038228044da8467179e241c4f78333066a03044e7816308d24eda1dec36b01be08041a4805112f227140e0862f077a50b44c88a01136a208c4e7436b84020d24317836b077b45043ed8bb728050dae100834901be0dac4e2803b0c5e0ef49c68535286e045c8a094650176030428b8ca3188e2d3c1f291e2877b110ca17899104220cac7b14399a85a273a1a8c1fb12f10d260288cbc86870d0c71e82cb1c610d0e7c584d920050cf6a2e8b4e860303cc0c0420193be080416bc05112f10ad60b3910a85471154767418987ce0a8a08dc159023501ce0398a88815b04f40e4923080a34f54028818924fa055c315847b19ba4d4c603895b127202b415a8787038e037c317833d0baa0b5c9d4922d0f720d245c790db0dbd0b5e2a0812b096a15b48809169068631020c4c0ad00a218ac23d82b503ea062215ad44905ae30320c4c2b5060201444fd80ad0c5e45843f481891ffe402c0af857b1e250ad606f830100a202b43178c0f08a211ec315878724fa071c0ae815707620cf415a84250baa0acc8b58c39096a15b45988d850f720d0e01892e08603014493e8051060202b406f862f02be0ec46c38bcd068617fc23d862b0f0e071c5fa8bc517721a541cc80d08687055c0ae847b0c561e1c0e3862f275204ac25a833d0ada17542a0873d171632dc06887990f7200c44dd85368603014405680df0c5e0c0219ec5ff0bbe13d41de43018f022e3c23d862b24fa301c0ab8301178a204c1a1839886032e3c9d486f90dee04ac39e833c80a302b402889fb03eb14fc31481610b1d05f619a83c71581014602893d4815f02bc4f94051815a01440ee9449024e10242038c2d17fd0146649846d0c5e05f44e7895d0bd20e0c05685ff01be081c4ef846d07f212b44e2843303ea2fd4028846506a20c048b4851b015230340e985cd0f9d0d46616846d17ea17fc0e387850886125421287990a364e3c606809d06a1014623680ad095a17fc3178ba70ace)))) (q (q (ReplayFast.packedGroup 6 0x458c08481890236277c0e18a91151629f40fdc90d03cf43b459941c393ea280422c861914fa243487685950f61062623891630bfa4ff409381dd28921f8c20586390b9a15a491f86730e9a44d47b9411b93be04240af811b031245044ff418993be042450089ff0212057c01d81890385046e03c857321be046c50081c3885226441e882da831301e42b9882d07ce070c060807b1a2e4bfc1a08188838701e4416844f0f0a11c42fe8573038a2abc16c8d711876027c2a486350bbd046e238923524ce0812084c15f22c625e40af82df02be070c4ef84590c3207b403c8573134a0cb436481fb0812102c0f3812702365124054820913221ebc4448108841311c412283e721fe1d8c1dd90d70376030494884a30635079e22c8cd513ea24343bd883907a2079c4c841fb8d920cb430c81c10c461e1c03c84710bfa15cc0e2840503ba436405489f5022e14f439b85ed10f61e5c27382a910be177a0f6c15f01fe27fa0f3c471048a0f9c3b183b907760504948912303cd070e0af86230f0e01e423885fd0ae6071422582ad102a437c870916f21b230ec00a82510a92002c9f5913881df1cdc2f680ee834f0144563419580a22bba097cdad186e39d203cc15f287601e44e240ef999e1e4a03cc12f01de057c03c81c3024e2c0a097c12f01de057c03c91630ae6069c0ca8a7d121a2c1c6638af481df094c10480ef0ae601e4097815f034e458c0fd81c3024e0c7c0f641fb8f864d340fd4253841203bc2b98079025e057c0d388b90fa6152c1a2878d0e9e1cdc3f19161204108262b98079025e057c0d39163117203bc3c683450ee6114410481c3024e1d3c5868b3716322b746b68b1e841301e40af9163117215cc09781a708a21dcc077878d068a152c39b874f22c2407a103c40717ad070e2fe86252486313486c40ef8ae601e4097815f034e22e48b1878d068a20548b7815d01de070a0fdc7c916b907b6590825316b9070e2b987730e9e2c342288f45214615ec85d41b7a28250dc08b80c128ca189405d851100ba0194870803b0a624ff445c916307e20a8469885170679069e93e815708f64d4c3c385fd0c4a07146068bc52892028c2ef94110dfe152203ac4c700e904be4da815f00f204bc0cac7c30c5904be097815f00f2458c2b981a70ee6167c0748195139e0c9c12941959406065427941a797c227fa097c07902be22e44ef411f864e1dea03cc979025e047c03c8a01136a1f240d3916f1ade26920d3c079023e04bc077ca010f921e3407789f4825f25e40af811f08fe01e4097916f05be45843e189b51a9616e44d2412f823e057c2fe8079086a04bc29882df0f8626d448889ee825f11640e089f5136a279c3e983270a7a166c3bd81a70582040466f89a4823f057c03c811f12da259c29189bf12e625f430b8ad50f8a310a08fc9b502be01e44ef89bf0a46186408f90e1140227d44d285ed09b1047e21a8a0116c227ba03cc9ff00f226d207fc7d9023d01e603c815f12f24ff407f812f1366500c3d3834528ba48bc249412f8efe18640e0844f080a02a422b84290f860c9c574891f124e200c8e7812f134a438445889ee81ff50dc22784050f0a11fc1a281c501fe06544d99403023e11f20cac7d9140103fe2278a23140101e603c89df02be27fc3ef942b1aae03fa0b4c05116b1057e02889fc825f217416740f98bd62aea06fc905272901e607c812f01be2da403c813f8fbe50d206fc4412526037a097cb4301f2278c0288bd5167903e609780f901be2da207cc0f90f8604bca01914105ba11043c281c5286e0e4c4d98363084a11bc1a280e71372500c8a082dd08821e140e29437072626cc1b1842508de0d9c2918d5728ba024c12b81af02962b2a08fd14127fa26cca01866d0c120714311945d27c21d4409f872516ae292207cc12f01f2047a06fc9bf01bd047e29180e70c2a057c5498b0916aa047c5af415f937e14d207cc0e701f226e429a87df1aae0f7474340f9a57e03e2097cb4327fa039c30a8535148e2a1c57e8b37165e047e4dc80e903821bc429e85eb09d22854601887e81f31f6c6b840df80a22d8a03ccb6500a301e464f805080f30144103811f12b9014606f8c870ab2014407c878d00f218bc097920713bd04be097855900a2277c414843f055e323c4fd80f90f1a01e431787e1072603fc500412f86a2037a07cc0df190e037c2ac8051025e057c4ef893f24be214c70f80f882bf07ec6f7412f81be15640288345025e277c49f925f10a603e62ac8051055a01e431787e1219e0d440f680d301f215644e7888313dd04be06f89df06a203e44ff855900a226d44bb891f106a04bc41485e9223a1b6c0af855900a2323c07f89fa82bf20a421f8433068a057ca2d83e5194e354c20c921f242e0bac02e80a91b2d04be2ac8051191e27ec30685e9136a0b844f740ff936a264415589ce81bf257406f816901fe1e3422080790c5e233a07fd3d521c2065407f80df0ab204bc4ce8265036e27ec486817321da44444e5419581fe4c3a0b4c0ff01be277c4a08cad086227ec2d080f9136a179c2ac8dd6828f0f2457c412f80f2278a07fc95d0ab201448b780ff01be323c4fd860d0bce4e2431988db21da15640288c8f13f601e41cc8ae1140103fe06f8a650ab201448b7812f18be276464789fb00f2278c4b681c108c6) (ReplayFast.packedGroup 6 0xfac02386c50392072c3fa841f081a07140c3801900ca0c0c18d82e5245a25fca398ab3177d0c6e1f783eb0392072c3fa8ccc86072bcc8e0826d8d9e2e6c5c1826d170d0b8645c815e85bf06940d18de8824b01e40928a3913f50b7627091d685b7067c160428f851e0222167c4d5229a2232164c47517165022125c53f0bf61e14310882f0e8618042ef86b90ec24ca2028c05104950b060288890841b014410642b980a227b2157c0510b5d0aae02885b0851b01442da428580a216b213fc0510b6d0996990910284af51bc4a04253909a25f2128c1fd12d108764ef820983fa25e2103c20312b907b6352853283b717f4887803a83b318543d9892112461ffc40085070b0506de3b38c6c82ff2f0c93e416f880e0b2208dcacf058e0b2c71641178bfa2dba07cccb702fd01fe03c89fb28b2081ca2b403b80f227ec0af86210bfa18e401d807f0f421f8a03fc03b02be01e44fd86210bfa18e4034807f01f103fe3da82b70ec103e63f18bb513fe334c4bc89df138a116408d407f824e14fc1b5858c807701a403c89fb228200ec03f8285193a516203fd437007606bc0ec914100d2045c03f80c100f6018406fc35d132101fe0af9437007606a422791410bfa01e44fd81c50c421e140349465234a177c2a280ff0c7223c416c809d00fe05bc06f407f80d2057ca1b803b035206bc47891410f0a113c07f85fd03b20b6404e80f9175214cc034827300f227ec31085fd0c721f0c0e2808722e601fa07cc06902be50dc01d81a9035e23c48a08785089e03fc0ec85fd05b202749fe945d27c214cc03c89fb0c4217f431c87c300d2071404386fb00ff164c1d7831506ba07b201dc07913f607140af86210bfa1e14034914128ca46942ef85450a7602a407f93fd089e03e401d869d0faa1d445d486c50a2e01fc1d98a0081f301e44fd815f00d251640b088f1036e06e201dc15f228217f4227806900f227ec01d8ba90a2e188436281c50f0a51948d285df0a7602a407f93fd00fe28044d293f713dd01fe4f1896d13b2275c3bf80f8807700ec0af93fd00f227ec31085fd089e45040e2878500d251948d285df0a8a28b4299839d21f500ee0af93fd00f227ec0e286210bfa1e14034914128ca46942ef85450ea218e4a1b81db03560f14227803b01fe1f0c298913311e20b6404e820900fe114c10e424da66e249c4018b9e843b277c2158a01043a0cb44d2421d89125004442420987ce0e44146831d1a0607b64c58995130222c44b141db80f227ec0dc81ed16d614ca0ecc07913f650dc0d487d503b2076a102d2c303664cd405d8cb883db45049fe866f09c9077628a90d083b744dc2c941d9810e0dfa03fd3810196027467a406980fe30fc03c89fb1272112c03482ad08d650bca16925f1a1202e465c85a708d634040ed9133226a07648938ade83b3071410e87e103b210920edc62709d907664858c7f286d01a603f8c3f21c201e44fd893924f620540b292d70a6601e44fd8165002a004c623807d1946039c034411f822e056c0d9411590d6112c86c81d919862792034d30300d101fe225807913f607140af86210bfa20540ee90e110d643640b28115055a01fc02e92d10b26163c2eb854507422414330893519a214ca03fc115055a057c03c89fb0c4217f431c87c3102a21ac22581db00fe01dc03c89fb02ca00540e287e321f2047c67a407f82ca005400986210c72311c65187e30ed601fc1f8411f8ed6311a08ac15f00f227ec31085fd0c72076c3f1844b21b204043e18815002a004c43590e103ba14cc6238ca30ed60f140f689ab022a26d44fa811f13fd07b64de89e113b2117c4e541db80f227ec0af8815089617f443590e103ba437c310827f0da61e14009807913f6071429984f9188e01f466884e50faa2ee203cc079028f50ec0af4115a1be02a458a8b1101fb13a4232407980f22712077c625186501e603c80ef0f860934077815f028e03f43e181c3022a053e3e68a00822b500c362914101524ff43168b1b08a22a145a28b35029e18643bf853d03b62cac2cd8587117a229c08a94351659076e9fe8b3528061b148a080a90a6203e459640fd82be03bc3e1814700f203f40e1c1c30fa61f145a241c396d206263e68b42828f03bc3e1810985be057a07ec4710bfa071422793fd1366500c336875118760ab4a1a8aae81df057c03c80fd11721104291942f1dde26fc08081090386051c0f680ef031229fc541845f1515062607e852300f211040af942f038622e44df8109028e3bbc08081ed01de1d3c2fe8467040a076c0c489f5042215cc3b987370b3e3e8a077c435156a03bc561420580f244b41e28af9139d07b65948b5d170a2b2a0a3ca8f15922c9c0a38b68838750b407e418995d629f4a00890c8213148c3ef89dd0086497c42b40fd82be042407e81c30f1a1f8c4ef862d0311070e07e810902be277c4ff807918f606264bc89cf1b16280207ec10902be01e42b980ff0c4603f4093916f03ba512421381ed13be273c4d283c708aa0cb436487fd031217c42b6851513dd062639891bf122a23dc38e86e922f6468207ec15f0c4603fc08485fd00f227fc4ef80fd13ea1cdc4e7897908aa317c08d40fd93ea116430c81c10efa1e1c0e2853d0e6e17b453e890d10fa139c2ef80fd0cc2046e4e789a5078e2862084c15f00f2)) (q (ReplayFast.packedGroup 6 0x183c2e38e630916123468082a91102249c888460f835a1b92305c1ad02be08ec3028b7907d606bc77783e5078a2ac45288ab515920cd4305460d8bfe509a305c62124ba1b9456185c723061f0c731460982162b42302c6010476057c29985f9284e2d3435781ad06ba27ea0e4c1cb03921fd2300c5a3132117fe2e386e48bdf188462a86388bd317dc9d594608b6316c44b945e79f123e042648f7a8bcb41bc85584c9212108ee11d85e3864611422f0cfe71fea132480045dd9fca133c7f1432592ae414a191c1db02bd08ee0af81db035a057c31281f108ee08ec19289b506462642192c5dd035a057c98481af186e060c31281f108ee49f48d7831f09be138c7628f0f200a3fac7fc900f0af60b3a11dc1af035a057c31281f108ee4c242ee8c370a6248248b18baf04760c764c38325135908ee0f8847724fa46bc18e8ec51c863ec40e78a4d14ba08ec52c45dd835a057c31281f108ee354c98445d38dc638cc7158e411c7e099c1dc45cb9f5a17067d584c91f51131e822902d099240e2157c4c7055d0a36263828c8953131c25444a7898e129a142c4c7050909fe263827e898b131c26245a38d3e279a26ac4d513cd127e24f89e68b37168c4f345978b36279a269c4d313cd134626889e6899f133c4f344cb8996279a264c4c913cd130e26189e689b7136c4f3435d86ba165a032c6c500c90c6e30e831a8607097c181424d88b60932251cb730945120e2f8848284971f64125417784be05da2d5c47f0075046600a811888bb16ac22e45bf8f7a057a2dec58b18dd0b7633482dc836f189c0db45bb89e64e1a2dcc6171b2516de5f58bc88b0b17f49218033121d12ee33484ba830f00546d9413593ce061c8cf81348a5f16144bd452b8a5e16fc29545a98b52279a2dad15b16da1e7a2d8c95903f227622d7c83d283d0bee17d857b0af23c421aec35d1e5e160485645ad89c60fc22d3cf0b05f615f47fe45a1855a10fc23584248b33504c17345979e4e42042be90928b0f01749768531195d160e36085de8adf139429882f8875b18841d645598dda26522a9c50d11fd0d1e1a38b048a6b0f4c4e24505838e08720fbc96d03ee254a0bcc05f192a49540bc45038376065e0cb894081ef03dc07d83ff83660ffa27ec4fd034606346cf44fd9e66062c705431f8de20c7a27bc32f064e2a9c87b8aaa89e717ec0af44ed8baa151c692801889c30a6435744c18982279a26ccb5d0e6e2c5a26bc59f13f50b1634b82c51c5e0b1c72b42c5858a0b2c7c144cd9696472225cc399128101b603689e680571c84015439d873a279a24ec49d13cd128e8a9803a892714fc96f43ff87fe250223eca0d273111960fc895e88c7154c015445f83fa080c4a34451909a25e2226c47927e5102621f91c726da199420443298bea0ca2218cd03034d10ae3da87411715109e21e8d66820f1f14083417d82fa27ea20fc5fd24864364657805d03e510660fe8940881b07e45a14063a4fa018c9a9433f814a1092092c3e10249029e159945f014e0c448999135067d102698b896a880303c451343f185361aba08dc343034a046a1eec237053d0f0e1e18ac887a3356c09c43cf8c8e51e21e1cac30e6e2ac21ddc83d2781046e08d8d8087730ee45508abe87731b243638a9a87670ecc1dc8f6705063e4a1dcc27d04ea40321d9cfdf209609e47ba436b8f0a0daa0a7c14f13bd0ec60e1900a875b226c31c43a18e9e04e40828cd31da10e7e33e86810d063f1a1ccc3cf13bd0b3e2a882ce87271b5c3684319888a0b9c18c82e2872338ec0e78ebe86d71e1c0e1807686cf2e4481d436388ea1b621aec5790af63ce21a8c40718b90d062fd844c867b187c5b043298d8e495c59f431f8dda2c1a18ecafb0de22bf218dc0d910762092158d3bd0972238c2f7426d875a503a116c62308260ab415887bf0d5908ae8fe884483b314fc2a3813a832b1f748d64117888e101408b93530dfa49f20c7c75b03b106260429284830f061c7dd8dce830f133426b84d11fc504d695c81351fe6136c7fa413589a2134c8004107845a2342071c7c50311033e284904f113d030e64486bd04b502163218d3280cb2adc4ee82b90d96065201ec1c7039607140e4803d008e1b1404281870032019402e80c31ea2033c55b89dd031d033e235841f06261fcc7a880470d8a17742e5851b153e2842061c41f0396072401e8085030e006402e8063008e1b1420681c5271e0b9410f8135181600f40428187039207140e58019271e019403180470d8a107c20682e508d60c4c89691f7052e011c20681c50ba617640e3818f20ee44d448d859713f6289c6a4871519950216206846b091e011c362803d083e0724206846b010a34ec7a882e50186285c31f80cf0e4e018c03280e304560da48e9826d1816284a071cf510186011c362841f081a0b940e481c50bb2471c4b7813502ee15bc07181071409038e0238c150e2a309a042c1cb038e038c01e80470d8a107c0e2846b00ca01749c78313010a0c6c4ee80470d8a17742e58ab70a362a7c367897f0d92264a18dc1c5038e063a0bbcaf306060034067403d8636279c01e831d07de264201ec31d07de0c6c35781c903960c7c0328019000a033c503803d02ee2bb218fc31d07de0fac18d86af15522a544b78af2863b11ac206848e86371034235848f07de) (q (ReplayFast.packedGroup 6 0x3dcc01e8e8b224a0b8c1b282888c13142c2b146058686134416245e99ca2132472c45e19b9e177694c8fe48b6b13442648dca8ad317842ee84cb09aa3fca195c407255d08461958211003900a632b8029095111c623882ad1a3514e629c8e911d32132c75045398a723a3c26a8e9a8a7313242678e928a43384470d84cf1c091436286815109a23a3a286ce9125323a62258c0cf006230821bbd129087a10449c18377025a099224ec4491cb239542648e508893112472784cb1ca5112626784d51c9910ce74f8ea509963a5a218c1b527664df42b5428f80f227ea04fc09f051d0e5615982ad018d0db61b684cf099241c21b6d0ad099641a21afc3ed019d0bfe1af813c85e71894a2b816128b2354c930840708260bcc1f6925d027a06cc35091e485e7515c20b841328b2058431292d118e6006412180a3222e17fc0fa80ac840317dc8b584af0ad208042b642bf9c06383c2648df685730fb4357428f8a1a13e211fc859119900ae01584d10992372c11f84b70a26357c6ec85790a720e044fd423f8056134400e8dd309a213246e590cb1af619a454f8dd50d0a1a9c357869304be36dc913805b10861c04378823e805737340a88fe30cd244dc0a88fe30cd200747fe82b9096e14842a580411d7e06744a082bf0d5e097c3538649051e00ac7fd42bf8a42010425b8ffd21963ffc0af85f7248624b454f86af1ff229241f787a904a50ae600e8ff702a23f8c8658e3b00421abc12f8291244e3eac425804d0782068c037428f8a264b62127c03913ba00ec90e813c82ab0554146401d9ec2069c6d38f63003a068c4a04243813648040b580e4834f069c7b184e309be3d947b08f5f04863d7416d8eb3051e15e42bd82bf1eda3bdc919824e854306944a0428f9ec6069c2718f6504863d7426f8f5f1ec21a0414791b504be2b8c7a582db1d6600cc044824f03063bdc146805907290a3e0d38f6304863d7447588c9034a0a32121c2b91d663d8415082bf034e3d8400f82b91d6600cc1478f4b00b6138c7b28681098a228c47688a11192137c7af8f63050a46d42a5854f04be090a15fcf630ae615ec15f42b9834e007c4a081991ec50a860d3801f12823d8c15c81a71ec20a841c1801f09c63d9434084df1ebe3d8c019828f1e96016c26288a1114a232442c928904be0a142a5854f04850afe15f8ef68573066475942a19ec615e42bd82b91ed9090e7b5836d0e09069e7b18f61099e3d940d385ad1eb9069e7b18f61099e3d942648f5f0cd244dc7b6803709623d2c346805b071a069c944824304be30dc49e82ff1ce1069e7b18f61099e3d942648f5f0cd244dc7b6857905ba152c42a88c9034a0aaa028c62111fd007e04380ce803b3d8c268806b1ec60bcc7af8051003a097c224857b1dee45c426e8d02803b3d8c00e8ef70af6112200ec05105e63d7c027806b030613747b281a70d0200742b78eb3003e01d440383c1239623b426282a10ae63d748c892fb0d2a3d2c2198f68803b0bcc7af84dd034e14c47b28681009e060c7b18f6b0caa23d447388eb123a472c464801b003e0074262827f1d6638ac03c854b01e606ac5e080cd0d6604f2150c3c505e63d7c0358f6309ba3d940d388f50a6234347b541a780d63d940d3804f1eca3d8c224857b1dee15cc028806b030606ac759801f0862097c150807525f60f047b588ed11e910c60359171086111261798f5f009e060c7b184dd1eca1a041468395a6ba1312028c18300a23d8a179c1831ec60144035849b09ca1a440af8023009e060c7b1839518ca127412f86a5022601d47b58807101a1c8c8e588c90c9e17a417984c5055e3d2c342854b1ed226243a886b70d7e17ec22485b5075e48922f4cf630ae615ec3ba8ef707ce0edc6b4449d80d6126c2728f6325663dac2a78a71112a232413f42b987563bda028c0511ed9069e7ae82a7050e069a0b4c169093a0ae228ed34d0551146630d8c1c831f165c260818e86cf2dc41b390310b02411a1b3c57b06cd062e28c8f350316383a28cc1a3031a368226cc5fd00f2398c4fd443793fe27bc4ae89f5086e269224cc7d9093110ce38086f105e10f7e3918db886ff16a459a42a9a4fa03443c093530b7a1462067c2a902be08ec075807d01060fac0d78eef07ca10cc29881c109c60dfc28487a3113e033c6b0874f1b0e2f3492f86dd046a033456d85d309b239a41ef83c289b31c6438b8e5c86ff138c0d783eb1dde06b447d83e5078a2d341bf8979138a28044fd835d0e1a273c233c3350f210dfe0e089c506fe290c5488a83151a2a2c3ad810b1de90dfe1bf89fa88670aa411d83eb02be06b41f283c50f861f744fd89c511f625e41bfc9cf15f22802154c15f047603ac03e83eb035e3bbc0d683e516f217a430687450b261ac41bf89910e9e27d4669895d0c1227120e0cd5b09be17349aa40eb8476057c35786050c16168c5bc83eb035e06b4075874f0c1a3bbc4e28433038229bc26c8b5d02163bb20e0c1ad0c1a2de428e83eb035e03ac3a78eef11f60f9421984350f8a0aa45218a6b14be1d540e0846714fa0cd4863860f121a122c24688771a0110ce2198a6c81d717dc9d9853f01d62f4a219c74f16b6042c6698eec85532de41f583e5035a06bc7aa874f05522c8408587371dd90aa60d687c5086606fc3068b790a3a0fac1f28461066a) (ReplayFast.packedGroup 6 0x7b450081f322c226d46a68518812f057c35285330bf20124010801b0cd619a433286670a3613d404b82c502361b244ff89410faa2ea43ef84c101021144203817113f5025e69a89a4809b0b3404b40498d4a199433380492132043426490b280931a94332866900360084149815f0092024c29985f90fba063492c831f2162425c264907480931a9433386650cd20084149815f00924d6c30f834103da45840d040498d4a1994334801b009240d481584c92081012635286650cd2006c010829302be1914024809f026a07dc0268fd3202e0bbc17b8bf1219904d601885330bf21f8c03881350c5206867f48ff70992400a09ac7e321f20c1c18884b903b60e52038c0310b660174038920080931a9433386650cd219ac00d802102be14cc2fc85cf0a3613d4024805d22ea039423b8d2d03e2334c53d837c809b1994334866b00420a4c0af825f03ee3f4c83d909d1f3a0d2c17840498d4a14cc27d86670cca19a4335801b00420a4c0af804903ee3f4c80b8f9d1d5218ec73240498a66173c62086430c8e1f8c6968cd306fa2fbc9c18a7b06221b949a38bf104dd00860af86650cce01349ad86a50cd2006c04993b5004213ec28181350b8a1b1c38b8b430782120482440218d4a006c33586690cca199c328825f0042199c334804d276a1a94255801b0cd61994328825f22662fc4311830f0c7217e40248135075219bc319404d8d4a12ac00d866b0cd21994333865104be18dc026853309f616cc0f5802180420ea430981a11b961c2c6f841a187f213443858fe2804318bc2ee83f900421c2c0279084809b1a9400d825f0429012623180491b9e37ec6c48ded1b5e382424082c70aae211c4318525066218c4705404988c617741fc81a10a1a01240268660842b199c33281f30cd219ac328853309f6085423186730042012428646739b9e18bc24091330fba277a10ac3a90cde372c10a8df10e161f7492c8df28cdf0ea401084d100923a3a317cdcf1c121c2c70544ab80361a94255437f92820dfc0fe85a9151508561d48ddd034a18bc4a040218522085423181a1004219867bc92991efd08561d484d1034640947bb8021804208549d641f78cc21f4c0fb89de8cc31994333935b13fd17762ee8ff2875305441d482908c83401c7fd84c91fd90ea6264854f1b5a45446ef429187520a42317c1db08a118b66c78ea302a23a522d9c0a30136146a1d8c1c31ffe3fc426483b0869700bc1a544ab8c86326a025c6a50a6e14cc2fc804b0c71118e6f09027253240c21e0c3c109a2054482f43c19c0a13246fc43a9875237d42648e00875313440a8905a8523419c84392991c1908667eb8fd909923f6a10bce831cfe132474041f78036024a0f9ca3326a607cc5d487e283db49643f18ba9080e447a0c6c46b284e123c92c911e80e30ea400c406f8bee057a026c021042a16ca00dc01b0cd207b414d8deb0d4a1994335862d03ee415c12f8f77004216cc42583c1009a0a6c6f5825f00de068c829401b8d4a199c33286690cd618b40f681f70536194412f84ab1b5637d46f882c71bda18bc148846310a245f40388219042e365400d83452446366c0c6894088c7016c178926f05de2fc46f94291852218b43328669053607b42558df10cd636ac3338df50c8e097c1f3846324221902231cded1bee1c842bc89fb0b2606ac2318d948c5f199c33482910c5e299c25581ed053637b431686651be2191c31f8df7252219063858df28c7f15e44fd44ab83da19a433286a509a2418c35284d10cd219ac31681ed03ee097c7bc80210e1616cc2559064852307b4316829b0cd21994319829120ae1c5c82f46339bf21c5c6f842918d4a199433481ed09a20a4483144ab90861c04319429183da18b4335866905221c5c7be42918d4a19a431681ed03ee097c01085b310861c04178876f05de1c5c5f8907e83ef0a447de829b1b7613447df41ed8d4a07b494c81510c5a0a4414d866b0cca097c0fb8fc11efe155c02688430e021dbc84284ab211649645f887b505de477484444ab8d4a18b4332829b0e2e07da0f6c62d053619ac33286670ca2097c31f8dad1c0237fc0178557109645246fd854f03da12aa31fc29105361a9426486410c7e36f2320c8430c5a0a6c335866504be19042ab8e088c830a6c6d7463f84be1a94316805b09921c04178926f05de0a6c5f88e0a8c670bc4318c2ef17e118b633586a50cd20a6c316462f8d4a14da316c02b0bc317847f943b18fc60ec2314c9df064e26d20f6c4fb03d9189e3e18637178d07de0fb8dff0992382230fc7d926b518762418fd10cb90cf621a833c8c330794795430da16241347cc8e1d212e0c348644613a0ca41642688df28c07180c30984cf09a63822309cdff09b6420a303c62127161b92301ce13214e134484645ffa162425c2688e1c8b8b46a41fd433f867e177a1fdc3f91bfe38242648df087f307dc83184d120ad07de0a89299210505d6308906c82d30fcc0ba8b8d208504960928169128207dc0b9845e83ef05a44a0812502e6213c0fb416982be059c2ff41258c0e180c2fe84f3109e04941fc833907f617140b486128b8b17142e3876b0b19184e3f287c720d50fee22383fb23524c8a308c4d509924232307c6e90a122882306c15f0bf224b2305cfff1fea1c4c7fb428988d60ab421f916712d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e60bc815e8b3316640af45878b0e057a2b5c56b02bd0eb61d6815e87a30f440af441f883e057a30ccaa502bd06560ca815e8497092c0af461396f2057a116c22d02bd17f66ad815e8bf7398c0af4117822e057a077c0ef02bd17e64df815e8bef27a40af45f398f6057a2f7c8fd02bd170e2e1815e8bcb2e940af45e1905e057a2eeca4902bd176e5ee815e85af0b5c0af45d594e6057a2e8c92d02bd173e44f815e87030e040af45cb9032057a2e4c68b02bd1716522815e8b7f299c0af45bba5de057a076c0ed02bd16d6777815e8b6723ec0af40438086057a2d5d41302bd169e9da815e8b2350a40af458f9466057a2c1d34d02bd15fe4ee815e880b10140af44f189e2057a2bec84102bd14de523815e8a63458c0af4527a0ee057a28ed30902bd146e921815e8a1314240af45198c42057a286c62302bd140e3ec815e89eb18940af44a18fbe057a242c7dd02bd1136298815e884718e40af44218c6e057a19ec63502bd0bb62fe815e85cb17e40af428985123f949738dce8513136c26a8dca849b1f3412641df889a057a09ac15f1482188c081c479063503d6381815e8003057c2eb85c90ba2108c2ed863911fa12840008bd701ea1e1c07487850dc613d207ac4170f1610843c4878706220c5c89991ec8003057c24285c9094243640ef80390ba2108c2ed85d70c7223f43c28787017204d400080f5102e49e414440f582be1e1c3c285d10b9250f2000c15f0b92174431c87850f0e1f8c0af85c90ba2108c2ed85d70c72128486c81df007202e409a878701d201a424288fd000210843c484170f0a0b9468292df02060fa4617877101ea27ec18f82ec82071e143c38103028627bc4b189831326265419e89808207057c034878701d2050c18f8705020513d618f8ab71aa112b68bb8c80895725244c98055132912860af85d10846176c2eb85c90c7223f43c2878708c5121e88086f2890b057c2e885c915b218e2231c95d13fe015450041f389ae07ca21dcec11d9215e475f4433a692057a20ec4cb1e4910360af844b26910fe6272839c87cf00bc9c843c1a3be3202140c5e1078216d47f1427b88d243a49bb426984d2007413d8acc84d322741408268878317842da81511b990efe682936084f7098c13d8db685b3086413185ca85a3136c7fa40bb8882148c05d42b5a3023202152c1a90b1d07ae14e82a5007e50fa09dd1a5038a0b64299809d1a02177c20e858d0d6233445f587710e5207aa07ad2230276076407a859114c607aa05dd15526d6235405d80f3244600640b2828e82ff05fc9a941298a8e1b92092cc01134901ce0af82d10f8601dc094816722c6188431b83c1056a28e492e86e5006604942ea8547015a0bf425181dd0a660efc060807b25a20f9c03983f90b460f0a1fcc3930866133c30c43e799a617921e0c16703720f841f2803b22c611421dfc6af07ce006c1a443b1a81a057a1d4c5ef02bd0e4e8339087099642aa1a4c1db077e1a9a197ccd3210d0ca681982dd20490ad61f380ce83b71abc00d9136825314dc0ed942b065e04a20edc2d103b604a459d87e2825314dc16887c300ee059c3a78da918e24f3c09441db8a6e076c16881670f321e6c2998349056a0e4c19486e4872700dc15843298a8e0ca46208031027a28e41f384b0856b059c0d982b50d5e4f3c1ce4349865e14da194c53705a21f0c03b81671b5204a463842d182be059c2f74125824a398c0b385930eca1db4572853305a24fb43f142d1872616ea094c1670c42163c2ec85d50b2617bc094876d15ca0cec1b98873095a0f8488180e905a20ed41d7806123fa123c06d42d199c21de420987e30d861cfa06dd1610ad102ae23483e502ce0b44055405580aa27ba055ca39037200cc8cb405588761f145bb891511ee22a448688ad21da1b1c3be85f3037e13a432e86ed0c360ca4897834918a614b4280887d0e36149c05584cb0afe015406d924709890e563ec85fb0f0e18940e3851c869750ec2d543419e5a15f4852433f8b2e27d2198c6ed21410cbe0b38f5486372f6400d86ae861f03745f9409780be025a06cc0d9129a07e44d642f789020bda183cebf09923af217ec7df03b501a6a1d806885f7130484541e1995e078217bd03d090e09be7ec84851ffd08562ce89f483ef11bc17e41f380ca1b8c00441eb867e160a06bc43d07d2439410f938301ae426a0a1c15f137e2804250815f287625040f9814303d627bc27481f7063626d20fbc15f09e202a423585bf0c3a27fa0f9c2e112f107ae0af89bf0b2906860fe89de82eb1e1c31585de82e30bec2d341358bfa105c207883f21b1046e28580410ac628aa086c32f0639027e04080ee812f17dc0458d27169501c6347804b8d5e006c3534049809218440ba84cf20ad012683190a70996420a010c9710d8e257c206897a80371994335802100921fbc00d80711a0e0a4c0af81f70d4a14cc2fc8669012e012ca0e9132809744e4314404982be01c40fb80490d4a006c33586690cca199c025925902be4d6c04983b10e1641447d08481058e2672025c0710095025e7f88fff0992402a038c10d134a1a9433286690cd6006c010853302be043408d80970c8a027c2fc834121c21f8c038935308a1046e33a89a4821b025c352804900420a4c36482bb0f86057c332866713fe1f5430f87df139a) (ReplayFast.packedGroup 6 0x3e141c982c718b218420a6c00305360a6404385190c5e06a40b0814d1da640947bb85e3069e176c1bb89c4829b000c043801b0d4e076c1c0864b0c5e05840d4829305360a6412f85190bc6176c1bb874b029a334c263414d93ea127c0aa81830a9e15547bf8edd029a06a434b41cd8bf6013617285328007013400141559dc2154484341158a621142026c04d019e017c968807d00c2516403981150d5e14e47e18f2703ca4d5c81941158d3a14e402b811509aa3c741948fbc822b3c947e0869703ca09c453a4057a04a13548184003809a04bc06781830006020c018803300ae3b2c2b981150d3a00a208ad0250d5e146c81f85511c9229aa02bc00301061abc01980310a36020c01a804d0ae6060c02b844902aa19f426a81cf022a3dda0aacedd1efe073c08ac27d1291015e82a90810bce3b7c72a834f0aa2044441388c70555000e02680cf0ae6060c04684e3000606a4014805720aa420476f8551005a0abc4639159104e12a4331823d0cb63e0490f908d068a2b4c0888e5480af060c2b980cf009a06a4014815b011a0724097805720a63b4c14688c722fa46dc7bb811505063f8a08ac57320a60a34462890119e2146408a858d20ba19fc256863d0ca20554329875f039a08d482b838d23fa11141b08ad304163ef4136830b09d9045614688cd10ea45c47de8683095a19440aa8653046a415c1a2887307b60bdc1374057830615cc067804d035200a40b38161011a195c02b8edd005a04547e0868304e207440de8f7f190223a4475915910e212a42aa9087243e0d140a383db047f11fc22841d18cae0ad208ac1a9030615cc0468167019e013401480571dba195c0b0917119122ebc33d8643022a3dfc13e82b5236d045606781cd022a44b422840578cae0b3c14688cb11da2b8c75b8c890cf612b41418ebe805340948189033059e3b2a001c04d011a138c09780cf0ae6060c0da81d127ea08f411f8057204a40c48198f152072153c15588c7118a456441584a90052000c723924f04863a2211fc08d0c46175c2e381290b26033c0da81c9161e0ed412c83af05fe0754251423d82aa415432f909082ab195c32a905a80af15cc02b8fc31f923f047818fbd0a9e0a3446388c522b220ac2548029000638d492782431cf5015e11e905521023c9c84880570716153c1468155118e000c8ac84a8847b1a0c13884ad1e4a0f049ac41d1811a138c02680cf0ae6060c0e88263047a3d3c7bf8f811ee208fc77c423d809a02340e882630c860ea431185450b26113409780cf047a14448129031005e3edc1338683046240e4439903504ea48448f485370a121e84191802084eb339c899869e84c704a43fa86230bae0ea42c980cf036a113427181c9025e2c3c646876b05660ebc13186790f3a1b8c42987e284c70dcc9bf423d811a264406784e3206609d47fa41d187521f0c09487f50c4615142eb85930a32013427181c9025e033c24d82a520aa42048198f270cc600bc11e8fc3161e323434c83b507ee1dac15981d12122153c4c88a8b16ba09d438f423d84c6015c1c58383250208f434382ef251e423a1c1c85122fa086c9d683450ea24242152c3a90b26013409780cf03060a941c18659204a40c47db802f04ce1a0c118903910e6489481a869f8e0e40da32cc6230a8a164c2b9921104fa19641cf84ad20a6421434b802f14a61c1c843887321051a5e5d88f248707188c2a2804d025e033c1c185110cb240948188f151f6e00bc1338683248208c4428903922fa4c643a842a582521fd431185450bae164c02681c9025e033c5878c8d076a0acc0e88511204a40c415290388a2309f44c8449b82521fd431185450bae164c02684e3039204bc067857303063ddc7bf8f811ee23be411f8f4f161e32341da82b303a23e14152c54f13e904be28c853f054a1882026c519009a34849d5404d8b560b7428c8037019e01ac0268f811ee2137c039868b186e02340978cb90a22018477c8f4f065307941388696809b013426f849b0a32033c19480370d1630dc0468cb90a223a240308f1503ca3edc1338962809b0b7428c8037009a137c039868b186e023465c85111d36018479381e51f86098c34bc38b14e9013601b80cf0d2e09f432c80370352137c50d93ab03ba01cc61b819100c213ec34f92c11c6a39ec0268fc48d3f3ca4735804d1c491a5e26f8c20895b12b4146423fa6b208fc146468b801e004c04646899dba3b542658ee48cfb19f426484d51dbd19f676b84cf1da519d62658f7e8ce7409c26790248cdf132c26490ae8cc3133c839414b9a9a052a2d2c5a5128d19760b084508c774584140463985ca072c89046378fa627fa249c519092518d628c81db0b1918ce29f86208c6310dc4e2462f83b6164a249c06f092506be0d481af0a3200cc0b581ef147a498409e446588ca25ea315d08f09a238520bfc2750506179a0afc17f02bd04a6094815e872b0e540af434b8696057a30fc61f02bd0bf617e815e8c1f183c0af406980d2057a313c62702bd181e303815e813f027c0af4097812e057a0c6c18d02bd07b60f6815e838307040af44d989b2057a100c20102bd18967aa815e8c471b940af424f849e057a310d35502bd0146028815e8c3b509c0af42f385e6057a218c43102bd126624c815e827f04fc0af456f8ade057a2c2c58502bd)) (q (ReplayFast.packedGroup 6 0x192c68283ad0bb6010c2e687510c42156c0d5831f09ae27ec756907d21723e7c075901b280a427a0b5c43f092a11a404985bb24be0fac4a0936f193216b41d6817b063e13f201ec0e702d610fc235803d055a3dcc0eb81ed26da471a0f6c2ad08d6376c9b68ba283af1fcc01e846b02d60ab47b9868f00362fac2d091d9225a0f8c978872b0b9e44d20b5c43f01ce453c1568e8b05c634dc6848887052e25ac59c868f0d6e121437d405592ba01544ff411b85ce08f207cc60307f6075c54f90cb0132076c07c87870a1a173c5c7811b0a36064207cc1db0d5e2a7c2ff80f921960264299831f05ca142c0b5833d0c4e0ad4025869303da157450685990c0a269215ac04b0d261abc8a7818d134a0a5c302416b801205ac1d6814f1732135a0ebc0f903ae143428c833d02d6012c35781db0d2600240a784d707de09ea0ebc0f921960ad48bf81d6856b03e4865809905ca142c35781770bae046c0dd829703af181417389a482d7427426890b681f30fec07c8603219635f47048dff0d5e076c14b81351ba616645b38db0826b00241c0863e81f30af470e8de5056a180c1fd816b057e04d452080f926a6075c6c642bf857a1bb470e40f981ce288427a847b01f105ae1fd8603057a38745d08099037605ac08d81270a1a13d419e809300e50af63018a9f07f50ad60d28e088237046c25d42b3806248242069250833f0db4844408f8306166c047819d0566424c0cf836c8567133c26a905d033f00dc0cf808a833b067470184cf1c31067626884db2125064e2cd89fa811f1abc1598297032600ac29985a90b36023c5d68bab057e144c865850b001227ec1738d7f00a20b2c575408f8b3613440ce815113f63b8c82e8381011d0ace16f81938306024414d859b0326067e02f859313f5064e0c1808b255a00dc0c984c92076067c7714193a05e064c0cf8f2114f63b6a14fc62b215109d614f8274855f14fc31a42ab85660aac15742b385660aac80642b38556430c38890be855f0abc866870f202d0abe38c870d20250aae15582af0e0e1c5480e42af85564314385901085571c2438b8713201d0a962928fea853f0a7c26882d0853f37342678dd085171e142b0879e85131464037853f02ef189c2114047808e10548de912907de05dc1dc4283851e045426b4275a002373c2698ff284df383c85684d3211101ee52791c880af01ec02b426d85123f9c80081511ba1098e7928f1f09963cba11bc325046e15e42bd8f20846f308c78e421d864e2602024c94923aa0122106cd03172a22fc6da41af8a3201bc6934191843a0af2071c07304a6130407190a082d728ac16e80410375055602f8011011904a6883932081d73c1c2bd8fca80e71bb4129404991de29da01dc32712cd00a628c82e5089a108c01387c30a7e348c312838100ee0962013c51900e6009c0e680290bb624e424280eb025206a401d80b109c24964132842106fa06340738cd3063e26d47ea864105ea3aaa01dc02901d604a40018027127207340d4803b02aa020465c8141090a11fc3e1818300f6012426784cb1daa15c47bc828b046e28044bc8d4d077501260018027005224e40758129035200ec09780490a7235cc99685e88093000c013802901d604a40d4812f02d617a40698519127200ec0aa85db12ba01244fb852f02161fcc4e340498a32000c0138029039a03ac09481a900760554040815b00be12142ed84630292269428b86c9009105ae014847f030631a410641558d5e12c430085e9265a04be33e8ee481d70fbc0754129839a00a403985190bb6121449a862f1272009c094912d02d504a604289a50092030636489fe80f701ec81f84c9205101ee26586728077056c02f81a90a3603042994029864600a432e862e8053009c014832300761a2c228851f28b24b44072403b864600ec04f8450807701ec0408027064601cc01d81a9025233e409e85691856458201dc027025e00a619180eb010205542b4402780e600dc25e8027005223841af803b0d621e842284029806e064428c82e508461f0c03b8029004e238c5068259036a0c8c0d7845084b3146465c858b0c7100a6013859306461972013c19105ca077428c8037097a190c32884fb141a4ef416e80730006187489986b1126a23840d48cb9184202542ca825f08fe060c014900f217e397c7ca82c7004d00a62678f8d208615c47734003800601ec01491c5010e020410593bd03ba1664001808100f600a404391c504164ef40ee8a0d047b0b144d2420b876214fc299850b0bdd015e02b903282d735340738538829b478c29b874e825f0c8c6398450805304bc001802905160a540a680870ad2020428c816b02c232e42f185db046e082c615874f19a60cbc82d84d5212108de049848505661fcc8968333286505ae001802905160a540a680870ad201cc0408519036a164c31181290b8e108c0b584850d6208f411b87f3041508f60348c2b0279082e4d281d1864226d20b5c14d0006021c2b4808102d500a60a68003010e15a4040802907de05ae19181558bc605ac17991608053053400180870ad215cc0c181550b2606a40148481041619f40e88f770ae24152105d0811efe15c476e41d18cfa15444fa41558006053414f80870ad201cc28c8c7d0d32027c2f185db01261fcc896848519a61d3c4d2877120b6) (q (ReplayFast.packedGroup 6 0x50bc074400b815a138c0dc815b03761134000851901be033401c91a5028e002a06fc0ad01ea1a8c27181bb0372056c0b3844d0002146427880ff0ee2037c32684f9001e04f4040c7f3010103fe242809281bf019404c85df0842024a056c613015a040401380ad01fe01a401484f11d4e16d40d480cf028e021ca16874501bd03fe05680cf0126121407f41018a3201bc010853f265218940d48d1e81ff00a43098462819f0fbc06740ad87f202b408083e50236148c08f85b501fe06ac2c9411b82020fac056861308c6271424285bb076210da056c3f90c2604041f58001015a06cc090874f089a0fbc0ee84b7141a09bc08d860119a6134470b41218a3218cc25a812e815b0404172861d0a320f941f783eb0002184c0d580ad0a7e499409586070d6248ac2df860906062642056c10105ca17ec2468519089a0fbc1f580010c264614056860119a642ac70b815120dd02b6172804103ba142c20280ac820302bc09b81210372059c0dd8613127214643a7810105da17e4278844100d2048c5eb813b0dc611ac07483f9063e35349f7830d19560a9c1dc410181e604020dac5cf08c504de09081bb0c2601bc093812d8c3a118a090c1b902ca06ec07980010a323124080812b025d040609e804107f103fe02084bf0d6212142fc8136815f0fac6ed8081815e492c18f808081c73534742408181c61d5c04040e387d644a422984111a5e039c04984a1109e492c074843d0042051c0718d4117f60de4080820f01fe118c226802908fa18b207fc09309421f0c4dc852f0f5a247c2d289b50bea0d1c0e989a481c734bc073924b01d202aa057cd2f01ce213c92580e90ee60c7c26b80ab9a9a3ab2040d24b063e0204427924b09ad02061f5924b028e146405583ad0f8624e407380e91a9a3a344bc8a01139e0e3c1dd4021825a02049a580a100420fac88381e300fa4eac090863301c64ebc05740e387d610f440780af9a5e3142010c081025a0084057910703821f8c3a38ac4815f03fc010828301c61dcc040844d2696051c1e281b5019a049472280af13de269412682fe836b02049a5812d014203fc01080e30ee61d040a384510b061f8c73c874718ce15b425784dd01de03a4a07869a804304b404080a1028e087c01040a187fe007c0da4021825a07342b687490c421764090850d0a6e1e1c040844d2696051c010853108f615f465d844309ca007c04187f5056602840e584451a160c620e5c125046622640e54021825a07342b687490c4215042ec81210a1a14dc07f8081089a4d2c0a381810092008423a833907c232ec0f18227076608ac11942279a0a16dc37141cd8a6e03fc040812d089a4d2c0a384df095e13740dd81b3043e073461e8450843f057422841cd87c2051c0c08019038e11ec2be8443241202841b28319024a340c0e5d1bb0ba503fe0968081089a01bc28c85fb0baa14fc319833b10da33043a484af00321f8c07a81cb092603fa071c081025a09041f087e30382441a05bc4c10c2a23042954081843e038c3e18077016e14cc04084b5096604b40378147039a00a41af89fb036a0bd402f91c5067a142c28a85130bbe15842a0854306f62dd400c92c7044e1f8c12c93a922c20ae416482d389823fd2164c4cf0722257215cc4c11fe5096621882c901cd089e3f98d2f01cd087e04085330a2639e20e6c12d03760fb41f580e3016e14cc04084b5028e1f8c2898451038e4ea423d8bbb1746049413a412f84b24ca2071c1470b06038c1f5845081c7160c0a3809308a102de040806f028e0ae405b81cd0b06235c211809313f62a7c28680e2816f0204299812d220e06d417a829900be0df48e2855d067a142c3134081825a01bc310856d024218cc2e687470e92108c192835f036a017c04080710d5e1a9c0ed82990c920ddc3f18b8f06c60602040c325025a0d7c0da805f0c6614cc03786210b9a108c4fd856d0e8e048427d854b028e0d1402b82d30102006404a83270fc611449d4847b181a036c24e82bb043e0094097867d0651009601281cf0222089c05b4329865213048294329874619d2193c325025a0d7c0da805f024218cc697884f03010b4e0968633064a0d7c0da8c21006a0b4c2138d2f02a90b4e0a38451025a15b43a3806f0c42173421187e3064a0d7c610803505a61a2c3a4853108f615f45e2844308560c4a192c12d03760fb4357839c8487017412141f38942173c0f9419b868a03a46a6831f1b1e3a347518ead033639f20ebc4d703ad0b7e20f803314f64f4428e417985be422a00ac4f527a2022c0f7801502f100062078000846f1dcc0cf835d046e100420e42ad8a7e0ab2185c0f116450bfe6aa8952850b0a148a584a885e70a3c4ae426f85ce0bca0cfc36d033e417426a9092833b1dcc2cf819d04dd0b7e33782de85ef0a0c84442f5837600dc61042f386862692174c6330c4a29ec1fc42df8cc241aa168c3cd1396261c1e489bc859f1504391856a85970a4c3d28314858f130419842bf89820f6215ec1ef03e211dc6a942b58a7e01bc0968519089a349c156c63507f104860378121160108f629f806f0a32348c690808c825346ac8c983eb025107b6284846283af0c7c66990d282d74d84682945d008503ae92f843f092a104c0b582e926e61994234809307ea240c2dd803d05761abc64c936109ba) (ReplayFast.packedGroup 6 0x1bac1cf900e808f228445288c910b20a347868d151f5a237c7ed401380b60164780400f801e004c27a8336808b0d04845400f801e004a021c4e32235003e007853124fa002c11d83a913f601063b9800b06ce05c4240831c807f002c228403d83b601c42ee401380161364228400f8752021c00589fb09b2003c21185d10a1a172c039825301ce13041638e9d0f9a08ba007c0870099002e00780cf0126121401e800b0a624ddc21f89a5063e03a40e880128017002c00780cf0126121426b8773007a0c7c074803f01ce02aa01fc00f019e024c242800b0ee6135c01e831f01d2406c14784f50b6611b460681a9091e399c779843f039e2694190894c807b003c0678093090a002c235848f081600fc29880ed01de135c0418037007a067a01fc00f019e11ac247840b225a26946ed800b01261214020832b0626011402182e5007e3a2c8998087031a0f72022c46b001e033c247840b0626002c049848524ce09ea020c00f019e44b44d28ddb0016024c24284a10081010e242877303e50106147803f048a273c4ae89ff020e280201fd3a3132208444e2403d809601c434994328027039c071400f807a176c057800f0bf218742dd806f05ca18c2007c00b001e27ec2268040801f003c0098d3d001600fc02180af12de00f42ed828f0ee6135c10684aa808300fc007819c802700fc057803d0bb6010c0078047089a000400981c70b66163c236815d02ae0f54022825517b6336407783051a0a010421281bb091a0aaa022c3ef10523692009c03f008e02bc005801307de435c03281b88027002c00789fb007e011c2268773008625bc0098421008a01940b8835d157a09e44c8406580ce0c02022c03d0bb600fc021800b037606cc0088067121206043218c4501f6276a009c00b051e113401e85db0bfa1d3c009403d807e002c286877300ca0fac1f7828f008a113401e81b300260204484940f188a11ac2c840818016003c021806507d60fbc4b783c5007e14343b984f509ae08344fd8963130a26544c1855908cd0116007803f001614340224065867a024a01fc3e501260cf402183e5037650b44278041037203cc09e85650abe01bc0b1801926ee10fc4c78093090a103c8de811d0a6211a431c856325be03348ba80a701d2019401f4047801e002c022c19d13f5010e00783f88027173c009403d8b9e003c226800b051e15bc009c04308c5003e005800f051e171c2e684230bb627ec30e801307d60fbc1f28b4d0d5e04a422684dd01ee00f42a4856d0356084c0b88abd03e6135c255826104ee10244818dc4807b191c71b40138026113402581db0d5e1a4c13d80468027002c007828f0b8e17342ed812c801f002c01e800f07ca0474147827b0d26012c22681b4801f00f40058045001e0fbc00d81bb037246f414780f3008e14cc3518beb03e620a40c08421067a004c06485df289e0e1a023c00b07de00f42e782e5089a012c0388693031a0c7c26b909f1c46134485c400f8d5e113401e8045084200f402286af01021aa432480a122524c5c250833d007a173c0058001051e011c2ef83cb09f2163c255800f2382035a050c00b082a105c245846d037606e4079818108420cf422693e8810300f402284a102521abc2e786430c8a19a4335800108420cf422685670102122c9c180ac8103159c005828f2252020402385df079613e4052858f0622052c25540479a76011a040c0c30362096c98580a0808b173c04983eb07de1abc26e80810cce169c0568495008a102c5ef8902815b010c2e7936f001611ac0eb40818b9e024c1f786af26de1134005828f0d524c5c022846d01d609cc2bf81ec808b173c04983ef0d5e4dbc26e800b07d6164424a81290816169c18981d6807b002c01e8773179a12146ab92b0807b1a4400583e526ee06ec0dc8093087e0edc242803d079e1aa201fc31f061900f642781ea801702b400586af010202b400586af07de18bc31a804b0d26151c1578533004e02ec14e8a990375002e0568613001601bc010853f09ba121c07a87230b7d002e01e80ad09c600fc00583e507d6113428c82ed0bf213c422084d900d2122c09d403d815a138c00583eb07de0f94022803f089a05ac6bb86131272146406f83c3007a12ac284846f0a4e32ec1958bf0807b00f490483b90195037e05684e300160fac1f783e5008a00fc8e08d770c26334c3ca40458d26466c12d930b036500fe056800b07de0fac1f284e3089a184c49c800f001a00fc2878045090a037c74584ab01ae466c3a240df824616d2022c44d09b20ea406684dd0089035e0a583150656149c9b7403f815a002c1f783eb1aee138c2268613127201a4204836f01d612149b784ab19a60c7c7ea901904d63882005c0ad09c6113430981bb00160efc06b869301be00e401f80ff070e019206fc0ad01ae1a4c309844d00160efc27180df103e03fc13483b881ff37044c840df815a035c34885cf0d26138c0dd81b902b624e4034912d007a066c09e40d7815a002c354866b09c606e40b380c304d22642065d1bb1cc1002e05684e30372056c0b3816503761134309800b0dc601a406b912d027a097455c400b815a138c0dc815b03761134309800b00d210fc06b82212135002e056844d09c606ec309800b0b8e151430e8309019613c423140cb819a00e406581d5056e)))) (q (q (ReplayFast.packedGroup 6 0x3d1c959806d9e92164c02989fa80c33cb402784dd1e46018479b40159e26368c796804f09ba3c8c79b868f00b200548c98f4700c3044c13b826b1dfe4f1c78440159282137479180231e5a013c79b825f022601d47a38809100e45648be91cb253a3d2400a8f3f0cb6155c11284a709523bfc75884ff0a960dd4714824f1311016602c8f3680bb0b0475840598346368a029c5810af23cda01dc0371a89001e4a0807b0122004400d829b069227ec2cd809100220a4c14c829b04be05ec1858f251e3e3c3478b8efb1e0a130c0178663007621448be800702a603547988e270576145c95a403b8122097c178805305de0382018c5330bf20bb4191850d02124384018805905be00ec0088d2700ba1ed407a85930a8e017c657858480bb17e487083230062016416f803b01b611e43d282ed10160c5c20581e080771e9403882cb22c2353410b40318bf200b61fc81db00e2077c31d4019838a1454202851b088e18241de40178032005c26784d3172d00666958b9b09a2344a00bcd0f09b62e4a008c01113f5005635b802c8023005401d8017002219f200bc03b002a1a24008c011128215a41fc802500ae1204005828f0a62000c0ac805f12da254c0e7849d250600c400c809b013a14e43c180d8802300ec00a83f90ad22504005828f004a000c02b848100ba31440aa8011002e03ec31085b112a601840e78119018e1272030c953021626f202ec56907f200ec4a0802500ae1204001805f051e002c4a981cf093a4a0c018809f187201748b0403b802a166c34483f903060614131805f195e12740e7851b12b900561fc8569009a4ab453d809100da27ec2cd801505be098c0a280f1185e25b401d832d08e2259200ac3f9009a4ab4030806d13f6166c0198a7b030e01cc00a81910ef2121411b407387f20134956901500de061c03689fb0b3605e446b807303861434211407387f2013404892ad00c201b44fd859b14f616cc3bc83e9087a1244237823680db01344a0405d817a14ca024c44d04be1abc02489410b4601cc1b5805d07f2144c28a807d00f2142c03685051c0e01440c9407d906209d203cc59907f101ce226935100ba0fe42898515089a01e4039914f18b609d203cc05d089a01244a089fb00da166c2608dfa80e70174226804905ca01cc30785a30c3a03a414f407380ba113403685a307f211342858b9d1c0e2e6c02885a913e9019e286923a80bb012412f8059889a0242024c44d0092097c02c896f0042283202cc04904be1abc1fc8035004a013461040498092097c22686ae8093012402c851507f10166024825f009a11342584049889a0124026802504be0bd402b817f003901261fc8513089a002c12f827505ce0492023c091047a009a021c25f021900fe0ec8622805b19b41ef401d803a14c4009401d80860a3c016801d000600fc012844d01060724043800b00b2345402480ef1872011c010805d200a0c7c032cb8f26a603442de80a3084205d202ec0e917e214dc9a98bbb230e400c11483b8808f00fc0058047010e0b4202cc03f0106021c5d780ef0025010e0058323004a013451c8c73005a007401f807d010e002c0248d1518ee030c6b081b700e64012016c04d00860074023802500b200b44fd8c73002501667fa8ebf05b63f8a016c04d00860074023803f0106021c0c180591fce3b0c2a8802d118e09fa016c02d22b2209c25486510cc6196c7b2900d046a2b4c1a281111c7d01662bc8079009a010c0238003007e020c043800b00b23af47f791711f5209c402480ef0016012427a805d181a4c5471c405d88f607a407482a51cfd016602385770aea15e403c8573009a00940008003007e020c0e480870016060c16d8c13182e3b248b88eb504e22b8c02d804911d2239c47582c309ea14c40ab915922fa1c044648389070a0bc413f854f0a9a3b1c02c81a7243e0d841b88c79197e109423d877280b3195c017821b23322a8c1a68528808f009400e804d0086060c0238fda8087137c01fc01d0a6600a44fd82d3005227ec15c801d005215a4285851514360a3c4fd82e5009a165c2678cb51966000c1c8803f067a17bc021855d25f1010e0268ebf004a3f647fd835314d6008452d403f803a182a012c1ad0005007600e89fb0052007e2718532803b138c00e81db02e1007603c84e3057200fc271804d003e010c17a8299003a267c27d82dd0a9619a401b8c391436145489b8095087601647ec8e3b058a009202cc54b0af204d47f08e45059a00961a780248087138c15c84e300863f8c2bc81db1fdd010e03c800b022a138c264804d060e165c00f8219030602c42e080590086097c14c801d069e06f4424887107ae0e3489b8ffc808702c400f84e30432017c03c804d008602342588ffd006a0e441c6801d05b2292a02cc4e3003e013400d86670cd61994258856d003a0b9c16282d91539007e00f83f0809b06a400140479fae3f741608eba808313d4009403d8a0600f2009c00b0bc5000e005832308a213d419b800b00264584001802913f649f4298877302e1004e00184f50a3a01740f8927d066e002c00780e5017a05bc36d87e2800714cc27a833724fa14c4043801f000615cc020400389ea46bc2988337010e2ebc005927d23fe007c28e80d308ba003c3e189fb0006004c27b831c8027060c0098047098a) (ReplayFast.packedGroup 6 0x96004800108fe06bc008803b08a1000e011800905ca108c3da86d50f6e12643ab844d189e00ac0018101009a00940a0805f13f60044167856b184212cc327853b0a86092401481488057008c01a82e500121e1c000847f07f2005c105850b0c1205dc4fd80410a7611440a0857d01de00a606989b50de202da004ca010046000423f82e50012008c37687850056071c014800108fe1134029894100a2034c2e290f501d211cc1cc824d134a07bc04b8bcb00c9014622d87cd00e62ef44fd84e700a1014e226802900022ccc491880112421ffc30d86ed0a6207d426b89fb00da01cc0a080d30a3900ae015804f847e0002015c02b12fa00a401a8a4103fa0002015c029009e04cc000802b00a5013e4a08035851e049c0274029806a00a40008059847e0d2c4a0405383fa09444b283d3049900d60148209000100ae870845e805300a4000847f00a605cc1cc8a01040600044ae90e1049a2692014c02300a6000423f82e5089a108c3f1894128ae147c014803f02c200d420384ef057a18bc3f8813d05620fb4015403582c200d2029c00100a601640fc897880b3000402982f30065014e2268053063e03a44fd84c1067e4212029c44d00a601e401189fb098227e42cb800108fe0dac0e382e5066e17140a080d30406016452084e70bbe16f417b407993f600042e280d300e7130459986ed1246200429540538046000423f82e50846014c03c896080a711344fd80730a620a3c4a889590dda014a039c023066e05041728423089a000423f89fb00e601e62f987e280e7185c49489590b361304599853d269d012610a894080131f8c21140018012277c039802300162504500844d0b2a000402489fb02e625e403d80790b5227d40d782ad0032095a03dc02305ca108c3e18001089a002c2d7814128de18bc27880190a7235cc1fc4079809227ec0b9897903ca008c02489fb02e625e46a580d30bb627fc005894128de13c422090e111aa371c28b89a502da1b2479840498046280430d82e508461f0c2ca844d001625042cd84c1009225e40a293c11242248c3ff88010ce10126011844d0982002c4a0859b0ae616541728423210a03a489a92910092100c4c84075801604140058cd30e9e04e47764009801201d44ef407787f2005c9eb4075940201ce242860d00d717e40058256802b113400740098012277c30c80150f8a27fa00ac9cf089a008c230858f01a60b8423686190b66002c0e382e5000200540358b2509ce2ef2035c02300021184069800b0f4e0b9403586ed177a139c2ef858b00e64f443668a7b0122161c01b912d0fe633f4082874f19a602148b98ef080e7002c8718139032d01ae011809704160ab200ac023000211842c780d308da186400581c705ca44445de891f09ce43bc5928289009226444ff83e919a9004e0d782ac8013004c004806b002901b626085070b1101ae00590e108a1005687082568027008c17287c308450026009825712f2002409f89de801311344d281c50f4e01dc4ef84f1001201ac4ff859513ea10e400a406b8046154a004c4d7001101960c1816880c30034100405d80ca49f202cc597057d014e230818e809f00a41024045856a18ca00dc01b0445010e0e381748083000c0d9403f85fa1362019c2091281008e19e84f5008200cc011946f08824b7401f40418a3227ea01fc0330a3213d4286859f001100d600181b88067010401981a1128100ce27a8978802b17b4497400980120c2c0114009801605ec3b98f11004600cc22680351e721c6438a870f002a00247a084a124f100d6271818a8067008c0478f34805f144c68c402b84da010c10e831c803f0a74015826e801f007c007853305ca108c28c89fb1282166c17d401f803e00bc00f852109b6134484a402f9c2242bc269908a803f007c017862f13f6014c0ed90bc805f007c00a857b0c5e27ea011c00b1281007e31781db008a27ea00ac01f1e76005422681db0045007e79b8015089a133c7964015802a3cec2998f37003e368c26f8f231e5a195c34080351dfe00bc0198f470a9e08c4142827d04ce15e478d8f0926363d22019c533003e368c26f8f23006a3bfc01780151e763cb434086571e6e00cc7588551111a0b6c8ac8f1b11d246d414282670ae615e478492fb1e9100ce01a8eff0a66007c6d18f2d09be3c8c79b80151e7600cc0268941009e02247848267007d013e00f8da3009a250401980351dfe14cc79684df1e463cdc00a8f3b04be00fe01786810cae46d408788e9068a456401f84a90b3a27ea01ac01f1b463cdc01a8f47092e3c6c02782a0806b3cdc0278941006a066475840359e6e013c4a0801f1b4600d414a81a51e3500d600a8f3b1e6e013c299801f1b46137c791854f006a43740448f0900b20d541b48f1b04e22b0a02cc01f1b4614cc26f87310b4d013e299801f1b46137c7918f37002a3cec0c1804d00b9007e03583ff002a3cec7968f37003e3bfc0d1839a803f005479d806b07f20be47a38f2d1e6e19dc00f88f504be0a1c2528f1a803f005403583f90b56152c79b853311d623240d1827e802b007c00a402380da3cb200acda30a66137479180231e5a013c79b8f13002a3d0c342807304be1a8c02c806100ea3d1c40391cb253a13147a485730e464b143ba850d143d01ce2998f131b463cdc0d18f2d00c2)) (q (ReplayFast.packedGroup 6 0x27ec0ca83b1016614cc002814d07a204146698ee91d72068c0d2868d00b636641d084c509c6137c1fa88a300ea3b6412f88ed2369001624281f68007277c00189f5000a271400380211281001e00189f5000a27140998206800b001c0048a0108fe053c00189f5000a00344e7800f1282080c5a4895d026227ea007c00d139e0f1c214800708fe00240a78a01001e11dc4da8629239e079c442400f8046001c00689cf08fe00240a78a0128ae05f40f8400d800e0014298847312821724103400788fe25e42288005007e1062001c003000e11fc0018450801314dc0024007800a00fc01940038046152c002878509e600040e380030a060aa2001c0071282000c4fd8207000a11fc2278a01029e179469f89ce8007001c4a08207000227bc0018a0127ee2692003c00113de17ac002847f007e0e54298895d139e28042ca814f037e220c27480d30b7251644fd400593fe00144a08007001a01bc004800f13e9002600080090f42118a007c9fb000227bc1d3890d0be21df40028941000e002400089ef10de06fc4ae400d804600044f783a7121a17c43be80051282001c23f8423001a1f8c0108001001227bc3d089fb12ba27d40df886e801b00144a080070a62003400089ef074e246440187d3139e26940ff89c4801b00040028941000e27bc1d389191006244c432890d10ce1f4c004853108fe00349a9927d12ba273c4e2814108aa0f1c19a82a30f5e0d641cb8629132227d411c80ef01ba027c00d80610a65003615d80010a6600044f783a71232200c48a88a91226219448690ed0be21f4c21786c7000a250400380090a6203f42808b3312c227244e98455078e0cd43d781cf06b20f9c1ab400985da01a403f400780b20016104800713ea080c002813312b900164e2800113de27fc1d387d30d8e0f4c00482031402257448c880302be00149a98063134a115c19682d5136a02a41874009800200244f74007840625740038a01000227bc4ff800983f60e9a003c9ff0fa6001c1fe845912f2045c4e285352181001e00089ef0fa60e9c48c8803041200160af8117134a14d45cf40038896101405c8433007217dc0af80bf1a9e0c7c074824309f90006226800108fe00240018005001e00c400689a5000e16fc3198045002601348b481f501f21b242324007800e00b2007c023000a12d400180090f0e00042898515134a0cb400786090a36013c23d831b04ea00746a2400f80062694000847f0012001400680c10131003601182e50bc2140c00685130a160a2a006c02d0496001a002c00f0006002400289a5001a18bc1fc851305ae030407c400f801a00240028027001e1b343558003000211fc31780db17ce00dc25e8bf106fe27c2007c005008e009c004800d0002164c00f8be7016a00dc30f808b27a218dc123800f0f6a0c52002c00d00060024000847f000a001c5f380b5006e187c25e802b002200a40008003134a0cb423f8009000e00dc4fd808b0012000440581710f6a18dc00a4011800211fc0048003000a001c01b84bd17ce0b744fd916117e2007402489f0800f008c008831b08f211ec8b0801d000d0016011800108fe00240018005001a1e1c1fc927d047e0c8c00c400580460012006c02300060024000847f002e00940178005806a0014081863a800b008c3c382e50cd228ac9b28c29001a00149eb40358c96012a017c001000600944d2832d04e9009600b80090f0e00942de802f03b60042017c02300be0b948e293d6804b017c00b8009000211fc0128011006e12f4045802b00530d2c22840258006002400089a500e20cb4033801d0999005e01180030012005c013805f011632bc01b801f19fa009401e8188804b000400189a5065a15a200fc0010006269419681db0ad1005e01180090f0e0b9400b81db0b1601da00bc00100062694196801700e209d200bc0230002000c4d2832d00121eec281827505021abc0258a0d26ca1a4c042801e8007008c001844d0012126400b80290d5e0c6c1328411080e104c56b8cd3005e0a442708024805f28349b2851306a100a6001844d1a3a00a2015c1c71a8a2fdc0778bf100b900a600b800108fe000c226801107f2015c01390e1097205cc0c840178002002423f8003089a005c870802900220fe4013804703224d4c0b985870d9a451c1f94029800616ac017401780461abc18d8297080e104c01240038046113400480170d5e0c6c203841300060a5c012c2e30a2e1fba001c0230012113400b800300e22e3c033800108fe4ca4012803508a100964fd800108fe12e40bd8366802f008c001844d00120b941c080170846004425985130a1614540b787c1004a2e2c2a09205083617ba012c0230012000c000847f089a0e044fd90e1002212d4289851502de1f043748499085a18dc3c38451038e4d4c30480d3004a000423f895d136a18a4260852b0406115c45a8941100606ec1e28488804b00249a980d3000211fc6a280210a62273c31489c5098213ac2954017800211fc004844d00060e0417290e100221574285804308a1000e0118009000611340ed82e5084633a425982e88007008c0048499089a000c0ed878700220e9406280210a1615840128016800711340ed8023089a00243c3800108fe0b9421187b70f6a1b5400190e1004a0fe400b81910966082c28583631649) (q (ReplayFast.packedGroup 2 0x400180050bb6170c02a40059402000c0358023000a22bc453800300c616cc2c781c7090a2d042e786950bf220442378787000227bc4ff848301522b6c21f925f045a50c494a8d5324c210941d582eb06b63292002c023000612145a080010b1e034c2d986e90bf2173c408800b128227bc296852b0c2a) (ReplayFast.packedGroup 1 0x227bc00287a70006001c3e184a108c627fc17081430d8e17c44bc89c5086a165440d40078046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h99 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z4898 u8 8) u60 60) u72 72) u120 120) u124 124)
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,(R (R Z7667 u88 88) u108 108),(R u1 Z3 1)⟩,⟨(R u16 Z787 16),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1475 29),Z6154,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2361 109),(R Z6853 u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z181,Z3596,(R (R Z7776 u99 99) u108 108),Z181⟩,⟨Z1006,Z5252,Z1006,Z1006⟩,⟨(R u16 Z1623 16),(R Z6402 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2578 49),(R (R Z7109 u88 88) u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3850,Z459,Z459⟩,⟨Z1170,Z5566,Z1170,Z1170⟩,⟨(R Z1945 u40 40),Z6556,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7320 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z564,(R (R Z4785 u8 8) u72 72),Z564,Z564⟩,⟨Z1359,Z5974,Z1359,Z1359⟩,⟨Z2209,Z6734,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7533 u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3403,(R Z7686 u88 88),(R u1 Z38 1)⟩,⟨Z921,Z4978,Z921,Z921⟩,⟨(R u93 Z1497 93),(R Z6198 u99 99),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6878,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,(R Z7793 u99 99),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),Z5325,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1729,Z6440,Z1729,Z1729⟩,⟨(R Z2652 u60 60),(R Z7152 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨(R u56 Z1205 56),(R (R Z5690 u60 60) u124 124),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1994 39),(R Z6592 u99 99),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2895 49),Z7360,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4804 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1390,Z6012,Z1390,Z1390⟩,⟨Z2249,Z6777,Z2249,Z2249⟩,⟨Z3207,Z7563,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3472,(R Z7713 u108 108),(R u65 Z70 65)⟩,⟨(R Z960 u17 17),(R (R Z5055 u60 60) u124 124),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1529 93),Z6250,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6977 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z291,Z3721,Z7835,Z291⟩,⟨Z1101,Z5397,Z1101,Z1101⟩,⟨(R u39 Z1770 39),(R Z6476 u88 88),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2726 113),(R (R Z7231 u88 88) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),Z512,Z512⟩,⟨(R u93 Z1293 93),Z5746,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6658,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z7393,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4829 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,Z6062,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z6813,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,(R (R Z7598 u99 99) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R Z7748 u108 108),(R u65 Z117 65)⟩,⟨Z990,Z5136,Z990,Z990⟩,⟨(R u29 Z1566 29),Z6350,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z7028,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1140,Z5467,Z1140,Z1140⟩,⟨Z1860,Z6514,Z1860,Z1860⟩,⟨(R Z2783 u120 120),(R Z7262 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z545,(R (R Z4767 u8 8) u72 72),Z545,Z545⟩,⟨Z1342,(R (R Z5860 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2179,Z6690,Z2179,Z2179⟩,⟨Z3037,(R (R Z7503 u88 88) u99 99),Z3037,Z3037⟩⟩,⟨⟨Z722,(R (R Z4857 u8 8) u72 72),Z722,Z722⟩,⟨Z1442,Z6100,Z1442,Z1442⟩,⟨Z2329,(R Z6832 u108 108),Z2329,Z2329⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7641 u88 88),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z7671 u88 88) u108 108),(R u1 Z12 1)⟩,⟨(R u16 Z796 16),(R (R Z4918 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1485 93),Z6164,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R Z6864 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3617,(R (R Z7780 u99 99) u108 108),(R Z188 u72 72)⟩,⟨Z1017,(R (R Z5274 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1628,Z6410,Z1628,Z1628⟩,⟨(R u49 Z2589 49),(R Z7119 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z475,Z3866,Z475,Z475⟩,⟨Z1190,Z5586,Z1190,Z1190⟩,⟨(R Z1950 u40 40),Z6564,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2842 56),Z7331,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z569,(R (R Z4789 u8 8) u72 72),Z569,Z569⟩,⟨Z1365,(R Z5984 u88 88),Z1365,Z1365⟩,⟨Z2215,(R Z6741 u108 108),Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7546 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,Z7691,(R u1 Z42 1)⟩,⟨Z926,Z5005,Z926,Z926⟩,⟨(R u29 Z1501 29),Z6212,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),Z6931,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z247,Z3675,(R Z7819 u108 108),Z247⟩,⟨Z1042,Z5333,Z1042,Z1042⟩,⟨(R Z1736 u33 33),Z6448,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7166,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z499,(R (R Z4733 u8 8) u72 72),Z499,Z499⟩,⟨Z1212,(R (R Z5706 u60 60) u124 124),Z1212,Z1212⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6600 u99 99),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u113 Z2933 113),(R Z7365 u99 99),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z593,(R (R Z4812 u8 8) u72 72),Z593,Z593⟩,⟨Z1395,Z6020,Z1395,Z1395⟩,⟨Z2257,Z6795,Z2257,Z2257⟩,⟨Z3216,(R Z7568 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R Z7717 u108 108),(R u1 Z89 1)⟩,⟨Z969,Z5075,Z969,Z969⟩,⟨(R u93 Z1533 93),(R Z6260 u99 99),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z6986,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3729,Z7843,(R Z295 u72 72)⟩,⟨Z1109,(R (R Z5415 u60 60) u124 124),Z1109,Z1109⟩,⟨Z1820,(R Z6484 u88 88),Z1820,Z1820⟩,⟨(R u56 Z2749 56),(R Z7236 u88 88),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z524,(R (R Z4752 u8 8) u72 72),Z524,Z524⟩,⟨Z1311,(R (R Z5776 u60 60) u124 124),Z1311,Z1311⟩,⟨(R Z2133 u97 97),Z6666,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2992,Z7397,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4837 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1415,(R Z6074 u108 108),Z1415,Z1415⟩,⟨(R u109 Z2316 109),(R Z6818 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3268,(R Z7602 u99 99),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3574,(R Z7752 u108 108),(R Z139 u99 99)⟩,⟨Z994,(R (R Z5162 u60 60) u124 124),Z994,Z994⟩,⟨(R u93 Z1580 93),Z6358,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),Z7035,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3794,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1145 u88 88),Z5488,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6524,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2787,(R Z7275 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z550,(R (R Z4771 u8 8) u72 72),Z550,Z550⟩,⟨Z1347,(R (R Z5872 u60 60) u124 124),Z1347,Z1347⟩,⟨(R Z2184 u108 108),Z6698,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3043,(R Z7508 u88 88),Z3043,Z3043⟩⟩,⟨⟨Z767,(R (R Z4867 u8 8) u72 72),Z767,Z767⟩,⟨Z1450,Z6118,Z1450,Z1450⟩,⟨(R u45 Z2333 45),Z6837,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z7647 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7677 u88 88),(R u65 Z21 65)⟩,⟨Z894,Z4945,Z894,Z894⟩,⟨(R u93 Z1489 93),Z6184,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),(R Z6868 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z192 u72 72),Z3633,(R Z7784 u99 99),(R Z192 u72 72)⟩,⟨Z1024,(R (R Z5311 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1654 u88 88),(R Z6422 u108 108),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2603 113),(R Z7130 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,⟨(R Z1195 u88 88),(R (R Z5622 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 Z1961 104),(R (R Z6576 u99 99) u108 108),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u56 Z2849 56),(R Z7341 u88 88),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z574,(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),Z574,Z574⟩,⟨Z1374,Z5992,Z1374,Z1374⟩,⟨(R Z2238 u108 108),Z6748,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3180,(R Z7551 u108 108),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R (R Z7698 u99 99) u108 108),(R u65 Z62 65)⟩,⟨(R Z931 u81 81),Z5011,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1505 29),Z6224,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2448 16),(R Z6952 u108 108),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R Z268 u8 8),Z3684,(R Z7823 u108 108),(R Z268 u8 8)⟩,⟨(R u93 Z1077 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,(R Z6456 u88 88),Z1754,Z1754⟩,⟨(R (R Z2680 u120 120) u124 124),Z7187,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z503,(R (R Z4737 u8 8) u72 72),Z503,Z503⟩,⟨(R Z1222 u8 8),Z5732,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 Z2067 104),(R Z6636 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2946,(R Z7378 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4819 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1402,Z6028,Z1402,Z1402⟩,⟨(R Z2265 u60 60),Z6801,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3235,(R Z7574 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3500,Z7729,(R u1 Z99 1)⟩,⟨Z979,(R (R Z5085 u60 60) u124 124),Z979,Z979⟩,⟨Z1552,Z6272,Z1552,Z1552⟩,⟨Z2522,Z6995,Z2522,Z2522⟩⟩,⟨⟨(R Z299 u72 72),Z3735,Z7848,(R Z299 u72 72)⟩,⟨Z1117,Z5434,Z1117,Z1117⟩,⟨Z1827,(R Z6492 u88 88),Z1827,Z1827⟩,⟨Z2768,Z7245,Z2768,Z2768⟩⟩,⟨⟨Z533,(R (R Z4756 u8 8) u72 72),Z533,Z533⟩,⟨Z1322,Z5800,Z1322,Z1322⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,⟨(R Z2996 u124 124),(R Z7494 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4847 u8 8) u72 72),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1424,Z6082,Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6823 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u56 Z3278 56),Z7625,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3585,Z7757,(R Z163 u8 8)⟩,⟨Z998,Z5193,Z998,Z998⟩,⟨(R u93 Z1590 93),(R Z6374 u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2555 113),(R Z7083 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨Z1149,Z5521,Z1149,Z1149⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z6536 u99 99),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7287,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z556,(R (R Z4775 u8 8) u72 72),Z556,Z556⟩,⟨Z1351,(R Z5926 u108 108),Z1351,Z1351⟩,⟨(R Z2188 u108 108),Z6704,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3047 u124 124),(R Z7513 u99 99),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4874 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1461 u124 124),Z6130,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2337 45),Z6843,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,(R Z7651 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3376,(R Z7682 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z906 u17 17),Z4957,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1493 93),(R Z6188 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6872,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z218,Z3641,(R Z7788 u99 99),Z218⟩,⟨Z1031,Z5317,Z1031,Z1031⟩,⟨(R (R Z1658 u80 80) u88 88),Z6430,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R Z7138 u99 99) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z3879,Z488,Z488⟩,⟨(R Z1199 u88 88),Z5656,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R Z6584 u99 99),Z1969,Z1969⟩,⟨(R u56 Z2858 56),Z7351,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4800 u8 8) u72 72),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1382,(R Z6004 u108 108),Z1382,Z1382⟩,⟨Z2243,Z6761,Z2243,Z2243⟩,⟨Z3195,Z7557,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3460,(R Z7702 u99 99),(R u65 Z66 65)⟩,⟨Z936,Z5036,Z936,Z936⟩,⟨(R u29 Z1509 29),Z6242,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6972 u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z281,Z3710,(R Z7828 u108 108),Z281⟩,⟨(R Z1091 u81 81),(R (R Z5379 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1760 u97 97),(R (R Z6468 u88 88) u108 108),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2713 113),Z7224,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,(R (R Z4741 u8 8) u72 72),Z508,Z508⟩,⟨(R u93 Z1281 93),Z5738,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z6646 u108 108),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨Z2966,Z7386,Z2966,Z2966⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4825 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1407,Z6046,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3245,Z7582,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z7737 u99 99),(R u1 Z103 1)⟩,⟨(R Z985 u81 81),Z5104,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u29 Z1556 29),Z6284,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R Z7016 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3756,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1127,Z5443,Z1127,Z1127⟩,⟨Z1834,(R Z6500 u99 99),Z1834,Z1834⟩,⟨Z2778,Z7254,Z2778,Z2778⟩⟩,⟨⟨Z541,(R (R Z4761 u8 8) u72 72),Z541,Z541⟩,⟨Z1330,(R (R Z5844 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2158,Z6682,Z2158,Z2158⟩,⟨Z3016,Z7499,Z3016,Z3016⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4852 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1438 u60 60),Z6092,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2324 109),(R Z6827 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3293,(R (R Z7634 u88 88) u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3591,Z7761,(R Z167 u8 8)⟩,⟨Z1002,Z5202,Z1002,Z1002⟩,⟨(R u93 Z1594 93),Z6386,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2574,(R Z7095 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1158,Z5532,Z1158,Z1158⟩,⟨(R (R Z1920 u97 97) u103 103),Z6548,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2831,(R Z7311 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z560,(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),Z560,Z560⟩,⟨Z1355,Z5958,Z1355,Z1355⟩,⟨Z2197,Z6712,Z2197,Z2197⟩,⟨Z3051,(R Z7524 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4888 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1469 29),(R Z6142 u108 108),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6847,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R (R Z7656 u88 88) u99 99),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,(R (R Z7668 u88 88) u108 108),(R u1 Z5 1)⟩,⟨(R u16 Z789 16),(R (R Z4903 u8 8) u72 72),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1477 29),Z6155,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),(R Z6854 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z182,Z3613,(R (R Z7777 u99 99) u108 108),Z182⟩,⟨Z1007,(R (R Z5255 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1624,(R Z6404 u88 88),Z1624,Z1624⟩,⟨(R u49 Z2579 49),(R (R Z7111 u88 88) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z460,Z3854,Z460,Z460⟩,⟨Z1172,(R (R Z5569 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z1946 u40 40),Z6558,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7323 u99 99),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z565,(R (R Z4786 u8 8) u72 72),Z565,Z565⟩,⟨Z1360,Z5978,Z1360,Z1360⟩,⟨Z2210,Z6735,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7534 u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3405,(R Z7687 u88 88),(R u1 Z39 1)⟩,⟨Z922,(R (R Z4988 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1498 93),(R Z6200 u99 99),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6879,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,(R Z7794 u99 99),(R u65 Z233 65)⟩,⟨Z1039,Z5327,Z1039,Z1039⟩,⟨Z1730,Z6442,Z1730,Z1730⟩,⟨Z2664,(R Z7154 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z496,Z3884,Z496,Z496⟩,⟨Z1206,(R (R Z5695 u60 60) u124 124),Z1206,Z1206⟩,⟨(R u39 Z1995 39),(R Z6594 u99 99),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u113 Z2921 113),Z7361,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4806 u8 8) u72 72),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1391,Z6014,Z1391,Z1391⟩,⟨Z2251,Z6778,Z2251,Z2251⟩,⟨Z3208,Z7564,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R Z7714 u108 108),(R u65 Z71 65)⟩,⟨(R Z962 u17 17),(R (R Z5070 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1530 93),Z6252,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6978 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3722,Z7836,Z292⟩,⟨Z1106,(R (R Z5400 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1773,(R Z6478 u88 88),Z1773,Z1773⟩,⟨Z2731,(R Z7232 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z518,(R (R Z4749 u8 8) u72 72),Z518,Z518⟩,⟨(R Z1304 u81 81),(R (R Z5750 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2116 109),Z6660,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z7394,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4831 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1412,Z6064,Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z6815,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3264,(R Z7599 u99 99),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3547,(R Z7749 u108 108),(R u65 Z125 65)⟩,⟨Z991,Z5138,Z991,Z991⟩,⟨(R u29 Z1567 29),Z6352,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3765,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1142 u88 88),Z5474,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z1863 104),Z6516,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2784 u120 120),(R Z7263 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z546,(R (R Z4768 u8 8) u72 72),Z546,Z546⟩,⟨Z1343,(R (R Z5866 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2180,Z6692,Z2180,Z2180⟩,⟨Z3038,(R (R Z7505 u88 88) u108 108),Z3038,Z3038⟩⟩,⟨⟨Z724,(R (R Z4858 u8 8) u72 72),Z724,Z724⟩,⟨Z1444,Z6102,Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u120 120) u124 124),(R (R Z7643 u88 88) u99 99),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3353,(R (R Z7672 u88 88) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4921,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1486 93),Z6170,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z6865 u108 108),Z2382,Z2382⟩⟩,⟨⟨(R Z189 u72 72),Z3619,(R (R Z7781 u99 99) u108 108),(R Z189 u72 72)⟩,⟨Z1018,(R (R Z5295 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1639,Z6412,Z1639,Z1639⟩,⟨(R u49 Z2590 49),Z7122,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,⟨Z1191,(R (R Z5595 u60 60) u124 124),Z1191,Z1191⟩,⟨(R u104 Z1951 104),Z6566,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 Z2844 56),(R (R Z7334 u88 88) u99 99),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4790 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1368,Z5986,Z1368,Z1368⟩,⟨Z2231,Z6742,Z2231,Z2231⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7547 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z7692,(R u1 Z43 1)⟩,⟨Z927,Z5006,Z927,Z927⟩,⟨(R u29 Z1502 29),Z6214,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R Z6947 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z256,Z3677,(R Z7820 u108 108),Z256⟩,⟨(R u29 Z1044 29),Z5339,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1737 u33 33),(R Z6450 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R Z2677 u120 120),Z7167,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z500,(R (R Z4734 u8 8) u72 72),Z500,Z500⟩,⟨(R u56 Z1214 56),(R (R Z5714 u60 60) u124 124),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6630 u108 108),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u113 Z2934 113),(R Z7367 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,(R (R Z4814 u8 8) u72 72),Z594,Z594⟩,⟨Z1396,Z6022,Z1396,Z1396⟩,⟨Z2260,Z6796,Z2260,Z2260⟩,⟨Z3232,(R (R Z7569 u88 88) u99 99),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,Z7718,(R u1 Z90 1)⟩,⟨Z970,Z5076,Z970,Z970⟩,⟨(R u93 Z1534 93),(R Z6266 u108 108),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z6987,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3730,Z7844,(R Z296 u72 72)⟩,⟨Z1111,(R (R Z5416 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1821,(R Z6486 u88 88),Z1821,Z1821⟩,⟨(R u56 Z2750 56),(R Z7239 u99 99),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z525,(R (R Z4753 u8 8) u72 72),Z525,Z525⟩,⟨Z1315,(R (R Z5780 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2136,Z6668,Z2136,Z2136⟩,⟨(R Z2993 u124 124),(R Z7489 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4838 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1416,(R Z6076 u108 108),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6819 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3272 56),(R Z7603 u99 99),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R Z7753 u108 108),Z141⟩,⟨Z995,(R (R Z5175 u60 60) u124 124),Z995,Z995⟩,⟨(R u93 Z1581 93),Z6362,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z7059 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3797,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1146,(R (R Z5491 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u45 Z1879 45),Z6528,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7277 u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z551,(R (R Z4772 u8 8) u72 72),Z551,Z551⟩,⟨Z1348,Z5879,Z1348,Z1348⟩,⟨(R Z2185 u108 108),Z6700,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3044,(R Z7509 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z768,(R (R Z4869 u8 8) u72 72),Z768,Z768⟩,⟨Z1451,Z6120,Z1451,Z1451⟩,⟨(R u45 Z2334 45),(R Z6839 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7648 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3366,(R Z7678 u88 88),(R u65 Z24 65)⟩,⟨Z901,(R (R Z4949 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1490 93),(R Z6185 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z6869,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3635,(R Z7785 u99 99),(R Z193 u72 72)⟩,⟨Z1025,Z5312,Z1025,Z1025⟩,⟨(R Z1655 u80 80),(R Z6424 u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),Z7131,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z483,Z3876,Z483,Z483⟩,⟨(R Z1196 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 Z1962 104),(R Z6578 u99 99),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u56 Z2851 56),(R Z7342 u88 88),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z575,(R (R Z4797 u8 8) u72 72),Z575,Z575⟩,⟨Z1377,(R Z5994 u99 99),Z1377,Z1377⟩,⟨(R (R Z2239 u99 99) u108 108),Z6753,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3181,Z7552,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R Z7699 u99 99),(R u65 Z63 65)⟩,⟨(R Z932 u81 81),Z5014,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1506 29),Z6228,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u40 40),(R Z6959 u88 88),(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨(R Z269 u8 8),Z3686,(R Z7824 u108 108),(R Z269 u8 8)⟩,⟨(R u93 Z1082 93),Z5353,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,(R (R Z6458 u88 88) u99 99),Z1755,Z1755⟩,⟨Z2681,(R Z7203 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z504,(R (R Z4738 u8 8) u72 72),Z504,Z504⟩,⟨Z1254,Z5733,Z1254,Z1254⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R Z6638 u108 108),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,⟨Z2952,(R Z7379 u108 108),Z2952,Z2952⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4820 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1403,Z6030,Z1403,Z1403⟩,⟨(R Z2266 u60 60),Z6803,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3237,(R Z7575 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,(R (R Z7734 u99 99) u108 108),(R u1 Z100 1)⟩,⟨Z980,Z5093,Z980,Z980⟩,⟨Z1553,Z6274,Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R (R Z7002 u99 99) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3737,Z7849,Z300⟩,⟨Z1118,Z5436,Z1118,Z1118⟩,⟨Z1828,Z6494,Z1828,Z1828⟩,⟨Z2769,(R Z7248 u99 99),Z2769,Z2769⟩⟩,⟨⟨Z534,(R (R Z4757 u8 8) u72 72),Z534,Z534⟩,⟨Z1323,(R (R Z5815 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2152,Z6678,Z2152,Z2152⟩,⟨Z2997,Z7495,Z2997,Z2997⟩⟩,⟨⟨Z696,(R (R Z4848 u8 8) u72 72),Z696,Z696⟩,⟨Z1425,Z6086,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6824 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u56 Z3279 56),Z7626,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3586,Z7758,(R Z164 u8 8)⟩,⟨Z999,Z5194,Z999,Z999⟩,⟨(R u93 Z1591 93),Z6378,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2556 113),Z7084,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1153,Z5526,Z1153,Z1153⟩,⟨(R u109 Z1905 109),(R Z6542 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u39 Z2804 39),Z7288,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z557,(R (R Z4777 u8 8) u72 72),Z557,Z557⟩,⟨Z1352,Z5935,Z1352,Z1352⟩,⟨Z2189,Z6706,Z2189,Z2189⟩,⟨(R Z3048 u124 124),Z7516,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4875 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1462 u124 124),Z6132,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2338 45),Z6844,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,(R (R (R Z7653 u88 88) u99 99) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3378,(R Z7683 u88 88),Z35⟩,⟨(R Z907 u17 17),Z4960,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1494 93),Z6192,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6873,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7789 u99 99),(R u65 Z221 65)⟩,⟨Z1035,Z5318,Z1035,Z1035⟩,⟨Z1712,Z6432,Z1712,Z1712⟩,⟨(R Z2626 u99 99),(R Z7139 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z489,Z3880,Z489,Z489⟩,⟨Z1200,(R (R Z5660 u60 60) u124 124),Z1200,Z1200⟩,⟨Z1975,(R Z6586 u99 99),Z1975,Z1975⟩,⟨(R u56 (R Z2861 u40 40) 56),Z7352,(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩,⟨⟨Z579,(R (R Z4801 u8 8) u72 72),Z579,Z579⟩,⟨Z1383,Z6006,Z1383,Z1383⟩,⟨Z2244,Z6769,Z2244,Z2244⟩,⟨Z3197,Z7559,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,(R Z7703 u99 99),(R u65 Z67 65)⟩,⟨Z941,(R (R Z5039 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1510 29),Z6244,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),(R (R Z6973 u88 88) u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z282,Z3716,(R Z7830 u108 108),Z282⟩,⟨Z1095,Z5380,Z1095,Z1095⟩,⟨(R Z1761 u97 97),(R Z6470 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2714 113),(R Z7227 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,(R (R Z4744 u8 8) u72 72),Z509,Z509⟩,⟨(R u93 Z1286 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z6648 u108 108),Z2083,Z2083⟩,⟨(R Z2970 u60 60),Z7387,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4826 u8 8) u72 72),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1408,Z6050,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6808,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3258,Z7583,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,(R Z7738 u99 99),(R u1 Z104 1)⟩,⟨(R Z986 u81 81),(R (R Z5124 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u29 Z1557 29),Z6288,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R Z7017 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z321 u8 8),Z3758,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1128,Z5455,Z1128,Z1128⟩,⟨Z1838,(R Z6508 u108 108),Z1838,Z1838⟩,⟨Z2780,Z7255,Z2780,Z2780⟩⟩,⟨⟨Z542,(R (R Z4763 u8 8) u72 72),Z542,Z542⟩,⟨Z1335,(R (R Z5850 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2159,Z6683,Z2159,Z2159⟩,⟨Z3018,Z7500,Z3018,Z3018⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4853 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1439 u60 60),Z6094,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2325 109),(R Z6828 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3294,(R (R Z7636 u88 88) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z175,Z3593,Z7762,Z175⟩,⟨Z1003,(R (R Z5205 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u93 Z1595 93),Z6388,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2575,(R Z7098 u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3843,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1160,(R (R Z5539 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1924,Z6550,Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7313 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z561,(R (R Z4782 u8 8) u72 72),Z561,Z561⟩,⟨Z1356,Z5962,Z1356,Z1356⟩,⟨Z2198,(R Z6719 u88 88),Z2198,Z2198⟩,⟨Z3105,Z7525,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1470 29),Z6146,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2358 109),(R (R Z6849 u99 99) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R (R Z7657 u88 88) u99 99),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,(R (R Z7669 u88 88) u108 108),(R u1 Z8 1)⟩,⟨(R u16 Z790 16),Z4905,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1483 29),Z6156,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z6855 u99 99),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z183,Z3614,(R (R Z7778 u99 99) u108 108),Z183⟩,⟨Z1008,(R (R Z5265 u60 60) u124 124),Z1008,Z1008⟩,⟨(R u16 Z1625 16),Z6406,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2587 49),(R Z7114 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z471,Z3855,Z471,Z471⟩,⟨Z1186,Z5576,Z1186,Z1186⟩,⟨(R Z1947 u40 40),Z6560,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2839 u103 103),(R Z7325 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4787 u8 8) u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1362,Z5980,Z1362,Z1362⟩,⟨Z2211,(R Z6736 u88 88),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7536 u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3408,(R Z7688 u99 99),(R u1 Z40 1)⟩,⟨Z923,Z4991,Z923,Z923⟩,⟨(R u93 Z1499 93),(R Z6208 u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2412 109),(R Z6923 u99 99),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3651,(R Z7796 u99 99),(R u65 Z239 65)⟩,⟨(R Z1040 u88 88),Z5328,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1734 u33 33),Z6444,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2670,Z7160,Z2670,Z2670⟩⟩,⟨⟨Z497,Z3885,Z497,Z497⟩,⟨(R u56 Z1208 56),Z5697,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u39 Z1996 39),(R Z6596 u99 99),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R (R Z7363 u99 99) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z584 16),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1393,Z6016,Z1393,Z1393⟩,⟨Z2253,Z6793,Z2253,Z2253⟩,⟨Z3209,Z7566,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z87,Z3489,(R Z7715 u108 108),Z87⟩,⟨Z967,Z5073,Z967,Z967⟩,⟨(R u93 Z1531 93),Z6256,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R Z6980 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3725,Z7839,Z293⟩,⟨Z1107,(R (R Z5405 u60 60) u124 124),Z1107,Z1107⟩,⟨(R Z1789 u33 33),(R Z6480 u88 88),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2734,(R Z7234 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z519,(R (R Z4750 u8 8) u72 72),Z519,Z519⟩,⟨Z1307,(R (R Z5751 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2121 109),Z6662,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z7395,Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,(R Z6066 u99 99),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6816,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u56 Z3266 56),(R Z7600 u99 99),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3566,(R Z7750 u108 108),(R u65 Z126 65)⟩,⟨Z992,(R (R Z5145 u60 60) u124 124),Z992,Z992⟩,⟨(R u29 Z1568 29),(R Z6354 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z7030,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3773,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1143 u88 88),(R (R Z5478 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6518,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2785,(R Z7272 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z547,(R (R Z4769 u8 8) u72 72),Z547,Z547⟩,⟨Z1344,(R (R Z5867 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2182,Z6694,Z2182,Z2182⟩,⟨Z3041,(R Z7506 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4862 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1445,Z6106,Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3313 u124 124),(R (R Z7645 u88 88) u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3355,(R Z7673 u88 88),(R u65 Z19 65)⟩,⟨(R u16 (R Z803 u8 8) 16),Z4938,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1487 93),Z6178,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z6866 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3620,(R Z7782 u99 99),(R Z190 u72 72)⟩,⟨Z1019,(R (R Z5300 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1645,(R Z6414 u99 99),Z1645,Z1645⟩,⟨(R u49 Z2591 49),Z7124,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z480,Z3873,Z480,Z480⟩,⟨Z1192,(R (R Z5605 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u104 Z1954 104),Z6568,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u56 Z2845 56),(R (R Z7336 u88 88) u108 108),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4792 u8 8) u72 72),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1369,Z5988,Z1369,Z1369⟩,⟨(R (R Z2236 u99 99) u108 108),Z6743,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3158,(R Z7548 u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3424,Z7694,(R u1 Z44 1)⟩,⟨Z929,Z5007,Z929,Z929⟩,⟨(R u29 Z1503 29),Z6218,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2433 u103 103),Z6948,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨Z264,Z3680,(R Z7821 u108 108),Z264⟩,⟨(R u93 Z1070 93),Z5342,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,(R Z6452 u88 88),Z1749,Z1749⟩,⟨(R Z2678 u124 124),Z7168,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z501,(R (R Z4735 u8 8) u72 72),Z501,Z501⟩,⟨(R u56 Z1216 56),(R (R Z5722 u60 60) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6632 u108 108),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u113 Z2939 113),(R Z7369 u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z599,(R (R Z4815 u8 8) u72 72),Z599,Z599⟩,⟨Z1400,Z6024,Z1400,Z1400⟩,⟨(R Z2263 u60 60),(R Z6797 u99 99),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3233,(R (R Z7571 u88 88) u108 108),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z7723,(R u1 Z91 1)⟩,⟨Z971,Z5077,Z971,Z971⟩,⟨(R u93 Z1535 93),(R Z6268 u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6992 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3732,Z7845,(R Z297 u72 72)⟩,⟨Z1114,Z5420,Z1114,Z1114⟩,⟨Z1822,(R Z6488 u88 88),Z1822,Z1822⟩,⟨Z2754,(R Z7241 u108 108),Z2754,Z2754⟩⟩,⟨⟨Z528,(R (R Z4754 u8 8) u72 72),Z528,Z528⟩,⟨Z1318,(R (R Z5786 u60 60) u124 124),Z1318,Z1318⟩,⟨Z2147,Z6672,Z2147,Z2147⟩,⟨(R Z2994 u124 124),Z7490,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4842 u8 8) u72 72),Z671,Z671⟩,⟨Z1418,Z6078,Z1418,Z1418⟩,⟨(R u109 Z2318 109),(R (R Z6820 u88 88) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u56 Z3273 56),(R Z7617 u108 108),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z161,Z3581,Z7754,Z161⟩,⟨Z996,(R (R Z5190 u60 60) u124 124),Z996,Z996⟩,⟨(R u93 Z1582 93),(R Z6366 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),(R Z7061 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨(R Z1147 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1880 45),Z6532,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7280,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z554,(R (R Z4773 u8 8) u72 72),Z554,Z554⟩,⟨Z1349,Z5886,Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z6701,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3045,(R Z7510 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4871 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1453,(R Z6122 u88 88),Z1453,Z1453⟩,⟨(R u45 Z2335 45),(R Z6841 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7649 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R Z7680 u88 88),(R u65 Z25 65)⟩,⟨(R Z904 u17 17),Z4951,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1491 93),(R Z6186 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6870,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z194,Z3637,(R Z7786 u99 99),Z194⟩,⟨Z1029,Z5313,Z1029,Z1029⟩,⟨(R (R Z1656 u80 80) u88 88),Z6426,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),Z7133,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z485,Z3877,Z485,Z485⟩,⟨(R Z1197 u88 88),(R (R Z5650 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 Z1963 104),(R Z6580 u99 99),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u56 Z2853 56),(R Z7344 u99 99),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4798 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1380,(R Z5996 u99 99),Z1380,Z1380⟩,⟨(R (R Z2240 u99 99) u108 108),Z6754,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3182,Z7553,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R Z7700 u99 99),(R u65 Z64 65)⟩,⟨(R Z933 u81 81),Z5015,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1507 29),Z6232,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u104 Z2469 104),(R Z6962 u99 99),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z270 u8 8),Z3688,(R Z7825 u108 108),(R Z270 u8 8)⟩,⟨(R u93 Z1083 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R (R Z6460 u88 88) u99 99),Z1756,Z1756⟩,⟨(R u49 Z2682 49),(R Z7215 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,(R (R Z4739 u8 8) u72 72),Z506,Z506⟩,⟨(R u29 Z1255 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R Z6640 u108 108),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,⟨Z2956,(R Z7381 u108 108),Z2956,Z2956⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1404,Z6034,Z1404,Z1404⟩,⟨(R Z2267 u60 60),Z6804,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3242,(R Z7577 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R Z7735 u99 99),(R u1 Z101 1)⟩,⟨(R Z983 u81 81),Z5096,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1554 29),Z6278,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R Z7003 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3738,Z7851,(R u39 Z315 39)⟩,⟨Z1119,Z5437,Z1119,Z1119⟩,⟨Z1832,Z6496,Z1832,Z1832⟩,⟨Z2770,(R Z7250 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z536,(R (R Z4758 u8 8) u72 72),Z536,Z536⟩,⟨Z1327,Z5816,Z1327,Z1327⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,⟨(R Z2998 u124 124),Z7496,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z714,(R (R Z4849 u8 8) u72 72),Z714,Z714⟩,⟨Z1434,Z6088,Z1434,Z1434⟩,⟨(R u109 Z2322 109),(R Z6825 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3280,Z7627,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z165,Z3587,Z7759,Z165⟩,⟨Z1000,Z5196,Z1000,Z1000⟩,⟨(R u93 Z1592 93),Z6380,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),(R Z7086 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1154,(R (R Z5529 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u109 Z1906 109),(R Z6544 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2807 39),Z7292,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z558,(R (R Z4778 u8 8) u72 72),Z558,Z558⟩,⟨Z1353,Z5939,Z1353,Z1353⟩,⟨Z2191,Z6708,Z2191,Z2191⟩,⟨(R Z3049 u124 124),Z7517,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z776,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z776,Z776⟩,⟨(R Z1463 u124 124),(R Z6134 u99 99),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2339 45),Z6845,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3323,(R (R Z7654 u88 88) u99 99),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3382,(R Z7684 u88 88),(R u1 Z36 1)⟩,⟨(R Z908 u17 17),(R (R Z4963 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1495 93),Z6194,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6874,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,(R Z7790 u99 99),(R u65 Z226 65)⟩,⟨(R Z1036 u88 88),Z5320,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1723,Z6434,Z1723,Z1723⟩,⟨Z2628,(R Z7141 u99 99),Z2628,Z2628⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨Z1202,Z5662,Z1202,Z1202⟩,⟨(R u39 Z1989 39),(R Z6588 u99 99),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 (R Z2864 u40 40) 56),(R Z7353 u99 99),(R u56 (R Z2864 u40 40) 56),(R u56 (R Z2864 u40 40) 56)⟩⟩,⟨⟨Z580,(R (R Z4802 u8 8) u72 72),Z580,Z580⟩,⟨Z1388,Z6008,Z1388,Z1388⟩,⟨Z2246,(R Z6772 u108 108),Z2246,Z2246⟩,⟨Z3199,Z7560,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,(R Z7704 u99 99),(R u65 Z68 65)⟩,⟨(R Z957 u17 17),(R (R Z5044 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6246 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R (R Z6975 u88 88) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z283,Z3718,(R Z7832 u108 108),Z283⟩,⟨Z1096,Z5381,Z1096,Z1096⟩,⟨(R Z1762 u97 97),(R Z6472 u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2719 113),(R Z7228 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R (R Z4745 u8 8) u72 72),Z510,Z510⟩,⟨(R u93 Z1287 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z6652 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,Z7390,Z2978,Z2978⟩⟩,⟨⟨Z618,(R (R Z4827 u8 8) u72 72),Z618,Z618⟩,⟨Z1409,Z6052,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R Z6811 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3260,(R Z7588 u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R Z7739 u99 99),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),Z5127,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u29 Z1564 29),Z6290,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z7022,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3759,Z340,Z340⟩,⟨Z1131,Z5457,Z1131,Z1131⟩,⟨(R u104 Z1856 104),Z6510,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2781 u120 120),(R (R Z7258 u99 99) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z543,(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),Z543,Z543⟩,⟨Z1336,(R (R Z5851 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2170,Z6684,Z2170,Z2170⟩,⟨Z3019,(R Z7501 u88 88),Z3019,Z3019⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4854 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1440,Z6096,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6829,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R Z7637 u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z176,Z3594,Z7764,Z176⟩,⟨Z1004,Z5229,Z1004,Z1004⟩,⟨Z1604,Z6394,Z1604,Z1604⟩,⟨(R u49 Z2576 49),Z7103,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3847,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1165,Z5541,Z1165,Z1165⟩,⟨Z1930,Z6552,Z1930,Z1930⟩,⟨(R Z2835 u120 120),Z7318,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z562,(R (R Z4783 u8 8) u72 72),Z562,Z562⟩,⟨Z1357,Z5964,Z1357,Z1357⟩,⟨Z2199,Z6726,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7530,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1473 29),Z6148,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),(R Z6850 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3331,(R (R Z7658 u88 88) u99 99),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R (R Z7670 u88 88) u108 108),(R u1 Z9 1)⟩,⟨(R u16 Z793 16),Z4915,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1484 93),Z6162,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z6863 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z187,Z3615,(R (R Z7779 u99 99) u108 108),Z187⟩,⟨Z1009,Z5267,Z1009,Z1009⟩,⟨(R u16 Z1626 16),Z6408,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2588 49),(R Z7117 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z472,Z3861,Z472,Z472⟩,⟨Z1187,(R (R Z5585 u60 60) u124 124),Z1187,Z1187⟩,⟨(R Z1948 u40 40),Z6562,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2841 56),Z7330,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z567,(R (R Z4788 u8 8) u72 72),Z567,Z567⟩,⟨Z1363,(R Z5982 u88 88),Z1363,Z1363⟩,⟨Z2212,Z6737,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7537 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,(R Z7690 u108 108),(R u1 Z41 1)⟩,⟨Z924,(R (R Z4999 u60 60) u124 124),Z924,Z924⟩,⟨Z1500,Z6210,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6925 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z244,Z3672,(R Z7818 u108 108),Z244⟩,⟨(R Z1041 u88 88),Z5331,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1735 u33 33),Z6446,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7165,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨(R u56 Z1210 56),(R (R Z5705 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6598 u99 99),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u113 Z2928 113),(R Z7364 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z585,(R (R Z4811 u8 8) u72 72),Z585,Z585⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨Z2255,(R Z6794 u88 88),Z2255,Z2255⟩,⟨Z3211,(R Z7567 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7716 u108 108),Z88⟩,⟨Z968,Z5074,Z968,Z968⟩,⟨(R u93 Z1532 93),(R Z6258 u99 99),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),(R Z6983 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3726,Z7841,(R Z294 u72 72)⟩,⟨Z1108,(R (R Z5409 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1818,(R Z6482 u88 88),Z1818,Z1818⟩,⟨(R u56 Z2748 56),(R Z7235 u88 88),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z522,(R (R Z4751 u8 8) u72 72),Z522,Z522⟩,⟨Z1309,(R (R Z5771 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u109 Z2122 109),Z6664,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z7396,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4836 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,(R Z6068 u99 99),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z6817,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,(R Z7601 u99 99),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R Z7751 u108 108),(R u65 Z128 65)⟩,⟨Z993,(R (R Z5154 u60 60) u124 124),Z993,Z993⟩,⟨(R u29 Z1569 29),(R Z6356 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),Z7032,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3793,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1144 u88 88),Z5479,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z6520,Z1871,Z1871⟩,⟨(R Z2786 u120 120),(R Z7274 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z548,(R (R Z4770 u8 8) u72 72),Z548,Z548⟩,⟨Z1345,Z5868,Z1345,Z1345⟩,⟨(R Z2183 u108 108),Z6696,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,(R Z7507 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z750,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z750,Z750⟩,⟨Z1447,Z6114,Z1447,Z1447⟩,⟨(R u45 Z2332 45),Z6835,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7646 u88 88),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7674 u88 88),(R u65 Z20 65)⟩,⟨Z883,Z4939,Z883,Z883⟩,⟨(R u93 Z1488 93),Z6182,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6867 u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z191,Z3632,(R Z7783 u99 99),Z191⟩,⟨Z1023,(R (R Z5310 u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6416 u99 99),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R Z7128 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z481,Z3874,Z481,Z481⟩,⟨Z1193,(R (R Z5614 u60 60) u124 124),Z1193,Z1193⟩,⟨Z1957,(R (R Z6574 u99 99) u108 108),Z1957,Z1957⟩,⟨(R u56 Z2847 56),(R Z7339 u88 88),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z573,(R (R Z4793 u8 8) u72 72),Z573,Z573⟩,⟨Z1370,Z5990,Z1370,Z1370⟩,⟨(R (R Z2237 u99 99) u108 108),Z6744,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3179,(R Z7550 u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,Z7695,(R u1 Z45 1)⟩,⟨(R Z930 u81 81),(R (R Z5009 u60 60) u124 124),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1504 29),Z6222,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,(R Z6950 u99 99),Z2435,Z2435⟩⟩,⟨⟨Z267,Z3682,(R Z7822 u108 108),Z267⟩,⟨(R u93 Z1076 93),Z5345,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,(R Z6454 u88 88),Z1753,Z1753⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7181 u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z502,(R (R Z4736 u8 8) u72 72),Z502,Z502⟩,⟨(R u56 Z1219 56),Z5724,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6634 u108 108),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2942,(R Z7377 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z605,(R (R Z4816 u8 8) u72 72),Z605,Z605⟩,⟨Z1401,Z6026,Z1401,Z1401⟩,⟨Z2264,(R Z6799 u108 108),Z2264,Z2264⟩,⟨Z3234,(R Z7572 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z7725,(R u1 Z92 1)⟩,⟨Z972,Z5081,Z972,Z972⟩,⟨(R u93 Z1536 93),Z6270,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6994 u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z298,Z3733,Z7846,Z298⟩,⟨Z1116,Z5433,Z1116,Z1116⟩,⟨Z1826,(R Z6490 u88 88),Z1826,Z1826⟩,⟨Z2759,Z7242,Z2759,Z2759⟩⟩,⟨⟨Z531,(R (R Z4755 u8 8) u72 72),Z531,Z531⟩,⟨Z1321,(R (R Z5787 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,⟨(R Z2995 u124 124),(R Z7492 u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1419,Z6080,Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R (R Z6822 u88 88) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3274,Z7622,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3582,Z7756,(R Z162 u8 8)⟩,⟨Z997,(R (R Z5191 u60 60) u124 124),Z997,Z997⟩,⟨(R u93 Z1583 93),(R Z6368 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2554 113),Z7082,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1148,(R (R Z5500 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6534 u99 99),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 Z2796 56),Z7285,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z555,(R (R Z4774 u8 8) u72 72),Z555,Z555⟩,⟨Z1350,(R Z5907 u88 88),Z1350,Z1350⟩,⟨Z2187,Z6702,Z2187,Z2187⟩,⟨(R Z3046 u124 124),(R Z7511 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1456,Z6126,Z1456,Z1456⟩,⟨(R u45 Z2336 45),Z6842,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R Z7650 u88 88),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z7681 u88 88),(R u65 Z28 65)⟩,⟨(R Z905 u17 17),Z4956,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1492 93),(R Z6187 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z6871,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3639,(R Z7787 u99 99),(R u1 Z195 1)⟩,⟨Z1030,Z5316,Z1030,Z1030⟩,⟨(R (R Z1657 u80 80) u88 88),Z6428,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z7134,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,Z3878,Z486,Z486⟩,⟨(R Z1198 u88 88),(R (R Z5651 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 Z1966 104),(R Z6582 u99 99),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u56 Z2855 56),(R Z7346 u108 108),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4799 u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,(R Z6002 u108 108),Z1381,Z1381⟩,⟨(R Z2241 u99 99),(R Z6757 u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3183,Z7556,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3458,(R Z7701 u99 99),(R u65 Z65 65)⟩,⟨(R Z934 u81 81),(R (R Z5018 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1508 29),Z6238,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u104 Z2475 104),(R Z6971 u88 88),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z272,Z3708,(R Z7826 u108 108),Z272⟩,⟨(R u93 Z1088 93),Z5375,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1759 u97 97),(R (R Z6466 u88 88) u108 108),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2708 113),(R Z7218 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,(R (R Z4740 u8 8) u72 72),Z507,Z507⟩,⟨(R u29 Z1266 29),Z5737,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R Z6644 u108 108),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,⟨Z2965,(R Z7382 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4824 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1406,Z6038,Z1406,Z1406⟩,⟨(R Z2268 u60 60),(R Z6806 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3244,(R Z7579 u99 99),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R Z7736 u99 99),(R u1 Z102 1)⟩,⟨(R Z984 u81 81),(R (R Z5099 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1555 29),Z6280,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z7004 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3739,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1121,Z5441,Z1121,Z1121⟩,⟨Z1833,(R Z6498 u99 99),Z1833,Z1833⟩,⟨Z2777,Z7251,Z2777,Z2777⟩⟩,⟨⟨Z539,(R (R Z4759 u8 8) u72 72),Z539,Z539⟩,⟨Z1328,(R (R Z5840 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2157,Z6681,Z2157,Z2157⟩,⟨Z2999,Z7498,Z2999,Z2999⟩⟩,⟨⟨Z715,(R (R Z4850 u8 8) u72 72),Z715,Z715⟩,⟨(R Z1437 u60 60),Z6090,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2323 109),(R Z6826 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u56 Z3284 56),(R Z7633 u88 88),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3589,Z7760,(R Z166 u8 8)⟩,⟨Z1001,Z5197,Z1001,Z1001⟩,⟨(R u93 Z1593 93),Z6382,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),Z7089,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1155,Z5531,Z1155,Z1155⟩,⟨(R u109 Z1917 109),Z6546,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2828,(R Z7308 u88 88),Z2828,Z2828⟩⟩,⟨⟨Z559,(R (R Z4779 u8 8) u72 72),Z559,Z559⟩,⟨Z1354,Z5954,Z1354,Z1354⟩,⟨Z2194,Z6710,Z2194,Z2194⟩,⟨(R Z3050 u124 124),(R Z7522 u99 99),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4887 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1464 u124 124),(R Z6136 u99 99),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2356 109),Z6846,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,(R (R Z7655 u88 88) u99 99),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R Z7685 u88 88),(R u1 Z37 1)⟩,⟨Z920,Z4968,Z920,Z920⟩,⟨(R u93 Z1496 93),Z6196,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z6876,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3645,(R Z7792 u99 99),(R u65 Z227 65)⟩,⟨(R Z1037 u88 88),(R (R Z5324 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1727,Z6436,Z1727,Z1727⟩,⟨(R u56 Z2647 56),(R Z7142 u99 99),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z492,Z3882,Z492,Z492⟩,⟨Z1203,(R (R Z5669 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u39 Z1990 39),(R Z6590 u99 99),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 (R Z2865 u40 40) 56),(R Z7355 u108 108),(R u56 (R Z2865 u40 40) 56),(R u56 (R Z2865 u40 40) 56)⟩⟩,⟨⟨Z581,(R (R Z4803 u8 8) u72 72),Z581,Z581⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨Z2247,Z6775,Z2247,Z2247⟩,⟨Z3205,Z7562,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3471,(R Z7712 u108 108),(R u65 Z69 65)⟩,⟨(R Z959 u17 17),(R (R Z5048 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1528 93),(R Z6248 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2496 49),(R Z6976 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z290,Z3719,Z7833,Z290⟩,⟨Z1098,Z5388,Z1098,Z1098⟩,⟨(R Z1763 u97 97),(R Z6474 u88 88),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2720 113),(R (R Z7229 u88 88) u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,(R (R Z4746 u8 8) u72 72),Z511,Z511⟩,⟨(R u93 Z1292 93),Z5745,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6654,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2979,Z7391,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4828 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,(R Z6054 u88 88),Z1410,Z1410⟩,⟨(R u45 Z2303 45),Z6812,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3261,(R Z7590 u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R Z7740 u99 99),(R u65 Z116 65)⟩,⟨Z989,(R (R Z5135 u60 60) u124 124),Z989,Z989⟩,⟨(R u29 Z1565 29),Z6292,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z7023,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3762,Z343,Z343⟩,⟨Z1139,Z5464,Z1139,Z1139⟩,⟨(R u104 Z1857 104),Z6512,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2782 u120 120),(R Z7259 u99 99),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z544,(R (R Z4766 u8 8) u72 72),Z544,Z544⟩,⟨Z1341,Z5852,Z1341,Z1341⟩,⟨Z2171,Z6688,Z2171,Z2171⟩,⟨(R Z3023 u60 60),(R Z7502 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1441,Z6098,Z1441,Z1441⟩,⟨(R u109 Z2328 109),(R Z6830 u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3306,(R Z7638 u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z177,Z3595,Z7765,Z177⟩,⟨Z1005,(R (R Z5244 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1606,Z6400,Z1606,Z1606⟩,⟨(R u49 Z2577 49),(R Z7108 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z455,Z3848,Z455,Z455⟩,⟨Z1167,Z5550,Z1167,Z1167⟩,⟨Z1943,Z6554,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),Z7319,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z563,(R (R Z4784 u8 8) u72 72),Z563,Z563⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨Z2203,Z6729,Z2203,Z2203⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7532 u99 99) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1474 29),Z6150,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2360 109),(R Z6851 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R (R Z7659 u88 88) u99 99),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
